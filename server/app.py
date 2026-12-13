#!/usr/bin/env python3
"""University Meals backend: anonymous install stats + announcements + FCM push.

Privacy: stores only a random anonymous installId, app version, wilaya code,
residence name
and timestamps. No names, matricules or passwords ever.
Storage: Postgres (DATABASE_URL) single-row JSONB, so stats/announcements
survive redeploys/restarts. Falls back to a local JSON file when no
DATABASE_URL is set (local dev).
"""
import base64
import hmac
import json
import os
import re
import socket
import sys
import copy
import threading
import time
import urllib.parse
import urllib.request
from datetime import datetime, timezone
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

DATA_FILE = os.environ.get("DATA_FILE", "data.json")
ADMIN_PASSWORD = os.environ.get("ADMIN_PASSWORD", "")
FCM_TOPIC = "announcements"
ADMIN_TOPIC = "admin-alerts"
_lock = threading.Lock()
INSTALL_ID_RE = re.compile(r"^[A-Za-z0-9_-]{8,64}$")

WILAYA_NAMES = {
    "1": "أدرار", "2": "الشلف", "3": "الأغواط", "4": "أم البواقي",
    "5": "باتنة", "6": "بجاية", "7": "بسكرة", "8": "بشار",
    "9": "البليدة", "10": "البويرة", "11": "تمنراست", "12": "تبسة",
    "13": "تلمسان", "14": "تيارت", "15": "تيزي وزو", "16": "الجزائر",
    "17": "الجلفة", "18": "جيجل", "19": "سطيف", "20": "سعيدة",
    "21": "سكيكدة", "22": "سيدي بلعباس", "23": "عنابة", "24": "قالمة",
    "25": "قسنطينة", "26": "المدية", "27": "مستغانم", "28": "المسيلة",
    "29": "معسكر", "30": "ورقلة", "31": "وهران", "32": "البيض",
    "33": "إليزي", "34": "برج بوعريريج", "35": "بومرداس", "36": "الطارف",
    "37": "تندوف", "38": "تيسمسيلت", "39": "الوادي", "40": "خنشلة",
    "41": "سوق أهراس", "42": "تيبازة", "43": "ميلة", "44": "عين الدفلى",
    "45": "النعامة", "46": "عين تموشنت", "47": "غرداية", "48": "غليزان",
    "49": "تيميمون", "50": "برج باجي مختار", "51": "أولاد جلال", "52": "بني عباس",
    "53": "عين صالح", "54": "عين قزام", "55": "تقرت", "56": "جانت",
    "57": "المغير", "58": "المنيعة",
}


def wilaya_label(code):
    code = str(code or "").strip()
    if code in WILAYA_NAMES:
        return code + " " + WILAYA_NAMES[code]
    return "غير معروفة بعد"


def now_iso():
    return datetime.now(timezone.utc).isoformat()


def ensure(data):
    if not isinstance(data, dict):
        data = {}
    data.setdefault("installs", {})
    data.setdefault("announcements", [])
    data.setdefault("bookingHealth", [])
    data.setdefault("banner", {"on": False, "text": "", "wilaya": "", "id": 0})
    data.setdefault("lastAdminAlertAt", 0)
    return data


DATABASE_URL = os.environ.get("DATABASE_URL", "")
_db_ready = False


class DbUnavailable(Exception):
    pass


_ipv4_cache = {"host": None, "addr": None, "at": 0.0}


def _connect(timeout=10):
    """Connect forcing IPv4. Neon hostnames also resolve to IPv6, and
    Render's network has no IPv6 route: libpq then hangs/fails with
    'Network is unreachable' (2026-12-13 stats outage). hostaddr pins
    the IPv4 address while host= in the URL keeps TLS SNI/cert checks."""
    import psycopg
    host = urllib.parse.urlparse(DATABASE_URL).hostname
    if not host or "neon.tech" not in host:
        return psycopg.connect(DATABASE_URL, connect_timeout=timeout)
    # Use the direct (non-pooler) endpoint host: with hostaddr pinning,
    # the pooler SNI/endpoint routing rejects auth. Single instance
    # does not need PgBouncer pooling.
    direct = host.replace("-pooler", "")
    now = time.time()
    if _ipv4_cache["host"] != direct or now - _ipv4_cache["at"] > 300:
        infos = socket.getaddrinfo(direct, 5432, socket.AF_INET,
                                   socket.SOCK_STREAM)
        _ipv4_cache.update(host=direct, addr=infos[0][4][0], at=now)
    endpoint = direct.split(".")[0]
    # channel_binding=require in the Neon URL breaks SCRAM auth when
    # hostaddr pinning is used; drop it (TLS still required by sslmode).
    parts = urllib.parse.urlparse(DATABASE_URL)
    query = [(k, v) for k, v in urllib.parse.parse_qsl(parts.query)
             if k != "channel_binding"]
    conninfo = urllib.parse.urlunparse(
        parts._replace(query=urllib.parse.urlencode(query)))
    return psycopg.connect(
        conninfo, connect_timeout=timeout, host=direct,
        hostaddr=_ipv4_cache["addr"],
        options="endpoint=%s -c statement_timeout=8000" % endpoint)


def _db():
    return _connect(10)


def _db_init(cur):
    global _db_ready
    if not _db_ready:
        cur.execute("CREATE TABLE IF NOT EXISTS kv ("
                    "id int PRIMARY KEY, data jsonb NOT NULL)")
        _db_ready = True


def _db_retry(work):
    """Run work(cur) in one transaction, retrying transient DB failures.

    Raises DbUnavailable after all attempts. NEVER falls back to an empty
    state: a failed load that returns {} followed by a successful save
    would wipe every install/announcement (the 2026-12-13 stats reset).
    """
    last = None
    for attempt, delay in enumerate((0, 1)):
        if delay:
            time.sleep(delay)
        try:
            with _db() as conn, conn.cursor() as cur:
                _db_init(cur)
                result = work(cur)
                conn.commit()
                return result
        except DbUnavailable:
            raise
        except Exception as exc:
            last = exc
            _ipv4_cache["at"] = 0.0
            print("db attempt failed:", type(exc).__name__,
                  re.sub(r"postgres(ql)?://\S+", "[db]", str(exc))[:200],
                  file=sys.stderr, flush=True)
    raise DbUnavailable(type(last).__name__ if last else "unknown")


_cache = {"data": None, "at": 0.0}


def _cache_put(data):
    _cache["data"] = copy.deepcopy(data)
    _cache["at"] = time.time()


def load_cached(max_age=20):
    """Read-only path: serve fresh-enough cache, refresh when stale, and
    serve stale data rather than hang/fail when Neon is unreachable."""
    if _cache["data"] is not None and time.time() - _cache["at"] < max_age:
        return copy.deepcopy(_cache["data"])
    try:
        return load()
    except DbUnavailable:
        if _cache["data"] is not None:
            return copy.deepcopy(_cache["data"])
        raise


def load():
    if DATABASE_URL:
        def work(cur):
            cur.execute("SELECT data FROM kv WHERE id=1")
            row = cur.fetchone()
            return ensure(row[0]) if row else ensure({})
        data = _db_retry(work)
        _cache_put(data)
        return data
    try:
        with open(DATA_FILE, encoding="utf-8") as fh:
            return ensure(json.load(fh))
    except Exception:
        return ensure({})


def _record_count(data):
    return len(data.get("installs", {})) + len(data.get("announcements", []))


def save(data):
    if DATABASE_URL:
        def work(cur):
            # Catastrophic-shrink guard: no legitimate path drops installs+
            # announcements from >=3 to <=1 in one save (deletes remove one
            # at a time). Refuse rather than wipe.
            cur.execute("SELECT data FROM kv WHERE id=1 FOR UPDATE")
            row = cur.fetchone()
            if row:
                old = ensure(row[0])
                if _record_count(old) >= 3 and _record_count(data) <= 1:
                    raise DbUnavailable("shrink_guard")
            cur.execute(
                "INSERT INTO kv (id, data) VALUES (1, %s::jsonb) "
                "ON CONFLICT (id) DO UPDATE SET data=EXCLUDED.data",
                (json.dumps(data, ensure_ascii=False),))
        _db_retry(work)
        _cache_put(data)
        return
    tmp = DATA_FILE + ".tmp"
    with open(tmp, "w", encoding="utf-8") as fh:
        json.dump(data, fh, ensure_ascii=False)
    os.replace(tmp, DATA_FILE)


_db_status = {"ok": None, "at": 0.0, "error": None}


def db_probe():
    """Real-connectivity check; result cached for /health. Render's health
    checker disconnects after a few seconds, so /health itself must reply
    instantly from cache and never wait on Neon (a synchronous probe kept
    the 2026-12-13 deploy stuck in update_in_progress)."""
    if not DATABASE_URL:
        _db_status.update(ok=False, at=time.time())
        return False
    try:
        with _connect(8) as conn, conn.cursor() as cur:
            cur.execute("SELECT 1")
            cur.fetchone()
        _db_status.update(ok=True, at=time.time(), error=None)
        return True
    except Exception as exc:
        err = type(exc).__name__ + ": " + re.sub(
            r"postgres(ql)?://\S+", "[db]", str(exc))[:200]
        _db_status.update(ok=False, at=time.time(), error=err)
        print("db probe failed:", err, file=sys.stderr, flush=True)
        return False


# ---- FCM HTTP v1 via service account (optional) ----
_fcm_token = {"value": None, "exp": 0}


def fcm_access_token(sa):
    if _fcm_token["value"] and time.time() < _fcm_token["exp"] - 60:
        return _fcm_token["value"]
    from cryptography.hazmat.primitives import hashes, serialization
    from cryptography.hazmat.primitives.asymmetric import padding

    def b64(obj):
        raw = json.dumps(obj, separators=(",", ":")).encode()
        return base64.urlsafe_b64encode(raw).rstrip(b"=").decode()

    iat = int(time.time())
    unsigned = b64({"alg": "RS256", "typ": "JWT"}) + "." + b64({
        "iss": sa["client_email"],
        "scope": "https://www.googleapis.com/auth/firebase.messaging",
        "aud": "https://oauth2.googleapis.com/token",
        "iat": iat, "exp": iat + 3600,
    })
    key = serialization.load_pem_private_key(sa["private_key"].encode(), None)
    sig = key.sign(unsigned.encode(), padding.PKCS1v15(), hashes.SHA256())
    jwt = unsigned + "." + base64.urlsafe_b64encode(sig).rstrip(b"=").decode()
    body = urllib.parse.urlencode({
        "grant_type": "urn:ietf:params:oauth:grant-type:jwt-bearer",
        "assertion": jwt,
    }).encode()
    req = urllib.request.Request("https://oauth2.googleapis.com/token", data=body)
    with urllib.request.urlopen(req, timeout=20) as resp:
        tok = json.loads(resp.read())
    _fcm_token["value"] = tok["access_token"]
    _fcm_token["exp"] = time.time() + int(tok.get("expires_in", 3600))
    return _fcm_token["value"]


def parse_send_at(value):
    """Accept epoch ms/s or ISO string; return aware datetime or None."""
    if value is None or value == "":
        return None
    try:
        if isinstance(value, (int, float)) or str(value).strip().isdigit():
            ts = float(value)
            if ts > 1e11:
                ts /= 1000.0
            return datetime.fromtimestamp(ts, timezone.utc)
        dt = datetime.fromisoformat(str(value).replace("Z", "+00:00"))
        return dt if dt.tzinfo else dt.replace(tzinfo=timezone.utc)
    except Exception:
        return None


def process_due():
    """Send scheduled announcements whose time came. Called on every
    request and by a background loop. Render free tier sleeps when idle:
    the loop pauses then, and overdue items fire on the next request/wake."""
    due = []
    if not _lock.acquire(blocking=False):
        return
    try:
        data = load()
        changed = False
        for item in data["announcements"]:
            if item.get("status") == "scheduled":
                when = parse_send_at(item.get("sendAt"))
                if when and when <= datetime.now(timezone.utc):
                    item["status"] = "sent"
                    item["at"] = now_iso()
                    due.append(item)
                    changed = True
        if changed:
            save(data)
    finally:
        _lock.release()
    for item in due:
        send_fcm(item["title"], item["body"], item.get("id"))


def _scheduler_loop():
    while True:
        time.sleep(45)
        try:
            db_probe()
        except Exception:
            pass
        try:
            process_due()
        except Exception:
            pass


def send_fcm(title, body_text, ann_id=None, topic=None, typ="announcement"):
    """Returns (sent: bool, detail: str). Missing service account = graceful."""
    raw = os.environ.get("FIREBASE_SERVICE_ACCOUNT_JSON", "").strip()
    if not raw:
        return False, "firebase_not_configured"
    try:
        sa = json.loads(raw)
        token = fcm_access_token(sa)
        payload = json.dumps({"message": {
            "topic": topic or FCM_TOPIC,
            "notification": {"title": title, "body": body_text},
            "data": {"type": typ, "title": title, "body": body_text,
                         "id": ("srv-%s" % ann_id) if ann_id else ""},
            "android": {"priority": "high"},
        }}).encode()
        url = ("https://fcm.googleapis.com/v1/projects/"
               f"{sa['project_id']}/messages:send")
        req = urllib.request.Request(url, data=payload, method="POST")
        req.add_header("Authorization", "Bearer " + token)
        req.add_header("Content-Type", "application/json")
        with urllib.request.urlopen(req, timeout=20) as resp:
            resp.read()
        return True, "sent"
    except Exception as exc:  # never break announce on FCM failure
        return False, f"fcm_error: {type(exc).__name__}"


class Handler(BaseHTTPRequestHandler):
    def log_message(self, *args):
        pass

    def reply(self, code, obj):
        body = json.dumps(obj, ensure_ascii=False).encode()
        self.send_response(code)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Access-Control-Allow-Origin", "*")
        self.send_header("Access-Control-Allow-Headers", "Content-Type, X-Admin-Password")
        self.send_header("Content-Length", str(len(body)))
        try:
            self.end_headers()
            self.wfile.write(body)
        except (BrokenPipeError, ConnectionResetError):
            pass

    def read_json(self):
        try:
            length = int(self.headers.get("Content-Length", 0))
            if length <= 0 or length > 65536:
                return {}
            return json.loads(self.rfile.read(length) or b"{}")
        except Exception:
            return {}

    def admin_ok(self):
        given = self.headers.get("X-Admin-Password", "")
        return bool(ADMIN_PASSWORD) and hmac.compare_digest(given, ADMIN_PASSWORD)

    def do_OPTIONS(self):
        self.reply(204, {})

    def do_GET(self):
        try:
            self._do_get()
        except DbUnavailable:
            self.reply(503, {"error": "db_unavailable"})
        except Exception:
            self.reply(500, {"error": "internal"})

    def do_POST(self):
        try:
            self._do_post()
        except DbUnavailable:
            self.reply(503, {"error": "db_unavailable"})
        except Exception:
            self.reply(500, {"error": "internal"})

    def _do_get(self):
        path = urllib.parse.urlparse(self.path).path
        if path in ("/", "/health"):
            return self.reply(200, {"ok": True, "service": "university-meals",
                                    "fcm": bool(os.environ.get(
                                        "FIREBASE_SERVICE_ACCOUNT_JSON")),
                                    "db": bool(DATABASE_URL),
                                    "dbOk": _db_status["ok"],
                                    "dbError": _db_status.get("error")})
        if path == "/announcements":
            if True:
                items = [a for a in load_cached()["announcements"]
                         if a.get("status") != "scheduled"][-20:][::-1]
            return self.reply(200, {"announcements": items})
        if path == "/admin/announcements":
            if not self.admin_ok():
                return self.reply(401, {"error": "unauthorized"})
            if True:
                items = load_cached()["announcements"][::-1]
            return self.reply(200, {"announcements": items})
        if path == "/banner":
            wilaya = urllib.parse.parse_qs(
                urllib.parse.urlparse(self.path).query).get("wilaya", [""])[0]
            if True:
                b = load_cached().get("banner") or {}
            target = str(b.get("wilaya", "") or "")
            show = bool(b.get("on") and b.get("text")
                        and (not target or target == str(wilaya)))
            return self.reply(200, {"banner": b if show else
                                    {"on": False, "text": "", "wilaya": target,
                                     "id": b.get("id", 0)}})
        if path == "/admin/banner":
            if not self.admin_ok():
                return self.reply(401, {"error": "unauthorized"})
            if True:
                b = load_cached().get("banner") or {}
            return self.reply(200, {"banner": b})
        if path == "/stats":
            if not self.admin_ok():
                return self.reply(401, {"error": "unauthorized"})
            data = load_cached()
            installs = data["installs"].values()
            today = now_iso()[:10]
            week_ago = time.time() - 7 * 86400
            versions, wilayas, residences_raw = {}, {}, {}
            active_today = active_week = 0
            for inst in installs:
                versions[inst.get("version", "?")] = versions.get(inst.get("version", "?"), 0) + 1
                w = wilaya_label(inst.get("wilaya", ""))
                wilayas[w] = wilayas.get(w, 0) + 1
                res = str(inst.get("residence", "") or "").strip()
                if res:
                    residences_raw[res] = residences_raw.get(res, 0) + 1
                if inst.get("lastSeen", "")[:10] == today:
                    active_today += 1
                try:
                    seen = datetime.fromisoformat(inst["lastSeen"]).timestamp()
                    if seen >= week_ago:
                        active_week += 1
                except Exception:
                    pass
            health = data.get("bookingHealth", [])
            def hsum(days):
                cut = time.time() - days * 86400
                ok = partial = fail = skipped = 0
                for h in health:
                    try:
                        ts = datetime.fromisoformat(h["at"]).timestamp()
                    except Exception:
                        continue
                    if ts < cut:
                        continue
                    if h.get("outcome") == "ok":
                        ok += 1
                    elif h.get("outcome") == "partial":
                        partial += 1
                    elif h.get("error") == "auth":
                        skipped += 1  # not logged in: benign, not a booking failure
                    else:
                        fail += 1
                total = ok + partial + fail
                return {"ok": ok, "partial": partial, "fail": fail,
                        "skippedAuth": skipped,
                        "total": total,
                        "successRate": round(100.0 * ok / total, 1) if total else None}
            errors = {}
            day_ago = time.time() - 86400
            for h in health:
                try:
                    if datetime.fromisoformat(h["at"]).timestamp() < day_ago:
                        continue
                except Exception:
                    continue
                if h.get("outcome") != "ok" and h.get("error"):
                    errors[h["error"]] = errors.get(h["error"], 0) + 1
            last_errors = sorted(errors.items(), key=lambda kv: -kv[1])[:5]
            # Top residences; small groups (<3) merge into أخرى so a
            # tiny count never points at identifiable students.
            residences = {}
            other_res = 0
            for name, n in sorted(residences_raw.items(),
                                  key=lambda kv: -kv[1]):
                if n >= 3:
                    residences[name] = n
                else:
                    other_res += n
            if other_res:
                residences["أخرى"] = other_res
            return self.reply(200, {
                "bookingHealth": {"today": hsum(1), "week": hsum(7),
                                  "lastErrors": [{"error": k, "count": v}
                                                 for k, v in last_errors]},
                "banner": data.get("banner"),
                "totalInstalls": len(data["installs"]),
                "activeToday": active_today,
                "activeWeek": active_week,
                "versions": versions,
                "wilayas": wilayas,
                "residences": residences,
                "announcements": len(data["announcements"]),
            })
        return self.reply(404, {"error": "not_found"})

    def _do_post(self):
        path = urllib.parse.urlparse(self.path).path
        body = self.read_json()
        if path in ("/register", "/ping"):
            install_id = str(body.get("installId", ""))
            if not INSTALL_ID_RE.match(install_id):
                return self.reply(400, {"error": "bad_install_id"})
            with _lock:
                data = load()
                inst = data["installs"].get(install_id)
                if inst is None:
                    inst = {"firstSeen": now_iso()}
                    data["installs"][install_id] = inst
                inst["lastSeen"] = now_iso()
                if body.get("version"):
                    inst["version"] = str(body["version"])[:20]
                if body.get("wilaya") is not None:
                    inst["wilaya"] = str(body["wilaya"])[:10]
                if body.get("residence"):
                    inst["residence"] = str(body["residence"]).strip()[:120]
                save(data)
            return self.reply(200, {"ok": True})
        if path == "/admin/delete-install":
            if not self.admin_ok():
                return self.reply(401, {"error": "unauthorized"})
            with _lock:
                data = load()
                existed = data["installs"].pop(str(body.get("installId", "")), None)
                save(data)
            return self.reply(200, {"ok": True, "deleted": bool(existed)})
        if path == "/admin/delete-announcement":
            if not self.admin_ok():
                return self.reply(401, {"error": "unauthorized"})
            target = str(body.get("id", ""))
            with _lock:
                data = load()
                before = len(data["announcements"])
                data["announcements"] = [
                    a for a in data["announcements"]
                    if str(a.get("id")) != target]
                save(data)
            return self.reply(200, {"ok": True,
                                    "deleted": len(data["announcements"]) < before})
        if path == "/booking-report":
            outcome = str(body.get("outcome", ""))
            if outcome not in ("ok", "partial", "fail"):
                return self.reply(400, {"error": "bad_outcome"})
            error = re.sub(r"[^a-z_]", "", str(body.get("error", ""))[:40])
            alert = None
            with _lock:
                data = load()
                data["bookingHealth"].append({
                    "at": now_iso(), "outcome": outcome,
                    "booked": max(0, min(99, int(body.get("booked", 0) or 0))),
                    "gaps": max(0, min(99, int(body.get("gaps", 0) or 0))),
                    "error": error,
                    "wilaya": str(body.get("wilaya", ""))[:10],
                    "version": str(body.get("version", ""))[:20]})
                cut = time.time() - 30 * 86400
                data["bookingHealth"] = [
                    h for h in data["bookingHealth"]
                    if parse_send_at(h.get("at")) and
                    parse_send_at(h["at"]).timestamp() >= cut][-2000:]
                hour_ago = time.time() - 3600
                fails = sum(1 for h in data["bookingHealth"]
                            if h["outcome"] == "fail" and h.get("error") != "auth"
                            and parse_send_at(h["at"]).timestamp() >= hour_ago)
                if (fails >= 3 and time.time() - float(
                        data.get("lastAdminAlertAt", 0) or 0) >= 3600):
                    data["lastAdminAlertAt"] = time.time()
                    alert = fails
                save(data)
            if alert:
                send_fcm("تنبيه فشل الحجز",
                         f"فشل الحجز {alert} مرات في آخر ساعة. تحقق من صحة الحجز.",
                         None, ADMIN_TOPIC, "admin_alert")
            return self.reply(200, {"ok": True})
        if path == "/admin/banner":
            if not self.admin_ok():
                return self.reply(401, {"error": "unauthorized"})
            text = str(body.get("text", "")).strip()[:300]
            on = bool(body.get("on")) and bool(text)
            with _lock:
                data = load()
                raw_w = str(body.get("wilaya", ""))
                raw_w = raw_w.translate(str.maketrans("٠١٢٣٤٥٦٧٨٩", "0123456789"))
                digits = "".join(c for c in raw_w if c.isdigit())[:2]
                data["banner"] = {"on": on, "text": text,
                                  "wilaya": digits,
                                  "id": int(time.time() * 1000)}
                save(data)
                b = data["banner"]
            return self.reply(200, {"ok": True, "banner": b})
        if path == "/announce":
            if not self.admin_ok():
                return self.reply(401, {"error": "unauthorized"})
            title = str(body.get("title", "")).strip()[:120]
            text = str(body.get("body", "")).strip()[:1000]
            if not title or not text:
                return self.reply(400, {"error": "title_and_body_required"})
            when = parse_send_at(body.get("sendAt"))
            scheduled = bool(when and when > datetime.now(timezone.utc))
            item = {"id": int(time.time() * 1000), "title": title,
                    "body": text, "at": now_iso(),
                    "status": "scheduled" if scheduled else "sent"}
            if scheduled:
                item["sendAt"] = when.isoformat()
            with _lock:
                data = load()
                data["announcements"].append(item)
                data["announcements"] = data["announcements"][-50:]
                save(data)
            if scheduled:
                return self.reply(200, {"ok": True, "scheduled": True,
                                        "fcmSent": False, "detail": "scheduled",
                                        "announcement": item})
            sent, detail = send_fcm(title, text, item["id"])
            return self.reply(200, {"ok": True, "fcmSent": sent, "detail": detail,
                                    "announcement": item})
        return self.reply(404, {"error": "not_found"})


if __name__ == "__main__":
    threading.Thread(target=_scheduler_loop, daemon=True).start()
    port = int(os.environ.get("PORT", "10000"))
    ThreadingHTTPServer(("0.0.0.0", port), Handler).serve_forever()
