#!/usr/bin/env python3
"""University Meals backend: anonymous install stats + announcements + FCM push
+ student support inbox (element 10, 2.7.0).

Privacy: stats store only a random anonymous installId, app version, wilaya
code, residence name and timestamps — never a name, matricule or password.
The one exception is a support message the student sends on purpose: its
text, plus name/matricule ONLY if the student explicitly chose to attach
them (anonymous is the client default); no installId is accepted or stored
with it, so an anonymous message cannot be linked to an install record.
Storage: Postgres (DATABASE_URL) single-row JSONB, so stats/announcements
survive redeploys/restarts. Falls back to a local JSON file when no
DATABASE_URL is set (local dev).
"""
import base64
import hashlib
import hmac
import ipaddress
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
import uuid
from collections import deque
from datetime import datetime, timezone
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

try:
    import fcntl
except ImportError:  # non-POSIX local dev; Render/Linux has it
    fcntl = None

DATA_FILE = os.environ.get("DATA_FILE", "data.json")
ADMIN_PASSWORD = os.environ.get("ADMIN_PASSWORD", "")
FCM_TOPIC = "announcements"
ADMIN_TOPIC = "admin-alerts"
_lock = threading.Lock()
INSTALL_ID_RE = re.compile(r"^[A-Za-z0-9_-]{8,64}$")


def _env_int(name, default):
    try:
        return int(os.environ.get(name, "") or default)
    except ValueError:
        return default


# ---- abuse guard tunables (element 7, 2.7.0) ----
# Sized from the prototype in training/2026-12-17-server-load-ratelimit
# (20/20) and today's reality (~39 installs, shared residence/university
# NAT). Per-IP limits bite only on NEW installs and on anonymous reports;
# a known install is never IP-limited. Shed stats writes reply
# 200 {"ok": true, "stored": false}: the app is fire-and-forget here
# (2.6.x checks only the 2xx status) and booking never depends on this
# server, so shedding must not trigger client retries.
MAX_INSTALLS = _env_int("MAX_INSTALLS", 20000)
EXPIRY_DAYS = _env_int("INSTALL_EXPIRY_DAYS", 90)
GLOBAL_NEW_PER_HOUR = _env_int("GLOBAL_NEW_PER_HOUR", 300)
IP_NEW_PER_HOUR = _env_int("IP_NEW_PER_HOUR", 30)
IP_NEW_PER_DAY = _env_int("IP_NEW_PER_DAY", 200)
KNOWN_PING_BURST = _env_int("KNOWN_PING_BURST", 20)
KNOWN_PING_REFILL_S = _env_int("KNOWN_PING_REFILL_S", 30)
REPORTS_PER_INSTALL_HOUR = _env_int("REPORTS_PER_INSTALL_HOUR", 6)
REPORT_DEDUPE_S = _env_int("REPORT_DEDUPE_S", 600)
ALERT_DISTINCT_FAILS = _env_int("ALERT_DISTINCT_FAILS", 3)
ALERT_COOLDOWN_S = 3600
ACTIVE_DAYS = 30           # identified reporter must have pinged within this
ANON_REPORTS_PER_IP_HOUR = _env_int("ANON_REPORTS_PER_IP_HOUR", 600)
PUBLIC_POST_PER_IP_MIN = _env_int("PUBLIC_POST_PER_IP_MIN", 300)
PUBLIC_GET_PER_IP_MIN = _env_int("PUBLIC_GET_PER_IP_MIN", 600)
ADMIN_MAX_FAILURES = _env_int("ADMIN_MAX_FAILURES", 10)
ADMIN_FAILURE_WINDOW_S = _env_int("ADMIN_FAILURE_WINDOW_S", 600)
ADMIN_LOCKOUT_S = _env_int("ADMIN_LOCKOUT_S", 600)
SCHEDULED_RETRY_BASE_S = 60
SCHEDULED_RETRY_MAX_S = 3600
SEND_CLAIM_STALE_S = 600   # a "sending" claim older than this is reclaimable
MAX_SEND_AT_AHEAD_S = 366 * 86400
# ---- support inbox tunables (element 10, 2.7.0) ----
# A support send is user-initiated and must fail loudly (429), never shed
# silently like stats. Per-IP is generous because a whole residence shares
# one NAT address and an outage is exactly when many students write at
# once; the global hourly cap (counted from stored timestamps, so it
# survives restarts), the stored-message cap and the admin-alert cooldown
# are what bound a flood. No installId is taken with a message, so there
# is deliberately no per-install limit to bind identity to.
SUPPORT_PER_IP_HOUR = _env_int("SUPPORT_PER_IP_HOUR", 30)
SUPPORT_GLOBAL_PER_HOUR = _env_int("SUPPORT_GLOBAL_PER_HOUR", 100)
SUPPORT_MAX_STORED = _env_int("SUPPORT_MAX_STORED", 500)
SUPPORT_TEXT_MAX = 1000
SUPPORT_ALERT_COOLDOWN_S = _env_int("SUPPORT_ALERT_COOLDOWN_S", 300)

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
    if not isinstance(data.get("supportMessages"), list):
        data["supportMessages"] = []
    data.setdefault("lastSupportAlertAt", 0)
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
    return (len(data.get("installs", {})) + len(data.get("announcements", []))
            + len(data.get("supportMessages", [])))


class _file_lock:
    """Cross-process lock for local-file mode (two dev processes on one
    DATA_FILE). No-op where fcntl is unavailable; _lock still serializes
    threads inside this process."""

    def __enter__(self):
        self._fh = None
        if fcntl is not None:
            self._fh = open(DATA_FILE + ".lock", "a+")
            fcntl.flock(self._fh, fcntl.LOCK_EX)
        return self

    def __exit__(self, *exc):
        if self._fh is not None:
            fcntl.flock(self._fh, fcntl.LOCK_UN)
            self._fh.close()
        return False


def transact(mutator):
    """Atomic read-modify-write of the whole state blob (element 9).

    During every Render deploy two instances are alive at once, and a
    per-process threading.Lock cannot stop them overwriting each other:
    load() in one transaction + save() in another meant last writer
    wins and the other instance's update vanished. Here the read, the
    mutation and the write happen in ONE transaction holding
    SELECT ... FOR UPDATE on the state row, so a concurrent instance
    blocks, then re-reads the committed state and applies its own
    mutation on top. Same single-row JSONB shape as live data.

    mutator(data) -> (result, dirty): mutate data in place, return
    dirty=False to skip the write (rate-limit sheds). It may run twice
    if _db_retry retries a transient failure, so it must derive its
    result from data alone and be safe to re-enter on fresh state
    (every call site is: register/delete/banner are idempotent, the
    announce append dedupes by id, a re-run claim sees its own fresh
    "sending" claim and yields nothing, booking-report dedupe absorbs
    an ambiguously-committed row for identified installs, a support
    append dedupes by client id). In-memory
    guard counters recorded inside a mutator may double-count on such
    a retry — that only tightens a limit, never loosens it.

    A DB failure raises DbUnavailable and NEVER falls back to an empty
    state (2026-12-13 wipe); the catastrophic-shrink guard is checked
    against the locked pre-mutation state before any write.
    """
    with _lock:
        if DATABASE_URL:
            def work(cur):
                # Create the row if this is the very first write ever;
                # a concurrent creator waits, then DO NOTHING, and the
                # SELECT ... FOR UPDATE below serializes both of us.
                cur.execute(
                    "INSERT INTO kv (id, data) VALUES (1, '{}'::jsonb) "
                    "ON CONFLICT (id) DO NOTHING")
                cur.execute("SELECT data FROM kv WHERE id=1 FOR UPDATE")
                row = cur.fetchone()
                if row is None:
                    raise DbUnavailable("state_row_missing")
                data = ensure(row[0])
                before = _record_count(data)
                result, dirty = mutator(data)
                if dirty:
                    if before >= 3 and _record_count(data) <= 1:
                        raise DbUnavailable("shrink_guard")
                    cur.execute(
                        "UPDATE kv SET data=%s::jsonb WHERE id=1",
                        (json.dumps(data, ensure_ascii=False),))
                return result, data
            result, data = _db_retry(work)
            _cache_put(data)  # only after the commit succeeded
            return result
        with _file_lock():
            try:
                with open(DATA_FILE, encoding="utf-8") as fh:
                    data = ensure(json.load(fh))
            except Exception:
                data = ensure({})
            before = _record_count(data)
            result, dirty = mutator(data)
            if dirty:
                if before >= 3 and _record_count(data) <= 1:
                    raise DbUnavailable("shrink_guard")
                tmp = DATA_FILE + ".tmp"
                with open(tmp, "w", encoding="utf-8") as fh:
                    json.dump(data, fh, ensure_ascii=False)
                os.replace(tmp, DATA_FILE)
            return result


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


# ---- abuse guard state (in-memory; resets on Render sleep/restart) ----
# The global new-install breaker below is computed from stored firstSeen
# timestamps, so it survives restarts; per-IP windows do not (accepted
# weakness: the persistent breaker + install cap still bound minting).
_guard_lock = threading.Lock()
_ip_hits = {}        # (bucket, ip) -> deque[timestamps]
_ping_buckets = {}   # installId -> [tokens, updated_at]
_admin_failures = {}  # ip -> [deque[timestamps], locked_until]


def _reset_guard_state():
    """Test hook: clear every in-memory guard counter."""
    with _guard_lock:
        _ip_hits.clear()
        _ping_buckets.clear()
        _admin_failures.clear()


def _ip_count(bucket, ip, window, now=None):
    now = time.time() if now is None else now
    with _guard_lock:
        if len(_ip_hits) > 10000:  # bound memory under IP rotation
            stale = [k for k, dq in _ip_hits.items()
                     if not dq or dq[-1] < now - 86400]
            for k in stale:
                del _ip_hits[k]
        dq = _ip_hits.get((bucket, ip))
        if not dq:
            return 0
        cut = now - window
        while dq and dq[0] < cut:
            dq.popleft()
        return len(dq)


def _ip_record(bucket, ip, now=None):
    now = time.time() if now is None else now
    with _guard_lock:
        _ip_hits.setdefault((bucket, ip), deque()).append(now)


def _ip_allow(bucket, ip, limit, window):
    """Sliding-window check-and-record for one IP bucket."""
    now = time.time()
    if _ip_count(bucket, ip, window, now) >= limit:
        return False
    _ip_record(bucket, ip, now)
    return True


def _take_ping_token(install_id):
    now = time.time()
    with _guard_lock:
        tok, upd = _ping_buckets.get(install_id, (float(KNOWN_PING_BURST), now))
        tok = min(float(KNOWN_PING_BURST),
                  tok + (now - upd) / max(1, KNOWN_PING_REFILL_S))
        if tok < 1:
            _ping_buckets[install_id] = [tok, now]
            return False
        _ping_buckets[install_id] = [tok - 1, now]
        return True


def _ts_of(value):
    dt = parse_send_at(value)
    return dt.timestamp() if dt else None


def _prune_expired(data, now=None):
    """Drop installs unseen for EXPIRY_DAYS, oldest first. Keeps at
    least 2 records total so a poisoned all-expired state can never
    trip transact()'s catastrophic-shrink guard and wedge registration."""
    now = time.time() if now is None else now
    cut = now - EXPIRY_DAYS * 86400
    installs = data["installs"]
    expired = []
    for iid, inst in installs.items():
        seen = _ts_of(inst.get("lastSeen") or inst.get("firstSeen"))
        if seen is None or seen < cut:
            expired.append((seen or 0, iid))
    expired.sort()
    max_remove = len(installs) + len(data["announcements"]) - 2
    removed = 0
    for _, iid in expired:
        if removed >= max_remove:
            break
        del installs[iid]
        with _guard_lock:
            _ping_buckets.pop(iid, None)
        removed += 1
    return removed


def _global_new_last_hour(data, now=None):
    now = time.time() if now is None else now
    cut = now - 3600
    return sum(1 for inst in data["installs"].values()
               if (_ts_of(inst.get("firstSeen")) or 0) >= cut)


def _install_hash(install_id):
    """Short hash stored on booking reports: distinct-install counting
    and dedupe work without writing the raw installId into health rows."""
    return hashlib.sha256(install_id.encode()).hexdigest()[:16]


def _safe_int(value, lo, hi):
    try:
        return max(lo, min(hi, int(value or 0)))
    except (TypeError, ValueError):
        return lo


def _clean_support_text(value):
    """Support message body: text only, control chars dropped (newlines
    kept), stripped. Returns "" for non-text/empty; caller enforces the
    length cap so an over-long message is rejected, never truncated."""
    if not isinstance(value, str):
        return ""
    text = value.replace("\r\n", "\n").replace("\r", "\n")
    text = re.sub(r"[\x00-\x08\x0b\x0c\x0e-\x1f\x7f]", "", text)
    return text.strip()


def _clean_support_line(value, cap):
    """One-line identity field (name / version): whitespace collapsed,
    control chars dropped, capped. "" when absent — the caller then omits
    the field entirely, so anonymous really stores no identity keys."""
    if not isinstance(value, str):
        return ""
    return re.sub(r"\s+", " ",
                  re.sub(r"[\x00-\x1f\x7f]", " ", value)).strip()[:cap]


def _support_unread(data):
    return sum(1 for m in data["supportMessages"] if not m.get("read"))


def _support_add(data, item, now):
    """transact() mutator: store one support message.

    Returns ((status, alert_unread), dirty); status is "stored",
    "duplicate" (same client id already stored — an ambiguous-commit
    retry re-running this mutator, or a client retry, must not double
    the message or re-alert), "rate" (global hourly cap) or
    "inbox_full". Room is made by dropping the oldest READ messages
    first; an inbox full of unread messages rejects loudly instead of
    silently evicting a message the admin never saw. The FCM alert is
    claimed here (lastSupportAlertAt) under the state lock so two
    instances cannot both push, and is rate-limited by the cooldown so
    a flood cannot spam the admin's phone; the push itself happens
    after commit, outside transact()."""
    messages = data["supportMessages"]
    if any(str(m.get("id")) == str(item["id"]) for m in messages):
        return ("duplicate", None), False
    recent = sum(1 for m in messages
                 if (_ts_of(m.get("at")) or 0) >= now - 3600)
    if recent >= SUPPORT_GLOBAL_PER_HOUR:
        return ("rate", None), False
    dirty = False
    while len(messages) >= SUPPORT_MAX_STORED:
        oldest_read = next((i for i, m in enumerate(messages)
                            if m.get("read")), None)
        if oldest_read is None:
            return ("inbox_full", None), dirty
        del messages[oldest_read]
        dirty = True
    messages.append(item)
    alert = None
    if now - float(data.get("lastSupportAlertAt", 0) or 0) \
            >= SUPPORT_ALERT_COOLDOWN_S:
        data["lastSupportAlertAt"] = now
        alert = _support_unread(data)
    return ("stored", alert), True


def _claim_due(data, now):
    """transact() mutator: claim every due scheduled announcement.

    Runs under the state-row lock, so when two instances' scheduler
    loops fire together (Render deploy overlap) exactly one of them
    sees "scheduled" and claims; the other blocks, re-reads, sees the
    fresh "sending" claim and yields nothing — one sender only.
    claimId ties the claim to this claimant: finalize refuses to touch
    an item whose claim was reclaimed by someone else meanwhile."""
    due = []
    for item in data["announcements"]:
        status = item.get("status")
        if status == "sending":
            claimed = _ts_of(item.get("claimedAt")) or 0
            if now - claimed < SEND_CLAIM_STALE_S:
                continue
            status = "scheduled"  # stale claim: reclaim below
        if status != "scheduled":
            continue
        when = parse_send_at(item.get("sendAt"))
        if not when or when.timestamp() > now:
            continue
        retry_at = _ts_of(item.get("nextAttemptAt")) or 0
        if retry_at > now:
            continue
        item["status"] = "sending"
        item["claimedAt"] = now_iso()
        item["claimId"] = uuid.uuid4().hex
        due.append(dict(item))
    return due, bool(due)


def _finalize_due(data, item, sent, detail):
    """transact() mutator: record the FCM outcome for our own claim."""
    for stored in data["announcements"]:
        if str(stored.get("id")) != str(item.get("id")):
            continue
        if (stored.get("status") != "sending"
                or stored.get("claimId") != item.get("claimId")):
            # Deleted, or our claim went stale and another instance
            # reclaimed it: that instance owns the outcome now.
            return None, False
        if sent:
            stored["status"] = "sent"
            stored["at"] = now_iso()
            stored.pop("claimedAt", None)
            stored.pop("claimId", None)
            stored.pop("nextAttemptAt", None)
        else:
            attempts = _safe_int(stored.get("attempts"), 0, 10 ** 6) + 1
            backoff = min(SCHEDULED_RETRY_MAX_S,
                          SCHEDULED_RETRY_BASE_S * (2 ** min(attempts, 6)))
            stored["status"] = "scheduled"
            stored["attempts"] = attempts
            stored["lastError"] = str(detail)[:120]
            stored["lastAttemptAt"] = now_iso()
            stored["nextAttemptAt"] = datetime.fromtimestamp(
                time.time() + backoff, timezone.utc).isoformat()
            stored.pop("claimedAt", None)
            stored.pop("claimId", None)
            print("scheduled announcement %s FCM failed (%s), "
                  "retry in %ss" % (item.get("id"), detail, backoff),
                  file=sys.stderr, flush=True)
        return None, True
    return None, False


def process_due():
    """Send scheduled announcements whose time came (background loop;
    Render free tier sleeps when idle, overdue items fire on wake).

    An item is marked "sent" ONLY after FCM confirms success. Due items
    are first claimed atomically (see _claim_due) so two instances
    cannot double-send; a claim older than SEND_CLAIM_STALE_S (crash
    mid-send) is reclaimable. On FCM failure the item returns to
    "scheduled" with attempts/lastError/nextAttemptAt (backoff capped
    at 1 h) and is retried later instead of being silently lost.
    The FCM call itself stays OUTSIDE transact(): no network I/O while
    holding the state-row lock."""
    due = transact(lambda data: _claim_due(data, time.time()))
    for item in due:
        sent, detail = send_fcm(item["title"], item["body"], item.get("id"))
        transact(lambda data, item=item, sent=sent, detail=detail:
                 _finalize_due(data, item, sent, detail))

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

    def reply(self, code, obj, headers=None):
        body = json.dumps(obj, ensure_ascii=False).encode()
        self.send_response(code)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Access-Control-Allow-Origin", "*")
        self.send_header("Access-Control-Allow-Headers", "Content-Type, X-Admin-Password")
        for name, value in (headers or {}).items():
            self.send_header(name, str(value))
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
            parsed = json.loads(self.rfile.read(length) or b"{}")
            return parsed if isinstance(parsed, dict) else {}
        except Exception:
            return {}

    def client_ip(self):
        """Real client IP behind Render's edge. Render sits behind
        Cloudflare, which sets CF-Connecting-IP to the true client and
        rejects client-supplied values for it; X-Forwarded-For is
        append-only, so its left entries are client-forgeable and only
        the last (proxy-appended) entry is trustworthy as a fallback.
        Assumes Render is the sole ingress (true for this deployment)."""
        for header in ("CF-Connecting-IP", "True-Client-IP"):
            value = (self.headers.get(header) or "").strip()
            try:
                return str(ipaddress.ip_address(value))
            except ValueError:
                pass
        xff = self.headers.get("X-Forwarded-For") or ""
        entries = [e.strip() for e in xff.split(",") if e.strip()]
        if entries:
            try:
                return str(ipaddress.ip_address(entries[-1]))
            except ValueError:
                pass
        return self.client_address[0]

    def admin_ok(self):
        given = self.headers.get("X-Admin-Password", "")
        if not ADMIN_PASSWORD:
            return False
        # Header bytes arrive decoded as latin-1; re-encoding that way
        # recovers the exact bytes the client sent (UTF-8 for a
        # non-ASCII password). compare_digest on str raises TypeError
        # for non-ASCII, which used to surface as a 500.
        try:
            given_b = given.encode("latin-1")
        except UnicodeEncodeError:
            given_b = given.encode("utf-8", "ignore")
        return hmac.compare_digest(given_b, ADMIN_PASSWORD.encode("utf-8"))

    def admin_guard(self):
        """True if the admin password is correct; otherwise replies
        401 (or 429 while this IP is locked out) and returns False.
        ADMIN_MAX_FAILURES failures inside the window lock the IP for
        ADMIN_LOCKOUT_S — even a correct password is refused until it
        expires, but only from that IP, so an attacker cannot lock the
        admin out from elsewhere. Failures are logged (never the
        password) so guessing is visible in Render logs."""
        ip = self.client_ip()
        now = time.time()
        with _guard_lock:
            entry = _admin_failures.get(ip)
            locked_until = entry[1] if entry else 0
        if locked_until > now:
            retry = int(locked_until - now) + 1
            self.reply(429, {"error": "too_many_attempts",
                             "retryAfter": retry},
                       {"Retry-After": retry})
            return False
        if self.admin_ok():
            with _guard_lock:
                _admin_failures.pop(ip, None)
            return True
        with _guard_lock:
            dq, _ = _admin_failures.get(ip, (deque(), 0))
            cut = now - ADMIN_FAILURE_WINDOW_S
            while dq and dq[0] < cut:
                dq.popleft()
            dq.append(now)
            locked = now + ADMIN_LOCKOUT_S if len(dq) >= ADMIN_MAX_FAILURES else 0
            _admin_failures[ip] = [dq, locked]
            count = len(dq)
        print("admin auth failure ip=%s count=%d%s" % (
            ip, count, " LOCKED" if locked else ""),
            file=sys.stderr, flush=True)
        self.reply(401, {"error": "unauthorized"})
        return False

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
        if path in ("/announcements", "/banner") and not _ip_allow(
                "public_get", self.client_ip(), PUBLIC_GET_PER_IP_MIN, 60):
            # App treats a failed fetch as "keep cached copy", so a 429
            # here never breaks the UI. /health stays exempt (Render).
            return self.reply(429, {"error": "rate_limited"},
                              {"Retry-After": 60})
        if path == "/announcements":
            if True:
                items = [a for a in load_cached()["announcements"]
                         if a.get("status") == "sent"][-20:][::-1]
            return self.reply(200, {"announcements": items})
        if path == "/admin/announcements":
            if not self.admin_guard():
                return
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
            if not self.admin_guard():
                return
            if True:
                b = load_cached().get("banner") or {}
            return self.reply(200, {"banner": b})
        if path == "/admin/support":
            if not self.admin_guard():
                return
            # Fresh load, not the 20s cache: the admin opens the inbox
            # because a push just arrived, possibly written by the other
            # instance during a deploy overlap. Admin-only, low volume.
            data = load()
            items = data["supportMessages"][::-1]  # newest first
            return self.reply(200, {"messages": items,
                                    "unread": _support_unread(data)})
        if path == "/stats":
            if not self.admin_guard():
                return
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
                "supportUnread": _support_unread(data),
            })
        return self.reply(404, {"error": "not_found"})

    def _do_post(self):
        path = urllib.parse.urlparse(self.path).path
        body = self.read_json()
        if path in ("/register", "/ping"):
            install_id = str(body.get("installId", ""))
            if not INSTALL_ID_RE.match(install_id):
                return self.reply(400, {"error": "bad_install_id"})
            ip = self.client_ip()
            # Cheap pre-load burst shed (generous: shared NAT, app pings
            # on open with a 10-minute client throttle).
            if not _ip_allow("public_post", ip, PUBLIC_POST_PER_IP_MIN, 60):
                return self.reply(200, {"ok": True, "stored": False})
            now = time.time()

            def mutate(data):
                inst = data["installs"].get(install_id)
                if inst is None:
                    # New install: the only path that grows state, so it
                    # is the only IP-gated one. Shed = 200 stored:false;
                    # the app marks itself registered and later pings
                    # land here again until a window opens. The gating
                    # reads the locked state, so two instances cannot
                    # both slip a new install past the same limit check
                    # on stale copies (per-IP windows stay per-process).
                    if len(data["installs"]) >= MAX_INSTALLS:
                        _prune_expired(data, now)
                    if len(data["installs"]) >= MAX_INSTALLS:
                        return False, False
                    if _global_new_last_hour(data, now) >= GLOBAL_NEW_PER_HOUR:
                        return False, False
                    if (_ip_count("ip_new", ip, 3600, now) >= IP_NEW_PER_HOUR
                            or _ip_count("ip_new", ip, 86400, now)
                            >= IP_NEW_PER_DAY):
                        return False, False
                    _ip_record("ip_new", ip, now)
                    inst = {"firstSeen": now_iso()}
                    data["installs"][install_id] = inst
                elif not _take_ping_token(install_id):
                    # Known install hammering: shed this write, never
                    # IP-limit it (residence NAT is shared by design).
                    return False, False
                inst["lastSeen"] = now_iso()
                if body.get("version"):
                    inst["version"] = str(body["version"])[:20]
                wilaya = str(body.get("wilaya", "")).strip()
                if wilaya.isdigit() and 1 <= int(wilaya) <= 58:
                    inst["wilaya"] = wilaya
                if body.get("residence"):
                    inst["residence"] = str(body["residence"]).strip()[:120]
                return True, True

            stored = transact(mutate)
            return self.reply(200, {"ok": True, "stored": stored})
        if path == "/admin/delete-install":
            if not self.admin_guard():
                return
            def mutate(data):
                existed = data["installs"].pop(
                    str(body.get("installId", "")), None)
                return bool(existed), bool(existed)

            return self.reply(200, {"ok": True,
                                    "deleted": transact(mutate)})
        if path == "/admin/delete-announcement":
            if not self.admin_guard():
                return
            target = str(body.get("id", ""))

            def mutate(data):
                before = len(data["announcements"])
                data["announcements"] = [
                    a for a in data["announcements"]
                    if str(a.get("id")) != target]
                deleted = len(data["announcements"]) < before
                return deleted, deleted

            return self.reply(200, {"ok": True,
                                    "deleted": transact(mutate)})
        if path == "/booking-report":
            outcome = str(body.get("outcome", ""))
            if outcome not in ("ok", "partial", "fail"):
                return self.reply(400, {"error": "bad_outcome"})
            error = re.sub(r"[^a-z_]", "", str(body.get("error", ""))[:40])
            ip = self.client_ip()
            if not _ip_allow("public_post", ip, PUBLIC_POST_PER_IP_MIN, 60):
                return self.reply(200, {"ok": True, "stored": False})
            # Identity binding: 2.6.x sends NO installId here (verified
            # in Server.java bookingPayload), so an absent/unknown id
            # must stay accepted for stats or every current user's
            # health data dies. Anonymous reports are per-IP capped
            # and NEVER count toward the admin alert. Only a known
            # install seen within ACTIVE_DAYS is identity-bound
            # (stored as a short hash), per-install capped + deduped,
            # and only distinct identified installs can raise an alert.
            install_id = str(body.get("installId", ""))
            now = time.time()

            def mutate(data):
                alert = None
                inst = (data["installs"].get(install_id)
                        if INSTALL_ID_RE.match(install_id) else None)
                seen = (_ts_of(inst.get("lastSeen") or inst.get("firstSeen"))
                        if inst else None)
                identified = bool(inst and seen
                                  and now - seen <= ACTIVE_DAYS * 86400)
                ihash = _install_hash(install_id) if identified else None
                if identified:
                    mine = [h for h in data["bookingHealth"]
                            if h.get("install") == ihash
                            and (_ts_of(h.get("at")) or 0) >= now - 3600]
                    if len(mine) >= REPORTS_PER_INSTALL_HOUR:
                        return (False, None), False
                    if any(h.get("outcome") == outcome
                           and now - (_ts_of(h.get("at")) or 0)
                           < REPORT_DEDUPE_S for h in mine):
                        return (False, None), False
                elif not _ip_allow("anon_report", ip,
                                   ANON_REPORTS_PER_IP_HOUR, 3600):
                    return (False, None), False
                wilaya = str(body.get("wilaya", "")).strip()
                row = {
                    "at": now_iso(), "outcome": outcome,
                    "booked": _safe_int(body.get("booked"), 0, 99),
                    "gaps": _safe_int(body.get("gaps"), 0, 99),
                    "error": error,
                    "wilaya": wilaya if (wilaya.isdigit()
                                         and 1 <= int(wilaya) <= 58) else "",
                    "version": str(body.get("version", ""))[:20]}
                if ihash:
                    row["install"] = ihash
                else:
                    row["anon"] = True
                data["bookingHealth"].append(row)
                cut = now - 30 * 86400
                data["bookingHealth"] = [
                    h for h in data["bookingHealth"]
                    if (_ts_of(h.get("at")) or 0) >= cut][-2000:]
                if identified and outcome == "fail" and error != "auth":
                    distinct = {h["install"] for h in data["bookingHealth"]
                                if h.get("install")
                                and h.get("outcome") == "fail"
                                and h.get("error") != "auth"
                                and (_ts_of(h.get("at")) or 0) >= now - 3600}
                    if (len(distinct) >= ALERT_DISTINCT_FAILS
                            and now - float(data.get("lastAdminAlertAt", 0)
                                            or 0) >= ALERT_COOLDOWN_S):
                        data["lastAdminAlertAt"] = now
                        alert = len(distinct)
                return (True, alert), True

            stored, alert = transact(mutate)
            if alert:
                send_fcm("تنبيه فشل الحجز",
                         f"فشل الحجز عند {alert} تثبيتات مختلفة في آخر ساعة. "
                         "تحقق من صحة الحجز.",
                         None, ADMIN_TOPIC, "admin_alert")
            return self.reply(200, {"ok": True, "stored": stored})
        if path == "/admin/banner":
            if not self.admin_guard():
                return
            text = str(body.get("text", "")).strip()[:300]
            on = bool(body.get("on")) and bool(text)
            def mutate(data):
                raw_w = str(body.get("wilaya", ""))
                raw_w = raw_w.translate(str.maketrans("٠١٢٣٤٥٦٧٨٩", "0123456789"))
                digits = "".join(c for c in raw_w if c.isdigit())[:2]
                data["banner"] = {"on": on, "text": text,
                                  "wilaya": digits,
                                  "id": int(time.time() * 1000)}
                return dict(data["banner"]), True

            return self.reply(200, {"ok": True,
                                    "banner": transact(mutate)})
        if path == "/announce":
            if not self.admin_guard():
                return
            title = str(body.get("title", "")).strip()[:120]
            text = str(body.get("body", "")).strip()[:1000]
            if not title or not text:
                return self.reply(400, {"error": "title_and_body_required"})
            # A present-but-unparseable sendAt used to fall through to
            # an immediate send; reject it instead. A valid past time
            # stays an immediate send (admin clock skew / "send now"),
            # and absurdly far futures are rejected as typos.
            raw_send_at = body.get("sendAt")
            when = parse_send_at(raw_send_at)
            if raw_send_at not in (None, "") and when is None:
                return self.reply(400, {"error": "bad_send_at"})
            if when and when.timestamp() > time.time() + MAX_SEND_AT_AHEAD_S:
                return self.reply(400, {"error": "bad_send_at"})
            scheduled = bool(when and when > datetime.now(timezone.utc))
            item = {"id": int(time.time() * 1000), "title": title,
                    "body": text, "at": now_iso(),
                    "status": "scheduled" if scheduled else "sent"}
            if scheduled:
                item["sendAt"] = when.isoformat()
            def mutate(data):
                # Dedupe by id: if a first attempt committed but the
                # connection died before we learned of it, _db_retry
                # re-runs this mutator on state that already holds the
                # item — appending again would duplicate it. A distinct
                # announce landing in the same millisecond with other
                # text gets its id bumped instead of being swallowed.
                for existing in data["announcements"]:
                    if str(existing.get("id")) == str(item["id"]):
                        if (existing.get("title") == item["title"]
                                and existing.get("body") == item["body"]):
                            return None, False
                        item["id"] += 1
                data["announcements"].append(item)
                data["announcements"] = data["announcements"][-50:]
                return None, True

            transact(mutate)
            if scheduled:
                return self.reply(200, {"ok": True, "scheduled": True,
                                        "fcmSent": False, "detail": "scheduled",
                                        "announcement": item})
            sent, detail = send_fcm(title, text, item["id"])
            return self.reply(200, {"ok": True, "fcmSent": sent, "detail": detail,
                                    "announcement": item})
        if path == "/support":
            # Student support message (element 10). Identity is opt-in
            # per message: name/matricule are stored only when the
            # client sends them, which it does only when the student
            # picked "send with my name and student number" — anonymous
            # is the default and stores no identity keys at all. No
            # installId is accepted here, so an anonymous message cannot
            # be linked to the anonymous install record.
            text = _clean_support_text(body.get("text"))
            if not text:
                return self.reply(400, {"error": "text_required"})
            if len(text) > SUPPORT_TEXT_MAX:
                return self.reply(400, {"error": "text_too_long"})
            if not _ip_allow("support", self.client_ip(),
                             SUPPORT_PER_IP_HOUR, 3600):
                return self.reply(429, {"error": "rate_limited"},
                                  {"Retry-After": 3600})
            client_id = str(body.get("clientId", ""))
            item = {"id": client_id if INSTALL_ID_RE.match(client_id)
                    else uuid.uuid4().hex,
                    "text": text, "at": now_iso(), "read": False}
            name = _clean_support_line(body.get("name"), 120)
            if name:
                item["name"] = name
            matricule = re.sub(r"[^A-Za-z0-9_-]", "",
                               _clean_support_line(
                                   body.get("matricule"), 64))[:32]
            if matricule:
                item["matricule"] = matricule
            version = _clean_support_line(body.get("version"), 20)
            if version:
                item["version"] = version
            status, alert = transact(
                lambda data: _support_add(data, item, time.time()))
            if status == "rate":
                return self.reply(429, {"error": "rate_limited"},
                                  {"Retry-After": 3600})
            if status == "inbox_full":
                return self.reply(429, {"error": "inbox_full"},
                                  {"Retry-After": 3600})
            if alert:
                # Generic body only: the student's text/identity never
                # travels through FCM, it waits in the admin inbox.
                send_fcm("رسالة دعم جديدة",
                         "رسائل دعم غير مقروءة: %d. "
                         "افتح قسم المسؤول لقراءتها." % alert,
                         None, ADMIN_TOPIC, "support")
            return self.reply(200, {"ok": True, "stored": True,
                                    "duplicate": status == "duplicate",
                                    "id": item["id"]})
        if path == "/admin/support/read":
            if not self.admin_guard():
                return
            target = str(body.get("id", ""))
            want_read = body.get("read", True) is not False

            def mutate(data):
                for m in data["supportMessages"]:
                    if str(m.get("id")) == target:
                        changed = bool(m.get("read")) != want_read
                        m["read"] = want_read
                        return (True, _support_unread(data)), changed
                return (False, _support_unread(data)), False

            found, unread = transact(mutate)
            return self.reply(200, {"ok": True, "found": found,
                                    "unread": unread})
        if path == "/admin/support/delete":
            if not self.admin_guard():
                return
            target = str(body.get("id", ""))

            def mutate(data):
                before = len(data["supportMessages"])
                data["supportMessages"] = [
                    m for m in data["supportMessages"]
                    if str(m.get("id")) != target]
                deleted = len(data["supportMessages"]) < before
                return (deleted, _support_unread(data)), deleted

            deleted, unread = transact(mutate)
            return self.reply(200, {"ok": True, "deleted": deleted,
                                    "unread": unread})
        return self.reply(404, {"error": "not_found"})


if __name__ == "__main__":
    threading.Thread(target=_scheduler_loop, daemon=True).start()
    port = int(os.environ.get("PORT", "10000"))
    ThreadingHTTPServer(("0.0.0.0", port), Handler).serve_forever()
