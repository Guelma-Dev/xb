#!/usr/bin/env python3
"""University Meals backend: anonymous install stats + announcements + FCM push
+ student support inbox (element 10, 2.7.0) with two-way replies
(element 13, 2.7.2), hardened against impersonation/flooding
(element 15, 2.7.2): attached identity is free text and is always
labelled unverified in the admin inbox, the inbox is paginated with
an explicit byte budget (never a silently truncated reply), bulk
read/delete clears a flood in one action, and the student/admin
HTTP reply goes out before any FCM push so a slow push can never
look like a failed send. Limits/auth reworked (element 18, 2.7.2):
residence/CGNAT-sized per-IP ceilings, the global new-install figure
alerts instead of blocking, the install cap evicts LRU instead of
refusing newcomers, and admin auth has no lockout — the correct
password always works, wrong ones get a fixed globally-spaced delay
recorded in a persistent global counter. Element 20 (2.7.2) egress/
consistency hardening: the scheduler sleeps until the next due item
(tiny scalar projection, at most one check per 15 min, so Neon can
suspend), public reads project only the section they need, a known
unchanged ping is answered from cache and a changed one is a partial
JSONB update instead of a full-blob read/write, caches are versioned
serialized snapshots that never regress or show uncommitted state,
_db_retry retries only transient DB failures (programming errors
surface as 500, never a masked 503) and mutators are side-effect
free so an ambiguous commit cannot double-count or swallow an alert,
expired installs are pruned daily (not only at the cap), an immediate
announcement is published with a pending push that retries until FCM
accepts it, scheduled items are claimed one at a time, every admin
alert claim is released if its push ultimately fails, /health leaks
nothing, sockets/threads/DB waits are bounded, FCM never blocks an
HTTP reply, and a missing DATABASE_URL is a loud 503 unless file
storage was explicitly allowed for local dev.

Privacy: stats store only a random anonymous installId, app version, wilaya
code, residence name and timestamps — never a name, matricule or password.
The one exception is a support message the student sends on purpose: its
text, plus name/matricule/wilaya/residence attached from the signed-in
account (2.8.13: identified pre-selected with the exact fields shown;
2.8.14: identity is stored either way — the anonymous option only
hides it in the admin list, this server withholds it from the inbox
payload, and the admin alone reveals it via the guarded
/admin/support/reveal, which audit-logs the reveal, when there is
abuse or need; the support screen states this before sending;
admin-only, never public, never the password); no installId is
accepted or stored with it, so a support message cannot be linked
to an install record.
Replies (element 13) ride on a random per-conversation secret the app
generates and keeps on the phone: only its SHA-256 hash is stored here,
the hash is never returned to the admin inbox, and whoever presents the
secret (POST body, never a URL) reads that conversation's replies — so an
anonymous student receives the developer's reply without any identity or
install link. The reply push is a generic FCM message to a topic named
after the hash; no reply text or identity travels through FCM.
Admin-only trial update channel: GET/POST /admin/update-channel sit
behind admin_guard (X-Admin-Password) like every sensitive action — the
matricule alone reveals nothing, and an unauthenticated caller gets the
same 401 as any other admin route. The stored adminUpdate section
(versionCode/versionName/apkUrl/size/sha256/notes) is returned only
after the password checks out. The trial APK itself is NOT served here
and its URL must not be guessable: validation requires HTTPS on the
publishing host (the host the app already pins for updates) with an
unguessable path segment (>=24 chars, e.g. a random hex directory under
an unlisted path), never the public university-meals.apk path. The link
exists only in this guarded response — it is not in update.json, not
linked from the landing page, and a leaked link is revoked by clearing
the channel and deleting/renaming the uploaded file. A short-lived
token proxy was rejected as disproportionate new infrastructure for a
single-owner trial channel; size+SHA-256 verification in the app still
gates installation either way.
Two apps share this server: the original University Meals and the pink
«وجباتي» (app="wajabati", sent in /register, /ping and /support).
Install and support records store an `app` field; a record with no
(or an unknown) app value is the original app ("university-meals") —
that covers every record written before the pink app existed and
every old client that sends no app field. GET /stats and
GET /admin/support filter by ?app=; with NO app parameter they show
the original app ONLY (wajabati excluded by default), so the
original app's admin screens — which send no app parameter — keep
showing exactly their own numbers instead of a mixture, while the
pink app asks for ?app=wajabati and sees only its own. An unknown
?app= value is a 400, never a silent fallback. Announcements, the
banner, booking health, rate limits, the support inbox cap and the
support alert cooldown stay shared/global: one ministry backend and
one owner serve both apps, and booking-health rows carry no app tag
in the client contract.
Storage: Postgres (DATABASE_URL) single-row JSONB, so stats/announcements
survive redeploys/restarts. A local JSON file is used ONLY when
ALLOW_FILE_STORAGE=1 is set explicitly (local dev/tests); without
DATABASE_URL and without that opt-in the server refuses storage
(503) instead of silently writing to an erasable ephemeral file.
"""
import base64
import hashlib
import hmac
import ipaddress
import json
import math
import os
import random
import re
import socket
import sys
import threading
import time
import urllib.parse
import urllib.request
import uuid
from collections import deque
from datetime import datetime, timedelta, timezone
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

try:
    import fcntl
except ImportError:  # non-POSIX local dev; Render/Linux has it
    fcntl = None


# ---- bounded env parsing (item 68) ----
# Every tunable is range-checked at import: a negative/zero/NaN/inf or
# out-of-range value falls back to the safe default and records the
# variable NAME (never its value) for the startup config report, so a
# typo in Render env can no longer silently arm a DB busy-loop
# (SCHEDULER_MAX_SLEEP_S<0) or wipe every install
# (INSTALL_EXPIRY_DAYS<0 through the allow_shrink maintenance prune).
_ENV_ISSUES = []


def _env_issue(name):
    if name not in _ENV_ISSUES:
        _ENV_ISSUES.append(name)


def _env_bool(name, default=False):
    """One boolean parser for every flag (item 68): 1/true/yes/on in
    any case is True, 0/false/no/off/empty is False, anything else
    is a recorded config issue and the default — the old per-flag
    case-sensitive checks silently turned "True" bridge flags off."""
    raw = os.environ.get(name)
    if raw is None:
        return default
    value = raw.strip().lower()
    if value in ("1", "true", "yes", "on"):
        return True
    if value in ("0", "false", "no", "off", ""):
        return False
    _env_issue(name)
    return default


def _env_int(name, default, lo=None, hi=None):
    raw = os.environ.get(name, "")
    if raw is None or str(raw).strip() == "":
        return default
    try:
        value = int(str(raw).strip(), 10)
    except (TypeError, ValueError):
        _env_issue(name)
        return default
    if (lo is not None and value < lo) or (hi is not None and value > hi):
        _env_issue(name)
        return default
    return value


def _env_float(name, default, lo=None, hi=None):
    raw = os.environ.get(name, "")
    if raw is None or str(raw).strip() == "":
        return default
    try:
        value = float(str(raw).strip())
    except (TypeError, ValueError):
        _env_issue(name)
        return default
    if not math.isfinite(value) or (lo is not None and value < lo) \
            or (hi is not None and value > hi):
        _env_issue(name)
        return default
    return value


DATA_FILE = os.environ.get("DATA_FILE", "data.json")
ALLOW_FILE_STORAGE = _env_bool("ALLOW_FILE_STORAGE")
ADMIN_PASSWORD = os.environ.get("ADMIN_PASSWORD", "")
# Preferred storage (item 68+): PBKDF2 hash of the admin
# password, so the plaintext need not live in env at all.
# When both are set either is accepted (migration without
# lockout); remove ADMIN_PASSWORD once the hash is proven.
ADMIN_PASSWORD_HASH = os.environ.get(
    "ADMIN_PASSWORD_HASH", "").strip()
# FCM topics are per-server (item 62): env-configurable with the
# historical defaults, so this deployment can never push onto the
# sister app's topic by accident. A blank/invalid value falls back
# to the default and is recorded for the startup report.
_FCM_TOPIC_RE = re.compile(r"^[A-Za-z0-9\-_.~%]{1,900}$")


def _env_topic(name, default):
    value = os.environ.get(name, "").strip()
    if not value:
        return default
    if _FCM_TOPIC_RE.match(value):
        return value
    _env_issue(name)
    return default


FCM_TOPIC = _env_topic("FCM_ANNOUNCEMENTS_TOPIC", "announcements")
ADMIN_TOPIC = _env_topic("FCM_ADMIN_ALERTS_TOPIC", "admin-alerts")

# ---- bridge to the sister app server (owner-ordered 2026-12-18) ----
# The two servers/DBs stay separate; the bridge carries ONLY:
# wajabati support conversations -> original admin inbox (labelled
# app="wajabati", source="wajabati"), admin replies back to the
# wajabati server, and original announcements -> wajabati server.
# Authenticated by a shared secret header; disabled unless both
# BRIDGE_SECRET and BRIDGE_PEER_URL are set. Direction flags keep
# it one-way each: wajabati forwards support, original forwards
# announcements and merges the mirrored inbox into its default view.
BRIDGE_SECRET = os.environ.get("BRIDGE_SECRET", "")
BRIDGE_PEER_URL = os.environ.get("BRIDGE_PEER_URL", "").rstrip("/")
BRIDGE_FORWARD_SUPPORT = _env_bool("BRIDGE_FORWARD_SUPPORT")
BRIDGE_FORWARD_ANNOUNCEMENTS = _env_bool("BRIDGE_FORWARD_ANNOUNCEMENTS")
BRIDGE_MERGE_INBOX = _env_bool("BRIDGE_MERGE_INBOX")
# Item 39: failed bridge auth is slowed like admin auth (correct
# secret checked first, never throttled); a legitimate full-thread
# snapshot (50 replies x 1000 Arabic chars) exceeds the generic
# 64 KB body cap, so authenticated bridge support gets its own
# bounded limit instead of silently stopping the mirror (item 44).
BRIDGE_FAIL_DELAY_S = _env_float("BRIDGE_FAIL_DELAY_S", 1.0, 0, 30)
BRIDGE_BODY_MAX_BYTES = 256 * 1024
BRIDGE_TOMBSTONE_MAX = 1000
BRIDGE_TOMBSTONE_DAYS = 30
_lock = threading.Lock()
INSTALL_ID_RE = re.compile(r"^[A-Za-z0-9_-]{8,64}$")

# ---- two apps, one server (pink «وجباتي» distinction) ----
# Allowlist, not free text: an arbitrary app string from an
# unauthenticated /register or /support must never fragment the
# stats into attacker-chosen buckets. Unknown/missing values are
# the original app, which is also what every pre-existing record
# and old client means.
DEFAULT_APP = "university-meals"
# Item 103: the app THIS server serves directly. Direct
# /support and /register are stamped with it; the sister app's
# badge arrives only through the authenticated bridge.
OWN_APP = "university-meals"
KNOWN_APPS = frozenset(("university-meals", "wajabati"))


def _clean_app(value):
    """The known app id in `value`, or None when absent/unknown."""
    if isinstance(value, str) and value.strip() in KNOWN_APPS:
        return value.strip()
    return None


def _support_record_app(record):
    """Item 103: the app a support conversation may be BADGED as.
    Only the authenticated bridge mirror (source="wajabati") earns
    the wajabati badge; a direct /support body claim never does —
    the direct path stamps this server's own app (OWN_APP), and a
    legacy stored claim without the bridge source reads as this
    server's own app, so impersonated rows leave the wajabati
    inbox/unread/bulk-delete scope. On the wajabati server itself
    OWN_APP is wajabati, so its direct students keep their badge."""
    if isinstance(record, dict) \
            and record.get("source") == "wajabati":
        return "wajabati"
    return OWN_APP


def _record_app(record):
    """App a stored install/support record belongs to: its stored
    `app` when known, else the original app (old records)."""
    if isinstance(record, dict):
        return _clean_app(record.get("app")) or DEFAULT_APP
    return DEFAULT_APP


def _requested_app(values):
    """Resolve an ?app= / body `app` selector to (app, explicit, ok).

    Missing/empty means the original app (explicit=False): the
    original app's admin screens send no app parameter and must
    keep seeing only their own stats/inbox, with wajabati excluded
    by default. A present but unknown value is ok=False so the
    caller answers 400 instead of silently showing the wrong app.
    `values` is a parse_qs dict (list values) or a JSON body dict."""
    raw = values.get("app") if isinstance(values, dict) else None
    if isinstance(raw, list):
        raw = raw[0] if raw else None
    if raw is None or (isinstance(raw, str) and not raw.strip()):
        return DEFAULT_APP, False, True
    app = _clean_app(raw)
    if app is None:
        return None, True, False
    return app, True, True



def _safe_float(value, default=0.0):
    """Finite float from stored/hostile data, else default (items
    62/67): a poisoned stamp ("x", NaN, inf, bool) must never raise
    inside maintenance/auth paths and wedge them forever."""
    if isinstance(value, bool):
        return default
    try:
        if isinstance(value, str) and len(value.strip()) > 32:
            return default
        result = float(value)
    except (TypeError, ValueError, OverflowError):
        return default
    return result if math.isfinite(result) else default


# ---- abuse guard tunables (element 7, 2.7.0; reworked element 18) ----
# Element 18: a whole residence — or a carrier CGNAT pool — shares one
# public IP, so per-IP limits sized for a household (30 new installs/h)
# blocked the 31st real student, and the 300/h global breaker was a
# one-attacker national kill switch for registration. Per-IP ceilings
# are now sized for a residence/CGNAT pool and only stop a single
# address minting at machine speed; the global hourly figure is an
# ALERT threshold (admin push, cooldown-claimed in stored state), never
# a rejection. The install cap evicts least-recently-seen records
# instead of refusing newcomers, so fake installs kept alive by pinging
# cannot poison the cap against real students (they churn out LRU-first;
# stats stay approximate under attack, registration never wedges).
# A known install is never IP-limited. Shed stats writes reply
# 200 {"ok": true, "stored": false}: the app is fire-and-forget here
# (2.6.x checks only the 2xx status) and booking never depends on this
# server, so shedding must not trigger client retries.
MAX_INSTALLS = _env_int("MAX_INSTALLS", 20000, 10, 1000000)
EXPIRY_DAYS = _env_int("INSTALL_EXPIRY_DAYS", 90, 1, 3650)
GLOBAL_NEW_ALERT_PER_HOUR = _env_int(
    "GLOBAL_NEW_ALERT_PER_HOUR",
    _env_int("GLOBAL_NEW_PER_HOUR", 300, 1, 1000000), 1, 1000000)
GLOBAL_NEW_PER_HOUR = GLOBAL_NEW_ALERT_PER_HOUR  # legacy name; alert only
NEW_INSTALL_ALERT_COOLDOWN_S = _env_int(
    "NEW_INSTALL_ALERT_COOLDOWN_S", 3600, 0, 2592000)
IP_NEW_PER_HOUR = _env_int("IP_NEW_PER_HOUR", 1000, 1, 1000000)
IP_NEW_PER_DAY = _env_int("IP_NEW_PER_DAY", 5000, 1, 1000000)
KNOWN_PING_BURST = _env_int("KNOWN_PING_BURST", 20, 1, 10000)
KNOWN_PING_REFILL_S = _env_int("KNOWN_PING_REFILL_S", 30, 1, 86400)
REPORTS_PER_INSTALL_HOUR = _env_int(
    "REPORTS_PER_INSTALL_HOUR", 6, 0, 10000)
REPORT_DEDUPE_S = _env_int("REPORT_DEDUPE_S", 600, 0, 86400)
ALERT_DISTINCT_FAILS = _env_int("ALERT_DISTINCT_FAILS", 3, 1, 10000)
ALERT_COOLDOWN_S = 3600
ACTIVE_DAYS = 30           # identified reporter must have pinged within this
# Item 98 (health poisoning): retention is partitioned — identified
# rows keep their own 2000-row window and anonymous rows a separate
# 200, so an anon flood can never evict real students' rows (the old
# shared health[-2000:] with a 3000/h anon allowance let ONE IP wipe
# the whole window in an hour). Headline stats count identified
# rows only. Alerts are two-tier: established installs (first seen
# at least a day ago) alert at ALERT_DISTINCT_FAILS; brand-new
# installs — mintable at 1000/h/IP — need a much larger distinct
# count and have their OWN cooldown, so a manufactured surge can
# neither fire the real alert cheaply nor consume its cooldown and
# mute a genuine failure an hour later.
HEALTH_IDENTIFIED_MAX = _env_int(
    "HEALTH_IDENTIFIED_MAX", 2000, 10, 100000)
HEALTH_ANON_MAX = _env_int("HEALTH_ANON_MAX", 200, 0, 100000)
ESTABLISHED_INSTALL_AGE_S = _env_int(
    "ESTABLISHED_INSTALL_AGE_S", 86400, 0, 2592000)
ALERT_NEW_DISTINCT_FAILS = _env_int(
    "ALERT_NEW_DISTINCT_FAILS", 10, 1, 10000)
ANON_REPORTS_PER_IP_HOUR = _env_int(
    "ANON_REPORTS_PER_IP_HOUR", 300, 0, 1000000)
PUBLIC_POST_PER_IP_MIN = _env_int(
    "PUBLIC_POST_PER_IP_MIN", 3000, 1, 1000000)
PUBLIC_GET_PER_IP_MIN = _env_int(
    "PUBLIC_GET_PER_IP_MIN", 6000, 1, 1000000)
# Admin auth (element 18): NO lockout. The old 10-failures/10-min IP
# lock refused even the correct password, so a stale saved password in
# the owner's app — or a guessing CGNAT neighbour — imprisoned the
# owner, while distributed guessing had no global ceiling at all and
# the in-memory counter reset on every Render sleep. Now the correct
# password is checked first and ALWAYS accepted; a wrong one is only
# slowed: a fixed delay, with reply slots spaced globally (distributed
# or concurrent guessing cannot exceed ~1 reply per delay interval
# until the wait cap), recorded in a persistent global counter (own
# kv row / sidecar file, survives sleep/restart) that alerts the admin
# past a threshold. The wait is capped so attacker threads cannot pile
# up unboundedly; the cap softens the rate bound under massive
# parallelism, which is the accepted trade for never locking the owner.
ADMIN_FAIL_DELAY_S = _env_float("ADMIN_FAIL_DELAY_S", 1.0, 0, 30)
ADMIN_FAIL_MAX_WAIT_S = _env_float(
    "ADMIN_FAIL_MAX_WAIT_S", 5.0, 0, 60)
ADMIN_FAILURE_WINDOW_S = _env_int(
    "ADMIN_FAILURE_WINDOW_S", 3600, 60, 2592000)
ADMIN_GLOBAL_FAIL_ALERT = _env_int(
    "ADMIN_GLOBAL_FAIL_ALERT", 20, 1, 100000)
ADMIN_FAIL_ALERT_COOLDOWN_S = _env_int(
    "ADMIN_FAIL_ALERT_COOLDOWN_S", 3600, 0, 2592000)
SCHEDULED_RETRY_BASE_S = 60
SCHEDULED_RETRY_MAX_S = 3600
# Item 41: FCM topic messages are capped at 2048 bytes on the wire.
# Title+body travel twice (notification + data, the client contract),
# so the byte budget — not the 120/1000 char caps — is what decides
# whether an Arabic announcement can ever be pushed. Creation
# rejects over-budget text explicitly instead of storing a poison
# item that retries hourly forever; retries are capped too.
FCM_TOPIC_MAX_BYTES = 2048
ANNOUNCE_MAX_ATTEMPTS = _env_int("ANNOUNCE_MAX_ATTEMPTS", 8, 1, 100)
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
SUPPORT_PER_IP_HOUR = _env_int("SUPPORT_PER_IP_HOUR", 300, 0, 1000000)
SUPPORT_GLOBAL_PER_HOUR = _env_int(
    "SUPPORT_GLOBAL_PER_HOUR", 100, 0, 1000000)
SUPPORT_MAX_STORED = _env_int("SUPPORT_MAX_STORED", 500, 1, 100000)
SUPPORT_TEXT_MAX = 1000
SUPPORT_ALERT_COOLDOWN_S = _env_int(
    "SUPPORT_ALERT_COOLDOWN_S", 300, 0, 86400)
# ---- support hardening tunables (element 15, 2.7.2) ----
# Admin inbox page: count cap AND encoded-byte budget, whichever hits
# first; hasMore/nextOffset say so explicitly instead of the old
# all-messages reply that the client silently truncated at 512 KB
# (~250 long messages rendered as an empty inbox).
SUPPORT_PAGE_DEFAULT = 50
SUPPORT_PAGE_MAX = 100
SUPPORT_PAGE_BYTES = _env_int(
    "SUPPORT_PAGE_BYTES", 256 * 1024, 1024, 16777216)
# Item 33: /support/replies gets the same encoded-byte budget
# discipline as the admin inbox page, keeping the NEWEST
# conversations (old clients ignore hasMore/nextCursor and simply
# stop receiving an unbounded reply they silently truncated).
SUPPORT_REPLIES_BYTES = _env_int(
    "SUPPORT_REPLIES_BYTES", 256 * 1024, 1024, 16777216)
# A claimed alert slot is only spent once FCM actually accepts the
# push: failures retry, and after the last failure the claim is
# released so the next message re-alerts instead of the cooldown
# silently swallowing the only notification.
SUPPORT_ALERT_RETRY_S = _env_int("SUPPORT_ALERT_RETRY_S", 60, 0, 86400)
SUPPORT_ALERT_RETRIES = _env_int("SUPPORT_ALERT_RETRIES", 2, 0, 20)
# ---- support replies tunables (element 13, 2.7.2) ----
# The conversation secret is a client-generated random id (UUID); only
# its SHA-256 hash is stored. Fetching replies is a POST of the secrets
# the phone holds (capped list), per-IP limited generously (shared NAT,
# fetch on every app open) — a wrong secret simply matches nothing.
SUPPORT_REPLY_MAX = 1000
SUPPORT_MAX_REPLIES = _env_int("SUPPORT_MAX_REPLIES", 50, 1, 1000)
SUPPORT_FETCH_PER_IP_HOUR = _env_int(
    "SUPPORT_FETCH_PER_IP_HOUR", 3000, 0, 1000000)
SUPPORT_MAX_THREADS_FETCH = 50
THREAD_SECRET_RE = re.compile(r"^[A-Za-z0-9_-]{32,64}$")
# ---- element 20 tunables ----
FCM_TIMEOUT_S = _env_float("FCM_TIMEOUT_S", 8, 1, 60)
ALERT_RETRY_S = _env_int("ALERT_RETRY_S", 60, 0, 86400)
ALERT_RETRIES = _env_int("ALERT_RETRIES", 2, 0, 20)
SCHEDULER_MAX_SLEEP_S = _env_int("SCHEDULER_MAX_SLEEP_S", 900, 10, 86400)
MAINTENANCE_INTERVAL_S = _env_int(
    "MAINTENANCE_INTERVAL_S", 86400, 60, 2592000)
PUBLIC_SECTION_CACHE_S = _env_int(
    "PUBLIC_SECTION_CACHE_S", 20, 0, 3600)
ADMIN_SECTION_CACHE_S = _env_int("ADMIN_SECTION_CACHE_S", 5, 0, 3600)
STATS_CACHE_S = _env_int("STATS_CACHE_S", 60, 0, 3600)
PING_SKIP_MAX_AGE_S = _env_int(
    "PING_SKIP_MAX_AGE_S", 6 * 3600, 0, 604800)
INSTALL_CACHE_TTL_S = _env_int("INSTALL_CACHE_TTL_S", 1200, 0, 86400)
HTTP_TIMEOUT_S = _env_float("HTTP_TIMEOUT_S", 15, 1, 120)
MAX_HANDLER_THREADS = _env_int("MAX_HANDLER_THREADS", 64, 4, 1024)
DB_CONNECT_TIMEOUT_S = _env_int("DB_CONNECT_TIMEOUT_S", 5, 1, 60)
DB_STATEMENT_TIMEOUT_MS = _env_int(
    "DB_STATEMENT_TIMEOUT_MS", 5000, 100, 120000)
DB_LOCK_TIMEOUT_MS = _env_int("DB_LOCK_TIMEOUT_MS", 1500, 50, 60000)
# Item 109: statement/lock timeouts bound a RUNNING statement, not a
# holder idle BETWEEN statements inside a transaction. A silently
# dead connection between SELECT ... FOR UPDATE on the state row and
# the UPDATE would hold the global row lock without bound (every
# write 503s, reads keep working, no self-heal). The idle-in-
# transaction timeout makes Postgres kill that session instead.
DB_IDLE_IN_TXN_TIMEOUT_MS = _env_int(
    "DB_IDLE_IN_TXN_TIMEOUT_MS", 15000, 1000, 300000)
# Item 66: lock_timeout must fire BEFORE statement_timeout, or row
# contention surfaces as 57014 (not retried) instead of 55P03
# (retried). A misconfigured pair is clamped and reported, never
# silently shipped equal again.
if DB_LOCK_TIMEOUT_MS >= DB_STATEMENT_TIMEOUT_MS:
    DB_LOCK_TIMEOUT_MS = max(50, DB_STATEMENT_TIMEOUT_MS // 2)
    _env_issue("DB_LOCK_TIMEOUT_MS")
# Item 63 (safe side): bounded admin/bridge lanes. Overflow is a
# 429 BEFORE any password check / counter / DB touch, so a guessing
# flood can occupy at most ADMIN_LANE_MAX handler threads (and at
# most LANE_PER_IP_MAX of them from one address) instead of all 64;
# the rest of the server (students, health, booking-status) keeps
# its threads. Trade-off, accepted in the item: during a distributed
# flood filling the whole lane the owner can also see 429 and must
# retry — the correct password is still never lockout-refused once
# a lane slot is held.
ADMIN_LANE_MAX = _env_int("ADMIN_LANE_MAX", 8, 1, 64)
BRIDGE_LANE_MAX = _env_int("BRIDGE_LANE_MAX", 4, 1, 64)
LANE_PER_IP_MAX = _env_int("LANE_PER_IP_MAX", 2, 1, 16)
# Total per-request deadline (item 63): the socket timeout alone is
# per-recv, so a slow-loris dribble could hold a thread far past it.
REQUEST_DEADLINE_S = _env_float("REQUEST_DEADLINE_S", 30, 5, 300)
BRIDGE_REQUEST_DEADLINE_S = _env_float(
    "BRIDGE_REQUEST_DEADLINE_S", 60, 5, 300)
DELETE_MY_DATA_PER_IP_HOUR = _env_int(
    "DELETE_MY_DATA_PER_IP_HOUR", 30, 0, 10000)
# Item 66: DB retry budget — backoff+jitter under a total deadline,
# long enough for a Neon wake (57P03), never an unbounded loop.
DB_RETRY_BUDGET_S = _env_float("DB_RETRY_BUDGET_S", 12, 0, 60)
DB_RETRY_MAX_ATTEMPTS = _env_int("DB_RETRY_MAX_ATTEMPTS", 4, 1, 10)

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


_ARABIC_DIGITS = str.maketrans("٠١٢٣٤٥٦٧٨٩", "0123456789")


def _clean_wilaya(value):
    """Canonical wilaya code "1".."58" or "" (item 62 V3).

    The old `value.isdigit() and 1 <= int(value) <= 58` 500ed on
    hostile input: "²".isdigit() is True but int("²") raises, and a
    several-thousand-digit string trips Python's int digit limit.
    Only ASCII/Arabic-Indic digits, at most 3 of them, ever reach
    int() here; bool/float/dict/list are simply not a wilaya."""
    if isinstance(value, bool):
        return ""
    if isinstance(value, int):
        return str(value) if 1 <= value <= 58 else ""
    if not isinstance(value, str):
        return ""
    text = value.strip().translate(_ARABIC_DIGITS)
    if not text or len(text) > 3 or not text.isascii() \
            or not text.isdigit():
        return ""
    number = int(text)
    return str(number) if 1 <= number <= 58 else ""


def wilaya_label(code):
    code = _clean_wilaya(code)
    if code in WILAYA_NAMES:
        return code + " " + WILAYA_NAMES[code]
    return "غير معروفة بعد"


# Element 26: «نشطون اليوم» is the Algerian calendar day (UTC+1,
# no DST), not the UTC date the server clock happens to show —
# an install seen at 00:30 in Algiers is today, not yesterday.
ALGIERS = timezone(timedelta(hours=1))


def _algiers_date(iso):
    """Calendar date in Algiers of an ISO timestamp, or None."""
    try:
        dt = datetime.fromisoformat(str(iso))
    except Exception:
        return None
    if dt.tzinfo is None:
        dt = dt.replace(tzinfo=timezone.utc)
    return dt.astimezone(ALGIERS).date()


def now_iso():
    return datetime.now(timezone.utc).isoformat()


# Item 67: type repairs are counted and logged (key + shape only,
# never values), and the poisoned shape is quarantined by name in
# state instead of being silently zeroed — a corrupt section used
# to either 500 every DB path or vanish without a trace.
_ensure_repair_counts = {}


def _ensure_repair(data, key, detail):
    _ensure_repair_counts[key] = _ensure_repair_counts.get(key, 0) + 1
    quarantine = data.get("_quarantine")
    if not isinstance(quarantine, dict):
        quarantine = {}
    quarantine[key] = detail
    data["_quarantine"] = quarantine
    if _ensure_repair_counts[key] == 1:
        print("state repair: %s (%s)" % (key, detail),
              file=sys.stderr, flush=True)


def _booking_stop_default():
    return {"stopped": False, "message": "", "updatedAt": None}


def ensure(data):
    if not isinstance(data, dict):
        data = {}
    if not isinstance(data.get("installs"), dict):
        if "installs" in data:
            _ensure_repair(data, "installs",
                           type(data.get("installs")).__name__)
        data["installs"] = {}
    else:
        bad = [k for k, v in data["installs"].items()
               if not isinstance(v, dict)]
        if bad:
            _ensure_repair(data, "installs_rows", str(len(bad)))
            for key in bad:
                del data["installs"][key]
    for section in ("announcements", "bookingHealth",
                    "supportMessages", "bridgeTombstones",
                    "bridgeOutbox", "supportRevealLog"):
        value = data.get(section)
        if not isinstance(value, list):
            if section in data:
                _ensure_repair(data, section, type(value).__name__)
            data[section] = []
        else:
            kept = [row for row in value if isinstance(row, dict)]
            if section == "bridgeTombstones":
                # Deleted bridged conversations/announcements
                # (items 39/44): a late snapshot retry must not
                # resurrect what the owner deleted. Entries:
                # {"id": root-or-ann:id, "at": epoch}. A tombstone
                # with a non-numeric "at" used to poison maintenance
                # forever (item 67); it is dropped and counted.
                kept = [row for row in kept
                        if _safe_float(row.get("at"), None) is not None]
            if len(kept) != len(value):
                _ensure_repair(data, section + "_rows",
                               str(len(value) - len(kept)))
                data[section] = kept
    banner = data.get("banner")
    if not isinstance(banner, dict):
        if "banner" in data:
            _ensure_repair(data, "banner", type(banner).__name__)
        data["banner"] = {"on": False, "text": "", "wilaya": "",
                          "id": 0}
    else:
        clean_banner = {
            "on": banner.get("on") is True,
            "text": banner.get("text") if isinstance(
                banner.get("text"), str) else "",
            "wilaya": _clean_wilaya(banner.get("wilaya", "")),
            "id": banner.get("id") if isinstance(
                banner.get("id"), int)
            and not isinstance(banner.get("id"), bool) else 0}
        if clean_banner != banner:
            _ensure_repair(data, "banner_fields", "shape")
            data["banner"] = clean_banner
    # Kill-switch (2026-12-24): per-server persisted booking stop.
    stop = data.get("bookingStop")
    if not isinstance(stop, dict):
        if "bookingStop" in data:
            _ensure_repair(data, "bookingStop", type(stop).__name__)
        data["bookingStop"] = _booking_stop_default()
    else:
        clean_stop = {
            "stopped": stop.get("stopped") is True,
            "message": stop.get("message") if isinstance(
                stop.get("message"), str) else "",
            "updatedAt": stop.get("updatedAt") if isinstance(
                stop.get("updatedAt"), str) else None}
        if clean_stop != stop:
            _ensure_repair(data, "bookingStop_fields", "shape")
            data["bookingStop"] = clean_stop
    for stamp in ("lastAdminAlertAt", "lastNewInstallAlertAt",
                  "lastSupportAlertAt", "lastPruneAt",
                  "lastBookingNewAlertAt"):
        if stamp not in data:
            data[stamp] = 0
        elif _safe_float(data.get(stamp), None) is None:
            _ensure_repair(data, stamp, type(data.get(stamp)).__name__)
            data[stamp] = 0
    if not isinstance(data.get("adminUpdate"), dict):
        # Admin trial channel: absent/corrupt means "no trial build",
        # never a half-formed record the app might act on.
        if data.get("adminUpdate") is not None:
            _ensure_repair(data, "adminUpdate",
                           type(data.get("adminUpdate")).__name__)
        data["adminUpdate"] = None
    state_id = data.get("_stateId")
    if state_id is not None and not (
            isinstance(state_id, str)
            and _STATE_ID_RE.match(state_id)):
        _ensure_repair(data, "_stateId", type(state_id).__name__)
        data.pop("_stateId", None)
    version = data.get("_stateVersion")
    if isinstance(version, bool) or not isinstance(version, int) \
            or version < 0:
        if "_stateVersion" in data:
            _ensure_repair(data, "_stateVersion",
                           type(version).__name__)
        data["_stateVersion"] = 0
    return data


DATABASE_URL = os.environ.get("DATABASE_URL", "")
_db_ready = False
# Item 68: distinguishes "DB never succeeded since boot"
# (misconfiguration: /health 503) from a later transient
# outage after a success (/health stays 200, no restart
# loop). Set only by a committed DB operation / probe.
_db_ever_ok = False
_db_status = {"ok": None, "at": 0.0, "error": None}
# Item 106: state-identity stamp. A VALID DATABASE_URL pointing at
# the wrong/empty database used to boot green as a "first deploy"
# and diverge writes from the real state. The state blob carries a
# random _stateId; EXPECTED_STATE_ID (per service, DIFFERENT on the
# two servers) pins which database this deployment may touch.
# Fail-safe adoption so current production cannot break on deploy:
# with EXPECTED_STATE_ID unset the first write stamps a fresh id
# (read it back from GET /admin/health -> stateId, then set
# EXPECTED_STATE_ID to it on Render and redeploy). Once set, a
# mismatched stamp refuses every read/write (wrong_database), and
# an UNSTAMPED database is refused too unless the one-time
# ALLOW_STATE_ADOPTION=1 is set for that deploy (then remove it).
EXPECTED_STATE_ID = os.environ.get("EXPECTED_STATE_ID", "").strip()
ALLOW_STATE_ADOPTION = _env_bool("ALLOW_STATE_ADOPTION")
_STATE_ID_RE = re.compile(r"^[A-Za-z0-9_-]{8,64}$")


def _expected_state_id():
    return EXPECTED_STATE_ID if _STATE_ID_RE.match(
        EXPECTED_STATE_ID or "") else ""


def _state_stamp_needed(data):
    """Item 106 identity gate. Returns the _stateId to stamp, or
    None when the stored stamp already satisfies the pin. Raises
    DbUnavailable("wrong_database"[_unstamped]) on mismatch."""
    stored = data.get("_stateId") if isinstance(data, dict) else None
    if not (isinstance(stored, str) and _STATE_ID_RE.match(stored)):
        stored = None
    expected = _expected_state_id()
    if stored is not None:
        if expected and stored != expected:
            raise DbUnavailable("wrong_database")
        return None
    if expected and not ALLOW_STATE_ADOPTION:
        raise DbUnavailable("wrong_database_unstamped")
    return expected or uuid.uuid4().hex


def _check_state_identity(data):
    """Read-path identity gate (no stamping on reads)."""
    stored = data.get("_stateId") if isinstance(data, dict) else None
    expected = _expected_state_id()
    if not expected:
        return
    if not (isinstance(stored, str) and _STATE_ID_RE.match(stored)):
        if not ALLOW_STATE_ADOPTION:
            raise DbUnavailable("wrong_database_unstamped")
    elif stored != expected:
        raise DbUnavailable("wrong_database")
_scheduler_wake = threading.Event()


def _wake_scheduler():
    _scheduler_wake.set()


def _storage_mode():
    """db | file | unconfigured (element 20). File storage is an
    explicit local-dev opt-in only: a missing DATABASE_URL in
    production must never silently degrade to an ephemeral file
    that the next redeploy wipes while /health says ok."""
    if DATABASE_URL:
        return "db"
    if ALLOW_FILE_STORAGE:
        return "file"
    return "unconfigured"


class DbUnavailable(Exception):
    pass


def _require_storage():
    if _storage_mode() == "unconfigured":
        raise DbUnavailable("storage_unconfigured")


_ipv4_cache = {"host": None, "addr": None, "at": 0.0}
_ipv4_lock = threading.Lock()


def _resolve_ipv4(host):
    """Bounded DNS (element 20): getaddrinfo has no timeout and a
    hung resolver used to hang every DB operation behind it. Resolve
    in a daemon thread with a deadline; fall back to the last known
    address rather than fail while Neon is actually reachable."""
    now = time.time()
    with _ipv4_lock:
        if (_ipv4_cache["host"] == host and _ipv4_cache["addr"]
                and now - _ipv4_cache["at"] <= 300):
            return _ipv4_cache["addr"]
        stale = _ipv4_cache["addr"] if _ipv4_cache["host"] == host else None
    result = {}

    def lookup():
        try:
            infos = socket.getaddrinfo(host, 5432, socket.AF_INET,
                                       socket.SOCK_STREAM)
            result["addr"] = infos[0][4][0]
        except Exception as exc:
            result["error"] = exc

    thread = threading.Thread(target=lookup, daemon=True)
    thread.start()
    thread.join(3)
    if result.get("addr"):
        with _ipv4_lock:
            _ipv4_cache.update(host=host, addr=result["addr"],
                               at=time.time())
        return result["addr"]
    if stale:
        return stale
    raise OSError("dns_resolution_failed")


def _connect(timeout=None):
    """Connect forcing IPv4. Neon hostnames also resolve to IPv6, and
    Render's network has no IPv6 route: libpq then hangs/fails with
    'Network is unreachable' (2026-12-13 stats outage). hostaddr pins
    the IPv4 address while host= in the URL keeps TLS SNI/cert checks.
    Statement/lock timeouts bound every wait (element 20): a wedged
    Neon or a lock held by a dying instance fails in seconds, not
    whenever TCP gives up."""
    import psycopg
    timeout = DB_CONNECT_TIMEOUT_S if timeout is None else timeout
    options = ("-c statement_timeout=%d -c lock_timeout=%d "
               "-c idle_in_transaction_session_timeout=%d" % (
                   DB_STATEMENT_TIMEOUT_MS, DB_LOCK_TIMEOUT_MS,
                   DB_IDLE_IN_TXN_TIMEOUT_MS))
    host = urllib.parse.urlparse(DATABASE_URL).hostname
    if not host or "neon.tech" not in host:
        return psycopg.connect(DATABASE_URL, connect_timeout=timeout,
                               options=options)
    # Use the direct (non-pooler) endpoint host: with hostaddr pinning,
    # the pooler SNI/endpoint routing rejects auth. Single instance
    # does not need PgBouncer pooling.
    direct = host.replace("-pooler", "")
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
        hostaddr=_resolve_ipv4(direct),
        options="endpoint=%s %s" % (endpoint, options))


def _db():
    return _connect()


# Item 67: projection casts must not raise 22P02 on a poisoned
# stamp/version written outside the API — a non-numeric value reads
# as 0 here and ensure() repairs (counted/logged) on the next write.
_SQL_NUMERIC_RE = r"^-?[0-9]+(\.[0-9]+)?([eE][+-]?[0-9]+)?$"
_SQL_STATE_VERSION = (
    "(CASE WHEN data->>'_stateVersion' ~ '^[0-9]+$' "
    "THEN (data->>'_stateVersion')::bigint ELSE 0 END)")


def _sql_stamp(key):
    return ("(CASE WHEN data->>'%s' ~ '%s' "
            "THEN (data->>'%s')::double precision ELSE 0 END)"
            % (key, _SQL_NUMERIC_RE, key))


def _db_init(cur):
    """CREATE the kv table if this process has not yet seen a
    committed init. Returns True when the CREATE ran in this
    transaction; _db_retry flips _db_ready only AFTER commit
    (item 67) — the old in-transaction flip meant a rolled-back
    first transaction (fresh/restored DB) never re-ran CREATE and
    every later query 42P01ed until restart while /health said ok."""
    if _db_ready:
        return False
    cur.execute("CREATE TABLE IF NOT EXISTS kv ("
                "id int PRIMARY KEY, data jsonb NOT NULL)")
    return True


_PROGRAMMING_ERRORS = (TypeError, KeyError, ValueError, AttributeError,
                       IndexError, NameError, AssertionError,
                       ZeroDivisionError, ImportError)


def _is_transient_db_error(exc, phase):
    """Element 20: retry only failures that can plausibly heal.
    Programming errors (a mutator bug, bad SQL) must surface as a
    500 the owner can see, not be retried and masked as a 503
    db_unavailable. Connect/commit-phase failures are transient by
    construction (the fake-PG ambiguous-commit tests raise there);
    work-phase failures retry only for connection/serialization/
    resource sqlstates or psycopg/OS errors without a sqlstate."""
    if isinstance(exc, _PROGRAMMING_ERRORS):
        return False
    sqlstate = getattr(exc, "sqlstate", None)
    if sqlstate:
        # Item 66 explicit map. Transient: connection class (except
        # 08P01 protocol violation — retrying the same bytes cannot
        # heal it), serialization/deadlock, lock-not-available
        # (55P03, reachable now that lock_timeout < statement_
        # timeout), Neon wake/shutdown (57P01/57P02/57P03), and
        # too-many-connections. NOT transient: 53000/53100/53200
        # (disk/memory — retrying worsens it), 57014 statement
        # timeout (a genuinely long statement; contention now
        # exits as 55P03 first), 42P01 (handled by bounded
        # re-init in _db_retry, item 67), everything else.
        if sqlstate == "08P01":
            return False
        return (sqlstate[:2] == "08"
                or sqlstate in ("40001", "40P01", "55P03", "25P03",
                                "57P01", "57P02", "57P03",
                                "53300", "53400"))
    if phase in ("connect", "commit"):
        return True
    if isinstance(exc, OSError):
        return True
    return type(exc).__module__.startswith("psycopg")


def _db_retry(work):
    """Run work(cur) in one transaction, retrying transient DB failures.

    Raises DbUnavailable after all attempts; programming errors
    propagate unchanged. NEVER falls back to an empty state: a failed
    load that returns {} followed by a successful save would wipe
    every install/announcement (the 2026-12-13 stats reset).
    Mutators must be side-effect free (element 20): an ambiguous
    commit re-runs work() on the committed state, so in-memory guard
    counters are recorded by callers only after transact() returns,
    and alert claims are recognised on the re-run instead of being
    swallowed (see the booking/support duplicate paths).

    Item 66: retries use exponential backoff + jitter under a total
    budget (DB_RETRY_BUDGET_S / DB_RETRY_MAX_ATTEMPTS) — a single
    0.5 s retry could not cover a Neon wake (57P03), and retrying
    lock contention without backoff just re-collides. Item 67:
    _db_ready flips only after commit, and a 42P01 (table dropped
    under a live process / restored DB) gets exactly one bounded
    re-init instead of 500ing until restart."""
    import contextlib
    global _db_ready, _db_ever_ok
    last = None
    reinitialized = False
    deadline = time.monotonic() + max(0.0, DB_RETRY_BUDGET_S)
    attempt = 0
    while True:
        attempt += 1
        phase = "connect"
        try:
            with contextlib.ExitStack() as stack:
                conn = stack.enter_context(_db())
                cur = stack.enter_context(conn.cursor())
                phase = "work"
                init_ran = _db_init(cur)
                result = work(cur)
                phase = "commit"
                conn.commit()
            if init_ran:
                _db_ready = True
            _db_ever_ok = True
            _db_status.update(ok=True, at=time.time(), error=None)
            return result
        except DbUnavailable:
            raise
        except Exception as exc:
            sqlstate = getattr(exc, "sqlstate", None)
            reinit = (sqlstate == "42P01" and not reinitialized)
            if not reinit and not _is_transient_db_error(exc, phase):
                print("db work error (not retried):",
                      type(exc).__name__,
                      re.sub(r"postgres(ql)?://\S+", "[db]",
                             str(exc))[:200],
                      file=sys.stderr, flush=True)
                raise
            last = exc
            if reinit:
                reinitialized = True
                _db_ready = False
                print("db table missing (42P01); one bounded "
                      "re-init", file=sys.stderr, flush=True)
            with _ipv4_lock:
                _ipv4_cache["at"] = 0.0
            err = type(exc).__name__ + ": " + re.sub(
                r"postgres(ql)?://\S+", "[db]", str(exc))[:200]
            _db_status.update(ok=False, at=time.time(), error=err)
            print("db attempt failed:", err, file=sys.stderr,
                  flush=True)
            if attempt >= max(1, DB_RETRY_MAX_ATTEMPTS):
                break
            delay = min(4.0, 0.5 * (2 ** (attempt - 1))) \
                + random.uniform(0, 0.25)
            if time.monotonic() + delay > deadline:
                break
            time.sleep(delay)
    raise DbUnavailable(type(last).__name__ if last else "unknown")

# ---- versioned serialized caches (element 20) ----
# The whole-state cache holds the exact serialized snapshot that was
# committed (or read under the row lock), tagged with the monotonic
# _stateVersion. A slow stale read finishing after a newer write can
# never overwrite/regress it, uncommitted mutator state is never
# cached, and hits are json.loads of the snapshot — no deepcopy of
# the whole blob on every read/write.
_cache = {"json": None, "at": 0.0, "version": -1}
_cache_lock = threading.Lock()
_section_cache = {}   # name -> {"json", "at", "version"}
_install_cache = {}   # installId -> {"fields", "at"} for ping-skip


def _cache_put(data, serialized=None):
    version = data.get("_stateVersion", 0)
    if serialized is None:
        serialized = json.dumps(data, ensure_ascii=False)
    with _cache_lock:
        if version < _cache["version"]:
            return False
        _cache.update(json=serialized, at=time.time(), version=version)
        return True


def _cache_snapshot():
    with _cache_lock:
        return dict(_cache)


def _section_cache_put(name, value, version):
    serialized = json.dumps(value, ensure_ascii=False)
    with _cache_lock:
        current = _section_cache.get(name)
        if current and version < current["version"]:
            return False
        _section_cache[name] = {"json": serialized, "at": time.time(),
                                "version": version}
        return True


def _section_cache_get(name, max_age):
    with _cache_lock:
        entry = _section_cache.get(name)
        if entry and time.time() - entry["at"] < max_age:
            return json.loads(entry["json"]), entry["version"]
    return None


def _section_cache_invalidate(name, version_floor):
    with _cache_lock:
        entry = _section_cache.get(name)
        floor = max(version_floor, entry["version"] if entry else -1)
        _section_cache[name] = {"json": None, "at": 0.0,
                                "version": floor}


def _install_cache_put(install_id, fields):
    with _cache_lock:
        if len(_install_cache) > 5000:
            cut = time.time() - INSTALL_CACHE_TTL_S
            for key in [k for k, v in _install_cache.items()
                        if v["at"] < cut]:
                del _install_cache[key]
        _install_cache[install_id] = {"fields": dict(fields),
                                      "at": time.time()}


def _install_cache_get(install_id):
    with _cache_lock:
        entry = _install_cache.get(install_id)
        if entry and time.time() - entry["at"] < INSTALL_CACHE_TTL_S:
            return dict(entry["fields"])
    return None


def _install_cache_drop(install_id):
    with _cache_lock:
        _install_cache.pop(install_id, None)


def _read_state_file():
    """Strict file read (element 20): a missing file is a fresh
    install; a corrupt/unreadable/non-dict file is DbUnavailable,
    never an empty state the next write would persist over the
    real data (the file-mode twin of the 2026-12-13 wipe)."""
    try:
        with open(DATA_FILE, encoding="utf-8") as fh:
            data = json.load(fh)
    except FileNotFoundError:
        return ensure({})
    except Exception as exc:
        raise DbUnavailable("state_file_unreadable") from exc
    if not isinstance(data, dict):
        raise DbUnavailable("state_file_corrupt")
    return ensure(data)


def _state_row_ids(cur):
    cur.execute("SELECT id FROM kv WHERE id IN (1, 3)")
    rows = cur.fetchall() if hasattr(cur, "fetchall") else []
    return {row[0] for row in rows}


def load():
    """Full state read (admin stats / maintenance paths only; hot
    public reads use load_section projections). A missing state row
    is a fresh install ONLY when the schema marker row is also
    absent; marker-without-state means the row was lost and an
    empty state must never be invented over it."""
    _require_storage()
    if _storage_mode() == "db":
        def work(cur):
            cur.execute("SELECT data FROM kv WHERE id=1")
            row = cur.fetchone()
            if row is None:
                if 3 in _state_row_ids(cur):
                    raise DbUnavailable("state_row_missing")
                return ensure({})
            if not isinstance(row[0], dict):
                raise DbUnavailable("state_row_corrupt")
            data = ensure(row[0])
            _check_state_identity(data)
            return data
        data = _db_retry(work)
        _cache_put(data)
        return data
    data = _read_state_file()
    _check_state_identity(data)
    _cache_put(data)
    return data


def load_cached(max_age=None):
    """Read-only whole-state path (admin stats): serve fresh-enough
    cache, refresh when stale, serve stale rather than fail when
    Neon is unreachable, and never regress to an older version than
    one already seen committed."""
    max_age = STATS_CACHE_S if max_age is None else max_age
    snap = _cache_snapshot()
    if snap["json"] is not None and time.time() - snap["at"] < max_age:
        return json.loads(snap["json"])
    try:
        data = load()
        if data.get("_stateVersion", 0) < snap["version"]:
            # A read that started before a newer commit landed:
            # reload once; if it still regresses, serve the newer
            # snapshot we already hold instead of going backwards.
            data = load()
            if data.get("_stateVersion", 0) < snap["version"]:
                if snap["json"] is not None:
                    return json.loads(snap["json"])
                raise DbUnavailable("stale_state_read")
        return data
    except DbUnavailable:
        if snap["json"] is not None:
            return json.loads(snap["json"])
        raise


_SECTION_DEFAULTS = {"announcements": [], "banner": {"on": False,
                     "text": "", "wilaya": "", "id": 0},
                     "supportMessages": [], "bookingHealth": [],
                     "adminUpdate": None,
                     "bookingStop": {"stopped": False, "message": "",
                                     "updatedAt": None}}


def load_section(name, max_age=None):
    """Projected read of one state section (element 20): Postgres
    extracts just that JSONB key, so a public /announcements or
    /banner hit — or an admin inbox open — no longer pulls the
    whole installs blob out of Neon (egress) every cache expiry.
    max_age=None means always fresh; otherwise a versioned section
    cache serves within max_age and stale-on-outage."""
    _require_storage()
    if max_age is not None:
        hit = _section_cache_get(name, max_age)
        if hit is not None:
            return hit[0]
    try:
        if _storage_mode() == "db":
            def work(cur):
                cur.execute(
                    "SELECT data->%s, " + _SQL_STATE_VERSION +
                    ", data->>'_stateId' FROM kv WHERE id=1",
                    (name,))
                row = cur.fetchone()
                if row is None:
                    if 3 in _state_row_ids(cur):
                        raise DbUnavailable("state_row_missing")
                    _check_state_identity({})
                    return (json.loads(json.dumps(
                        _SECTION_DEFAULTS.get(name))), 0)
                _check_state_identity({"_stateId": row[2]})
                value = row[0]
                if value is None:
                    value = json.loads(json.dumps(
                        _SECTION_DEFAULTS.get(name)))
                return value, int(row[1] or 0)
            value, version = _db_retry(work)
        else:
            data = _read_state_file()
            _check_state_identity(data)
            value = data.get(name, _SECTION_DEFAULTS.get(name))
            version = data.get("_stateVersion", 0)
    except DbUnavailable:
        with _cache_lock:
            entry = _section_cache.get(name)
        if entry and entry["json"] is not None:
            return json.loads(entry["json"])
        raise
    if max_age is not None:
        if not _section_cache_put(name, value, version):
            # Older than a version already cached/committed: serve
            # the newer snapshot, never regress the public view.
            with _cache_lock:
                entry = _section_cache.get(name)
            if entry and entry["json"] is not None:
                return json.loads(entry["json"])
    return value


def load_support_threads(hashes):
    """Only the conversations whose secret hash was presented
    (element 20): the filter runs inside Postgres over the JSONB
    array instead of shipping every support message to Python on
    each app-open fetch."""
    _require_storage()
    if _storage_mode() == "db":
        def work(cur):
            cur.execute(
                "SELECT elem FROM kv, jsonb_array_elements("
                "COALESCE(data->'supportMessages', '[]'::jsonb)) "
                "AS elem WHERE id=1 AND elem->>'threadHash' = ANY(%s)",
                (list(hashes),))
            return [row[0] for row in cur.fetchall()]
        return _db_retry(work)
    return [m for m in _read_state_file()["supportMessages"]
            if m.get("threadHash") in hashes]


def _record_count(data):
    return (len(data.get("installs", {})) + len(data.get("announcements", []))
            + len(data.get("supportMessages", [])))


def _shrink_refused(before, after, allow_shrink):
    """Catastrophic-shrink guard: refuse a write that collapses the
    record count (empty-state fallback, mutator bug) unless the
    caller explicitly allows it (bulk delete, expiry prune,
    register-time eviction)."""
    if allow_shrink or before < 3:
        return False
    return after <= 1 or (before >= 10 and after < before * 0.2)


class _file_lock:
    """Cross-process lock for local-file mode (two dev processes on one
    DATA_FILE), with a bounded wait (element 20): a wedged holder
    fails the request in seconds instead of queueing threads
    forever. No-op where fcntl is unavailable; _lock still
    serializes threads inside this process."""

    def __enter__(self):
        self._fh = None
        if fcntl is not None:
            self._fh = open(DATA_FILE + ".lock", "a+")
            deadline = time.time() + 10
            while True:
                try:
                    fcntl.flock(self._fh, fcntl.LOCK_EX | fcntl.LOCK_NB)
                    break
                except OSError:
                    if time.time() >= deadline:
                        self._fh.close()
                        raise DbUnavailable("state_lock_timeout")
                    time.sleep(0.05)
        return self

    def __exit__(self, *exc):
        if self._fh is not None:
            fcntl.flock(self._fh, fcntl.LOCK_UN)
            self._fh.close()
        return False


def _run_mutator(mutator, data, allow_shrink):
    """Shared transact core: snapshot, mutate, enforce the dirty
    contract. A mutator that changed state but returns dirty=False
    would silently discard its cleanup (element 20) — that is a
    programming error, raised loudly with the transaction rolled
    back, never a quiet lost update. Returns
    (result, dirty, serialized_or_None, announcements_changed,
    banner_changed)."""
    before_count = _record_count(data)
    before_json = json.dumps(data, ensure_ascii=False, sort_keys=True)
    before_ann = json.dumps(data.get("announcements"), sort_keys=True)
    before_banner = json.dumps(data.get("banner"), sort_keys=True)
    before_stop = json.dumps(data.get("bookingStop"), sort_keys=True)
    stamp = _state_stamp_needed(data)  # item 106, before any change
    result, dirty = mutator(data)
    if not dirty:
        after_json = json.dumps(data, ensure_ascii=False, sort_keys=True)
        if after_json != before_json:
            raise RuntimeError("mutator_changed_state_but_dirty_false")
        if stamp is None:
            return result, False, None, False, False, False
        # Adoption write: persist the identity stamp even when the
        # mutator itself changed nothing.
        data["_stateId"] = stamp
        dirty = True
    elif stamp is not None:
        data["_stateId"] = stamp
    if _shrink_refused(before_count, _record_count(data), allow_shrink):
        raise DbUnavailable("shrink_guard")
    data["_stateVersion"] = int(data.get("_stateVersion", 0)) + 1
    serialized = json.dumps(data, ensure_ascii=False)
    return (result, True, serialized,
            json.dumps(data.get("announcements"), sort_keys=True)
            != before_ann,
            json.dumps(data.get("banner"), sort_keys=True)
            != before_banner,
            json.dumps(data.get("bookingStop"), sort_keys=True)
            != before_stop)


def transact(mutator, allow_shrink=False):
    """Atomic read-modify-write of the whole state blob (element 9).

    During every Render deploy two instances are alive at once, and a
    per-process threading.Lock cannot stop them overwriting each other:
    load() in one transaction + save() in another meant last writer
    wins and the other instance's update vanished. Here the read, the
    mutation and the write happen in ONE transaction holding
    SELECT ... FOR UPDATE on the state row, so a concurrent instance
    blocks, then re-reads the committed state and applies its own
    mutation on top. Same single-row JSONB shape as live data.

    Element 20: in DB mode there is deliberately NO process-wide
    write lock — the row lock already serializes writers, and the
    old _lock meant one Neon outage queued every request thread
    behind a single 20-second failure. Hot paths avoid this
    full-blob path entirely (ping-skip / partial JSONB ping /
    projected section reads); what remains here is low-frequency
    (register, booking report, support, announce, admin actions).

    mutator(data) -> (result, dirty): mutate data in place, return
    dirty=False to skip the write (rate-limit sheds) — and then it
    must not have changed anything (enforced). It may run twice if
    _db_retry retries an ambiguous commit, so it must be pure:
    derive its result from data alone, no in-memory guard counters,
    no FCM, no prints (callers record/push after transact returns;
    alert claims are recognised on the re-run so they are pushed
    exactly once by the surviving attempt).

    A DB failure raises DbUnavailable and NEVER falls back to an empty
    state (2026-12-13 wipe); the catastrophic-shrink guard is checked
    against the locked pre-mutation state before any write.
    """
    _require_storage()
    if _storage_mode() == "db":
        def work(cur):
            existing = _state_row_ids(cur)
            if 3 in existing and 1 not in existing:
                raise DbUnavailable("state_row_missing")
            # Create the rows if this is the very first write ever;
            # a concurrent creator waits, then DO NOTHING, and the
            # SELECT ... FOR UPDATE below serializes both of us.
            cur.execute(
                "INSERT INTO kv (id, data) VALUES (1, '{}'::jsonb) "
                "ON CONFLICT (id) DO NOTHING")
            cur.execute(
                "INSERT INTO kv (id, data) VALUES "
                "(3, '{\"schema\": 1}'::jsonb) "
                "ON CONFLICT (id) DO NOTHING")
            cur.execute("SELECT data FROM kv WHERE id=1 FOR UPDATE")
            row = cur.fetchone()
            if row is None or not isinstance(row[0], dict):
                raise DbUnavailable("state_row_missing")
            data = ensure(row[0])
            (result, dirty, serialized, ann_changed, banner_changed,
             stop_changed) = _run_mutator(mutator, data, allow_shrink)
            if dirty:
                cur.execute(
                    "UPDATE kv SET data=%s::jsonb WHERE id=1",
                    (serialized,))
            return (result, data, serialized, ann_changed,
                    banner_changed, stop_changed)
        (result, data, serialized, ann_changed, banner_changed,
         stop_changed) = _db_retry(work)
        # Only after the commit succeeded: cache the exact committed
        # snapshot (or the locked read when nothing was written).
        _cache_put(data, serialized)
        if ann_changed:
            _section_cache_invalidate(
                "announcements", data.get("_stateVersion", 0))
            _wake_scheduler()
        if banner_changed:
            _section_cache_invalidate(
                "banner", data.get("_stateVersion", 0))
        if stop_changed:
            _section_cache_invalidate(
                "bookingStop", data.get("_stateVersion", 0))
        return result
    if not _lock.acquire(timeout=10):
        raise DbUnavailable("state_lock_timeout")
    try:
        with _file_lock():
            data = _read_state_file()
            (result, dirty, serialized, ann_changed, banner_changed,
             stop_changed) = _run_mutator(mutator, data, allow_shrink)
            if dirty:
                tmp = DATA_FILE + ".tmp"
                with open(tmp, "w", encoding="utf-8") as fh:
                    fh.write(serialized)
                    fh.flush()
                    os.fsync(fh.fileno())
                os.replace(tmp, DATA_FILE)
    finally:
        _lock.release()
    _cache_put(data, serialized)
    if ann_changed:
        _section_cache_invalidate(
            "announcements", data.get("_stateVersion", 0))
        _wake_scheduler()
    if banner_changed:
        _section_cache_invalidate("banner", data.get("_stateVersion", 0))
    if stop_changed:
        _section_cache_invalidate(
            "bookingStop", data.get("_stateVersion", 0))
    return result


def _ping_known_db(install_id, fields):
    """Partial JSONB ping update (element 20): merge the changed
    fields into installs[install_id] inside Postgres and return the
    updated record + new state version — a few hundred bytes each
    way instead of reading and rewriting the whole blob for the
    most frequent write the server gets. Returns None when the
    install is unknown (caller falls through to full register)."""
    def work(cur):
        # Item 106: partial paths bypass transact(), so the identity
        # gate (and adoption stamp) is applied here explicitly.
        cur.execute("SELECT data->>'_stateId' FROM kv WHERE id=1")
        id_row = cur.fetchone()
        if id_row is None:
            _check_state_identity({})
            return None
        stamp = _state_stamp_needed({"_stateId": id_row[0]})
        cur.execute(
            "UPDATE kv SET data = jsonb_set("
            "jsonb_set(jsonb_set(data, ARRAY['installs', %s], "
            "(data->'installs'->%s) || %s::jsonb), "
            "'{_stateVersion}', to_jsonb("
            + _SQL_STATE_VERSION + " + 1)), "
            "'{_stateId}', to_jsonb(COALESCE("
            "data->>'_stateId', %s))) "
            "WHERE id=1 AND jsonb_typeof(data->'installs'->%s) "
            "= 'object' "
            "RETURNING data->'installs'->%s, "
            + _SQL_STATE_VERSION,
            (install_id, install_id,
             json.dumps(fields, ensure_ascii=False),
             stamp or "", install_id, install_id))
        row = cur.fetchone()
        return (row[0], int(row[1] or 0)) if row else None
    result = _db_retry(work)
    if result is not None:
        # Whole-state snapshot is now behind; keep its version floor
        # so a stale read cannot regress the cache, drop the body.
        with _cache_lock:
            if result[1] > _cache["version"]:
                _cache.update(json=None, at=0.0, version=result[1])
    return result


def _health_partition(health):
    """Item 98 partitioned retention: identified and anonymous rows
    keep separate windows, so neither can evict the other. Order
    (chronological append) is preserved within the merged list."""
    identified = [h for h in health if h.get("install")]
    anon = [h for h in health if not h.get("install")]
    keep = set()
    for row in identified[-HEALTH_IDENTIFIED_MAX:]:
        keep.add(id(row))
    if HEALTH_ANON_MAX:
        for row in anon[-HEALTH_ANON_MAX:]:
            keep.add(id(row))
    return [h for h in health if id(h) in keep]


def _anon_ip_fingerprint(ip, now):
    """Item 98: daily-rotating HMAC fingerprint of an anon
    reporter's IP, for spotting one-source floods in stored rows
    without storing the address. Keyed by a server secret when one
    is configured; omitted (None) when none is, rather than storing
    a brute-forceable plain hash of an IPv4 address."""
    key = (ADMIN_PASSWORD_HASH or ADMIN_PASSWORD
           or BRIDGE_SECRET or "")
    if not key or not ip:
        return None
    day = datetime.fromtimestamp(now, timezone.utc).strftime("%Y%m%d")
    return hmac.new(key.encode("utf-8"),
                    ("anon-ip:" + day + ":" + str(ip)).encode("utf-8"),
                    hashlib.sha256).hexdigest()[:16]


def _booking_alert_owed(health, stamps, now):
    """Distinct-failure alert claim (element 20), two tiers
    (item 98): established installs alert at ALERT_DISTINCT_FAILS,
    brand-new installs only at ALERT_NEW_DISTINCT_FAILS, each with
    its own cooldown stamp — a manufactured new-install surge can
    neither fire the established alert nor consume its cooldown.
    Legacy rows without an "est" marker count as established (they
    were written under the old identified rule). Stamps the
    cooldown under the lock, but recognises our own stamp on an
    ambiguous-commit re-run so the push is still owed exactly
    once; a failed push releases the claim (see _push_alert).
    stamps: {"est": ts, "new": ts}. Returns
    ((count, tier) | None, stamps, claimed)."""
    stamps = {"est": _safe_float((stamps or {}).get("est")),
              "new": _safe_float((stamps or {}).get("new"))}
    tiers = (("est", ALERT_DISTINCT_FAILS), ("new",
             ALERT_NEW_DISTINCT_FAILS))
    for tier, threshold in tiers:
        distinct = {h["install"] for h in health
                    if isinstance(h, dict) and h.get("install")
                    and h.get("outcome") == "fail"
                    and h.get("error") != "auth"
                    and (h.get("est") is not False) == (tier == "est")
                    and (_ts_of(h.get("at")) or 0) >= now - 3600}
        if len(distinct) < threshold:
            continue
        last = stamps[tier]
        if last == now:
            return (len(distinct), tier), stamps, False
        if now - last >= ALERT_COOLDOWN_S:
            stamps[tier] = now
            return (len(distinct), tier), stamps, True
    return None, stamps, False


def _booking_report_apply(health, inst, stamps, row,
                          install_id, ip, now):
    """Pure booking-report logic (item 33 extraction): operates on
    the health rows + the reporter's install record + alert stamps
    only, so DB mode can run it on a projection instead of the
    whole state blob. Returns ((stored, alert, anon_stored),
    health, stamps, dirty); alert is (count, tier) or None.
    Cleanup persists even when the report is then shed; the anon
    IP counter is recorded by the caller after commit (element 20
    purity)."""
    outcome, error, row_at = row["outcome"], row["error"], row["at"]
    cut = now - 30 * 86400
    before = len(health)
    health = _health_partition(
        [h for h in health
         if isinstance(h, dict)
         and (_ts_of(h.get("at")) or 0) >= cut])
    cleanup = len(health) != before
    if not isinstance(inst, dict):
        inst = None
    seen = (_ts_of(inst.get("lastSeen") or inst.get("firstSeen"))
            if inst else None)
    identified = bool(inst and seen
                      and now - seen <= ACTIVE_DAYS * 86400)
    ihash = _install_hash(install_id) if identified else None
    first_seen = _ts_of(inst.get("firstSeen")) if inst else None
    established = bool(first_seen is not None
                       and now - first_seen
                       >= ESTABLISHED_INSTALL_AGE_S)
    if identified:
        mine = [h for h in health
                if h.get("install") == ihash
                and (_ts_of(h.get("at")) or 0) >= now - 3600]
        exact = any(h.get("at") == row_at for h in mine)
        if exact or len(mine) >= REPORTS_PER_INSTALL_HOUR or any(
                h.get("outcome") == outcome
                and now - (_ts_of(h.get("at")) or 0)
                < REPORT_DEDUPE_S for h in mine):
            alert, claimed = None, False
            dirty = cleanup
            if outcome == "fail" and error != "auth":
                alert, stamps, claimed = _booking_alert_owed(
                    health, stamps, now)
                dirty = dirty or claimed
            return (exact, alert, False), health, stamps, dirty
    else:
        # Exact-row duplicate = our ambiguous-commit re-run
        # (row_at is fixed per request); a real second report has
        # a different timestamp.
        if any(h.get("anon") and h.get("at") == row_at
               and h.get("outcome") == outcome
               and h.get("error") == error for h in health):
            return (True, None, False), health, stamps, cleanup
        if (_ip_count("anon_report", ip, 3600, now)
                >= ANON_REPORTS_PER_IP_HOUR):
            return (False, None, False), health, stamps, cleanup
    stored_row = dict(row)
    if ihash:
        stored_row["install"] = ihash
        stored_row["est"] = established
    else:
        stored_row["anon"] = True
        fingerprint = _anon_ip_fingerprint(ip, now)
        if fingerprint:
            stored_row["ipf"] = fingerprint
    health.append(stored_row)
    health = _health_partition(health)
    alert = None
    if identified and outcome == "fail" and error != "auth":
        alert, stamps, _claimed = _booking_alert_owed(
            health, stamps, now)
    return (True, alert, not identified), health, stamps, True


def _booking_report_db(row, install_id, ip, now):
    """Partial booking report (item 33): project only
    bookingHealth + the reporter's install record + alert stamp
    under the row lock, then jsonb_set those two keys back — the
    installs/support blob no longer crosses Neon egress on every
    report (the ~109-student egress cliff in the audit). Returns
    (stored, alert, anon_stored), or None when the state row does
    not exist yet (caller falls through to the full transact,
    which creates it). A corrupt health section is DbUnavailable,
    never an empty-state fallback."""
    def work(cur):
        cur.execute(
            "SELECT data->'bookingHealth', "
            "data->'installs'->%s, "
            + _sql_stamp("lastAdminAlertAt") + ", "
            + _SQL_STATE_VERSION + ", data->>'_stateId', "
            + _sql_stamp("lastBookingNewAlertAt") + " "
            "FROM kv WHERE id=1 FOR UPDATE",
            (install_id if INSTALL_ID_RE.match(install_id) else "",))
        found = cur.fetchone()
        if found is None:
            if 3 in _state_row_ids(cur):
                raise DbUnavailable("state_row_missing")
            _check_state_identity({})
            return None
        (health, inst, last_alert_at, version, state_id,
         last_new_alert_at) = found
        stamp = _state_stamp_needed({"_stateId": state_id})
        if health is None:
            health = []
        if not isinstance(health, list):
            raise DbUnavailable("state_row_corrupt")
        result, health, stamps, dirty = _booking_report_apply(
            health, inst,
            {"est": _safe_float(last_alert_at),
             "new": _safe_float(last_new_alert_at)},
            row, install_id, ip, now)
        if stamp is not None:
            dirty = True  # adoption stamp rides this write (106)
        if dirty:
            cur.execute(
                "UPDATE kv SET data = jsonb_set("
                "jsonb_set(jsonb_set(jsonb_set(jsonb_set(data, "
                "'{bookingHealth}', %s::jsonb), "
                "'{lastAdminAlertAt}', "
                "to_jsonb(%s::double precision)), "
                "'{lastBookingNewAlertAt}', "
                "to_jsonb(%s::double precision)), "
                "'{_stateVersion}', to_jsonb("
                + _SQL_STATE_VERSION + " + 1)), "
                "'{_stateId}', to_jsonb(COALESCE("
                "data->>'_stateId', %s))) "
                "WHERE id=1 "
                "RETURNING " + _SQL_STATE_VERSION,
                (json.dumps(health, ensure_ascii=False),
                 _safe_float(stamps["est"]),
                 _safe_float(stamps["new"]), stamp or ""))
            updated = cur.fetchone()
            version = int(updated[0]) if updated else version + 1
        return result, version, dirty
    outcome = _db_retry(work)
    if outcome is None:
        return None
    result, version, dirty = outcome
    if dirty:
        # Whole-state snapshot is now behind; keep its version
        # floor so a stale read cannot regress the cache.
        with _cache_lock:
            if version > _cache["version"]:
                _cache.update(json=None, at=0.0, version=version)
    return result


# ---- persistent global admin-failure counter (element 18) ----
# Stored OUTSIDE the main state blob (kv row id=2 / sidecar file): a
# guessing flood must not force a rewrite of the whole installs blob
# per attempt (Neon egress), and the counter must survive Render
# sleep/restart and be atomic across deploy-overlap instances
# (SELECT ... FOR UPDATE on its own row; flock in file mode). The
# correct-password path never touches it, so a counter/DB failure can
# never lock the owner out.
def _admin_counter_default():
    return {"failures": [], "nextSlot": 0.0, "lastAlertAt": 0.0}


def _admin_counter_file():
    return DATA_FILE + ".admin-guard.json"


def _admin_counter_transact(mutator):
    """Atomic read-modify-write of the admin counter state.
    mutator(state) -> (result, dirty), same contract as transact()."""
    _require_storage()
    if _storage_mode() == "db":
        def work(cur):
            cur.execute(
                "INSERT INTO kv (id, data) VALUES (%s, '{}'::jsonb) "
                "ON CONFLICT (id) DO NOTHING", (2,))
            cur.execute("SELECT data FROM kv WHERE id=%s FOR UPDATE", (2,))
            row = cur.fetchone()
            state = row[0] if row and isinstance(row[0], dict) else {}
            for key, value in _admin_counter_default().items():
                state.setdefault(key, value)
            result, dirty = mutator(state)
            if dirty:
                cur.execute("UPDATE kv SET data=%s::jsonb WHERE id=%s",
                            (json.dumps(state, ensure_ascii=False), 2))
            return result
        return _db_retry(work)
    if not _lock.acquire(timeout=10):
        raise DbUnavailable("state_lock_timeout")
    try:
        return _admin_counter_file_transact(mutator)
    finally:
        _lock.release()


def _admin_counter_file_transact(mutator):
    with _file_lock():
        # Strict read (element 20): a corrupt counter file must not
        # silently reset the guessing evidence to zero.
        try:
            with open(_admin_counter_file(), encoding="utf-8") as fh:
                state = json.load(fh)
        except FileNotFoundError:
            state = {}
        except Exception as exc:
            raise DbUnavailable("admin_counter_unreadable") from exc
        if not isinstance(state, dict):
            raise DbUnavailable("admin_counter_corrupt")
        for key, value in _admin_counter_default().items():
            state.setdefault(key, value)
        result, dirty = mutator(state)
        if dirty:
            tmp = _admin_counter_file() + ".tmp"
            with open(tmp, "w", encoding="utf-8") as fh:
                json.dump(state, fh, ensure_ascii=False)
            os.replace(tmp, _admin_counter_file())
        return result


def _record_admin_failure(now=None):
    """Atomically record one wrong admin password globally and reserve
    its reply slot. Returns (failures_in_window, delay_s, alert_count):
    delay is the fixed ADMIN_FAIL_DELAY_S, with concurrent/distributed
    failures spaced one delay apart via the persistent nextSlot, capped
    at ADMIN_FAIL_MAX_WAIT_S so threads cannot pile up unboundedly.
    alert is (count, claim_ts) set once per cooldown when the window
    count crosses
    ADMIN_GLOBAL_FAIL_ALERT. A counter-store failure still returns the
    fixed delay: guessing stays slowed, and the correct password (which
    never reaches here) stays unblockable."""
    now = time.time() if now is None else now

    def mutate(state):
        cut = now - ADMIN_FAILURE_WINDOW_S
        failures = [t for t in state.get("failures", [])
                    if isinstance(t, (int, float))
                    and not isinstance(t, bool)
                    and math.isfinite(t) and t >= cut]
        failures.append(now)
        state["failures"] = failures[-1000:]
        delay = max(0.0, ADMIN_FAIL_DELAY_S)
        next_slot = _safe_float(state.get("nextSlot"))
        reply_at = max(now + delay, next_slot
                       + (delay if next_slot > now else 0.0))
        # Item 63: nextSlot persists across deploys (never reset),
        # but its horizon is capped at the max wait — a flood must
        # not push it hours ahead so every later failure waits the
        # cap for hours. Spacing up to the cap is preserved.
        reply_at = min(reply_at,
                       now + max(delay, ADMIN_FAIL_MAX_WAIT_S))
        state["nextSlot"] = reply_at
        wait = min(max(0.0, ADMIN_FAIL_MAX_WAIT_S), reply_at - now)
        alert = None
        if (len(failures) >= ADMIN_GLOBAL_FAIL_ALERT
                and now - _safe_float(state.get("lastAlertAt"))
                >= ADMIN_FAIL_ALERT_COOLDOWN_S):
            state["lastAlertAt"] = now
            alert = (len(failures), now)
        return (len(failures), wait, alert), True

    try:
        return _admin_counter_transact(mutate)
    except Exception as exc:
        print("admin counter unavailable:", type(exc).__name__,
              file=sys.stderr, flush=True)
        return 0, max(0.0, ADMIN_FAIL_DELAY_S), None


def _admin_failure_count(now=None):
    """Failures inside the window, from the persistent counter."""
    now = time.time() if now is None else now
    cut = now - ADMIN_FAILURE_WINDOW_S
    try:
        return _admin_counter_transact(
            lambda state: (sum(1 for t in state.get("failures", [])
                               if isinstance(t, (int, float))
                               and not isinstance(t, bool)
                               and math.isfinite(t) and t >= cut),
                           False))
    except Exception:
        return 0


def db_probe():
    """Real-connectivity check for the ADMIN health view only
    (element 20): public /health answers from process state and
    leaks nothing, and nothing probes Neon on a timer any more —
    _db_status is maintained by actual DB operations, so an idle
    server lets Neon suspend instead of waking it every 45 s."""
    mode = _storage_mode()
    if mode == "unconfigured":
        _db_status.update(ok=False, at=time.time(),
                          error="storage_unconfigured")
        return False
    if mode == "file":
        globals()["_db_ever_ok"] = True
        _db_status.update(ok=True, at=time.time(), error=None)
        return True
    try:
        with _connect(DB_CONNECT_TIMEOUT_S) as conn, \
                conn.cursor() as cur:
            # Item 106: probe the kv table itself (SELECT 1 proved
            # only that SOME database answered) and the identity
            # stamp, so a wrong/empty database never reads green.
            cur.execute(
                "SELECT data->>'_stateId' FROM kv WHERE id=1")
            row = cur.fetchone()
            if row is None:
                if 3 in _state_row_ids(cur):
                    raise DbUnavailable("state_row_missing")
                _check_state_identity({})
            else:
                _check_state_identity({"_stateId": row[0]})
        globals()["_db_ever_ok"] = True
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
_fcm_token_lock = threading.Lock()


def fcm_access_token(sa):
    if _fcm_token["value"] and time.time() < _fcm_token["exp"] - 60:
        return _fcm_token["value"]
    with _fcm_token_lock:
        # Double-checked: concurrent pushes share one token fetch
        # instead of stampeding the OAuth endpoint (element 20).
        if _fcm_token["value"] and time.time() < _fcm_token["exp"] - 60:
            return _fcm_token["value"]
        return _fcm_access_token_locked(sa)


def _fcm_access_token_locked(sa):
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
    with urllib.request.urlopen(req, timeout=FCM_TIMEOUT_S) as resp:
        tok = json.loads(resp.read())
    _fcm_token["value"] = tok["access_token"]
    _fcm_token["exp"] = time.time() + int(tok.get("expires_in", 3600))
    return _fcm_token["value"]


def parse_send_at(value):
    """Accept epoch ms/s or ISO string; return aware datetime or None."""
    if value is None or value == "" or isinstance(value, bool):
        return None
    try:
        if isinstance(value, (int, float)) or (
                isinstance(value, str)
                and value.strip().isascii()
                and value.strip().isdigit()
                and len(value.strip()) <= 18):
            ts = float(value)
            if not math.isfinite(ts):
                return None
            if ts > 1e11:
                ts /= 1000.0
            return datetime.fromtimestamp(ts, timezone.utc)
        dt = datetime.fromisoformat(str(value).replace("Z", "+00:00"))
        return dt if dt.tzinfo else dt.replace(tzinfo=timezone.utc)
    except Exception:
        return None


# ---- abuse guard state (in-memory; resets on Render sleep/restart) ----
# Per-IP windows are in-memory (accepted: ceilings are residence-sized
# and only stop machine-speed minting from one address). What must NOT
# reset is persistent: the global new-install alert is computed from
# stored firstSeen timestamps + a stored cooldown claim, and admin
# failures live in the persistent counter above (element 18).
_guard_lock = threading.Lock()
_ip_hits = {}        # (bucket, ip) -> deque[timestamps]
_ping_buckets = {}   # installId -> [tokens, updated_at]
_admin_failures = {}  # ip -> deque[timestamps] (logging only, no lockout)
# Item 101: requests with NO admin credential at all are probes, not
# password guesses: counted here in memory only (no DB write, no
# alert push), never in the persistent guessing counter.
_admin_probes = {}    # ip -> deque[timestamps]
_bridge_fail_slot = [0.0]  # next bridge-auth failure reply time (item 39)
# Item 63: bridge failures counted separately from admin
# failures — neither counter ever touches the other, so a
# bridge-secret flood cannot inflate the admin alert (or
# vice versa) and lane overflow touches neither.
_bridge_failures = deque()


def _reset_guard_state(clear_persistent=True):
    """Test hook: clear in-memory guard counters (and, in file mode,
    the persistent admin counter; clear_persistent=False simulates a
    restart, where the persistent counter must survive)."""
    with _guard_lock:
        _ip_hits.clear()
        _ping_buckets.clear()
        _admin_failures.clear()
        _admin_probes.clear()
        _bridge_fail_slot[0] = 0.0
        _bridge_failures.clear()
    _lane_reset()
    with _cache_lock:
        _cache.update(json=None, at=0.0, version=-1)
        _section_cache.clear()
        _install_cache.clear()
    if clear_persistent and _storage_mode() == "file":
        def clear(state):
            state.update(_admin_counter_default())
            return None, True
        try:
            _admin_counter_transact(clear)
        except Exception:
            pass


def _ip_count_locked(bucket, ip, window, now):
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


def _ip_count(bucket, ip, window, now=None):
    now = time.time() if now is None else now
    with _guard_lock:
        return _ip_count_locked(bucket, ip, window, now)


def _ip_record(bucket, ip, now=None):
    now = time.time() if now is None else now
    with _guard_lock:
        _ip_hits.setdefault((bucket, ip), deque()).append(now)


def _ip_allow(bucket, ip, limit, window):
    """Sliding-window check-and-record for one IP bucket, atomic under
    one lock hold (element 18): the old count-then-record released the
    lock between check and record, so concurrent requests could all
    pass the same limit check before any of them recorded."""
    now = time.time()
    with _guard_lock:
        if _ip_count_locked(bucket, ip, window, now) >= limit:
            return False
        _ip_hits.setdefault((bucket, ip), deque()).append(now)
        return True


def _ping_tokens_available(install_id, now=None):
    """Peek without consuming (element 20): the token is consumed
    only after the ping write commits, so a retried mutator can
    never burn two tokens for one ping."""
    now = time.time() if now is None else now
    with _guard_lock:
        tok, upd = _ping_buckets.get(
            install_id, (float(KNOWN_PING_BURST), now))
        return min(float(KNOWN_PING_BURST),
                   tok + (now - upd) / max(1, KNOWN_PING_REFILL_S))


def _take_ping_token(install_id):
    now = time.time()
    with _guard_lock:
        tok, upd = _ping_buckets.get(
            install_id, (float(KNOWN_PING_BURST), now))
        tok = min(float(KNOWN_PING_BURST),
                  tok + (now - upd) / max(1, KNOWN_PING_REFILL_S))
        if tok < 1:
            _ping_buckets[install_id] = [tok, now]
            return False
        _ping_buckets[install_id] = [tok - 1, now]
        return True


def _forget_installs(install_ids):
    """Post-commit cleanup for pruned/evicted/deleted installs:
    called by handlers only after transact() returns, never from
    inside a mutator (element 20 purity)."""
    if not install_ids:
        return
    with _guard_lock:
        for iid in install_ids:
            _ping_buckets.pop(iid, None)
    for iid in install_ids:
        _install_cache_drop(iid)


def _ts_of(value):
    dt = parse_send_at(value)
    return dt.timestamp() if dt else None


def _prune_expired(data, now=None):
    """Drop every install unseen for EXPIRY_DAYS (element 20: this
    now runs in daily maintenance, not only when the 20000 cap is
    reached, so dead records no longer live forever). Pure: returns
    the removed ids; the caller forgets their guard buckets only
    after the write commits. Callers pass allow_shrink=True to
    transact() — pruning an all-expired state to zero is legitimate
    and must not trip the catastrophic-shrink guard."""
    now = time.time() if now is None else now
    cut = now - EXPIRY_DAYS * 86400
    installs = data["installs"]
    removed = []
    for iid, inst in list(installs.items()):
        if not isinstance(inst, dict):
            removed.append(iid)
            continue
        seen = _ts_of(inst.get("lastSeen") or inst.get("firstSeen"))
        if seen is None or seen < cut:
            removed.append(iid)
    for iid in removed:
        del installs[iid]
    return removed


def _make_room_for_install(data, now=None):
    """Free a slot for a new install at the cap (element 18): expired
    records first, then least-recently-seen, however active the rest
    look. The old cap refused the newcomer once 20000 records existed,
    so fake installs kept alive by pinging poisoned registration for
    everyone; eviction means a newcomer always lands and the stalest
    record (fake or dormant) churns out instead. Pure (element 20):
    returns the evicted ids for post-commit forgetting."""
    now = time.time() if now is None else now
    cap = max(2, MAX_INSTALLS)
    installs = data["installs"]
    if len(installs) < cap:
        return []
    removed = _prune_expired(data, now)
    while len(installs) >= cap:
        oldest = min(
            installs.items(),
            key=lambda kv: ((_ts_of(kv[1].get("lastSeen")
                                    or kv[1].get("firstSeen"))
                             if isinstance(kv[1], dict) else None) or 0,
                            kv[0]))[0]
        del installs[oldest]
        removed.append(oldest)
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
    """Clamped int from hostile input (item 62 V3): 1e999 parses
    to inf and int(inf) raised OverflowError (uncaught -> 500 on
    unauthenticated paths); NaN, bool, "²" and thousand-digit
    strings are likewise just lo, never an exception."""
    if isinstance(value, bool) or value is None:
        return lo
    if isinstance(value, float):
        if not math.isfinite(value):
            return lo
        return max(lo, min(hi, int(value)))
    if isinstance(value, str) and len(value.strip()) > 18:
        return lo
    try:
        return max(lo, min(hi, int(value or 0)))
    except (TypeError, ValueError, OverflowError):
        return lo


def _strip_surrogates(text):
    """Drop lone UTF-16 surrogates (item 42): they cannot be encoded
    as UTF-8, so one stored value used to 500 every later reply that
    carried it. Valid text is untouched."""
    return re.sub(r"[\ud800-\udfff]", "", text)


def _clean_support_text(value):
    """Support message body: text only, control chars dropped (newlines
    kept), stripped. Returns "" for non-text/empty; caller enforces the
    length cap so an over-long message is rejected, never truncated."""
    if not isinstance(value, str):
        return ""
    text = _strip_surrogates(value)
    text = text.replace("\r\n", "\n").replace("\r", "\n")
    text = re.sub(r"[\x00-\x08\x0b\x0c\x0e-\x1f\x7f]", "", text)
    return text.strip()


def _clean_support_line(value, cap):
    """One-line identity field (name / version): whitespace collapsed,
    control chars dropped, capped. "" when absent — the caller then omits
    the field entirely, so anonymous really stores no identity keys."""
    if not isinstance(value, str):
        return ""
    return re.sub(r"\s+", " ",
                  re.sub(r"[\x00-\x1f\x7f]", " ",
                         _strip_surrogates(value))).strip()[:cap]


def _support_unread(data, app=None):
    """Unread support count; app=None counts both apps (the global
    alert/cooldown view), an app id counts only that app's inbox."""
    return sum(1 for m in data["supportMessages"]
               if not m.get("read")
               and (app is None
                    or _support_record_app(m) == app))


def _thread_hash(secret):
    """Stored form of a conversation secret (element 13): SHA-256 hex.
    The secret itself never reaches storage or the admin inbox, so a
    state dump or an admin screenshot cannot be used to read replies,
    and the hash cannot be reversed into the secret."""
    return hashlib.sha256(secret.encode()).hexdigest()


def _support_replies(msg):
    replies = msg.get("replies")
    return replies if isinstance(replies, list) else []


def _support_admin_view(msg):
    """Admin inbox shape: everything except the thread hash, plus
    canReply (a pre-element-13 message has no return channel) and the
    identity verdict (element 15): POST /support is unauthenticated
    and name/matricule are free text anyone can type, so an attached
    identity is ALWAYS unverified — the admin UI must label it
    «هوية غير موثقة» and never present it as the real student."""
    view = {k: v for k, v in msg.items() if k != "threadHash"}
    # 2.8.14 hidden identity: anonymous-display messages keep
    # their identity at the server; the inbox payload withholds
    # the fields themselves (only identityStored says one exists)
    # until the admin reveals via /admin/support/reveal.
    stored_identity = bool(msg.get("name") or msg.get("matricule")
                           or msg.get("wilaya")
                           or msg.get("residence"))
    view["anonymous"] = msg.get("anonymous") is True
    view["identityStored"] = stored_identity
    if view["anonymous"]:
        for k in ("name", "matricule", "wilaya", "residence"):
            view.pop(k, None)
    # Always explicit in the admin view; the badge comes from the
    # bridge source, never a stored direct-path claim (item 103).
    view["app"] = _support_record_app(msg)
    view["replies"] = _support_replies(msg)
    view["canReply"] = bool(msg.get("threadHash"))
    view["identityVerified"] = False
    view["identityUnverified"] = bool(msg.get("name")
                                      or msg.get("matricule")
                                      or msg.get("wilaya")
                                      or msg.get("residence"))
    return view


def _support_student_view(msg):
    """What the secret holder reads back: own text + the reply thread.
    No identity fields (the student knows who they are), no hash."""
    return {"id": msg.get("id"), "text": msg.get("text", ""),
            "at": msg.get("at", ""),
            "lastAt": msg.get("lastAt") or msg.get("at", ""),
            "replies": [{"id": r.get("id"), "from": r.get("from", ""),
                         "text": r.get("text", ""), "at": r.get("at", "")}
                        for r in _support_replies(msg)
                        if isinstance(r, dict)]}


def _support_replies_page(conversations, budget, offset=0):
    """Byte-budgeted page of student conversations (item 33),
    newest activity first. Returns (page, has_more, next_offset).
    A single oversized thread keeps its newest replies and says
    how many older ones were trimmed (truncatedReplies) instead
    of being cut mid-JSON by the client."""
    ordered = sorted(
        conversations,
        key=lambda c: str(c.get("lastAt") or c.get("at") or ""),
        reverse=True)
    page = []
    size = 0
    index = offset
    while index < len(ordered):
        conv = ordered[index]
        encoded = len(json.dumps(
            conv, ensure_ascii=False).encode("utf-8"))
        if page and size + encoded > budget:
            break
        if not page and encoded > budget:
            conv = dict(conv)
            replies = list(conv.get("replies") or [])
            trimmed = 0
            while replies and len(json.dumps(
                    conv, ensure_ascii=False).encode(
                        "utf-8")) > budget:
                replies.pop(0)  # oldest first; newest survive
                trimmed += 1
                conv["replies"] = replies
            if trimmed:
                conv["truncatedReplies"] = trimmed
            encoded = len(json.dumps(
                conv, ensure_ascii=False).encode("utf-8"))
        page.append(conv)
        size += encoded
        index += 1
    return page, index < len(ordered), index


def _claim_support_alert(data, now):
    """Claim the admin-alert push slot under the state lock (cooldown),
    returning the unread count to announce or None."""
    if now - _safe_float(data.get("lastSupportAlertAt")) \
            >= SUPPORT_ALERT_COOLDOWN_S:
        data["lastSupportAlertAt"] = now
        return _support_unread(data)
    return None


def _release_alert_claim(field, claim):
    """Give back a claimed alert slot after FCM finally failed
    (elements 15+20): the cooldown must not swallow the only
    alert. Only our own claim is released — a newer claim (a
    later event already re-alerted) stays spent."""
    def mutate(data):
        if _safe_float(data.get(field)) == claim:
            data[field] = 0
            return True, True
        return False, False
    try:
        return transact(mutate)
    except DbUnavailable:
        return False


def _release_support_alert(claim):
    return _release_alert_claim("lastSupportAlertAt", claim)


def _release_admin_alert_claim(claim):
    def mutate(state):
        if _safe_float(state.get("lastAlertAt")) == claim:
            state["lastAlertAt"] = 0
            return True, True
        return False, False
    try:
        return _admin_counter_transact(mutate)
    except Exception:
        return False


def _push_alert(title, body, field, claim, typ="admin_alert",
                attempt=0, release=None):
    """Admin alert push with bounded retry + claim release
    (element 20, generalising element 15's support alert): the
    cooldown is stamped at claim time so two instances cannot both
    push, but if FCM never accepts, the claim is released so the
    next event re-alerts instead of the alert being lost for the
    whole cooldown."""
    sent, detail = send_fcm(title, body, None, ADMIN_TOPIC, typ)
    if sent:
        return True
    print("alert FCM failed (%s) field=%s attempt %d"
          % (detail, field, attempt), file=sys.stderr, flush=True)
    if attempt < ALERT_RETRIES:
        timer = threading.Timer(
            ALERT_RETRY_S,
            lambda: _push_alert(title, body, field, claim, typ,
                                attempt + 1, release))
        timer.daemon = True
        timer.start()
    elif release is not None:
        release()
    else:
        _release_alert_claim(field, claim)
    return False


def _push_alert_async(title, body, field, claim, typ="admin_alert",
                      release=None):
    """Fire-and-forget on a daemon thread: FCM latency (token +
    send, each bounded by FCM_TIMEOUT_S) never holds an HTTP
    handler thread or delays a reply (element 20)."""
    threading.Thread(target=_push_alert,
                     args=(title, body, field, claim, typ, 0, release),
                     daemon=True).start()


def _support_alert_push(unread, claim, attempt=0):
    """Push the admin support alert AFTER the student already got
    their HTTP reply (element 15). On FCM failure retry a bounded
    number of times, then release the claim so the next incoming
    message re-alerts; never let the cooldown eat the alert."""
    sent, detail = send_fcm(
        "رسالة دعم جديدة",
        "رسائل دعم غير مقروءة: %d. افتح قسم المسؤول لقراءتها." % unread,
        None, ADMIN_TOPIC, "support")
    if sent:
        return True
    print("support alert FCM failed (%s), attempt %d" % (detail, attempt),
          file=sys.stderr, flush=True)
    if attempt < SUPPORT_ALERT_RETRIES:
        timer = threading.Timer(
            SUPPORT_ALERT_RETRY_S,
            lambda: _support_alert_retry(claim, attempt + 1))
        timer.daemon = True
        timer.start()
    else:
        _release_support_alert(claim)
    return False


def _support_alert_push_async(unread, claim):
    threading.Thread(target=_support_alert_push, args=(unread, claim),
                     daemon=True).start()


def _support_alert_retry(claim, attempt):
    """Retry only if the claim is still ours and messages are still
    unread (the admin may have read them meanwhile); refresh the
    unread count so the push never announces a stale number."""
    def check(data):
        if _safe_float(data.get("lastSupportAlertAt")) != claim:
            return None, False
        unread = _support_unread(data)
        if unread == 0:
            data["lastSupportAlertAt"] = 0
            return 0, True
        return unread, False
    try:
        unread = transact(check)
    except DbUnavailable:
        unread = None
    if unread:
        _support_alert_push(unread, claim, attempt)
    elif unread is None and attempt <= SUPPORT_ALERT_RETRIES:
        timer = threading.Timer(
            SUPPORT_ALERT_RETRY_S,
            lambda: _support_alert_retry(claim, attempt + 1))
        timer.daemon = True
        timer.start()


def _support_bulk(data, action, ids, scope, app=DEFAULT_APP,
                  app_explicit=False):
    """transact() mutator: bulk mark-read/unread/delete (element 15)
    so a flood is cleared in one action instead of message by
    message while the 500-unread cap keeps real students out.
    Exactly one selector: an explicit id list, or a scope of
    all/read/unread. Returns ((affected, unread), dirty).

    App scoping: a scope selector only ever touches `app`'s inbox
    (default the original app, so its «delete all» can never wipe
    wajabati messages, and wajabati sends app="wajabati" to clear
    only its own). An explicit id list is already unambiguous, so
    it is app-filtered only when the caller explicitly sent app.
    The returned unread count is for `app`. Also returns the
    bridged root ids touched (items 39/44) so the caller can
    propagate delete/read to the peer after commit; deletes are
    tombstoned here so a late snapshot cannot resurrect them."""
    def selected(m):
        if ids is not None:
            if str(m.get("id")) not in ids:
                return False
            return (not app_explicit
                    or _support_record_app(m) == app)
        if _support_record_app(m) != app:
            return False
        if scope == "read":
            return bool(m.get("read"))
        if scope == "unread":
            return not m.get("read")
        return True  # scope == "all"
    def bridge_root(m):
        if m.get("bridgeRootId"):
            return str(m["bridgeRootId"])
        if BRIDGE_FORWARD_SUPPORT:
            return str(m.get("id"))
        return None
    if action == "delete":
        roots = [bridge_root(m) for m in data["supportMessages"]
                 if selected(m)]
        roots = [r for r in roots if r]
        before = len(data["supportMessages"])
        data["supportMessages"] = [
            m for m in data["supportMessages"] if not selected(m)]
        affected = before - len(data["supportMessages"])
        changed = affected > 0
        for root in roots:
            changed = _bridge_tombstone_add(
                data, root) or changed
        return (affected, _support_unread(data, app), roots), changed
    want = action == "read"
    affected = 0
    roots = []
    for m in data["supportMessages"]:
        if selected(m) and bool(m.get("read")) != want:
            m["read"] = want
            affected += 1
            root = bridge_root(m)
            if root:
                roots.append(root)
    return (affected, _support_unread(data, app), roots), affected > 0


def _support_duplicate_alert(data, now):
    """Alert owed on a duplicate (element 20): if the first attempt
    committed message+claim but the connection died before we
    learned of it, the re-run sees a duplicate whose claim stamp is
    exactly our claim time — the push is still owed and must not be
    swallowed. A later genuine client retry re-alerts only if the
    cooldown has elapsed and messages are still unread.
    Returns (alert_unread_or_None, dirty)."""
    unread = _support_unread(data)
    if unread == 0:
        return None, False
    if _safe_float(data.get("lastSupportAlertAt")) == now:
        return unread, False
    alert = _claim_support_alert(data, now)
    return alert, alert is not None


def _support_add(data, item, now):
    """transact() mutator: store one support message (element 10) or a
    student follow-up in an existing conversation (element 13).

    Returns ((status, alert_unread, root_id), dirty); status is
    "stored" (new conversation), "followup" (appended to the thread
    whose hash item carries — identity fields on a follow-up are
    ignored by the caller, so an anonymous thread stays anonymous),
    "duplicate" (same client id already stored — an ambiguous-commit
    retry re-running this mutator, or a client retry, must not double
    the message; an alert still owed from an ambiguous commit is
    returned so it is pushed once), "rate" (global hourly cap, new
    conversations only; follow-ups are bounded by the per-IP limit and
    the per-thread reply cap), "thread_full" or "inbox_full". Room is
    made by dropping the oldest READ messages first; an inbox full of
    unread messages rejects loudly instead of silently evicting a
    message the admin never saw. The FCM alert is claimed here
    (lastSupportAlertAt) under the state lock so two instances cannot
    both push, and is rate-limited by the cooldown so a flood cannot
    spam the admin's phone; the push itself happens after commit,
    outside transact()."""
    messages = data["supportMessages"]
    thread_hash = item.get("threadHash")
    if thread_hash:
        for msg in messages:
            if msg.get("threadHash") != thread_hash:
                continue
            replies = _support_replies(msg)
            if str(msg.get("id")) == str(item["id"]) or any(
                    str(r.get("id")) == str(item["id"]) for r in replies
                    if isinstance(r, dict)):
                alert, dirty = _support_duplicate_alert(data, now)
                return ("duplicate", alert, msg.get("id")), dirty
            if msg.get("blocked"):
                # 2.8.13 abuse handling: admin stopped this
                # conversation; follow-ups are refused loudly
                # (403 conversation_blocked), never stored. A
                # duplicate retry of an already-stored follow-up
                # was answered above, before this check.
                return ("blocked", None, msg.get("id")), False
            # Item 103 rider: reply caps are per side — a student
            # filling their side must not lock the admin out of
            # answering (and vice versa in _support_admin_reply).
            if sum(1 for r in replies if isinstance(r, dict)
                   and r.get("from") == "student") \
                    >= SUPPORT_MAX_REPLIES:
                return ("thread_full", None, msg.get("id")), False
            if _clean_app(msg.get("app")) is None:
                # Thread opened before app tagging: stamp this
                # server's own app (item 103), never a body claim.
                # An already-tagged thread never flips app.
                msg["app"] = OWN_APP
            # 2.8.14: a follow-up carries account identity too.
            # Adopt/refresh the stored identity; a thread that
            # had none (opened truly anonymous by an old client)
            # or was anonymous-display stays hidden until a
            # gated reveal — the follow-up field states this.
            had_identity = bool(msg.get("name")
                                or msg.get("matricule")
                                or msg.get("wilaya")
                                or msg.get("residence"))
            # An identified-display root keeps its original
            # identity: a follow-up cannot rewrite who the
            # admin already sees.
            if not had_identity or msg.get("anonymous") is True:
                for k in ("name", "matricule", "wilaya",
                          "residence"):
                    if item.get(k):
                        msg[k] = item[k]
            if not had_identity and (item.get("name")
                                     or item.get("matricule")):
                msg["anonymous"] = True
            replies.append({"id": item["id"], "from": "student",
                            "text": item["text"], "at": item["at"]})
            msg["replies"] = replies
            msg["read"] = False
            msg["lastAt"] = item["at"]
            return ("followup", _claim_support_alert(data, now),
                    msg.get("id")), True
    if any(str(m.get("id")) == str(item["id"]) for m in messages):
        alert, dirty = _support_duplicate_alert(data, now)
        return ("duplicate", alert, item["id"]), dirty
    # Cleanup first, and persist it even when the send is then
    # rejected (element 20): evicting read messages to make room
    # must not be thrown away by a later rate/inbox refusal.
    dirty = False
    while len(messages) >= SUPPORT_MAX_STORED:
        oldest_read = next((i for i, m in enumerate(messages)
                            if m.get("read")), None)
        if oldest_read is None:
            return ("inbox_full", None, item["id"]), dirty
        del messages[oldest_read]
        dirty = True
    recent = sum(1 for m in messages
                 if (_ts_of(m.get("at")) or 0) >= now - 3600)
    if recent >= SUPPORT_GLOBAL_PER_HOUR:
        return ("rate", None, item["id"]), dirty
    item.setdefault("replies", [])
    item["app"] = OWN_APP  # item 103: server-stamped, see route
    item["lastAt"] = item["at"]
    messages.append(item)
    return ("stored", _claim_support_alert(data, now), item["id"]), True


def _support_admin_reply(data, target_id, reply):
    """transact() mutator: append the developer's reply to one
    conversation (element 13). Returns ((status, thread_hash), dirty);
    status "ok", "duplicate" (same reply id — admin double-tap or an
    ambiguous-commit retry), "not_found", "no_channel" (message from
    before element 13: no secret was ever issued, so there is nobody
    to reply to) or "thread_full". The thread hash is returned only
    so the caller can push the generic FCM wake-up to its topic after
    commit; it is never sent to any client."""
    for msg in data["supportMessages"]:
        if str(msg.get("id")) != str(target_id):
            continue
        if not msg.get("threadHash"):
            return ("no_channel", None), False
        replies = _support_replies(msg)
        if any(str(r.get("id")) == str(reply["id"]) for r in replies
               if isinstance(r, dict)):
            return ("duplicate", msg["threadHash"]), False
        if sum(1 for r in replies if isinstance(r, dict)
               and r.get("from") == "admin") >= SUPPORT_MAX_REPLIES:
            return ("thread_full", None), False
        replies.append(reply)
        msg["replies"] = replies
        msg["read"] = True
        msg["lastAt"] = reply["at"]
        return ("ok", msg["threadHash"]), True
    return ("not_found", None), False


def _support_set_blocked(data, target_id, blocked):
    """transact() mutator (2.8.13): stop / un-stop one support
    conversation. Returns (status, dirty); status "ok" or
    "not_found". Only the flag flips — text, identity and replies
    stay for the admin record, and the admin can still reply or
    delete. Blocking is per-conversation (thread secret), never
    per-matricule: attached identity is unverified free text, so
    blocking by it could silence the impersonated student."""
    for msg in data["supportMessages"]:
        if str(msg.get("id")) != str(target_id):
            continue
        if bool(msg.get("blocked")) == bool(blocked):
            return "ok", False
        if blocked:
            msg["blocked"] = True
        else:
            msg.pop("blocked", None)
        return "ok", True
    return "not_found", False


def _support_reveal_identity(data, target_id, at_iso):
    """transact() mutator (2.8.14): reveal one hidden identity to
    the admin. Returns ((status, identity), dirty); status "ok"
    or "not_found". Every reveal is audit-logged (message id +
    time, never the identity) in supportRevealLog, capped at
    500 entries. Identity stays labelled unverified client-side:
    it is free text from an unauthenticated POST."""
    for msg in data["supportMessages"]:
        if str(msg.get("id")) != str(target_id):
            continue
        identity = {k: msg[k] for k in
                    ("name", "matricule", "wilaya", "residence")
                    if msg.get(k)}
        log = data.setdefault("supportRevealLog", [])
        if not isinstance(log, list):
            log = data["supportRevealLog"] = []
        log.append({"id": str(target_id), "at": at_iso})
        del log[:-500]
        return ("ok", identity), True
    return ("not_found", {}), False


# ---- bridge helpers (see BRIDGE_* env above) ----
# Items 39/44 hardening: the receive side applies the SAME limits
# and cleaning as direct support (a snapshot used to be stored
# verbatim: 600 messages over the 500 cap, 60k-char text, arbitrary
# threadHash redirecting the reply channel/FCM topic), deletions
# propagate both ways with tombstones so a late retry cannot
# resurrect a deleted conversation, stale snapshots never regress
# a mirror, auth failures are throttled, and receive endpoints are
# gated by the configured direction flags.

_THREAD_HASH_RE = re.compile(r"^[0-9a-f]{64}$")
_BRIDGE_ID_RE = re.compile(r"^[A-Za-z0-9_-]{1,64}$")


def _bridge_enabled():
    return bool(BRIDGE_SECRET and BRIDGE_PEER_URL
                and (BRIDGE_PEER_URL.startswith("https://")
                     or (os.environ.get("BRIDGE_ALLOW_HTTP") == "1"
                         and BRIDGE_PEER_URL.startswith(
                             "http://127.0.0.1"))))


def _bridge_secret_ok(given):
    """Constant-time secret check that never 500s (item 39): header
    bytes arrive latin-1-decoded, so re-encoding recovers the exact
    bytes sent; compare_digest on non-ASCII str used to raise
    TypeError and surface as a 500 instead of a generic 401."""
    if not BRIDGE_SECRET or not isinstance(given, str):
        return False
    try:
        given_b = given.encode("latin-1")
    except UnicodeEncodeError:
        given_b = given.encode("utf-8", "ignore")
    return hmac.compare_digest(
        given_b, BRIDGE_SECRET.encode("utf-8"))


def _bridge_auth_failure_delay(now=None):
    """Reserve a globally-spaced reply slot for a wrong bridge
    secret (item 39), mirroring admin auth: concurrent/distributed
    guessing cannot exceed ~1 reply per delay interval. The correct
    secret is checked before this and is never delayed."""
    now = time.time() if now is None else now
    delay = max(0.0, BRIDGE_FAIL_DELAY_S)
    if not delay:
        return 0.0
    with _guard_lock:
        nxt = _safe_float(_bridge_fail_slot[0])
        reply_at = max(now + delay,
                       nxt + (delay if nxt > now else 0.0))
        reply_at = min(reply_at, now + max(delay, 5.0))
        _bridge_fail_slot[0] = reply_at
    return min(5.0, max(0.0, reply_at - now))


def _bridge_receive_allowed(path):
    """Direction gating (item 39): the wajabati side
    (BRIDGE_FORWARD_SUPPORT) receives replies/read/announcements;
    the original side (merge inbox / forward announcements)
    receives support snapshots. Deletes flow both ways. With no
    direction flags configured at all, auth alone gates (back-
    compat for a peer configured before direction flags); with
    both sides configured (local test rigs) everything is allowed."""
    support_side = bool(BRIDGE_FORWARD_SUPPORT)
    inbox_side = bool(BRIDGE_MERGE_INBOX
                      or BRIDGE_FORWARD_ANNOUNCEMENTS)
    if support_side == inbox_side:
        return True
    if path == "/bridge/support":
        return inbox_side
    if path in ("/bridge/support-reply", "/bridge/announcement",
                "/bridge/announcement-delete"):
        return support_side
    # support-read / support-delete sync both ways (admin may act
    # on either side); unknown paths fall through to 404.
    return True


def _bridge_post_once(path, payload):
    """One delivery attempt. Returns "ok" (2xx), "permanent"
    (4xx that retrying the same bytes cannot heal) or "retry"."""
    if not _bridge_enabled():
        return "retry"
    body = json.dumps(payload, ensure_ascii=False).encode("utf-8")
    try:
        req = urllib.request.Request(
            BRIDGE_PEER_URL + path, data=body, method="POST")
        req.add_header("Content-Type", "application/json")
        req.add_header("X-Bridge-Secret", BRIDGE_SECRET)
        with urllib.request.urlopen(req, timeout=60) as resp:
            if 200 <= resp.status < 300:
                return "ok"
            return "retry"
    except urllib.error.HTTPError as exc:
        print("bridge %s failed: HTTP %d" % (path, exc.code),
              file=sys.stderr, flush=True)
        if exc.code in (400, 401, 403, 404, 410, 413):
            return "permanent"
        return "retry"
    except Exception as exc:
        print("bridge %s failed: %s" % (path, type(exc).__name__),
              file=sys.stderr, flush=True)
        return "retry"


def _bridge_post(path, payload):
    """POST to the peer with the legacy in-thread retries (kept for
    direct callers/tests). Production forwarding goes through the
    durable outbox below (item 75), not this fire-and-forget path:
    0/5/20/60 s of retries then silent loss, with the sender already
    answered 200, is how replies/announcements/deletes diverged."""
    if not _bridge_enabled():
        return False
    for delay in (0, 5, 20, 60):
        if delay:
            time.sleep(delay)
        result = _bridge_post_once(path, payload)
        if result == "ok":
            return True
        if result == "permanent":
            return False
    return False


# ---- durable bridge outbox (item 75) -------------------------------
# Every forwarded event is persisted in state (bridgeOutbox) BEFORE
# any delivery attempt, deduped by a deterministic id, and drained
# by ONE sequential worker with exponential backoff for up to
# BRIDGE_OUTBOX_MAX_AGE_S. A peer outage / Render sleep / deploy no
# longer loses events after ~85 s, and a 500-thread bulk delete
# enqueues in one transaction and drains sequentially instead of
# spawning 500 threads against the peer's 2-per-IP lane. Receivers
# are idempotent (reply ids, announcement bridgeId, tombstones,
# stale-snapshot guard), so redelivery after an ambiguous failure
# is safe.
BRIDGE_OUTBOX_MAX = _env_int("BRIDGE_OUTBOX_MAX", 1000, 10, 100000)
BRIDGE_OUTBOX_MAX_AGE_S = _env_int(
    "BRIDGE_OUTBOX_MAX_AGE_S", 7 * 86400, 3600, 2592000)
_bridge_drain_lock = threading.Lock()


def _bridge_outbox_id(path, payload):
    canonical = json.dumps(payload, ensure_ascii=False, sort_keys=True,
                           separators=(",", ":"))
    return hashlib.sha256(
        (path + "\n" + canonical).encode("utf-8")).hexdigest()[:32]


def _bridge_enqueue_many(events, now=None):
    """Persist (path, payload) events in ONE transaction. Returns
    the number newly enqueued (dedupe by deterministic id)."""
    if not events or not _bridge_enabled():
        return 0
    now = time.time() if now is None else now
    prepared = [(_bridge_outbox_id(path, payload), path, payload)
                for path, payload in events]

    def mutate(data):
        outbox = data.setdefault("bridgeOutbox", [])
        cut = now - BRIDGE_OUTBOX_MAX_AGE_S
        kept = [e for e in outbox if isinstance(e, dict)
                and _safe_float(e.get("at")) >= cut]
        known = {e.get("id") for e in kept}
        added = 0
        for event_id, path, payload in prepared:
            if event_id in known:
                continue
            kept.append({"id": event_id, "path": path,
                         "payload": payload, "at": now,
                         "attempts": 0, "nextAt": now})
            known.add(event_id)
            added += 1
        if len(kept) > BRIDGE_OUTBOX_MAX:
            # Bound state growth: oldest undelivered events drop
            # first, loudly. Deletes are re-derivable from
            # tombstones; a cap this size means a long peer outage.
            dropped = len(kept) - BRIDGE_OUTBOX_MAX
            print("bridge outbox cap: dropping %d oldest events"
                  % dropped, file=sys.stderr, flush=True)
            kept = kept[-BRIDGE_OUTBOX_MAX:]
        changed = kept != outbox
        data["bridgeOutbox"] = kept
        return added, changed

    added = transact(mutate, allow_shrink=True)
    if added:
        _wake_scheduler()
        threading.Thread(target=_bridge_outbox_drain,
                         daemon=True).start()
    return added


def _bridge_enqueue(path, payload, now=None):
    return _bridge_enqueue_many([(path, payload)], now=now)


def _bridge_outbox_drain(limit=50, now=None):
    """Deliver due outbox events sequentially (single-flight).
    Success/permanent-4xx removes the event; transient failure
    backs off 30 s doubling to 1 h; events older than the max age
    expire loudly. Returns (delivered, remaining)."""
    if not _bridge_enabled():
        return 0, 0
    if not _bridge_drain_lock.acquire(blocking=False):
        return 0, -1  # another drainer owns it
    delivered = 0
    try:
        for _ in range(limit):
            now = time.time() if now is None else now

            def claim(data):
                outbox = data.get("bridgeOutbox", [])
                cut = now - BRIDGE_OUTBOX_MAX_AGE_S
                fresh = [e for e in outbox if isinstance(e, dict)
                         and _safe_float(e.get("at")) >= cut]
                expired = len(outbox) - len(fresh)
                due = [e for e in fresh
                       if _safe_float(e.get("nextAt")) <= now]
                due.sort(key=lambda e: _safe_float(e.get("at")))
                event = dict(due[0]) if due else None
                if expired:
                    print("bridge outbox: %d events expired "
                          "undelivered" % expired,
                          file=sys.stderr, flush=True)
                    data["bridgeOutbox"] = fresh
                return (event, len(fresh)), bool(expired)

            event, remaining = transact(claim, allow_shrink=True)
            if event is None:
                return delivered, remaining
            result = _bridge_post_once(event["path"],
                                       event["payload"])
            finished_at = time.time() if now is None else now

            def finish(data):
                outbox = data.get("bridgeOutbox", [])
                if result in ("ok", "permanent"):
                    kept = [e for e in outbox
                            if e.get("id") != event["id"]]
                    data["bridgeOutbox"] = kept
                    return len(kept), kept != outbox
                for entry in outbox:
                    if entry.get("id") == event["id"]:
                        attempts = int(entry.get("attempts") or 0) + 1
                        entry["attempts"] = attempts
                        entry["nextAt"] = finished_at + min(
                            3600, 30 * (2 ** min(attempts - 1, 7)))
                        break
                return len(outbox), True

            remaining = transact(finish, allow_shrink=True)
            if result == "ok":
                delivered += 1
            elif result == "permanent":
                print("bridge outbox: permanent failure %s, dropped"
                      % event["path"], file=sys.stderr, flush=True)
            else:
                # Peer is struggling: stop this drain round rather
                # than hammering it with the whole queue.
                return delivered, remaining
        return delivered, remaining
    finally:
        _bridge_drain_lock.release()


def _bridge_async(path, payload):
    """Forward one event durably (item 75): enqueue, then drain.
    Name kept for call sites; nothing is fire-and-forget any more.
    Enqueue failure is logged, never raised into the request path
    (the originating action already committed and replied)."""
    try:
        _bridge_enqueue(path, payload)
    except Exception as exc:
        print("bridge enqueue failed %s: %s"
              % (path, type(exc).__name__),
              file=sys.stderr, flush=True)


def _bridge_snapshot(msg):
    snap = {k: msg.get(k) for k in
            ("id", "text", "at", "lastAt", "read", "name",
             "matricule", "version", "threadHash")
            if msg.get(k) not in (None, "")}
    snap["read"] = bool(msg.get("read"))
    # Whitelisted reply fields only: a legacy/abusive extra field
    # must not ride the bridge into the peer's storage.
    snap["replies"] = [
        {k: r.get(k) for k in ("id", "from", "text", "at")}
        for r in _support_replies(msg) if isinstance(r, dict)]
    return snap


def _bridge_forward_support(root_id):
    """Mirror one wajabati conversation to the original server."""
    if not (BRIDGE_FORWARD_SUPPORT and _bridge_enabled()):
        return
    def work():
        stored = load_section("supportMessages")
        for msg in stored if isinstance(stored, list) else []:
            if isinstance(msg, dict) \
                    and str(msg.get("id")) == str(root_id):
                _bridge_enqueue(
                    "/bridge/support",
                    {"message": _bridge_snapshot(msg)})
                return
    threading.Thread(target=work, daemon=True).start()


def _bridge_forward_reply(root_id, reply):
    _bridge_async("/bridge/support-reply",
                  {"rootId": str(root_id), "reply": dict(reply)})


def _bridge_forward_read(root_id, read):
    _bridge_async("/bridge/support-read",
                  {"rootId": str(root_id), "read": bool(read)})


def _bridge_forward_delete(root_id):
    _bridge_async("/bridge/support-delete",
                  {"rootId": str(root_id)})


def _bridge_forward_announcement(item):
    if BRIDGE_FORWARD_ANNOUNCEMENTS and not item.get("bridgedFrom"):
        _bridge_async("/bridge/announcement",
                      {"announcement": dict(item)})


def _bridge_forward_announcement_delete(ann_id):
    if BRIDGE_FORWARD_ANNOUNCEMENTS:
        _bridge_async("/bridge/announcement-delete",
                      {"bridgeId": str(ann_id)})


def _bridge_tombstoned(data, key):
    return any(isinstance(t, dict) and t.get("id") == key
               for t in data.get("bridgeTombstones", []))


def _bridge_tombstone_add(data, key, now=None):
    """Record a bridged deletion (pure mutator helper): pruned to
    BRIDGE_TOMBSTONE_DAYS / BRIDGE_TOMBSTONE_MAX so the list itself
    cannot grow without bound. Returns True if state changed."""
    now = time.time() if now is None else now
    cut = now - BRIDGE_TOMBSTONE_DAYS * 86400
    kept = [t for t in data.get("bridgeTombstones", [])
            if isinstance(t, dict) and t.get("id") != key
            and _safe_float(t.get("at"), None) is not None
            and _safe_float(t.get("at")) >= cut]
    kept.append({"id": key, "at": now})
    kept = kept[-BRIDGE_TOMBSTONE_MAX:]
    changed = kept != data.get("bridgeTombstones")
    data["bridgeTombstones"] = kept
    return changed


def _clamp_bridge_ts(value, now):
    """Parse an ISO timestamp, clamped to not-far-future so a bogus
    snapshot cannot pin a mirror at the top of the inbox forever.
    Returns (iso, epoch) or (None, None)."""
    ts = _ts_of(value)
    if ts is None:
        return None, None
    if ts > now + 300:
        ts = now
    return (datetime.fromtimestamp(ts, timezone.utc).isoformat(), ts)


def _clean_bridge_reply(raw, now):
    """One bridged reply under direct-support limits, or None."""
    if not isinstance(raw, dict):
        return None
    if raw.get("from") not in ("student", "admin"):
        return None
    text = _clean_support_text(raw.get("text"))
    if not text or len(text) > SUPPORT_TEXT_MAX:
        return None
    rid = raw.get("id")
    if not isinstance(rid, str) or not INSTALL_ID_RE.match(rid):
        return None
    at_iso, _ts = _clamp_bridge_ts(raw.get("at"), now)
    if at_iso is None:
        return None
    return {"id": rid, "from": raw["from"], "text": text,
            "at": at_iso}


def _clean_bridge_snapshot(snap, now):
    """Validate/clean an incoming support snapshot to exactly the
    direct-support contract (items 39/44), or None to reject whole:
    bounded id, text 1..SUPPORT_TEXT_MAX, at most
    SUPPORT_MAX_REPLIES valid replies, identity lines capped,
    threadHash only as a real SHA-256 hex (an arbitrary value used
    to redirect the reply channel and FCM topic; a malformed one
    is dropped, never stored)."""
    if not isinstance(snap, dict):
        return None
    root_id = snap.get("id")
    if not isinstance(root_id, str) \
            or not INSTALL_ID_RE.match(root_id):
        return None
    text = _clean_support_text(snap.get("text"))
    if not text or len(text) > SUPPORT_TEXT_MAX:
        return None
    at_iso, at_ts = _clamp_bridge_ts(snap.get("at"), now)
    if at_iso is None:
        return None
    last_iso, last_ts = _clamp_bridge_ts(
        snap.get("lastAt") or snap.get("at"), now)
    if last_iso is None or last_ts < at_ts:
        last_iso, last_ts = at_iso, at_ts
    raw_replies = snap.get("replies", [])
    if not isinstance(raw_replies, list) \
            or len(raw_replies) > 2 * SUPPORT_MAX_REPLIES:
        return None
    replies = []
    for raw in raw_replies:
        reply = _clean_bridge_reply(raw, now)
        if reply is None:
            return None
        replies.append(reply)
    # Item 103 rider: caps are per side, in snapshots too.
    for side in ("student", "admin"):
        if sum(1 for r in replies if r["from"] == side) \
                > SUPPORT_MAX_REPLIES:
            return None
    clean = {"id": root_id, "text": text, "at": at_iso,
             "lastAt": last_iso, "lastTs": last_ts,
             "read": snap.get("read") is True,
             "replies": replies}
    name = _clean_support_line(snap.get("name"), 120)
    if name:
        clean["name"] = name
    matricule = re.sub(r"[^A-Za-z0-9_-]", "",
                       _clean_support_line(
                           snap.get("matricule"), 64))[:32]
    if matricule:
        clean["matricule"] = matricule
    version = _clean_support_line(snap.get("version"), 20)
    if version.endswith("-a"):
        clean["anonymous"] = True
        version = version[:-2]
    if snap.get("anonymous") is True:
        clean["anonymous"] = True
    if version:
        clean["version"] = version
    wilaya = _clean_wilaya(snap.get("wilaya", ""))
    if wilaya:
        clean["wilaya"] = wilaya
    residence = _clean_support_line(snap.get("residence"), 120)
    if residence:
        clean["residence"] = residence
    thread_hash = snap.get("threadHash")
    if isinstance(thread_hash, str) \
            and _THREAD_HASH_RE.match(thread_hash):
        clean["threadHash"] = thread_hash
    return clean


def _bridge_receive_support(data, snap, now):
    """transact mutator: upsert the mirrored wajabati conversation.
    Returns ((status, alert_unread), dirty); status stored /
    updated / stale / deleted / inbox_full / bad. The mirror is
    tagged app=wajabati/source=wajabati so stats stay separate and
    the admin UI can label it; installs/health are never bridged.
    Same stored cap as direct support (oldest READ evicted first,
    unread-full refuses loudly), stale snapshots never regress the
    mirror, tombstoned conversations stay deleted, and an existing
    threadHash is never redirected by a later snapshot."""
    clean = _clean_bridge_snapshot(snap, now)
    if clean is None:
        return ("bad", None), False
    root_id = clean["id"]
    if _bridge_tombstoned(data, root_id):
        return ("deleted", None), False
    mirror_id = "wj-bridge-" + root_id
    for msg in data["supportMessages"]:
        if str(msg.get("id")) != mirror_id:
            continue
        existing_ts = _ts_of(msg.get("lastAt") or msg.get("at")) or 0
        if clean["lastTs"] < existing_ts or (
                clean["lastTs"] == existing_ts
                and len(clean["replies"])
                < len(_support_replies(msg))):
            return ("stale", None), False
        newer = clean["lastTs"] > existing_ts
        was_read = bool(msg.get("read"))
        msg.update({"text": clean["text"], "at": clean["at"],
                    "lastAt": clean["lastAt"],
                    "replies": clean["replies"],
                    "app": "wajabati", "source": "wajabati",
                    "bridgeRootId": root_id})
        for k in ("name", "matricule", "version",
                  "wilaya", "residence"):
            if clean.get(k):
                msg[k] = clean[k]
        if clean.get("anonymous"):
            msg["anonymous"] = True
        if clean.get("threadHash") and not msg.get("threadHash"):
            msg["threadHash"] = clean["threadHash"]
        # A follow-up (newer activity, unread at source) makes the
        # mirror unread again; an unchanged snapshot never
        # resurrects a message the admin already read here.
        msg["read"] = False if (newer and not clean["read"]) \
            else (was_read or clean["read"])
        alert = _claim_support_alert(data, now) \
            if newer and not msg["read"] else None
        return ("updated", alert), True
    # New mirror: same room-making as _support_add.
    messages = data["supportMessages"]
    dirty = False
    while len(messages) >= SUPPORT_MAX_STORED:
        oldest_read = next((i for i, m in enumerate(messages)
                            if isinstance(m, dict) and m.get("read")),
                           None)
        if oldest_read is None:
            return ("inbox_full", None), dirty
        del messages[oldest_read]
        dirty = True
    item = {"id": mirror_id, "text": clean["text"],
            "at": clean["at"], "lastAt": clean["lastAt"],
            "read": clean["read"], "app": "wajabati",
            "source": "wajabati", "bridgeRootId": root_id,
            "replies": clean["replies"]}
    for k in ("name", "matricule", "version", "threadHash",
              "wilaya", "residence", "anonymous"):
        if clean.get(k):
            item[k] = clean[k]
    messages.append(item)
    alert = _claim_support_alert(data, now) if not item["read"] else None
    return ("stored", alert), True


def _bridge_receive_reply(data, root_id, reply):
    """transact mutator on the SOURCE (wajabati) server: append the
    admin reply written in the original app. Returns
    ((status, thread_hash), dirty)."""
    if _bridge_tombstoned(data, str(root_id)):
        return ("deleted", None), False
    for msg in data["supportMessages"]:
        if str(msg.get("id")) != str(root_id):
            continue
        replies = _support_replies(msg)
        if any(str(r.get("id")) == str(reply.get("id"))
               for r in replies if isinstance(r, dict)):
            return ("duplicate", msg.get("threadHash")), False
        if sum(1 for r in replies if isinstance(r, dict)
               and r.get("from") == "admin") >= SUPPORT_MAX_REPLIES:
            return ("thread_full", None), False
        replies.append(reply)
        msg["replies"] = replies
        msg["read"] = True
        msg["lastAt"] = reply.get("at", now_iso())
        return ("ok", msg.get("threadHash")), True
    return ("not_found", None), False


def _bridge_receive_delete(data, root_id, now):
    """transact mutator: a bridged deletion lands here — remove the
    source conversation AND/OR its mirror (whichever this server
    holds) and tombstone the root so a late snapshot/reply retry
    cannot resurrect it. Returns (deleted_count, dirty)."""
    root_id = str(root_id)
    mirror_id = "wj-bridge-" + root_id
    before = len(data["supportMessages"])
    data["supportMessages"] = [
        m for m in data["supportMessages"]
        if str(m.get("id")) not in (root_id, mirror_id)]
    deleted = before - len(data["supportMessages"])
    changed = _bridge_tombstone_add(data, root_id, now)
    return deleted, bool(deleted or changed)

def _announcement_due_at(item, now):
    """When this announcement next needs the sender, or None.
    Covers scheduled items, immediate items whose push is still
    pending (element 20), and in-flight claims (stale time)."""
    status = item.get("status")
    push = item.get("pushStatus")
    if status == "sending" or push == "sending":
        claimed = _ts_of(item.get("claimedAt")) or 0
        return claimed + SEND_CLAIM_STALE_S
    if status == "scheduled":
        when = parse_send_at(item.get("sendAt"))
        if not when:
            return None
        return max(when.timestamp(),
                   _ts_of(item.get("nextAttemptAt")) or 0)
    if status == "sent" and push == "pending":
        return _ts_of(item.get("nextAttemptAt")) or 0
    return None


def _claim_one(data, now, claimant):
    """transact() mutator: claim ONE due announcement (element 20).

    The old bulk claim marked every due item "sending" then sent
    serially: with several items and slow FCM, later claims went
    stale mid-batch, another instance reclaimed and re-sent them —
    duplicates. Claiming one, sending it, finalizing it, then
    claiming the next keeps every claim fresh.
    claimId is claimant-scoped and generated BEFORE transact, so an
    ambiguous commit re-run recognises its own claim and resumes
    the send instead of leaving the item stuck until stale.
    Runs under the state-row lock: exactly one instance claims."""
    candidates = []
    for item in data["announcements"]:
        if not isinstance(item, dict):
            continue
        claim_id = str(item.get("claimId") or "")
        if claim_id.startswith(claimant + ":"):
            return dict(item), False  # our ambiguous-commit claim
        due_at = _announcement_due_at(item, now)
        if due_at is None or due_at > now:
            continue
        candidates.append((due_at, item))
    if not candidates:
        return None, False
    candidates.sort(key=lambda pair: pair[0])
    item = candidates[0][1]
    if item.get("status") == "sent":
        item["pushStatus"] = "sending"
    else:
        item["status"] = "sending"
    item["claimedAt"] = datetime.fromtimestamp(
        now, timezone.utc).isoformat()
    item["claimId"] = claimant + ":" + str(item.get("id"))
    return dict(item), True


def _claim_due(data, now):
    """Compatibility wrapper: claim at most one due item."""
    item, dirty = _claim_one(data, now, uuid.uuid4().hex)
    return ([item] if item else []), dirty


def _finalize_due(data, item, sent, detail):
    """transact() mutator: record the FCM outcome for our own claim.
    Pure (element 20): returns (backoff_s_or_None, dirty); the
    caller logs after commit."""
    for stored in data["announcements"]:
        if str(stored.get("id")) != str(item.get("id")):
            continue
        if stored.get("claimId") != item.get("claimId"):
            # Deleted, or our claim went stale and another instance
            # reclaimed it: that instance owns the outcome now.
            return None, False
        if sent:
            stored["status"] = "sent"
            stored["pushStatus"] = "sent"
            stored["sentAt"] = now_iso()
            stored.pop("claimedAt", None)
            stored.pop("claimId", None)
            stored.pop("nextAttemptAt", None)
            return None, True
        attempts = _safe_int(stored.get("attempts"), 0, 10 ** 6) + 1
        stored["attempts"] = attempts
        stored["lastError"] = str(detail)[:120]
        stored["lastAttemptAt"] = now_iso()
        stored.pop("claimedAt", None)
        stored.pop("claimId", None)
        # Item 41: permanent rejection (oversized/invalid payload,
        # sender mismatch) or the attempt cap ends the retry loop
        # explicitly. The announcement still publishes in-app
        # (status sent) with pushStatus failed in the admin list —
        # visible failure, never an hourly retry forever.
        if str(detail).startswith("fcm_permanent") \
                or attempts >= max(1, ANNOUNCE_MAX_ATTEMPTS):
            stored["status"] = "sent"
            stored["pushStatus"] = "failed"
            stored.pop("nextAttemptAt", None)
            return None, True
        backoff = min(SCHEDULED_RETRY_MAX_S,
                      SCHEDULED_RETRY_BASE_S * (2 ** min(attempts, 6)))
        retry_after = _fcm_retry_after_s(detail)
        if retry_after:
            # FCM told us when to come back (quota): honour it,
            # capped so a bogus header cannot park an item for days.
            backoff = max(backoff, min(retry_after, 6 * 3600))
        if stored.get("status") == "sending":
            stored["status"] = "scheduled"
        else:
            stored["pushStatus"] = "pending"
        stored["nextAttemptAt"] = datetime.fromtimestamp(
            time.time() + backoff, timezone.utc).isoformat()
        return backoff, True
    return None, False


def process_due(max_items=20):
    """Send due announcements one claim at a time (background loop
    and immediate-announce wake; Render free tier sleeps when idle,
    overdue items fire on wake).

    A scheduled item is marked "sent" ONLY after FCM confirms; an
    immediate item is published at once with pushStatus pending
    and its push retries with backoff until FCM accepts (element
    20 — previously it was marked sent before FCM and a failure
    was silently lost). The FCM call stays OUTSIDE transact(): no
    network I/O while holding the state-row lock. Returns the
    number of items processed."""
    claimant = uuid.uuid4().hex
    processed = 0
    while processed < max_items:
        item = transact(
            lambda data: _claim_one(data, time.time(), claimant))
        if not item:
            break
        sent, detail = send_fcm(item["title"], item["body"],
                                item.get("id"))
        backoff = transact(
            lambda data, item=item, sent=sent, detail=detail:
            _finalize_due(data, item, sent, detail))
        if not sent:
            print("announcement %s FCM failed (%s), retry in %ss"
                  % (item.get("id"), detail, backoff),
                  file=sys.stderr, flush=True)
        processed += 1
    return processed


def _scheduler_state():
    """(announcements, last_prune_at) via one tiny projection
    (element 20): the scheduler no longer reads the whole state
    blob every 45 s (~1920 full reads/day of egress, and Neon
    could never suspend)."""
    _require_storage()
    if _storage_mode() == "db":
        def work(cur):
            cur.execute(
                "SELECT data->'announcements', "
                + _sql_stamp("lastPruneAt") +
                " FROM kv WHERE id=1")
            row = cur.fetchone()
            if row is None:
                if 3 in _state_row_ids(cur):
                    raise DbUnavailable("state_row_missing")
                return [], 0.0
            return row[0] or [], _safe_float(row[1])
        return _db_retry(work)
    data = _read_state_file()
    return data["announcements"], _safe_float(data.get("lastPruneAt"))


def _next_due_at(announcements, now):
    dues = [due for due in
            (_announcement_due_at(item, now)
             for item in announcements if isinstance(item, dict))
            if due is not None]
    return min(dues) if dues else None


_maintenance_retry_at = 0.0


def _run_maintenance(now=None):
    """Daily expiry prune (element 20): installs unseen for
    EXPIRY_DAYS and booking-health rows older than 30 days are
    removed whether or not the install cap was ever reached.
    Stamps lastPruneAt in the same write; on failure nothing is
    stamped and the scheduler backs off instead of hammering."""
    now = time.time() if now is None else now

    def mutate(data):
        removed = _prune_expired(data, now)
        cut = now - 30 * 86400
        before_health = len(data["bookingHealth"])
        # Item 67: poison rows (non-dict health row, non-numeric
        # tombstone "at") are dropped and counted, never raise —
        # one such row used to wedge maintenance forever: no
        # lastPruneAt stamp, no pruning, silently, every day.
        poison = 0
        kept_health = []
        for h in data["bookingHealth"]:
            if not isinstance(h, dict) or _ts_of(h.get("at")) is None:
                poison += 1
                continue
            if _ts_of(h.get("at")) >= cut:
                kept_health.append(h)
        data["bookingHealth"] = _health_partition(kept_health)
        tomb_cut = now - BRIDGE_TOMBSTONE_DAYS * 86400
        kept_tombs = []
        for tomb in data.get("bridgeTombstones", []):
            at = _safe_float(tomb.get("at"), None) \
                if isinstance(tomb, dict) else None
            if at is None:
                poison += 1
                continue
            if at >= tomb_cut:
                kept_tombs.append(tomb)
        data["bridgeTombstones"] = kept_tombs[-BRIDGE_TOMBSTONE_MAX:]
        # Stamped unconditionally in the same write (item 67): a
        # poisoned row can no longer block the stamp.
        data["lastPruneAt"] = now
        return (removed, before_health - len(data["bookingHealth"]),
                poison), True

    removed, health_removed, poison = transact(
        mutate, allow_shrink=True)
    _forget_installs(removed)
    if removed or health_removed or poison:
        print("maintenance: pruned %d expired installs, %d health "
              "rows, %d poison rows"
              % (len(removed), health_removed, poison),
              file=sys.stderr, flush=True)
    return len(removed)


def _scheduler_loop():
    """Sleep until the next due announcement or maintenance run,
    at most SCHEDULER_MAX_SLEEP_S (15 min) between tiny projection
    checks — long enough for Neon to suspend between checks, short
    enough that an item scheduled by a dying deploy-overlap
    instance is at most ~15 min late. Local writes wake it at
    once via _scheduler_wake. No periodic db_probe (element 20)."""
    global _maintenance_retry_at
    while True:
        sleep_s = SCHEDULER_MAX_SLEEP_S
        try:
            now = time.time()
            if _bridge_enabled():
                try:
                    _bridge_outbox_drain()
                except Exception as exc:
                    print("bridge outbox drain failed:",
                          type(exc).__name__, file=sys.stderr,
                          flush=True)
            announcements, last_prune = _scheduler_state()
            next_due = _next_due_at(announcements, now)
            if next_due is not None and next_due <= now:
                process_due()
                announcements, last_prune = _scheduler_state()
                next_due = _next_due_at(announcements, time.time())
            maintenance_at = max(last_prune + MAINTENANCE_INTERVAL_S,
                                 _maintenance_retry_at)
            if maintenance_at <= now:
                try:
                    _run_maintenance(now)
                    maintenance_at = now + MAINTENANCE_INTERVAL_S
                except Exception as exc:
                    _maintenance_retry_at = now + 3600
                    maintenance_at = _maintenance_retry_at
                    print("maintenance failed:", type(exc).__name__,
                          file=sys.stderr, flush=True)
            wake_at = maintenance_at
            if next_due is not None:
                wake_at = min(wake_at, next_due)
            sleep_s = min(SCHEDULER_MAX_SLEEP_S,
                          max(1.0, wake_at - time.time()))
            if _bridge_enabled():
                # Retry due outbox events promptly (backoff floors
                # at 30 s) instead of at the 15-minute ceiling.
                sleep_s = min(sleep_s, 60)
        except Exception as exc:
            print("scheduler check failed:", type(exc).__name__,
                  file=sys.stderr, flush=True)
            sleep_s = 60
        _scheduler_wake.wait(timeout=sleep_s)
        _scheduler_wake.clear()


# Element 24: destination per push type, mirrored in the app's
# Nav.pushDest. A background notification tap reaches the app
# through its launcher with the data payload as extras; carrying
# the destination (and a non-empty bell id) in the payload is
# what lets it land on support/admin/announcements with a bell
# item instead of home with none.
FCM_DEST_BY_TYPE = {
    "announcement": "announcements",
    "support_reply": "support",
    "support": "admin_support",
    "admin_alert": "admin_support",
}


def fcm_payload(title, body_text, ann_id=None, topic=None,
                typ="announcement", now=None):
    """Pure FCM v1 message body (element 24). The bell id is
    never empty: announcements/replies keep srv-<id> (the app
    dedupes foreground, background-tap and app-open paths on
    it); admin/support alerts, which have no announcement id,
    get a type+timestamp id so each alert files its own bell
    item instead of collapsing into one empty-id item."""
    if ann_id:
        bell_id = "srv-%s" % ann_id
    else:
        stamp = int(now if now is not None else time.time())
        bell_id = "push-%s-%d" % (typ, stamp)
    android = {"priority": "high"}
    if ann_id:
        # Item 58 (server half): tag + collapse_key carry the
        # announcement id, so a crash-after-FCM-accept resend
        # (claim reclaimed at 600 s) REPLACES the tray entry
        # instead of stacking a second copy. The tag is inside
        # fcm_payload_bytes, so the 2048 budget stays exact.
        android["collapse_key"] = bell_id
        android["notification"] = {"tag": bell_id}
    elif typ in ("admin_alert", "support"):
        # Item 62 rider: admin alerts share one stable tray tag —
        # repeated alerts replace, never stack — while the bell
        # id above stays unique per alert for the in-app list.
        # Fail-soft: no id is required for the push to be valid.
        android["collapse_key"] = "admin-alert"
        android["notification"] = {"tag": "admin-alert"}
    msg = {
        "topic": topic or FCM_TOPIC,}
    if typ != "booking_run":
        # booking_run is data-only high priority so the app runs
        # the booking round in background instead of traying it.
        msg["notification"] = {"title": title, "body": body_text}
    msg.update({
        "data": {"type": typ, "title": title, "body": body_text,
                 "id": bell_id,
                 "dest": FCM_DEST_BY_TYPE.get(typ, "announcements")},
        "android": android,
    })
    return {"message": msg}


def fcm_payload_bytes(title, body_text, ann_id=None, topic=None,
                      typ="announcement"):
    """Exact wire size of the FCM message (item 41): UTF-8 JSON,
    ensure_ascii=False — the old default escaped every Arabic char
    to 6 bytes in BOTH copies (12 bytes/char), so a legal-maximum
    announcement measured ~13.7 KB against the 2048 topic limit."""
    return len(json.dumps(
        fcm_payload(title, body_text, ann_id, topic, typ),
        ensure_ascii=False).encode("utf-8"))


def _fcm_retry_after_s(detail):
    match = re.search(r"retry_after=(\d{1,9})", str(detail))
    return int(match.group(1)) if match else 0


# FCM v1 error statuses that will never succeed on retry with the
# same payload/credentials; everything else (quota, unavailable,
# internal, network) is transient and bounded by the attempt cap.
_FCM_PERMANENT_STATUSES = frozenset((
    "INVALID_ARGUMENT", "UNREGISTERED", "SENDER_ID_MISMATCH"))


def send_fcm(title, body_text, ann_id=None, topic=None, typ="announcement"):
    """Returns (sent: bool, detail: str). Missing service account =
    graceful. Detail classifies the failure (item 41):
    "fcm_permanent:<http>:<fcm-status>" never retries,
    "fcm_transient:..." retries with backoff (plus retry_after=N
    when FCM sent Retry-After). A 401 invalidates the cached OAuth
    token and retries once with a fresh one instead of failing
    every push until the cached token expires (~59 min)."""
    payload = json.dumps(
        fcm_payload(title, body_text, ann_id, topic, typ),
        ensure_ascii=False).encode("utf-8")
    if len(payload) > FCM_TOPIC_MAX_BYTES:
        return False, "fcm_permanent:payload_too_large:%d" % len(payload)
    raw = os.environ.get("FIREBASE_SERVICE_ACCOUNT_JSON", "").strip()
    if not raw:
        return False, "firebase_not_configured"
    try:
        sa = json.loads(raw)
        if not isinstance(sa, dict) or not all(
                isinstance(sa.get(k), str) and sa.get(k)
                for k in ("project_id", "client_email",
                          "private_key")):
            raise ValueError("service account shape")
    except Exception:
        # Item 68: a malformed service account will never heal on
        # retry — permanent, so the announcement ends pushStatus
        # failed instead of retrying as "transient" to the cap.
        # No part of the value is logged or returned.
        return False, "fcm_permanent:bad_service_account"
    try:
        url = ("https://fcm.googleapis.com/v1/projects/"
               f"{sa['project_id']}/messages:send")
        for attempt in (0, 1):
            token = fcm_access_token(sa)
            req = urllib.request.Request(url, data=payload,
                                         method="POST")
            req.add_header("Authorization", "Bearer " + token)
            req.add_header("Content-Type", "application/json")
            try:
                with urllib.request.urlopen(
                        req, timeout=FCM_TIMEOUT_S) as resp:
                    resp.read()
                return True, "sent"
            except urllib.error.HTTPError as exc:
                if exc.code == 401 and attempt == 0:
                    with _fcm_token_lock:
                        if _fcm_token.get("value") == token:
                            _fcm_token.update(value=None, exp=0)
                    continue
                fcm_status = ""
                try:
                    err = json.loads(exc.read() or b"{}")
                    fcm_status = str(
                        (err.get("error") or {}).get("status") or "")
                except Exception:
                    pass
                permanent = (
                    exc.code in (400, 403, 404, 410)
                    or fcm_status in _FCM_PERMANENT_STATUSES)
                detail = "fcm_%s:%d:%s" % (
                    "permanent" if permanent else "transient",
                    exc.code, fcm_status)
                retry_after = exc.headers.get("Retry-After") \
                    if exc.headers else None
                if retry_after and str(retry_after).strip().isdigit() \
                        and len(str(retry_after).strip()) <= 9:
                    detail += ":retry_after=%d" % int(retry_after)
                return False, detail
    except Exception as exc:  # never break announce on FCM failure
        return False, f"fcm_transient:{type(exc).__name__}"


def _reply_push_with_retry(reply_id, thread_hash, attempt=0):
    """Generic wake-up to one conversation's topic (element 13),
    sent after the admin already got their HTTP reply (element 15).
    One bounded retry on FCM failure; the student's fetch-on-open
    check remains the final fallback, so a lost push delays the
    nudge, never the reply itself."""
    sent, detail = send_fcm(
        "رد على رسالة الدعم",
        "وصلك رد من المطور. افتح قسم الدعم لقراءته.",
        reply_id, "support-" + thread_hash, "support_reply")
    if sent:
        return True
    print("support reply FCM failed (%s), attempt %d" % (detail, attempt),
          file=sys.stderr, flush=True)
    if attempt < SUPPORT_ALERT_RETRIES:
        timer = threading.Timer(
            SUPPORT_ALERT_RETRY_S,
            lambda: _reply_push_with_retry(reply_id, thread_hash,
                                           attempt + 1))
        timer.daemon = True
        timer.start()
    return False


def _reply_push_async(reply_id, thread_hash):
    threading.Thread(target=_reply_push_with_retry,
                     args=(reply_id, thread_hash), daemon=True).start()


# ---- admin-only trial update channel ----
# The trial APK lives at an unlisted, unguessable path on the same
# publishing host the app pins for public updates (Updater.UPDATE_HOST),
# so the existing download/verify/install path works unchanged and no
# new file-serving infrastructure exists to secure. The URL is disclosed
# only by the password-guarded endpoint below; validation refuses any
# URL a student could guess (including the public APK path) so the
# channel can never be pointed at a discoverable file by mistake.
ADMIN_UPDATE_HOST = "guelma-dev.github.io"
ADMIN_UPDATE_MAX_SIZE = 50 * 1024 * 1024
_ADMIN_UPDATE_SEGMENT_RE = re.compile(r"^[A-Za-z0-9_-]{24,}$")
_SHA256_RE = re.compile(r"^[0-9a-fA-F]{64}$")


def _validate_admin_update(raw):
    """(clean, None) or (None, field) — fail-closed, mirroring the
    app's parseUpdate gates (64-hex sha256, sane size, HTTPS pinned
    host) plus the unguessable-segment rule. mandatory is always
    forced False: a trial build must never trap even the owner."""
    if not isinstance(raw, dict):
        return None, "update"
    code = raw.get("versionCode")
    if isinstance(code, bool) or not isinstance(code, int) \
            or not (0 < code <= 10000000):
        return None, "versionCode"
    name = raw.get("versionName")
    if not isinstance(name, str) or not name.strip() \
            or len(name.strip()) > 40 \
            or any(ord(c) < 32 for c in name):
        return None, "versionName"
    url = raw.get("apkUrl")
    if not isinstance(url, str) or len(url) > 500:
        return None, "apkUrl"
    try:
        parts = urllib.parse.urlparse(url.strip())
        port = parts.port
    except ValueError:
        return None, "apkUrl"
    segments = [s for s in parts.path.split("/") if s]
    # Item 62 rider: no query (a "?x" suffix could point the same
    # path at different bytes than size/sha were computed for), no
    # traversal or encoded separators (%2e%2e, %2f, backslash, dot
    # segments, double slashes) — the URL must be the plain
    # unguessable path it claims to be.
    if parts.scheme.lower() != "https" \
            or (parts.hostname or "").lower() != ADMIN_UPDATE_HOST \
            or parts.username or parts.password \
            or port not in (None, 443) \
            or parts.fragment or parts.query \
            or "%" in parts.path or "\\" in parts.path \
            or "//" in parts.path \
            or any(s in (".", "..") for s in segments) \
            or not parts.path.lower().endswith(".apk") \
            or not any(_ADMIN_UPDATE_SEGMENT_RE.match(s)
                       for s in segments):
        return None, "apkUrl"
    size = raw.get("size")
    if isinstance(size, bool) or not isinstance(size, int) \
            or not (0 < size <= ADMIN_UPDATE_MAX_SIZE):
        return None, "size"
    sha = raw.get("sha256")
    if not isinstance(sha, str) or not _SHA256_RE.match(sha.strip()):
        return None, "sha256"
    notes = raw.get("notes", "")
    if isinstance(notes, list):
        if not all(isinstance(n, str) for n in notes):
            return None, "notes"
        notes = "\n".join(notes)
    if not isinstance(notes, str) or len(notes) > 500:
        return None, "notes"
    return {"versionCode": code, "versionName": name.strip(),
            "apkUrl": url.strip(), "size": size,
            "sha256": sha.strip().lower(), "mandatory": False,
            "notes": notes.strip()}, None


def _admin_update_view(stored):
    """What the guarded GET returns: the stored record re-validated,
    so a corrupt or hand-edited state can never leak a bad URL."""
    clean, _field = _validate_admin_update(stored)
    if clean is None:
        return None
    if isinstance(stored, dict) \
            and isinstance(stored.get("updatedAt"), str):
        clean["updatedAt"] = stored["updatedAt"][:40]
    return clean



# ---- bounded admin/bridge lanes (item 63, safe side) ----
# Admission control BEFORE password check, body read, counter or DB:
# at most ADMIN_LANE_MAX concurrent admin requests (BRIDGE_LANE_MAX
# bridge), at most LANE_PER_IP_MAX of them from one IP. Overflow is
# an immediate 429 + Retry-After. A wrong-password flood therefore
# parks in at most 8 threads during its spacing delay instead of
# all 64 (which used to 503 even the correct password), and student
# traffic/health keep the remaining threads. The lane slot is held
# for the whole request, including the failure delay — that holding
# is what bounds the guessing oracle rate; merely capping the
# sleep would let guesses cycle faster (the item's proven trap).
_lane_lock = threading.Lock()
_lane_counts = {"admin": 0, "bridge": 0}
_lane_ip_counts = {}


def _lane_reset():
    with _lane_lock:
        _lane_counts.update(admin=0, bridge=0)
        _lane_ip_counts.clear()


def _lane_for_path(path):
    if path.startswith("/bridge/"):
        return "bridge"
    if path.startswith("/admin/") or path in ("/stats", "/announce"):
        return "admin"
    return None


def _lane_acquire(lane, ip):
    limit = ADMIN_LANE_MAX if lane == "admin" else BRIDGE_LANE_MAX
    with _lane_lock:
        if _lane_counts[lane] >= max(1, limit):
            return False
        if _lane_ip_counts.get((lane, ip), 0) >= max(1, LANE_PER_IP_MAX):
            return False
        _lane_counts[lane] += 1
        _lane_ip_counts[(lane, ip)] = \
            _lane_ip_counts.get((lane, ip), 0) + 1
        return True


def _lane_release(lane, ip):
    with _lane_lock:
        _lane_counts[lane] = max(0, _lane_counts[lane] - 1)
        key = (lane, ip)
        if _lane_ip_counts.get(key, 0) <= 1:
            _lane_ip_counts.pop(key, None)
        else:
            _lane_ip_counts[key] -= 1


def _record_bridge_failure(now=None):
    """Bridge-auth failure count in the last hour, in its own
    counter (item 63 separate counters). In-memory: the spacing
    slot + lane are the bound; the admin counter stays persistent
    because it drives the owner alert."""
    now = time.time() if now is None else now
    with _guard_lock:
        cut = now - 3600
        while _bridge_failures and _bridge_failures[0] < cut:
            _bridge_failures.popleft()
        _bridge_failures.append(now)
        return len(_bridge_failures)


# ---- admin password verification (hashed storage support) ----
# Current deployment reality: ADMIN_PASSWORD env holds the plaintext
# and verification is a constant-time compare (never logged, never
# stored in state). Hashing it at startup would not change that —
# the plaintext would still sit in env. The real improvement is
# ADMIN_PASSWORD_HASH: set it (see README) and remove
# ADMIN_PASSWORD, and no plaintext exists server-side at all. While
# BOTH are set, either is accepted so migration cannot lock the
# owner out; a malformed hash falls back to the plaintext if one is
# set (and is reported at startup), never to "accept anything".
# Attempt limits: lane admission + globally-spaced failure delay +
# persistent failure counter/alert (element 18, item 63).
_ADMIN_HASH_RE = re.compile(
    r"^pbkdf2_sha256\$(\d{1,8})\$([A-Za-z0-9+/=]{8,64})"
    r"\$([A-Za-z0-9+/=]{16,128})$")


def _parse_admin_password_hash(value):
    """(iterations, salt, digest) or None when malformed."""
    if not isinstance(value, str):
        return None
    match = _ADMIN_HASH_RE.match(value.strip())
    if not match:
        return None
    iterations = int(match.group(1))
    if not 10000 <= iterations <= 2000000:
        return None
    try:
        salt = base64.b64decode(match.group(2), validate=True)
        digest = base64.b64decode(match.group(3), validate=True)
    except Exception:
        return None
    if len(salt) < 8 or len(digest) != 32:
        return None
    return iterations, salt, digest


def _hash_admin_password(password, iterations=600000):
    """Generate an ADMIN_PASSWORD_HASH value (run locally, see
    README). The password itself is never printed by this helper."""
    salt = os.urandom(16)
    digest = hashlib.pbkdf2_hmac(
        "sha256", password.encode("utf-8"), salt, iterations)
    return "pbkdf2_sha256$%d$%s$%s" % (
        iterations,
        base64.b64encode(salt).decode("ascii"),
        base64.b64encode(digest).decode("ascii"))


def _admin_password_configured():
    return bool(ADMIN_PASSWORD
                or _parse_admin_password_hash(ADMIN_PASSWORD_HASH))


def _verify_admin_password(given_b):
    """Constant-time verification against hash and/or plaintext.
    Both configured forms are always evaluated (no short-circuit
    timing tell about which form matched)."""
    hash_ok = False
    parsed = _parse_admin_password_hash(ADMIN_PASSWORD_HASH)
    if parsed is not None:
        iterations, salt, digest = parsed
        candidate = hashlib.pbkdf2_hmac(
            "sha256", given_b, salt, iterations)
        hash_ok = hmac.compare_digest(candidate, digest)
    plain_ok = False
    if ADMIN_PASSWORD:
        plain_ok = hmac.compare_digest(
            given_b, ADMIN_PASSWORD.encode("utf-8"))
    return bool(hash_ok or plain_ok)


# ---- startup config validation (item 68) ----
# FATAL = a feature is dead (admin locked, storage unconfigured,
# push credentials malformed); WARN = degraded/silent-off risk.
# Log-only first release: the process still starts and serves what
# it can (public reads, booking-status) instead of restart-looping
# — but every issue is named in the log and in /admin/health.
# Secret VALUES never appear: names and presence only.
def _startup_config_issues():
    issues = []

    def add(level, code):
        if (level, code) not in issues:
            issues.append((level, code))

    for name in _ENV_ISSUES:
        add("WARN", "env_invalid:" + name)
    mode = _storage_mode()
    if EXPECTED_STATE_ID and not _expected_state_id():
        add("WARN", "expected_state_id_malformed")
    elif mode == "db" and not _expected_state_id():
        # Item 106 adoption pending: stamp is being written; pin it.
        add("WARN", "expected_state_id_unset")
    if mode == "unconfigured":
        add("FATAL", "storage_unconfigured")
    elif mode == "file":
        add("WARN", "file_storage_ephemeral")
    hash_set = bool(ADMIN_PASSWORD_HASH)
    hash_ok = _parse_admin_password_hash(ADMIN_PASSWORD_HASH) is not None
    if hash_set and not hash_ok:
        add("WARN" if ADMIN_PASSWORD else "FATAL",
            "admin_password_hash_malformed")
    if not ADMIN_PASSWORD and not hash_ok:
        add("FATAL", "admin_password_missing")
    elif ADMIN_PASSWORD and hash_ok:
        add("WARN", "admin_password_plaintext_and_hash")
    raw_sa = os.environ.get("FIREBASE_SERVICE_ACCOUNT_JSON", "").strip()
    if not raw_sa:
        add("WARN", "firebase_not_configured")
    else:
        try:
            sa = json.loads(raw_sa)
            if not isinstance(sa, dict) or not all(
                    isinstance(sa.get(k), str) and sa.get(k)
                    for k in ("project_id", "client_email",
                              "private_key")):
                raise ValueError("shape")
        except Exception:
            add("FATAL", "firebase_service_account_malformed")
    bridge_flags = (BRIDGE_FORWARD_SUPPORT
                    or BRIDGE_FORWARD_ANNOUNCEMENTS
                    or BRIDGE_MERGE_INBOX)
    if bool(BRIDGE_SECRET) != bool(BRIDGE_PEER_URL):
        add("WARN", "bridge_partial_config")
    elif bridge_flags and not _bridge_enabled():
        add("WARN", "bridge_flags_on_but_disabled")
    elif BRIDGE_SECRET and BRIDGE_PEER_URL and not bridge_flags:
        add("WARN", "bridge_direction_flags_unset")
    return [{"level": level, "code": code}
            for level, code in issues]


def _log_startup_config():
    for issue in _startup_config_issues():
        print("config %s %s" % (issue["level"], issue["code"]),
              file=sys.stderr, flush=True)


def _public_announcement(item):
    """Whitelisted public shape (item 62 V7): id/title/body/at
    only, absent fields omitted (never null) — status, pushStatus,
    clientId and any future internal field stay server-side."""
    return {key: item[key] for key in ("id", "title", "body", "at")
            if key in item}


def _booking_stop_view(value):
    """Whitelisted kill-switch shape: exactly the three public
    fields, whatever else state may hold."""
    if not isinstance(value, dict):
        return _booking_stop_default()
    return {"stopped": value.get("stopped") is True,
            "message": value.get("message") if isinstance(
                value.get("message"), str) else "",
            "updatedAt": value.get("updatedAt") if isinstance(
                value.get("updatedAt"), str) else None}


class _DeadlineReader:
    """Item 74: absolute-deadline socket reader for request headers.

    The socket timeout alone is per-recv: a byte every 14 s against a
    15 s timeout held a handler thread forever, and 64 such dribbles
    exhausted every thread before the lanes ever saw a request.
    This wrapper bounds the WHOLE header block (and, once the path
    is known, the body) by one absolute deadline: every fill gets
    only the time remaining, so dribbling cannot extend it."""

    def __init__(self, handler, raw):
        self._handler = handler
        self._raw = raw
        self._buf = bytearray()

    def _fill(self, want=8192):
        handler = self._handler
        deadline = handler._deadline
        if deadline is None:
            started = handler._request_started or time.time()
            deadline = started + REQUEST_DEADLINE_S
        remaining = deadline - time.time()
        if remaining <= 0:
            raise TimeoutError("request_deadline")
        try:
            handler.connection.settimeout(
                min(handler.timeout, HTTP_TIMEOUT_S, remaining))
        except OSError:
            pass
        chunk = self._raw.read1(want)
        if chunk:
            self._buf += chunk
        return bool(chunk)

    def readline(self, size=-1):
        while True:
            idx = self._buf.find(b"\n")
            if idx >= 0:
                end = idx + 1
                if 0 <= size < end:
                    end = size
                line = bytes(self._buf[:end])
                del self._buf[:end]
                return line
            if 0 <= size <= len(self._buf):
                line = bytes(self._buf[:size])
                del self._buf[:size]
                return line
            if not self._fill():
                line = bytes(self._buf)
                self._buf.clear()
                return line

    def read1(self, size=-1):
        if self._buf:
            if size is None or size < 0:
                size = len(self._buf)
            chunk = bytes(self._buf[:size])
            del self._buf[:size]
            return chunk
        # Fill through the deadline, then hand back what arrived.
        if not self._fill(8192 if not size or size < 0 else size):
            return b""
        return self.read1(size)

    def read(self, size=-1):
        if size is None or size < 0:
            chunks = [bytes(self._buf)]
            self._buf.clear()
            while self._fill():
                chunks.append(bytes(self._buf))
                self._buf.clear()
            return b"".join(chunks)
        while len(self._buf) < size:
            if not self._fill():
                break
        chunk = bytes(self._buf[:size])
        del self._buf[:size]
        return chunk

    def close(self):
        try:
            self._raw.close()
        except Exception:
            pass


class Handler(BaseHTTPRequestHandler):
    # Bounded socket waits (element 20): a slow-loris client that
    # dribbles headers/body is cut at HTTP_TIMEOUT_S instead of
    # holding a handler thread forever.
    timeout = HTTP_TIMEOUT_S
    protocol_version = "HTTP/1.1"
    # Item 33: small JSON replies must not wait on Nagle/delayed-ACK
    # interaction (~41 ms -> ~0.3 ms measured in the audit).
    disable_nagle_algorithm = True
    _deadline = None
    _request_started = None
    _replied = False
    _admin_verified_digest = None

    def log_message(self, *args):
        pass

    def setup(self):
        super().setup()
        self._request_started = time.time()
        # Item 74: headers are read against an absolute deadline.
        self.rfile = _DeadlineReader(self, self.rfile)

    def handle_one_request(self):
        # Item 63 total deadline starts when header parsing starts,
        # not after it: a slow-loris header dribble counts against
        # the same budget as the body (checked in do_GET/do_POST
        # and enforced chunk-by-chunk in read_json).
        self._request_started = time.time()
        self._deadline = None
        self._replied = False
        self._admin_verified_digest = None
        try:
            self.connection.settimeout(self.timeout)
        except OSError:
            pass
        return super().handle_one_request()

    def _begin_deadline(self, path):
        limit = (BRIDGE_REQUEST_DEADLINE_S
                 if path.startswith("/bridge/")
                 else REQUEST_DEADLINE_S)
        started = self._request_started or time.time()
        self._deadline = started + limit
        return self._deadline

    def _remaining_s(self):
        if self._deadline is None:
            return REQUEST_DEADLINE_S
        return self._deadline - time.time()

    def reply(self, code, obj, headers=None):
        # Item 74: exactly one reply per request. An exception after
        # a 200 used to make _dispatch send a second response on the
        # same keep-alive connection, poisoning the next request.
        if self._replied:
            print("reply suppressed: already replied this request",
                  file=sys.stderr, flush=True)
            self.close_connection = True
            return
        self._replied = True
        # errors="replace": a legacy stored lone surrogate must not
        # turn this reply (or the 500 handler retrying it) into a
        # crash loop (item 42); new input rejects surrogates below.
        body = b"" if code == 204 else json.dumps(
            obj, ensure_ascii=False).encode("utf-8", "replace")
        self.send_response(code)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        # Item 62 V4: no CORS at all — every legitimate client is
        # the Android app (or the peer server), never a browser;
        # the old Access-Control-Allow-Origin: * let any web page
        # drive this API from a visitor's browser.
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header("Cache-Control", "no-store")
        self.send_header("Referrer-Policy", "no-referrer")
        for name, value in (headers or {}).items():
            self.send_header(name, str(value))
        self.send_header("Content-Length", str(len(body)))
        try:
            self.end_headers()
            self.wfile.write(body)
            self.wfile.flush()
        except (BrokenPipeError, ConnectionResetError, TimeoutError,
                OSError):
            self.close_connection = True

    # Item 42: a malformed body is an explicit error, never {}.
    # The old silent {} let an authenticated POST /admin/banner with
    # body "{broken" clear the live banner with clear-defaults, and
    # lone surrogates / NaN were stored or 500ed later. Returns the
    # dict, or None with self._json_error = (status, error) set; the
    # caller replies that error and touches no state.
    _json_error = None

    def read_json(self, limit=65536):
        self._json_error = None
        def fail(status, error):
            self._json_error = (status, error)
            self.close_connection = True
            return None
        # Item 62 V4: application/json required (415 otherwise).
        # Verified legitimate clients: both apps' Server.java and
        # the bridge sender always send
        # "application/json; charset=utf-8". Duplicate Content-Type
        # or Content-Length headers are refused outright — first-
        # vs-last header disagreement is a smuggling primitive.
        content_types = self.headers.get_all("Content-Type") or []
        if len(content_types) != 1:
            return fail(415, "unsupported_media_type")
        media = content_types[0].split(";")[0].strip().lower()
        if media != "application/json":
            return fail(415, "unsupported_media_type")
        if len(self.headers.get_all("Content-Length") or []) > 1:
            return fail(400, "invalid_json")
        if self.headers.get("Transfer-Encoding"):
            # Chunked bodies are not decoded here; refusing beats
            # reading zero bytes and acting on {} defaults.
            return fail(400, "invalid_json")
        try:
            length = int(self.headers.get("Content-Length", ""))
        except (TypeError, ValueError):
            return fail(400, "invalid_json")
        if length < 0:
            return fail(400, "invalid_json")
        if length > limit:
            # 413, not a misleading downstream field error. Never
            # drain an unbounded body; close so leftover bytes
            # cannot be parsed as the next request.
            return fail(413, "payload_too_large")
        if length == 0:
            return fail(400, "invalid_json")
        # Item 63: read in chunks against the TOTAL request
        # deadline, resetting the socket timeout to the remaining
        # budget each chunk — a dribbled body cannot stretch the
        # per-recv timeout indefinitely.
        chunks = []
        got = 0
        try:
            while got < length:
                remaining = self._remaining_s()
                if remaining <= 0:
                    return fail(408, "request_timeout")
                try:
                    self.connection.settimeout(
                        min(self.timeout, HTTP_TIMEOUT_S, remaining))
                except OSError:
                    pass
                chunk = self.rfile.read1(min(8192, length - got))
                if not chunk:
                    return fail(400, "invalid_json")
                chunks.append(chunk)
                got += len(chunk)
        except Exception:
            if self._remaining_s() <= 0:
                return fail(408, "request_timeout")
            return fail(400, "invalid_json")
        raw = b"".join(chunks)
        def reject_constant(_value):
            raise ValueError("non-JSON constant")
        def no_duplicate_keys(pairs):
            obj = {}
            for key, value in pairs:
                if key in obj:
                    raise ValueError("duplicate key")
                obj[key] = value
            return obj
        try:
            parsed = json.loads(
                raw, parse_constant=reject_constant,
                object_pairs_hook=no_duplicate_keys)
        except Exception:
            return fail(400, "invalid_json")
        if not isinstance(parsed, dict):
            return fail(400, "invalid_json")
        # Lone surrogates (\ud800) parse in Python but cannot be
        # UTF-8 encoded: stored, they poison every later reply.
        stack = [parsed]
        while stack:
            node = stack.pop()
            if isinstance(node, str):
                if re.search(r"[\ud800-\udfff]", node):
                    return fail(400, "invalid_json")
            elif isinstance(node, dict):
                stack.extend(node.keys())
                stack.extend(node.values())
            elif isinstance(node, list):
                stack.extend(node)
        return parsed

    def client_ip(self):
        """Real client IP behind Render's edge (verified element 18
        against Render's own docs: all public web-service traffic
        passes through Cloudflare + Render's load balancers, the app
        sees a proxy socket address, and Cloudflare adds
        CF-Connecting-IP with the true client — a client-supplied
        CF-Connecting-IP is rejected at the edge with HTTP 403
        (Cloudflare error 1000), never forwarded).

        Only CF-Connecting-IP is trusted. True-Client-IP was removed:
        it duplicates CF-Connecting-IP where the edge sets it and is
        a plain forgeable header where it does not. X-Forwarded-For
        is append-only — left entries are client-forgeable and the
        last entry is the Cloudflare egress address shared by many
        clients, so keying limits on it either trusts the client or
        buckets strangers together. Without CF-Connecting-IP (local
        dev, Render private network, health checks) the socket peer
        is the identity. Assumes Render's edge is the sole public
        ingress, true for this deployment; the raised residence-sized
        limits + never-reject-correct admin auth bound the damage if
        that assumption ever breaks."""
        value = (self.headers.get("CF-Connecting-IP") or "").strip()
        try:
            return str(ipaddress.ip_address(value))
        except ValueError:
            return self.client_address[0]

    def _admin_credential(self, given_b=None):
        """Presented credential bytes, or None when NO credential was
        presented (item 101): missing/empty header, a duplicated
        credential header, or an empty booking-stop body password
        with no header. given_b: password bytes already recovered by
        the caller (JSON body password, UTF-8 encoded). None = read
        the X-Admin-Password header: its bytes arrive latin-1-
        decoded, so re-encoding that way recovers the exact bytes
        sent (UTF-8 for a non-ASCII password)."""
        if given_b is None:
            headers = self.headers.get_all("X-Admin-Password") or []
            if len(headers) != 1 or not headers[0]:
                return None
            try:
                given_b = headers[0].encode("latin-1")
            except UnicodeEncodeError:
                given_b = headers[0].encode("utf-8", "ignore")
        return given_b or None

    def admin_ok(self, given_b=None):
        cred = self._admin_credential(given_b)
        if not cred or not _admin_password_configured():
            return False
        return _verify_admin_password(cred)

    def admin_guard(self, given_b=None):
        """True if the admin password is correct; otherwise replies
        401 after a fixed delay and returns False (element 18).

        The correct password is checked FIRST and is never refused —
        no lockout exists to refuse it with, so a stale saved password
        in the owner's app or a guessing CGNAT neighbour can no longer
        imprison the owner, and the correct path touches no counter or
        DB. A wrong password is recorded in the persistent global
        counter (distributed/concurrent guessing shares one ceiling
        and one alert, surviving Render sleep) and answered only after
        its globally-spaced fixed delay. Failures are logged (never
        the password) so guessing is visible in Render logs."""
        ip = self.client_ip()
        cred = self._admin_credential(given_b)
        if cred and _admin_password_configured():
            # Item 74: verify ONCE per request. The pre-body guard
            # and the branch guard used to each run PBKDF2-600k for
            # every admin POST. A digest of the verified credential
            # is cached for this request only; a different presented
            # credential is always verified fresh.
            digest = hashlib.sha256(cred).digest()
            if digest == self._admin_verified_digest or \
                    _verify_admin_password(cred):
                self._admin_verified_digest = digest
                with _guard_lock:
                    _admin_failures.pop(ip, None)
                return True
        now = time.time()
        if not cred:
            # Item 101: no credential presented is a probe, not a
            # guess. It must not feed the persistent guessing
            # counter/alert (one IP touching an admin path 20x/hour
            # used to fire a false "wrong password" push hourly and
            # write the DB per touch). In-memory probe count only,
            # same fixed delay + 401 shape as a wrong password.
            with _guard_lock:
                dq = _admin_probes.setdefault(ip, deque())
                cut = now - ADMIN_FAILURE_WINDOW_S
                while dq and dq[0] < cut:
                    dq.popleft()
                dq.append(now)
                probe_count = len(dq)
            print("admin probe (no credential) ip=%s count=%d"
                  % (ip, probe_count), file=sys.stderr, flush=True)
            if ADMIN_FAIL_DELAY_S > 0:
                time.sleep(min(ADMIN_FAIL_DELAY_S,
                               max(0.0, self._remaining_s())))
            self.close_connection = True
            self.reply(401, {"error": "unauthorized"})
            return False
        with _guard_lock:
            dq = _admin_failures.setdefault(ip, deque())
            cut = now - ADMIN_FAILURE_WINDOW_S
            while dq and dq[0] < cut:
                dq.popleft()
            dq.append(now)
            ip_count = len(dq)
        global_count, delay, alert = _record_admin_failure(now)
        print("admin auth failure ip=%s ip_count=%d global_count=%d" % (
            ip, ip_count, global_count), file=sys.stderr, flush=True)
        if alert:
            # Off-thread with retry + claim release (element 20):
            # the 401 delay is the throttle, FCM latency must not
            # add to it, and a failed push must not eat the alert.
            alert_count, alert_claim = alert
            _push_alert_async(
                "تنبيه محاولات دخول المسؤول",
                "سُجلت %d محاولة خاطئة لكلمة سر المسؤول في آخر "
                "ساعة. كلمتك الصحيحة ما زالت تعمل دائما؛ تحقق "
                "أنها ليست محاولة تخمين." % alert_count,
                None, alert_claim, "admin_alert",
                release=lambda claim=alert_claim:
                _release_admin_alert_claim(claim))
        if delay > 0:
            # Bounded by the total request deadline (item 63).
            time.sleep(min(delay, max(0.0, self._remaining_s())))
        self.close_connection = True
        self.reply(401, {"error": "unauthorized"})
        return False

    def do_OPTIONS(self):
        # No CORS (item 62): a browser preflight gets no
        # Access-Control-* grant and will not proceed; the app
        # never sends OPTIONS.
        self.reply(204, {}, {"Allow": "GET, POST, OPTIONS"})

    def _dispatch(self, handler):
        """Lane admission + total deadline + error mapping shared
        by GET/POST (items 62/63). Lane overflow: 429 before any
        password check, counter or DB touch, body unread so the
        connection closes."""
        path = urllib.parse.urlparse(self.path).path
        self._begin_deadline(path)
        lane = _lane_for_path(path)
        ip = self.client_ip()
        if lane is not None and not _lane_acquire(lane, ip):
            self.close_connection = True
            return self.reply(429, {"error": "rate_limited"},
                              {"Retry-After": 1})
        try:
            if self._remaining_s() <= 0 and path not in (
                    "/", "/health"):
                self.close_connection = True
                return self.reply(408, {"error": "request_timeout"})
            handler()
        except DbUnavailable:
            self.reply(503, {"error": "db_unavailable"})
        except Exception as exc:
            # Programming errors surface as 500 (element 20), logged
            # by type only — never masked as db_unavailable, never
            # leaked to the client.
            print("handler error:", type(exc).__name__,
                  file=sys.stderr, flush=True)
            self.reply(500, {"error": "internal"})
        finally:
            if lane is not None:
                _lane_release(lane, ip)

    def do_GET(self):
        self._dispatch(self._do_get)

    def do_POST(self):
        self._dispatch(self._do_post)

    def _do_get(self):
        path = urllib.parse.urlparse(self.path).path
        if path in ("/", "/health"):
            # Public health leaks nothing (element 20): no DB/FCM
            # configuration, no error strings. It reports process
            # liveness only — except unconfigured storage, which is
            # a deployment error that must fail loudly (503) rather
            # than silently write to an ephemeral file. A transient
            # Neon outage stays 200 so Render does not restart-loop
            # the process; detail lives behind admin auth below.
            if _storage_mode() == "unconfigured":
                return self.reply(503, {"ok": False,
                                        "service": "university-meals"})
            if _storage_mode() == "db" and not _db_ever_ok:
                # Item 68: DB configured but never succeeded since
                # boot = misconfiguration (wrong DATABASE_URL),
                # not a transient outage: 503 until the first
                # committed operation. After that first success a
                # later outage stays 200 (no Render restart loop).
                # Deploy note: confirm Render's health-check path
                # really is /health before relying on this signal.
                return self.reply(503, {"ok": False,
                                        "service": "university-meals"})
            return self.reply(200, {"ok": True,
                                    "service": "university-meals"})
        if path == "/admin/health":
            if not self.admin_guard():
                return
            if time.time() - _db_status["at"] > 60:
                db_probe()
            try:
                state_id = load_cached().get("_stateId")
            except Exception:
                state_id = None
            return self.reply(200, {
                "ok": _storage_mode() != "unconfigured",
                "storage": _storage_mode(),
                "dbOk": _db_status["ok"],
                "dbEverOk": _db_ever_ok,
                "dbError": _db_status.get("error"),
                "adminConfigured": _admin_password_configured(),
                # Item 106 adoption: copy stateId into the
                # EXPECTED_STATE_ID env var (different per service).
                "stateId": state_id,
                "expectedStateIdConfigured":
                    bool(_expected_state_id()),
                "configIssues": _startup_config_issues(),
                "fcm": bool(os.environ.get(
                    "FIREBASE_SERVICE_ACCOUNT_JSON"))})
        if path in ("/announcements", "/banner",
                    "/booking-status") and not _ip_allow(
                "public_get", self.client_ip(), PUBLIC_GET_PER_IP_MIN, 60):
            # App treats a failed fetch as "keep cached copy", so a 429
            # here never breaks the UI. /health stays exempt (Render).
            return self.reply(429, {"error": "rate_limited"},
                              {"Retry-After": 60})
        if path == "/announcements":
            items = [_public_announcement(a) for a in load_section(
                        "announcements", PUBLIC_SECTION_CACHE_S)
                     if isinstance(a, dict)
                     and a.get("status") == "sent"][-20:][::-1]
            return self.reply(200, {"announcements": items})
        if path == "/booking-status":
            # Kill-switch, public half: exactly the three
            # whitelisted fields. Short cache (5 s) + write
            # invalidation, so a stop lands quickly; per-server
            # state (wajabati has its own flag, never bridged).
            return self.reply(200, _booking_stop_view(
                load_section("bookingStop", 5)))
        if path == "/admin/announcements":
            if not self.admin_guard():
                return
            stored = load_section(
                "announcements", ADMIN_SECTION_CACHE_S)
            items = stored[::-1] if isinstance(stored, list) else []
            return self.reply(200, {"announcements": items})
        if path == "/banner":
            wilaya = urllib.parse.parse_qs(
                urllib.parse.urlparse(self.path).query).get("wilaya", [""])[0]
            b = load_section("banner", PUBLIC_SECTION_CACHE_S) or {}
            if not isinstance(b, dict):
                b = {}
            target = _clean_wilaya(b.get("wilaya", ""))
            show = bool(b.get("on") is True and b.get("text")
                        and (not target
                             or target == _clean_wilaya(wilaya)))
            return self.reply(200, {"banner": b if show else
                                    {"on": False, "text": "", "wilaya": target,
                                     "id": b.get("id", 0)}})
        if path == "/admin/banner":
            if not self.admin_guard():
                return
            b = load_section("banner", ADMIN_SECTION_CACHE_S) or {}
            return self.reply(200, {"banner": b})
        if path == "/admin/update-channel":
            # Trial channel: password first, always. Without it the
            # reply is the generic admin 401 — no hint that a trial
            # build, its version, or its URL exists. Fresh projected
            # read (no cache): the owner opens this right after
            # publishing a trial and must see exactly what is stored.
            if not self.admin_guard():
                return
            return self.reply(200, {"ok": True, "update":
                                    _admin_update_view(
                                        load_section("adminUpdate"))})
        if path == "/admin/support":
            if not self.admin_guard():
                return
            # Fresh projected load, not a cache: the admin opens
            # the inbox because a push just arrived, possibly
            # written by the other instance during a deploy overlap.
            # Only the support section crosses the wire (element 20).
            messages = load_section("supportMessages")
            if not isinstance(messages, list):
                messages = []
            # Newest activity first; the thread hash never leaves the
            # server (canReply is all the admin UI needs). Element 15
            # pagination: ?limit=&offset= with a count cap AND an
            # encoded-byte budget, so a flooded inbox returns an
            # explicit first page (hasMore/nextOffset) instead of one
            # huge reply the client silently truncated into an empty
            # inbox. A single oversized thread is returned whole as a
            # page of one — never cut mid-message.
            query = urllib.parse.parse_qs(
                urllib.parse.urlparse(self.path).query)
            # ?app=wajabati is the pink inbox; no app parameter is
            # the original app's inbox only (wajabati excluded by
            # default, see module docstring). Filtering happens
            # before pagination so limit/offset/total/unread all
            # describe the selected app's inbox.
            app, _explicit, app_ok = _requested_app(query)
            if not app_ok:
                return self.reply(400, {"error": "bad_app"})
            if BRIDGE_MERGE_INBOX and not _explicit:
                # Owner's unified inbox: own messages + mirrored
                # wajabati conversations (each labelled by its app/
                # source fields). Stats/installs stay separate;
                # ?app=wajabati still selects the pink inbox alone.
                messages = [m for m in messages
                            if isinstance(m, dict)]
            else:
                messages = [m for m in messages
                            if isinstance(m, dict)
                            and _support_record_app(m) == app]
            limit = _safe_int(query.get("limit", [""])[0],
                              1, SUPPORT_PAGE_MAX) \
                if query.get("limit") else SUPPORT_PAGE_DEFAULT
            offset = _safe_int(query.get("offset", [""])[0], 0, 10 ** 6)
            ordered = sorted(
                messages,
                key=lambda m: str(m.get("lastAt") or m.get("at") or ""),
                reverse=True)
            items = []
            size = 0
            for msg in ordered[offset:offset + limit]:
                view = _support_admin_view(msg)
                encoded = len(json.dumps(
                    view, ensure_ascii=False).encode("utf-8"))
                if items and size + encoded > SUPPORT_PAGE_BYTES:
                    break
                items.append(view)
                size += encoded
            next_offset = offset + len(items)
            has_more = next_offset < len(ordered)
            return self.reply(200, {
                "app": app,
                "messages": items,
                "unread": sum(1 for m in messages
                              if not m.get("read")),
                "total": len(ordered),
                "offset": offset,
                "limit": limit,
                "returned": len(items),
                "hasMore": has_more,
                "nextOffset": next_offset if has_more else None})
        if path == "/stats":
            if not self.admin_guard():
                return
            # ?app=wajabati is the pink app's stats; no app
            # parameter is the original app only (wajabati
            # excluded by default, see module docstring), so the
            # original admin screen keeps its own numbers.
            # Install-derived figures and supportUnread follow the
            # selected app; bookingHealth/banner/announcements
            # stay shared (no app tag in the client contract).
            app, _explicit, app_ok = _requested_app(
                urllib.parse.parse_qs(
                    urllib.parse.urlparse(self.path).query))
            if not app_ok:
                return self.reply(400, {"error": "bad_app"})
            data = load_cached()
            expiry_cut = time.time() - EXPIRY_DAYS * 86400
            live_installs = [
                inst for inst in data["installs"].values()
                if isinstance(inst, dict)
                and (_ts_of(inst.get("lastSeen")
                            or inst.get("firstSeen")) or 0)
                >= expiry_cut]
            installs_by_app = {"university-meals": 0, "wajabati": 0}
            for inst in live_installs:
                installs_by_app[_record_app(inst)] += 1
            installs = [inst for inst in live_installs
                        if _record_app(inst) == app]
            today = datetime.now(ALGIERS).date()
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
                if _algiers_date(inst.get("lastSeen", "")) == today:
                    active_today += 1
                try:
                    seen = datetime.fromisoformat(inst["lastSeen"]).timestamp()
                    if seen >= week_ago:
                        active_week += 1
                except Exception:
                    pass
            health = data.get("bookingHealth", [])
            # Item 98: headline health is identified installs only;
            # anonymous rows (one IP can mint them) are reported
            # separately and can never move the success rate.
            identified_health = [
                h for h in health
                if isinstance(h, dict) and h.get("install")]
            anon_health = [
                h for h in health
                if isinstance(h, dict) and not h.get("install")]
            def hsum(days, rows=None):
                cut = time.time() - days * 86400
                ok = partial = fail = skipped = 0
                for h in (identified_health if rows is None
                          else rows):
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
            for h in identified_health:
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
            # Element 26: installs with no residence yet are an
            # explicit row, so residence counts sum to the total
            # instead of percentages silently missing them.
            unknown_res = len(installs) - sum(residences_raw.values())
            if unknown_res > 0:
                residences["غير معروفة بعد"] = unknown_res
            return self.reply(200, {
                "app": app,
                "installsByApp": installs_by_app,
                "bookingHealth": {"today": hsum(1), "week": hsum(7),
                                  "anonToday": hsum(1, anon_health),
                                  "lastErrors": [{"error": k, "count": v}
                                                 for k, v in last_errors]},
                "banner": data.get("banner"),
                "totalInstalls": len(installs),
                "activeToday": active_today,
                "activeWeek": active_week,
                "versions": versions,
                "wilayas": wilayas,
                "residences": residences,
                "announcements": len(data["announcements"]),
                "supportUnread": _support_unread(
                    data, None if (BRIDGE_MERGE_INBOX
                                   and app == DEFAULT_APP)
                    else app),
            })
        return self.reply(404, {"error": "not_found"})

    def _do_bridge_post(self, path):
        """Server-to-server bridge (items 39/44): shared-secret auth
        FIRST (throttled failures, correct secret never delayed,
        non-ASCII header is a generic 401 not a 500), direction
        gating, then the body under its own bounded limit — a
        legitimate full-thread snapshot exceeds 64 KB and used to
        stop mirroring silently."""
        # Item 74: a disabled bridge refuses on the receive side
        # too. The secret alone used to authenticate receives even
        # with no peer configured / direction flags off, so turning
        # the bridge "off" in env never actually closed the door.
        if not _bridge_enabled():
            self.close_connection = True
            return self.reply(404, {"error": "bridge_disabled"})
        secret_headers = self.headers.get_all(
            "X-Bridge-Secret") or []
        given = secret_headers[0] if len(secret_headers) == 1 else ""
        if not _bridge_secret_ok(given):
            _ip_record("bridge_auth_fail", self.client_ip())
            delay = _bridge_auth_failure_delay()
            print("bridge auth failure ip=%s count=%d" % (
                self.client_ip(), _record_bridge_failure()),
                file=sys.stderr, flush=True)
            if delay > 0:
                time.sleep(min(delay,
                               max(0.0, self._remaining_s())))
            self.close_connection = True
            return self.reply(401, {"error": "unauthorized"})
        if not _bridge_receive_allowed(path):
            self.close_connection = True
            return self.reply(403, {"error": "bridge_direction"})
        body = self.read_json(limit=BRIDGE_BODY_MAX_BYTES)
        if body is None:
            status, error = self._json_error
            return self.reply(status, {"error": error})
        if path == "/bridge/support":
            snap = body.get("message")
            if not isinstance(snap, dict) or not snap.get("id"):
                return self.reply(400, {"error": "message_required"})
            claim_at = time.time()
            status, alert = transact(
                lambda data: _bridge_receive_support(
                    data, snap, claim_at))
            if status == "bad":
                return self.reply(400, {"error": "bad_message"})
            if status == "inbox_full":
                return self.reply(429, {"error": "inbox_full"},
                                  {"Retry-After": 3600})
            self.reply(200, {"ok": True, "status": status})
            if alert:
                _support_alert_push_async(alert, claim_at)
            return
        if path == "/bridge/support-reply":
            reply = body.get("reply")
            root_id = body.get("rootId")
            if not isinstance(reply, dict) or not reply.get("text") \
                    or not isinstance(root_id, str) \
                    or not INSTALL_ID_RE.match(root_id):
                return self.reply(400, {"error": "reply_required"})
            # Same limits as a direct admin reply (item 44: a
            # 5000-char bridged reply used to be stored verbatim).
            text = _clean_support_text(reply.get("text"))
            if not text:
                return self.reply(400, {"error": "reply_required"})
            if len(text) > SUPPORT_REPLY_MAX:
                return self.reply(400, {"error": "text_too_long"})
            reply_id = reply.get("id")
            if reply_id is not None and reply_id != "" and not (
                    isinstance(reply_id, str)
                    and INSTALL_ID_RE.match(reply_id)):
                return self.reply(400, {"error": "bad_reply_id"})
            at_iso, _ts = _clamp_bridge_ts(reply.get("at"),
                                          time.time())
            clean_reply = {
                "id": reply_id if isinstance(reply_id, str)
                and INSTALL_ID_RE.match(reply_id)
                else uuid.uuid4().hex,
                "from": "admin", "text": text,
                "at": at_iso or now_iso()}
            status, thread_hash = transact(
                lambda data: _bridge_receive_reply(
                    data, root_id, clean_reply))
            self.reply(200, {"ok": True, "status": status})
            if status == "ok" and thread_hash:
                _reply_push_async(clean_reply["id"], thread_hash)
            return
        if path == "/bridge/support-read":
            root_id = body.get("rootId")
            if not isinstance(root_id, str) \
                    or not INSTALL_ID_RE.match(root_id):
                return self.reply(400, {"error": "root_required"})
            if "read" in body and not isinstance(body["read"], bool):
                return self.reply(400, {"error": "bad_read"})
            want = body.get("read", True) is True
            def _mut(data):
                if _bridge_tombstoned(data, root_id):
                    return False, False
                for m in data["supportMessages"]:
                    if str(m.get("id")) in (
                            root_id, "wj-bridge-" + root_id):
                        changed = bool(m.get("read")) != want
                        m["read"] = want
                        return True, changed
                return False, False
            found = transact(_mut)
            return self.reply(200, {"ok": True, "found": found})
        if path == "/bridge/support-delete":
            root_id = body.get("rootId")
            if not isinstance(root_id, str) \
                    or not INSTALL_ID_RE.match(root_id):
                return self.reply(400, {"error": "root_required"})
            deleted = transact(
                lambda data: _bridge_receive_delete(
                    data, root_id, time.time()),
                allow_shrink=True)
            return self.reply(200, {"ok": True, "deleted": deleted})
        if path == "/bridge/announcement":
            ann = body.get("announcement")
            if not isinstance(ann, dict):
                return self.reply(400,
                                  {"error": "announcement_required"})
            ann_id = ann.get("id")
            title = ann.get("title")
            text = ann.get("body", "")
            if not isinstance(ann_id, (str, int)) \
                    or isinstance(ann_id, bool) \
                    or not _BRIDGE_ID_RE.match(str(ann_id)) \
                    or not isinstance(title, str) \
                    or not title.strip() or len(title.strip()) > 120 \
                    or not isinstance(text, str) \
                    or not text.strip() or len(text.strip()) > 1000:
                return self.reply(400, {"error": "bad_announcement"})
            status_in = ann.get("status") \
                if ann.get("status") in ("scheduled", "sent") \
                else "sent"
            at_iso, _ts = _clamp_bridge_ts(ann.get("at"),
                                          time.time())
            item = {"id": "bridge-" + str(ann_id),
                    "bridgeId": str(ann_id),
                    "bridgedFrom": "university-meals",
                    "title": title.strip(), "body": text.strip(),
                    "at": at_iso or now_iso(),
                    "status": status_in,
                    "pushStatus": "pending",
                    "nextAttemptAt": now_iso()}
            if status_in == "scheduled":
                when = parse_send_at(ann.get("sendAt"))
                # Item 62 rider: same sendAt horizon as a direct
                # announce — a bridged item scheduled years out
                # (or with a poisoned timestamp) is refused whole.
                if when is None or when.timestamp() \
                        > time.time() + MAX_SEND_AT_AHEAD_S:
                    return self.reply(
                        400, {"error": "bad_announcement"})
                item["sendAt"] = when.isoformat()
                item.pop("nextAttemptAt", None)
            # Item 41: an over-budget bridged announcement keeps
            # its in-app place but its push is marked failed up
            # front (scheduled items finalize at due time without
            # a network call) instead of retrying forever.
            if fcm_payload_bytes(item["title"], item["body"],
                                 item["id"]) > FCM_TOPIC_MAX_BYTES:
                item["pushStatus"] = "failed"
                item["lastError"] = "fcm_permanent:payload_too_large"
                item.pop("nextAttemptAt", None)
            def _mut_ann(data):
                if _bridge_tombstoned(data, "ann:" + str(ann_id)):
                    return "deleted", False
                for existing in data["announcements"]:
                    if existing.get("bridgeId") == item["bridgeId"]:
                        return "duplicate", False
                data["announcements"].append(item)
                data["announcements"] = data["announcements"][-50:]
                return "stored", True
            status = transact(_mut_ann)
            _wake_scheduler()
            return self.reply(200, {"ok": True, "status": status})
        if path == "/bridge/announcement-delete":
            ann_id = body.get("bridgeId")
            if not isinstance(ann_id, (str, int)) \
                    or isinstance(ann_id, bool) \
                    or not _BRIDGE_ID_RE.match(str(ann_id)):
                return self.reply(400, {"error": "id_required"})
            def _mut_del(data):
                before = len(data["announcements"])
                data["announcements"] = [
                    a for a in data["announcements"]
                    if str(a.get("bridgeId")) != str(ann_id)]
                deleted = len(data["announcements"]) < before
                changed = _bridge_tombstone_add(
                    data, "ann:" + str(ann_id)) or deleted
                return deleted, changed
            deleted = transact(_mut_del, allow_shrink=True)
            return self.reply(200, {"ok": True, "deleted": deleted})
        return self.reply(404, {"error": "not_found"})

    def _do_post(self):
        path = urllib.parse.urlparse(self.path).path
        if path.startswith("/bridge/"):
            return self._do_bridge_post(path)
        if path == "/admin/booking-stop":
            # Kill-switch, admin half: password in the JSON body
            # {password, stopped, message} (header also accepted).
            # The lane bounds this before the body is read; a wrong
            # password goes through the exact same spaced-delay +
            # persistent counter as every admin route — no bypass.
            body = self.read_json()
            if body is None:
                status, error = self._json_error
                return self.reply(status, {"error": error})
            raw_password = body.get("password")
            given_b = raw_password.encode("utf-8") \
                if isinstance(raw_password, str) and raw_password \
                else None
            if not self.admin_guard(given_b):
                return
            if not isinstance(body.get("stopped"), bool):
                return self.reply(400, {"error": "bad_stopped"})
            message = body.get("message", "")
            if not isinstance(message, str):
                return self.reply(400, {"error": "bad_message"})
            message = _clean_support_text(message)[:300]
            stop = {"stopped": body["stopped"], "message": message,
                    "updatedAt": now_iso()}

            def mutate_stop(data):
                data["bookingStop"] = dict(stop)
                return dict(stop), True

            return self.reply(200, dict(
                {"ok": True}, **transact(mutate_stop)))
        if path == "/admin/booking-run":
            # Emergency trigger: signal every app to run its normal
            # booking round now. Each phone still respects its own
            # selection, stop-all and manual cancels; booking is
            # tomorrow..+3, never same-day. Same admin guard.
            body = self.read_json()
            if body is None:
                status, error = self._json_error
                return self.reply(status, {"error": error})
            raw_password = body.get("password") if isinstance(body, dict) else None
            given_b = raw_password.encode("utf-8") \
                if isinstance(raw_password, str) and raw_password else None
            if not self.admin_guard(given_b):
                return
            run = {"id": int(time.time() * 1000), "at": now_iso()}
            def mutate_run(data):
                data["bookingRun"] = dict(run)
                return {"installs": len(data.get("installs", {}))}, True
            counts = transact(mutate_run)
            sent, detail = send_fcm(
                "تشغيل الحجز", "بدأ تشغيل الحجز التلقائي.",
                run["id"], FCM_TOPIC, "booking_run")
            return self.reply(200, {"ok": True, "run": run,
                                    "fcmSent": sent, "detail": detail,
                                    **counts})
        if _lane_for_path(path) == "admin":
            # Item 63: authenticate BEFORE reading the body — a
            # wrong-password flood no longer makes the server read
            # and parse a body per guess (the branch-level guard
            # below then re-checks the correct password, a no-op).
            if not self.admin_guard():
                return
        body = self.read_json()
        if body is None:
            status, error = self._json_error
            return self.reply(status, {"error": error})
        if path == "/delete-my-data":
            # Delete-my-data: installId is the only credential
            # (it is a random per-install secret the app holds).
            # Deletes the install record + its booking-health rows
            # (stored under the install hash). Support messages
            # carry NO installId by design and cannot be linked —
            # the response says so honestly instead of pretending.
            # Idempotent; rate-limited per IP (shared NAT sized).
            install_id = body.get("installId")
            if not isinstance(install_id, str) \
                    or not INSTALL_ID_RE.match(install_id):
                return self.reply(400, {"error": "bad_install_id"})
            if not _ip_allow("delete_my_data", self.client_ip(),
                             DELETE_MY_DATA_PER_IP_HOUR, 3600):
                return self.reply(429, {"error": "rate_limited"},
                                  {"Retry-After": 3600})
            ihash = _install_hash(install_id)

            def mutate_delete(data):
                existed = data["installs"].pop(install_id, None)
                before = len(data["bookingHealth"])
                data["bookingHealth"] = [
                    h for h in data["bookingHealth"]
                    if not (isinstance(h, dict)
                            and h.get("install") == ihash)]
                rows = before - len(data["bookingHealth"])
                return (bool(existed), rows), bool(existed or rows)

            deleted_install, deleted_rows = transact(
                mutate_delete, allow_shrink=True)
            _forget_installs([install_id])
            return self.reply(200, {
                "ok": True,
                "deletedInstall": deleted_install,
                "deletedBookingHealthRows": deleted_rows,
                "supportMessages": "not_linked_to_install"})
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
            ts_iso = datetime.fromtimestamp(now, timezone.utc).isoformat()
            updates = {}
            if isinstance(body.get("version"), (str, int)) \
                    and not isinstance(body.get("version"), bool) \
                    and str(body["version"]).strip():
                updates["version"] = str(body["version"]).strip()[:20]
            wilaya = _clean_wilaya(body.get("wilaya", ""))
            if wilaya:
                updates["wilaya"] = wilaya
            if isinstance(body.get("residence"), str) \
                    and body["residence"].strip():
                updates["residence"] = _strip_surrogates(
                    body["residence"]).strip()[:120]
            # App tag (item 103 rider): the server stamps its OWN
            # app; a body claim is ignored, so an unauthenticated
            # register/ping cannot mint installs into the sister
            # app's stats bucket. Each app now registers against
            # its own server, which stamps it correctly there.
            updates["app"] = OWN_APP
            # Ping-skip (element 20): a known install pinging with
            # unchanged fields and a recent lastSeen needs no DB
            # round-trip at all — stats freshness within hours is
            # plenty, and this was the server's most frequent
            # full-blob read+write. The token bucket still sheds
            # hammering. Cache entries expire in INSTALL_CACHE_TTL_S
            # so a delete on another instance is honoured promptly.
            cached = _install_cache_get(install_id)
            if cached is not None:
                seen = _ts_of(cached.get("lastSeen")) or 0
                if (0 <= now - seen < PING_SKIP_MAX_AGE_S
                        and all(cached.get(k) == v
                                for k, v in updates.items())):
                    stored = _take_ping_token(install_id)
                    return self.reply(200, {"ok": True,
                                            "stored": stored})
            # Changed known ping in DB mode: partial JSONB update,
            # no blob egress. Unknown installs fall through to the
            # full register transaction below.
            if (_storage_mode() == "db"
                    and _ping_tokens_available(install_id, now) >= 1):
                pinged = _ping_known_db(
                    install_id, dict(updates, lastSeen=ts_iso))
                if pinged is not None:
                    _take_ping_token(install_id)
                    _install_cache_put(install_id, pinged[0])
                    return self.reply(200, {"ok": True,
                                            "stored": True})

            def mutate(data):
                # Pure mutator (element 20): guard counters are
                # recorded by the caller after commit, so an
                # ambiguous-commit re-run cannot double-count.
                inst = data["installs"].get(install_id)
                if not isinstance(inst, dict):
                    inst = None
                alert = None
                evicted = []
                if inst is not None and inst.get("firstSeen") == ts_iso:
                    # Our own first attempt committed but the reply
                    # was lost: this is still a new install, and an
                    # alert claim stamped then is still owed.
                    hourly = _global_new_last_hour(data, now)
                    if (hourly >= GLOBAL_NEW_ALERT_PER_HOUR
                            and float(data.get(
                                "lastNewInstallAlertAt", 0) or 0) == now):
                        alert = hourly
                    return (True, alert, True, evicted,
                            dict(inst)), False
                if inst is None:
                    # New install: the only path that grows state, so it
                    # is the only IP-gated one — at residence/CGNAT-sized
                    # ceilings (element 18), so a shared address stops
                    # only machine-speed minting, never the 31st student.
                    # Shed = 200 stored:false; the app marks itself
                    # registered and later pings land here again until a
                    # window opens. The gating reads the locked state, so
                    # two instances cannot both slip past the same check
                    # on stale copies (per-IP windows stay per-process).
                    if (_ip_count("ip_new", ip, 3600, now)
                            >= IP_NEW_PER_HOUR
                            or _ip_count("ip_new", ip, 86400, now)
                            >= IP_NEW_PER_DAY):
                        return (False, None, False, evicted,
                                None), False
                    # Global hourly figure alerts, never blocks: one
                    # attacker must not hold a national kill switch over
                    # registration. Counted before eviction so cap churn
                    # cannot undercount it; claim under the state lock
                    # so two instances cannot both push; push after reply.
                    hourly = _global_new_last_hour(data, now) + 1
                    # Cap never refuses: evict expired/LRU (fake installs
                    # kept alive by pinging churn out, element 18).
                    evicted = _make_room_for_install(data, now)
                    if (hourly >= GLOBAL_NEW_ALERT_PER_HOUR
                            and now - float(
                                data.get("lastNewInstallAlertAt", 0) or 0)
                            >= NEW_INSTALL_ALERT_COOLDOWN_S):
                        data["lastNewInstallAlertAt"] = now
                        alert = hourly
                    inst = {"firstSeen": ts_iso}
                    data["installs"][install_id] = inst
                    is_new = True
                elif _ping_tokens_available(install_id, now) < 1:
                    # Known install hammering: shed this write, never
                    # IP-limit it (residence NAT is shared by design).
                    return (False, None, False, evicted, None), False
                else:
                    is_new = False
                inst["lastSeen"] = ts_iso
                inst.update(updates)
                # Store the app tag explicitly: wajabati when the
                # client sent it, the original app for a new/old
                # record with no known tag. A known stored tag is
                # kept when this ping sent no app field.
                inst["app"] = _record_app(inst)
                return (True, alert, is_new, evicted,
                        dict(inst)), True

            stored, alert, is_new, evicted, fields = transact(
                mutate, allow_shrink=True)
            if is_new and stored:
                _ip_record("ip_new", ip, now)
            elif stored:
                _take_ping_token(install_id)
            _forget_installs(evicted)
            if stored and fields:
                _install_cache_put(install_id, fields)
            self.reply(200, {"ok": True, "stored": stored})
            if alert:
                _push_alert_async(
                    "تنبيه تثبيتات جديدة",
                    "وصلت التثبيتات الجديدة إلى %d في آخر ساعة. "
                    "لم يُحجب أي طالب؛ تحقق إن كان انتشارا حقيقيا "
                    "أو إغراقا." % alert,
                    "lastNewInstallAlertAt", now)
            return
        if path == "/admin/delete-install":
            if not self.admin_guard():
                return
            def mutate(data):
                existed = data["installs"].pop(
                    str(body.get("installId", "")), None)
                return bool(existed), bool(existed)

            deleted = transact(mutate)
            if deleted:
                _forget_installs([str(body.get("installId", ""))])
            return self.reply(200, {"ok": True, "deleted": deleted})
        if path == "/admin/delete-announcement":
            if not self.admin_guard():
                return
            target = str(body.get("id", ""))

            def mutate(data):
                before = len(data["announcements"])
                gone = [a for a in data["announcements"]
                        if str(a.get("id")) == target]
                data["announcements"] = [
                    a for a in data["announcements"]
                    if str(a.get("id")) != target]
                deleted = len(data["announcements"]) < before
                changed = deleted
                if deleted and gone and not gone[0].get("bridgedFrom"):
                    changed = _bridge_tombstone_add(
                        data, "ann:" + target) or changed
                return deleted, changed

            deleted = transact(mutate)
            if deleted:
                _bridge_forward_announcement_delete(target)
            return self.reply(200, {"ok": True, "deleted": deleted})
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
            row_at = datetime.fromtimestamp(
                now, timezone.utc).isoformat()
            row = {
                "at": row_at, "outcome": outcome,
                "booked": _safe_int(body.get("booked"), 0, 99),
                "gaps": _safe_int(body.get("gaps"), 0, 99),
                "error": error,
                "wilaya": _clean_wilaya(body.get("wilaya", "")),
                "version": str(body.get("version", ""))[:20]
                if isinstance(body.get("version"), (str, int))
                and not isinstance(body.get("version"), bool)
                else ""}

            result = None
            if _storage_mode() == "db":
                result = _booking_report_db(row, install_id, ip, now)
            if result is None:
                def mutate(data):
                    inst = (data["installs"].get(install_id)
                            if INSTALL_ID_RE.match(install_id)
                            else None)
                    if not isinstance(data.get("bookingHealth"),
                                      list):
                        data["bookingHealth"] = []
                    res, health, stamps, dirty = \
                        _booking_report_apply(
                            data["bookingHealth"], inst,
                            {"est": data.get("lastAdminAlertAt", 0),
                             "new": data.get(
                                 "lastBookingNewAlertAt", 0)},
                            row, install_id, ip, now)
                    data["bookingHealth"] = health
                    if stamps["est"] != data.get(
                            "lastAdminAlertAt", 0):
                        data["lastAdminAlertAt"] = stamps["est"]
                    if stamps["new"] != data.get(
                            "lastBookingNewAlertAt", 0):
                        data["lastBookingNewAlertAt"] = stamps["new"]
                    return res, dirty
                result = transact(mutate)
            stored, alert, anon_stored = result
            if anon_stored and stored:
                _ip_record("anon_report", ip, now)
            # Reply first, push async (element 20): FCM latency
            # never delays the student's report acknowledgement.
            self.reply(200, {"ok": True, "stored": stored})
            if alert:
                alert_count, alert_tier = alert
                _push_alert_async(
                    "تنبيه فشل الحجز",
                    "فشل الحجز عند %d تثبيتات مختلفة في آخر ساعة. "
                    "تحقق من صحة الحجز." % alert_count,
                    "lastAdminAlertAt" if alert_tier == "est"
                    else "lastBookingNewAlertAt", now)
            return
        if path == "/admin/banner":
            if not self.admin_guard():
                return
            # Item 42: explicit typed keys. Missing/mistyped fields
            # used to fall through to the clear defaults, so a
            # truncated or {} body silently wiped the live banner.
            # The admin client always sends {on, text, wilaya}.
            if not isinstance(body.get("on"), bool) \
                    or not isinstance(body.get("text"), str) \
                    or not isinstance(body.get("wilaya"), (str, int)) \
                    or isinstance(body.get("wilaya"), bool):
                return self.reply(400, {"error": "bad_banner"})
            text = _strip_surrogates(body["text"]).strip()[:300]
            on = body["on"] and bool(text)
            # Element 22 + item 62: an invalid wilaya (0, 59-99,
            # "²", a thousand digits, embedded junk) is rejected,
            # never stored targeting nobody and never a 500. The
            # canonical form drops a leading zero so "05" matches
            # the "5" students report; "" means every wilaya.
            raw_w = body["wilaya"]
            if isinstance(raw_w, str) and not raw_w.strip():
                wilaya = ""
            else:
                wilaya = _clean_wilaya(raw_w)
                if not wilaya:
                    return self.reply(400, {"error": "bad_wilaya"})
            banner_id = int(time.time() * 1000)
            def mutate(data):
                data["banner"] = {"on": on, "text": text,
                                  "wilaya": wilaya,
                                  "id": banner_id}
                return dict(data["banner"]), True

            return self.reply(200, {"ok": True,
                                    "banner": transact(mutate)})
        if path == "/admin/update-channel":
            if not self.admin_guard():
                return
            # {"clear": true} or {"update": null} empties the channel;
            # otherwise the body (or its "update" member) is the trial
            # record. Invalid records are refused whole — the previous
            # channel content is never half-overwritten.
            if body.get("clear") is True or (
                    "update" in body and body["update"] is None):
                def clear(data):
                    had = data.get("adminUpdate") is not None
                    data["adminUpdate"] = None
                    return None, had
                return self.reply(200, {"ok": True,
                                        "update": transact(clear)})
            clean, field = _validate_admin_update(
                body.get("update", body))
            if clean is None:
                return self.reply(400, {
                    "error": "invalid_admin_update", "field": field})
            clean["updatedAt"] = now_iso()

            def mutate(data):
                data["adminUpdate"] = dict(clean)
                return _admin_update_view(data["adminUpdate"]), True

            return self.reply(200, {"ok": True,
                                    "update": transact(mutate)})
        if path == "/announce":
            if not self.admin_guard():
                return
            if not isinstance(body.get("title"), str) \
                    or not isinstance(body.get("body"), str):
                return self.reply(
                    400, {"error": "title_and_body_required"})
            title = _strip_surrogates(body["title"]).strip()[:120]
            text = _strip_surrogates(body["body"]).strip()[:1000]
            if not title or not text:
                return self.reply(400, {"error": "title_and_body_required"})
            # Item 41/51: byte budget at creation, explicit refusal.
            # The provisional id has the same digit count as the
            # stored one, so this is the exact wire size.
            wire = fcm_payload_bytes(
                title, text, int(time.time() * 1000))
            if wire > FCM_TOPIC_MAX_BYTES:
                # Item 56: honest refusal — nothing was stored,
                # nothing will appear in-app or be bridged.
                return self.reply(400, {
                    "error": "announcement_too_large",
                    "bytes": wire, "limit": FCM_TOPIC_MAX_BYTES,
                    "stored": False, "pushStatus": "not_stored"})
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
            # Item 33/51: optional clientId draft key. A retry with
            # the same key+content returns the stored announcement
            # (duplicate, no second push/bridge forward); the same
            # key with different content is a loud 409. No key =
            # old clients, accepted exactly as before.
            client_id = body.get("clientId")
            if client_id is not None and (
                    not isinstance(client_id, str)
                    or not INSTALL_ID_RE.match(client_id)):
                return self.reply(400, {"error": "bad_client_id"})
            # Immediate items are published at once (visible in the
            # app list) with pushStatus pending (element 20): the
            # scheduler pushes and retries with backoff until FCM
            # accepts, instead of the old mark-sent-then-push where
            # an FCM failure silently lost the notification.
            item = {"id": int(time.time() * 1000), "title": title,
                    "body": text, "at": now_iso(),
                    "status": "scheduled" if scheduled else "sent",
                    "pushStatus": "pending"}
            if scheduled:
                item["sendAt"] = when.isoformat()
            else:
                item["nextAttemptAt"] = now_iso()
            if client_id:
                item["clientId"] = client_id
            def mutate(data):
                # Dedupe by clientId first (item 33), then by id:
                # if a first attempt committed but the connection
                # died before we learned of it, _db_retry re-runs
                # this mutator on state that already holds the
                # item — appending again would duplicate it. A
                # distinct announce landing in the same millisecond
                # with other text gets its id bumped instead of
                # being swallowed.
                if client_id:
                    for existing in data["announcements"]:
                        if existing.get("clientId") != client_id:
                            continue
                        existing_when = parse_send_at(
                            existing.get("sendAt"))
                        same_send = (
                            (existing_when is None and not scheduled)
                            or (existing_when is not None
                                and when is not None
                                and abs(existing_when.timestamp()
                                        - when.timestamp()) < 1))
                        same = (
                            existing.get("title") == item["title"]
                            and existing.get("body") == item["body"]
                            and same_send)
                        if same:
                            return (dict(existing), True, False), False
                        return (None, False, True), False
                for existing in data["announcements"]:
                    if str(existing.get("id")) == str(item["id"]):
                        if (existing.get("title") == item["title"]
                                and existing.get("body") == item["body"]):
                            return (dict(existing), True, False), False
                        item["id"] += 1
                data["announcements"].append(item)
                data["announcements"] = data["announcements"][-50:]
                return (dict(item), False, False), True

            stored_item, duplicate, conflict = transact(mutate)
            if conflict:
                return self.reply(409, {
                    "error": "client_id_conflict"})
            _wake_scheduler()
            if not duplicate:
                _bridge_forward_announcement(stored_item)
            # Item 56: pushStatus is explicit at the top level so
            # the client can show "sending/failed" truthfully
            # instead of claiming "sent" before FCM accepts. It
            # mirrors the stored item (a duplicate retry reports
            # the original's real status, e.g. already sent).
            push_status = stored_item.get("pushStatus", "pending")
            if scheduled:
                return self.reply(200, {"ok": True, "scheduled": True,
                                        "duplicate": duplicate,
                                        "fcmSent": push_status == "sent",
                                        "pushStatus": push_status,
                                        "detail": "scheduled",
                                        "announcement": stored_item})
            # Queued, not yet pushed: the reply never waits on FCM
            # (element 20); pushStatus shows the outcome and
            # failures retry automatically.
            return self.reply(200, {"ok": True, "scheduled": False,
                                    "duplicate": duplicate,
                                    "fcmSent": push_status == "sent",
                                    "pushStatus": push_status,
                                    "detail": "queued",
                                    "announcement": stored_item})
        if path == "/support":
            # Student support message (element 10). Identity is opt-in
            # per message: name/matricule are stored only when the
            # client sends them, which it does only when the student
            # picked "send with my name and student number" — anonymous
            # is the default and stores no identity keys at all. No
            # installId is accepted here, so an anonymous message cannot
            # be linked to the anonymous install record.
            # Element 13: threadId is a random conversation secret the
            # app generated and keeps on the phone; only its hash is
            # stored. A known hash means this is a follow-up in that
            # conversation (identity fields are then ignored, so an
            # anonymous thread can never be de-anonymised by a later
            # send); an unknown hash opens a new conversation. A
            # malformed threadId is dropped, never stored raw: the
            # message still lands, just without a reply channel.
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
                    "text": text, "at": now_iso(), "read": False,
                    # Item 103: the SERVER stamps its own app and
                    # ignores any app claim in the body — direct
                    # /support is unauthenticated, so honouring
                    # app="wajabati" let anyone forge a wajabati
                    # badge/unread/bulk-delete scope on this server.
                    # Only the authenticated bridge mirror earns
                    # the sister badge (source="wajabati").
                    "app": OWN_APP}
            secret = str(body.get("threadId", ""))
            if THREAD_SECRET_RE.match(secret):
                item["threadHash"] = _thread_hash(secret)
            name = _clean_support_line(body.get("name"), 120)
            if name:
                item["name"] = name
            matricule = re.sub(r"[^A-Za-z0-9_-]", "",
                               _clean_support_line(
                                   body.get("matricule"), 64))[:32]
            if matricule:
                item["matricule"] = matricule
            # 2.8.13: place attached only with the identified
            # option (client-side decision, shown before send).
            # Cleaned like every identity field; absent/invalid
            # stores no key, so anonymous stays key-free. A
            # follow-up's identity fields are ignored by
            # _support_add, so a thread never gains place later.
            wilaya = _clean_wilaya(body.get("wilaya", ""))
            if wilaya:
                item["wilaya"] = wilaya
            residence = _clean_support_line(
                body.get("residence"), 120)
            if residence:
                item["residence"] = residence
            version = _clean_support_line(body.get("version"), 20)
            # 2.8.14 hidden identity: anonymous-display mode from
            # the explicit field or the "-a" version suffix the
            # client sends for older servers; identity fields
            # above are stored either way and withheld from the
            # admin inbox until a gated reveal.
            if version.endswith("-a"):
                item["anonymous"] = True
                version = version[:-2]
            if body.get("anonymous") is True:
                item["anonymous"] = True
            if version:
                item["version"] = version
            claim_at = time.time()
            status, alert, root_id = transact(
                lambda data: _support_add(data, item, claim_at))
            if status == "rate":
                return self.reply(429, {"error": "rate_limited"},
                                  {"Retry-After": 3600})
            if status == "inbox_full":
                return self.reply(429, {"error": "inbox_full"},
                                  {"Retry-After": 3600})
            if status == "thread_full":
                return self.reply(429, {"error": "thread_full"},
                                  {"Retry-After": 3600})
            if status == "blocked":
                return self.reply(
                    403, {"error": "conversation_blocked"})
            # Element 15: answer the student FIRST, push after. A
            # slow/failing FCM used to hold this reply hostage, so a
            # stored message looked like a failed send and the retry
            # (fresh UUID) duplicated it. Generic body only: the
            # student's text/identity never travels through FCM.
            self.reply(200, {"ok": True, "stored": True,
                             "duplicate": status == "duplicate",
                             "followup": status == "followup",
                             "id": root_id})
            if alert:
                _support_alert_push_async(alert, claim_at)
            _bridge_forward_support(root_id)
            return
        if path == "/support/replies":
            # Element 13: the phone presents the conversation secrets
            # it holds (POST body, never a URL, so secrets stay out of
            # logs) and reads back exactly those conversations. A
            # wrong/guessed secret matches nothing and the reply is an
            # empty list — no oracle for whether a conversation
            # exists. No identity, no installId, nothing to link.
            secrets = body.get("threads")
            if not isinstance(secrets, list):
                return self.reply(400, {"error": "threads_required"})
            if not _ip_allow("support_fetch", self.client_ip(),
                             SUPPORT_FETCH_PER_IP_HOUR, 3600):
                return self.reply(429, {"error": "rate_limited"},
                                  {"Retry-After": 3600})
            hashes = {_thread_hash(s) for s in secrets
                      [:SUPPORT_MAX_THREADS_FETCH]
                      if isinstance(s, str) and THREAD_SECRET_RE.match(s)}
            conversations = []
            if hashes:
                for msg in load_support_threads(hashes):
                    conversations.append(_support_student_view(msg))
            # Item 33: byte budget + hasMore/cursor, newest kept.
            # offset and cursor (last returned conversation id) are
            # both accepted; old clients send neither and ignore
            # the extra fields.
            offset = _safe_int(body.get("offset"), 0, 10 ** 6)
            cursor = body.get("cursor")
            if isinstance(cursor, str) and cursor:
                ordered_ids = [str(c.get("id")) for c in sorted(
                    conversations,
                    key=lambda c: str(c.get("lastAt")
                                      or c.get("at") or ""),
                    reverse=True)]
                if cursor in ordered_ids:
                    offset = ordered_ids.index(cursor) + 1
            page, has_more, next_offset = _support_replies_page(
                conversations, SUPPORT_REPLIES_BYTES, offset)
            return self.reply(200, {
                "conversations": page,
                "hasMore": has_more,
                "nextOffset": next_offset if has_more else None,
                "nextCursor": (str(page[-1].get("id"))
                               if has_more and page else None),
                "returned": len(page),
                "total": len(conversations)})
        if path == "/admin/support/reply":
            # Element 13: the developer answers one conversation. The
            # student is reached through their secret's hash — the
            # admin never sees the secret or (for anonymous threads)
            # any identity. Push after commit: generic wake-up to the
            # topic named after the hash, which only that student's
            # phone subscribed to; the reply text itself is fetched
            # from here, never sent through FCM.
            if not self.admin_guard():
                return
            text = _clean_support_text(body.get("text"))
            if not text:
                return self.reply(400, {"error": "text_required"})
            if len(text) > SUPPORT_REPLY_MAX:
                return self.reply(400, {"error": "text_too_long"})
            raw_reply_id = body.get("replyId")
            if raw_reply_id is not None and raw_reply_id != "" and not (
                    isinstance(raw_reply_id, str)
                    and INSTALL_ID_RE.match(raw_reply_id)):
                return self.reply(400, {"error": "bad_reply_id"})
            reply_id = raw_reply_id if isinstance(
                raw_reply_id, str) else ""
            reply = {"id": reply_id if INSTALL_ID_RE.match(reply_id)
                     else uuid.uuid4().hex,
                     "from": "admin", "text": text, "at": now_iso()}
            _target = str(body.get("id", ""))
            _bridge_root = None
            _stored_msgs = load_section("supportMessages")
            for _m in _stored_msgs if isinstance(
                    _stored_msgs, list) else []:
                if isinstance(_m, dict) and str(_m.get("id")) == _target:
                    _bridge_root = _m.get("bridgeRootId")
                    break
            status, thread_hash = transact(
                lambda data: _support_admin_reply(
                    data, _target, reply))
            if status == "not_found":
                return self.reply(404, {"error": "not_found"})
            if status == "no_channel":
                return self.reply(409, {"error": "no_reply_channel"})
            if status == "thread_full":
                return self.reply(429, {"error": "thread_full"},
                                  {"Retry-After": 3600})
            # Element 15: answer the admin first, push after (same
            # false-failure/duplicate trap as /support). ann_id
            # carries the reply id so the phone's bell item
            # (srv-<replyId>) dedupes against the fetch-on-open one.
            self.reply(200, {"ok": True,
                             "duplicate": status == "duplicate"})
            if status == "ok" and thread_hash:
                _reply_push_async(reply["id"], thread_hash)
            if status == "ok" and _bridge_root:
                _bridge_forward_reply(_bridge_root, reply)
            return
        if path == "/admin/support/reveal":
            # 2.8.14: reveal one anonymous-display identity.
            # Admin-only (admin_guard: password header/body with
            # the same delay/counter protections); the client
            # additionally gates the tap behind biometric or
            # password re-entry. The reveal is audit-logged.
            if not self.admin_guard():
                return
            target = str(body.get("id", ""))
            status, identity = transact(
                lambda data: _support_reveal_identity(
                    data, target, now_iso()))
            if status == "not_found":
                return self.reply(404, {"error": "not_found"})
            return self.reply(200, {"ok": True,
                                    "identity": identity})
        if path == "/admin/support/block":
            # 2.8.13 abuse handling: stop / un-stop one
            # conversation. Admin-only like every support action;
            # body {id, blocked: bool}. A stopped thread refuses
            # student follow-ups (403 conversation_blocked) but
            # stays readable/replyable/deletable here.
            if not self.admin_guard():
                return
            if not isinstance(body.get("blocked"), bool):
                return self.reply(400, {"error": "bad_blocked"})
            target = str(body.get("id", ""))
            status = transact(lambda data: _support_set_blocked(
                data, target, body["blocked"]))
            if status == "not_found":
                return self.reply(404, {"error": "not_found"})
            return self.reply(200, {"ok": True,
                                    "blocked": body["blocked"]})
        if path == "/admin/support/read":
            if not self.admin_guard():
                return
            # Optional body app="wajabati" scopes the action and
            # the returned unread count to that inbox; without it
            # the id alone selects the message (ids are unique
            # across both apps) and unread is the original app's,
            # matching GET /admin/support with no app parameter.
            app, app_explicit, app_ok = _requested_app(body)
            if not app_ok:
                return self.reply(400, {"error": "bad_app"})
            target = str(body.get("id", ""))
            if "read" in body and not isinstance(body["read"], bool):
                return self.reply(400, {"error": "bad_read"})
            want_read = body.get("read", True) is True

            def mutate(data):
                for m in data["supportMessages"]:
                    if str(m.get("id")) == target and (
                            not app_explicit
                            or _support_record_app(m) == app):
                        changed = bool(m.get("read")) != want_read
                        m["read"] = want_read
                        return ((True, _support_unread(data, app)),
                                changed)
                return (False, _support_unread(data, app)), False

            found, unread = transact(mutate)
            if found and target.startswith("wj-bridge-"):
                _bridge_forward_read(target[len("wj-bridge-"):],
                                     want_read)
            elif found and BRIDGE_FORWARD_SUPPORT:
                _bridge_forward_read(target, want_read)
            return self.reply(200, {"ok": True, "found": found,
                                    "app": app, "unread": unread})
        if path == "/admin/support/delete":
            if not self.admin_guard():
                return
            app, app_explicit, app_ok = _requested_app(body)
            if not app_ok:
                return self.reply(400, {"error": "bad_app"})
            target = str(body.get("id", ""))

            def mutate(data):
                root = None
                kept = []
                for m in data["supportMessages"]:
                    if str(m.get("id")) == target and (
                            not app_explicit
                            or _support_record_app(m) == app):
                        # Bridged conversation (39/44): tombstone
                        # locally, propagate to the peer below, so
                        # the mirror/source cannot resurrect it.
                        if m.get("bridgeRootId"):
                            root = str(m["bridgeRootId"])
                        elif BRIDGE_FORWARD_SUPPORT:
                            root = str(m.get("id"))
                        continue
                    kept.append(m)
                deleted = len(kept) < len(data["supportMessages"])
                data["supportMessages"] = kept
                changed = deleted
                if deleted and root:
                    changed = _bridge_tombstone_add(
                        data, root) or changed
                return (deleted, _support_unread(data, app),
                        root if deleted else None), changed

            deleted, unread, root = transact(mutate)
            if root:
                _bridge_forward_delete(root)
            return self.reply(200, {"ok": True, "deleted": deleted,
                                    "app": app, "unread": unread})
        if path == "/admin/support/bulk":
            # Element 15: one-action flood cleanup. Selector is an
            # explicit ids list OR scope all/read/unread; action is
            # delete/read/unread. allow_shrink: deleting every
            # support message on purpose must not trip the
            # catastrophic-wipe guard that protects stats. A scope
            # selector is confined to one app's inbox: body
            # app="wajabati" for the pink inbox, no app for the
            # original app's — one app's «delete all» can never
            # wipe the other app's messages.
            if not self.admin_guard():
                return
            app, app_explicit, app_ok = _requested_app(body)
            if not app_ok:
                return self.reply(400, {"error": "bad_app"})
            action = str(body.get("action", ""))
            if action not in ("delete", "read", "unread"):
                return self.reply(400, {"error": "bad_action"})
            raw_ids = body.get("ids")
            scope = str(body.get("scope", ""))
            if isinstance(raw_ids, list):
                ids = {str(i) for i in raw_ids[:1000]}
                scope = ""
            elif scope in ("all", "read", "unread"):
                ids = None
            else:
                return self.reply(400, {"error": "selector_required"})
            affected, unread, roots = transact(
                lambda data: _support_bulk(
                    data, action, ids, scope, app, app_explicit),
                allow_shrink=True)
            # Propagate bridged delete/read after commit (39/44)
            # through the durable outbox (item 75): ONE enqueue
            # transaction for the whole bulk, drained sequentially
            # — never 500 threads against the peer's lane limit.
            events = [
                ("/bridge/support-delete", {"rootId": root})
                if action == "delete" else
                ("/bridge/support-read",
                 {"rootId": root, "read": action == "read"})
                for root in roots[:SUPPORT_MAX_STORED]]
            if events:
                try:
                    _bridge_enqueue_many(events)
                except Exception as exc:
                    print("bridge bulk enqueue failed:",
                          type(exc).__name__, file=sys.stderr,
                          flush=True)
            return self.reply(200, {"ok": True, "affected": affected,
                                    "app": app, "unread": unread})
        return self.reply(404, {"error": "not_found"})


class BoundedThreadingHTTPServer(ThreadingHTTPServer):
    """Bounded handler threads (element 20): ThreadingHTTPServer
    spawns a thread per connection without limit, so a slow-loris
    flood could exhaust memory/threads. Beyond MAX_HANDLER_THREADS
    the connection is closed immediately; legitimate traffic (a
    few dozen students) never approaches the bound."""
    daemon_threads = True
    request_queue_size = 128

    def __init__(self, *args, **kwargs):
        self._slots = threading.BoundedSemaphore(
            max(1, MAX_HANDLER_THREADS))
        super().__init__(*args, **kwargs)

    def process_request(self, request, client_address):
        if not self._slots.acquire(blocking=False):
            # Item 33: slot exhaustion is an explicit 503 +
            # Retry-After, not a silent close the client cannot
            # distinguish from a network failure.
            body = b'{"error": "server_busy"}'
            response = (
                b"HTTP/1.1 503 Service Unavailable\r\n"
                b"Content-Type: application/json\r\n"
                b"Retry-After: 1\r\n"
                b"Content-Length: " + str(len(body)).encode()
                + b"\r\nConnection: close\r\n\r\n" + body)
            try:
                request.sendall(response)
                request.shutdown(socket.SHUT_WR)
                request.settimeout(0.2)
                try:
                    request.recv(4096)  # drain; avoid RST eating 503
                except OSError:
                    pass
            except OSError:
                pass
            request.close()
            return
        super().process_request(request, client_address)

    def process_request_thread(self, request, client_address):
        try:
            super().process_request_thread(request, client_address)
        finally:
            self._slots.release()


if __name__ == "__main__":
    # Item 68: named FATAL/WARN config report at startup (names
    # and presence only, never secret values), then serve what we
    # can — a config error must be loud, not a restart loop.
    port = _env_int("PORT", 10000, 1, 65535)
    _log_startup_config()
    if _storage_mode() != "unconfigured":
        threading.Thread(target=_scheduler_loop, daemon=True).start()
    BoundedThreadingHTTPServer(("0.0.0.0", port), Handler).serve_forever()
