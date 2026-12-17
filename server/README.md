# University Meals backend

Anonymous install stats + announcements + FCM push. No personal data.

Storage requires `DATABASE_URL` (Postgres/Neon). Local file storage is
explicit opt-in only: set `ALLOW_FILE_STORAGE=1` for local dev/tests;
without either, the server answers 503 instead of writing to an
ephemeral file. Public `/health` is liveness-only; DB/FCM detail is
behind admin auth at `/admin/health`.
