import base64
import hashlib
import hmac
import html as html_lib
import http.cookiejar
import ipaddress
import json
import os
import re
import secrets
import shutil
import socket
import tempfile
import threading
import time
import urllib.parse
import urllib.request
import uuid
from collections import defaultdict, deque
from fastapi import Depends, FastAPI, HTTPException, Request, WebSocket, WebSocketDisconnect
from fastapi.responses import FileResponse, HTMLResponse, JSONResponse, RedirectResponse, StreamingResponse
from pydantic import BaseModel
import yt_dlp

app = FastAPI(title="Reels Vault Media Parser")
_MEDIA_CACHE_DIR = os.path.join(tempfile.gettempdir(), "reels_vault_cache")
os.makedirs(_MEDIA_CACHE_DIR, exist_ok=True)

_RATE_BUCKETS: dict[str, deque[float]] = defaultdict(deque)
_RATE_LIMITED_PREFIXES = ("/auth/", "/admin/login", "/admin/2fa/", "/payments/submit", "/promos/validate", "/promos/redeem")


@app.middleware("http")
async def _rate_limit_middleware(request: Request, call_next):
    path = request.url.path
    if any(path.startswith(prefix) for prefix in _RATE_LIMITED_PREFIXES):
        client_ip = (request.headers.get("X-Forwarded-For") or (request.client.host if request.client else "unknown")).split(",")[0].strip()
        now = time.monotonic()
        bucket = _RATE_BUCKETS[f"{client_ip}:{path}"]
        while bucket and now - bucket[0] > 60.0:
            bucket.popleft()
        limit = 15 if path.startswith("/admin/") else 45
        if len(bucket) >= limit:
            return JSONResponse(status_code=429, content={"detail": "অতিরিক্ত রিকোয়েস্ট পাঠানো হয়েছে। অনুগ্রহ করে ১ মিনিট পর আবার চেষ্টা করুন।"})
        bucket.append(now)
    return await call_next(request)

_BROWSER_UA = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
    "(KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36"
)
_BOT_UA = "Mozilla/5.0 (compatible; Discordbot/2.0; +https://discordapp.com)"


class ParseRequest(BaseModel):
    url: str
    quality: str = "720p"


class BroadcastCreate(BaseModel):
    title: str = "Reels Vault আপডেট"
    body: str
    actionUrl: str = ""


class PromoCreate(BaseModel):
    code: str
    appliesTo: str = "both"  # "initial", "monthly", or "both"
    discountType: str = "percent"  # "percent" or "fixed"
    discountPercent: int = 100
    discountAmountBdt: int = 0
    durationDays: int = -1
    maxUses: int = 1
    isActive: bool = True
    purpose: str = ""


class PromoRedeem(BaseModel):
    code: str


class AuthSignupRequest(BaseModel):
    email: str
    password: str
    displayName: str = "User"
    deviceId: str = "local-device"
    promoCode: str = ""
    referralCodeUsed: str = ""
    uid: str = ""


class AuthLoginRequest(BaseModel):
    email: str
    password: str
    deviceId: str = "local-device"


class AuthProfileRequest(BaseModel):
    uid: str
    deviceId: str = "local-device"


class AuthRedeemPromoRequest(BaseModel):
    uid: str
    code: str


class AuthTrackShareRequest(BaseModel):
    uid: str


class AuthChangePasswordRequest(BaseModel):
    uid: str
    currentPassword: str
    newPassword: str


class AdminLoginRequest(BaseModel):
    email: str
    password: str


class AdminSignupRequest(BaseModel):
    email: str
    password: str
    displayName: str = "Admin"


class AdminUserUpdateRequest(BaseModel):
    isPaid: bool | None = None
    isLifetimeFree: bool | None = None
    isBanned: bool | None = None
    grantDays: int | None = None  # -1 = Lifetime, 0 = revoke, >0 = N days from now
    unlockOwnerDevice: bool = False


class PaymentSubmitRequest(BaseModel):
    uid: str
    method: str = "bKash"
    senderNumber: str
    trxId: str
    amountBdt: int = 0
    planType: str = "monthly"  # "initial", "monthly", "both"
    promoCode: str = ""


class PaymentActionRequest(BaseModel):
    action: str  # "approve" or "deny"
    durationDays: int = 30
    note: str = ""


class Admin2FAVerifyRequest(BaseModel):
    code: str


class Admin2FAToggleRequest(BaseModel):
    enabled: bool
    pin: str = ""


_DATA_DIR = os.path.dirname(os.path.abspath(__file__))
_BROADCASTS_FILE = os.path.join(_DATA_DIR, "broadcasts_data.json")
_CONFIG_FILE = os.path.join(_DATA_DIR, "remote_config.json")
_PROMOS_FILE = os.path.join(_DATA_DIR, "promos_data.json")
_USERS_FILE = os.path.join(_DATA_DIR, "users_data.json")
_DEVICES_FILE = os.path.join(_DATA_DIR, "devices_data.json")
_NOTIFS_FILE = os.path.join(_DATA_DIR, "admin_notifications.json")
_PAYMENTS_FILE = os.path.join(_DATA_DIR, "payments_data.json")
_ADMIN_SECURITY_FILE = os.path.join(_DATA_DIR, "admin_security.json")
_ADMIN_SECRET_FILE = os.path.join(_DATA_DIR, "admin_secret.key")


def _get_admin_secret() -> str:
    env_secret = (os.environ.get("RV_ADMIN_SECRET") or "").strip()
    if env_secret:
        return env_secret
    owner_hash = (os.environ.get("RV_OWNER_PASS_HASH") or "").strip()
    if owner_hash:
        return hashlib.sha256(b"rv_admin_secret:" + owner_hash.encode("utf-8")).hexdigest()[:32]
    if os.path.isfile(_ADMIN_SECRET_FILE):
        try:
            with open(_ADMIN_SECRET_FILE, "r", encoding="utf-8") as f:
                saved = f.read().strip()
                if saved:
                    return saved
        except OSError:
            pass
    generated = secrets.token_urlsafe(24)
    try:
        with open(_ADMIN_SECRET_FILE, "w", encoding="utf-8") as f:
            f.write(generated)
    except OSError:
        pass
    return generated


_ADMIN_SECRET = _get_admin_secret()


def require_admin(request: Request) -> None:
    provided = (request.headers.get("X-Admin-Key") or "").strip()
    if not provided or not hmac.compare_digest(provided, _ADMIN_SECRET):
        raise HTTPException(status_code=401, detail="Unauthorized: valid X-Admin-Key required")


def _validate_public_http_url(raw_url: str) -> str:
    clean = raw_url.strip()
    parsed = urllib.parse.urlparse(clean)
    if parsed.scheme not in ("http", "https") or not parsed.hostname:
        raise HTTPException(status_code=400, detail="Valid http/https URL required")
    host = parsed.hostname.lower()
    if host in ("localhost", "127.0.0.1", "::1", "0.0.0.0"):
        raise HTTPException(status_code=400, detail="Local/private URLs are not allowed")
    try:
        ip = ipaddress.ip_address(host)
        if ip.is_private or ip.is_loopback or ip.is_link_local or ip.is_reserved:
            raise HTTPException(status_code=400, detail="Private IP URLs are not allowed")
    except ValueError:
        try:
            resolved = socket.gethostbyname(host)
            ip = ipaddress.ip_address(resolved)
            if ip.is_private or ip.is_loopback or ip.is_link_local or ip.is_reserved:
                raise HTTPException(status_code=400, detail="Private network target not allowed")
        except OSError:
            pass
    return clean


_ENCRYPTED_FILES = {_USERS_FILE, _PAYMENTS_FILE, _PROMOS_FILE, _ADMIN_SECURITY_FILE}


def _data_cipher_keys() -> tuple[bytes, bytes]:
    master = (os.environ.get("RV_DATA_KEY") or _ADMIN_SECRET).encode("utf-8")
    enc_key = hashlib.sha256(b"rv-enc:" + master).digest()
    mac_key = hashlib.sha256(b"rv-mac:" + master).digest()
    return enc_key, mac_key


def _xor_keystream(enc_key: bytes, nonce: bytes, length: int) -> bytes:
    out = bytearray()
    counter = 0
    while len(out) < length:
        block = hashlib.sha256(enc_key + nonce + counter.to_bytes(4, "big")).digest()
        out.extend(block)
        counter += 1
    return bytes(out[:length])


def _encrypt_payload(raw_bytes: bytes) -> dict:
    enc_key, mac_key = _data_cipher_keys()
    nonce = os.urandom(16)
    stream = _xor_keystream(enc_key, nonce, len(raw_bytes))
    ct = bytes(a ^ b for a, b in zip(raw_bytes, stream))
    tag = hmac.new(mac_key, nonce + ct, hashlib.sha256).hexdigest()
    return {
        "_rv_enc": 1,
        "n": base64.b64encode(nonce).decode("ascii"),
        "c": base64.b64encode(ct).decode("ascii"),
        "t": tag,
    }


def _decrypt_payload(obj: dict) -> bytes | None:
    try:
        enc_key, mac_key = _data_cipher_keys()
        nonce = base64.b64decode(obj["n"])
        ct = base64.b64decode(obj["c"])
        expected_tag = hmac.new(mac_key, nonce + ct, hashlib.sha256).hexdigest()
        if not hmac.compare_digest(expected_tag, str(obj.get("t", ""))):
            return None
        stream = _xor_keystream(enc_key, nonce, len(ct))
        return bytes(a ^ b for a, b in zip(ct, stream))
    except Exception:
        return None


_CLOUD_PERSIST_FILES = {
    _USERS_FILE,
    _PROMOS_FILE,
    _PAYMENTS_FILE,
    _BROADCASTS_FILE,
    _CONFIG_FILE,
    _ADMIN_SECURITY_FILE,
    _DEVICES_FILE,
    _NOTIFS_FILE,
}
_CLOUD_BRANCH = (os.environ.get("RV_STATE_BRANCH") or "state").strip()
_CLOUD_LOCK = threading.Lock()
_CLOUD_SHAS: dict[str, str] = {}
_CLOUD_DIRTY: set[str] = set()
_CLOUD_TIMER: threading.Timer | None = None
_CLOUD_LOADED = False
_CLOUD_LAST_SYNC_MS = 0
_CLOUD_LAST_ERROR = ""


def _cloud_repo_and_token() -> tuple[str, str]:
    token = (os.environ.get("RV_GITHUB_TOKEN") or "").strip()
    repo = (os.environ.get("RV_GITHUB_REPO") or "edrisalidriseali/reels-vault-backend").strip()
    return repo, token


def _cloud_pull_all() -> None:
    global _CLOUD_LOADED, _CLOUD_LAST_SYNC_MS, _CLOUD_LAST_ERROR
    with _CLOUD_LOCK:
        if _CLOUD_LOADED:
            return
        _CLOUD_LOADED = True
    repo, token = _cloud_repo_and_token()
    if not token or not repo:
        return
    headers = {
        "Authorization": f"token {token}",
        "Accept": "application/vnd.github+json",
        "User-Agent": "ReelsVaultServer/1.0",
    }
    for path in _CLOUD_PERSIST_FILES:
        name = os.path.basename(path)
        url = f"https://api.github.com/repos/{repo}/contents/cloud_state/{name}?ref={_CLOUD_BRANCH}"
        try:
            req = urllib.request.Request(url, headers=headers)
            with urllib.request.urlopen(req, timeout=8) as resp:
                obj = json.loads(resp.read().decode("utf-8"))
            sha = obj.get("sha")
            content_b64 = obj.get("content", "")
            if sha:
                with _CLOUD_LOCK:
                    _CLOUD_SHAS[name] = sha
            if content_b64:
                raw_bytes = base64.b64decode(content_b64)
                with open(path, "wb") as f:
                    f.write(raw_bytes)
                _CLOUD_LAST_SYNC_MS = int(time.time() * 1000)
        except urllib.error.HTTPError as e:
            if e.code != 404:
                _CLOUD_LAST_ERROR = f"pull {name}: HTTP {e.code}"
        except Exception as e:
            _CLOUD_LAST_ERROR = f"pull {name}: {e}"


def _cloud_push_single(path: str) -> None:
    global _CLOUD_LAST_SYNC_MS, _CLOUD_LAST_ERROR
    repo, token = _cloud_repo_and_token()
    if not token or not repo or not os.path.isfile(path):
        return
    name = os.path.basename(path)
    url = f"https://api.github.com/repos/{repo}/contents/cloud_state/{name}"
    headers = {
        "Authorization": f"token {token}",
        "Accept": "application/vnd.github+json",
        "Content-Type": "application/json",
        "User-Agent": "ReelsVaultServer/1.0",
    }
    with open(path, "rb") as f:
        b64 = base64.b64encode(f.read()).decode("ascii")

    for attempt in range(2):
        with _CLOUD_LOCK:
            sha = _CLOUD_SHAS.get(name)
        if not sha:
            try:
                get_req = urllib.request.Request(f"{url}?ref={_CLOUD_BRANCH}", headers=headers)
                with urllib.request.urlopen(get_req, timeout=8) as resp:
                    sha = json.loads(resp.read().decode("utf-8")).get("sha")
                    if sha:
                        with _CLOUD_LOCK:
                            _CLOUD_SHAS[name] = sha
            except urllib.error.HTTPError:
                sha = None
            except Exception:
                sha = None

        body = {
            "message": f"Persist {name}",
            "content": b64,
            "branch": _CLOUD_BRANCH,
        }
        if sha:
            body["sha"] = sha
        try:
            req = urllib.request.Request(
                url,
                data=json.dumps(body).encode("utf-8"),
                headers=headers,
                method="PUT",
            )
            with urllib.request.urlopen(req, timeout=12) as resp:
                res = json.loads(resp.read().decode("utf-8"))
            new_sha = (res.get("content") or {}).get("sha")
            if new_sha:
                with _CLOUD_LOCK:
                    _CLOUD_SHAS[name] = new_sha
            _CLOUD_LAST_SYNC_MS = int(time.time() * 1000)
            _CLOUD_LAST_ERROR = ""
            return
        except urllib.error.HTTPError as e:
            if e.code == 409 and attempt == 0:
                with _CLOUD_LOCK:
                    _CLOUD_SHAS.pop(name, None)
                continue
            _CLOUD_LAST_ERROR = f"push {name}: HTTP {e.code}"
            return
        except Exception as e:
            _CLOUD_LAST_ERROR = f"push {name}: {e}"
            return


def _flush_cloud_dirty() -> None:
    with _CLOUD_LOCK:
        paths = list(_CLOUD_DIRTY)
        _CLOUD_DIRTY.clear()
    for p in paths:
        _cloud_push_single(p)


def _schedule_cloud_push(path: str) -> None:
    global _CLOUD_TIMER
    if path not in _CLOUD_PERSIST_FILES:
        return
    repo, token = _cloud_repo_and_token()
    if not token or not repo:
        return
    with _CLOUD_LOCK:
        _CLOUD_DIRTY.add(path)
        if _CLOUD_TIMER is not None:
            _CLOUD_TIMER.cancel()
        _CLOUD_TIMER = threading.Timer(1.5, _flush_cloud_dirty)
        _CLOUD_TIMER.daemon = True
        _CLOUD_TIMER.start()


@app.on_event("startup")
def _on_startup_cloud_sync() -> None:
    _cloud_pull_all()


_FILE_LOCK = threading.RLock()


def _load_json(path: str, default):
    if path in _CLOUD_PERSIST_FILES and not _CLOUD_LOADED:
        _cloud_pull_all()
    with _FILE_LOCK:
        try:
            if os.path.isfile(path):
                with open(path, "r", encoding="utf-8") as f:
                    parsed = json.load(f)
                if isinstance(parsed, dict) and parsed.get("_rv_enc") == 1:
                    raw = _decrypt_payload(parsed)
                    if raw is not None:
                        return json.loads(raw.decode("utf-8"))
                    return default
                return parsed
        except Exception:
            pass
    return default


def _save_json(path: str, data) -> None:
    with _FILE_LOCK:
        if path in _ENCRYPTED_FILES:
            raw_bytes = json.dumps(data, ensure_ascii=False).encode("utf-8")
            payload = _encrypt_payload(raw_bytes)
            with open(path, "w", encoding="utf-8") as f:
                json.dump(payload, f, ensure_ascii=False)
            _schedule_cloud_push(path)
            return
        with open(path, "w", encoding="utf-8") as f:
            json.dump(data, f, ensure_ascii=False, indent=2)
        _schedule_cloud_push(path)


def _hash_password(password: str, salt: str | None = None) -> str:
    salt_val = salt or secrets.token_hex(16)
    digest = hashlib.pbkdf2_hmac(
        "sha256", password.encode("utf-8"), salt_val.encode("utf-8"), 120_000
    ).hex()
    return f"{salt_val}${digest}"


def _verify_password(password: str, stored_hash: str) -> bool:
    if "$" not in stored_hash:
        return False
    salt_val, expected = stored_hash.split("$", 1)
    actual = hashlib.pbkdf2_hmac(
        "sha256", password.encode("utf-8"), salt_val.encode("utf-8"), 120_000
    ).hex()
    return hmac.compare_digest(actual, expected)


def _public_user_dict(u: dict) -> dict:
    return {
        "uid": u.get("uid", ""),
        "email": u.get("email", ""),
        "displayName": u.get("displayName", "User"),
        "activeDeviceId": u.get("activeDeviceId", ""),
        "trialEndsAt": u.get("trialEndsAt", int(time.time() * 1000)),
        "isPaid": bool(u.get("isPaid", False) or u.get("isOwner", False)),
        "paidExpiresAt": None if u.get("isOwner") else u.get("paidExpiresAt"),
        "isLifetimeFree": bool(u.get("isLifetimeFree", False) or u.get("isOwner", False)),
        "monthlyReferrals": int(u.get("monthlyReferrals", 0)),
        "referralSharesCount": int(u.get("referralSharesCount", 0)),
        "referralCode": u.get("referralCode", "RV-0000"),
        "isBanned": False if u.get("isOwner") else bool(u.get("isBanned", False)),
    }


def _generate_username_ref_code(display_name: str, email: str, existing_users: list) -> str:
    """Builds a unique uppercase referral code anchored to the user's name or email username."""
    raw_name = re.sub(r"[^A-Za-z0-9]", "", display_name or "").upper()
    if len(raw_name) < 2 or raw_name == "USER":
        local_part = (email or "").split("@")[0]
        raw_name = re.sub(r"[^A-Za-z0-9]", "", local_part).upper()
    prefix = (raw_name[:7] if len(raw_name) >= 2 else "USER")
    existing_codes = {str(u.get("referralCode", "")).upper() for u in existing_users}
    for _ in range(30):
        candidate = f"{prefix}-{secrets.randbelow(9000) + 1000}"
        if candidate not in existing_codes:
            return candidate
    return f"{prefix}-{uuid.uuid4().hex[:5].upper()}"


def _compute_promo_effect(promo_item: dict, trial_days: int, monthly_price_bdt: int = 0) -> tuple[bool, bool, int | None]:
    duration_days = int(promo_item.get("durationDays", 0))
    discount_type = promo_item.get("discountType", "percent")
    discount_percent = int(promo_item.get("discountPercent", 0))
    discount_amount_bdt = int(promo_item.get("discountAmountBdt", 0))
    applies_to = promo_item.get("appliesTo", "both")
    now_ms = int(time.time() * 1000)
    is_full_free = (discount_type == "percent" and discount_percent >= 100) or (
        discount_type == "fixed" and monthly_price_bdt > 0 and discount_amount_bdt >= monthly_price_bdt
    )
    if is_full_free and duration_days == -1:
        return True, True, None
    if is_full_free and duration_days > 0:
        return False, True, now_ms + duration_days * 86_400_000
    if is_full_free and applies_to == "monthly":
        return False, True, now_ms + 30 * 86_400_000
    if is_full_free and applies_to == "initial":
        return False, True, now_ms + trial_days * 86_400_000
    return False, False, None


@app.get("/", response_class=HTMLResponse)
def referral_download_page(ref: str = ""):
    cfg = get_remote_config()
    v_name = html_lib.escape(str(cfg.get("latestVersionName") or "1.0.33"))
    _, asset_size = _resolve_private_release_asset()
    size_label = f"{round(asset_size / (1024 * 1024), 1)} MB" if asset_size else "~58 MB"
    clean_ref = html_lib.escape(ref.strip().upper())
    ref_block = (
        f'<div class="ref-banner">'
        f'<div><span class="ref-label">আমন্ত্রণ কোড</span><strong id="refCode">{clean_ref}</strong></div>'
        f'<button type="button" class="copy-btn" onclick="copyRef(this)">কপি করুন</button>'
        f'</div>'
        if clean_ref
        else ""
    )
    return f"""<!doctype html>
<html lang="bn">
<head>
  <meta charset="utf-8" />
  <meta name="viewport" content="width=device-width, initial-scale=1" />
  <title>ReelsVault — অফলাইন ভিডিও সেভার</title>
  <style>
    :root {{
      --bg: #0f1115;
      --surface: #171a21;
      --surface-2: #1f242e;
      --border: #2a303d;
      --text: #f3f4f6;
      --muted: #9ca3af;
      --accent: #e11d48;
      --accent-hover: #be123c;
    }}
    * {{ box-sizing: border-box; }}
    body {{
      margin: 0;
      font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, "Noto Sans Bengali", sans-serif;
      background: var(--bg);
      color: var(--text);
      line-height: 1.55;
      padding: 24px 16px 40px;
    }}
    .wrap {{
      max-width: 460px;
      margin: 0 auto;
    }}
    .card {{
      background: var(--surface);
      border: 1px solid var(--border);
      border-radius: 16px;
      padding: 24px;
    }}
    .app-head {{
      display: flex;
      align-items: center;
      gap: 14px;
      margin-bottom: 18px;
    }}
    .app-icon {{
      width: 60px;
      height: 60px;
      border-radius: 14px;
      background: #12141a;
      border: 1px solid var(--border);
      display: flex;
      align-items: center;
      justify-content: center;
      flex-shrink: 0;
    }}
    .app-title h1 {{
      margin: 0;
      font-size: 21px;
      font-weight: 700;
      letter-spacing: -0.2px;
    }}
    .app-sub {{
      margin-top: 2px;
      font-size: 13px;
      color: var(--muted);
    }}
    .meta-row {{
      display: grid;
      grid-template-columns: repeat(3, 1fr);
      gap: 8px;
      padding: 12px 0;
      margin-bottom: 18px;
      border-top: 1px solid var(--border);
      border-bottom: 1px solid var(--border);
      text-align: center;
    }}
    .meta-item strong {{
      display: block;
      font-size: 14px;
      color: var(--text);
    }}
    .meta-item span {{
      font-size: 11.5px;
      color: var(--muted);
    }}
    .ref-banner {{
      display: flex;
      align-items: center;
      justify-content: space-between;
      gap: 10px;
      background: var(--surface-2);
      border: 1px solid var(--border);
      border-radius: 12px;
      padding: 12px 14px;
      margin-bottom: 16px;
    }}
    .ref-label {{
      display: block;
      font-size: 11px;
      color: var(--muted);
    }}
    .ref-banner strong {{
      font-size: 15px;
      letter-spacing: 0.5px;
    }}
    .copy-btn {{
      background: #2b3240;
      color: var(--text);
      border: 1px solid var(--border);
      border-radius: 8px;
      padding: 7px 12px;
      font-size: 12.5px;
      font-weight: 600;
      cursor: pointer;
    }}
    .dl-btn {{
      display: flex;
      align-items: center;
      justify-content: center;
      gap: 8px;
      width: 100%;
      background: var(--accent);
      color: #fff;
      text-decoration: none;
      padding: 13px 18px;
      border-radius: 12px;
      font-weight: 700;
      font-size: 15px;
      transition: background 0.15s ease;
    }}
    .dl-btn:hover {{ background: var(--accent-hover); }}
    .platforms {{
      margin-top: 14px;
      font-size: 12.5px;
      color: var(--muted);
      text-align: center;
    }}
    .section {{
      margin-top: 16px;
      background: var(--surface);
      border: 1px solid var(--border);
      border-radius: 16px;
      padding: 18px 20px;
    }}
    .section h2 {{
      margin: 0 0 10px;
      font-size: 14.5px;
      font-weight: 700;
    }}
    .list {{
      margin: 0;
      padding-left: 18px;
      font-size: 13px;
      color: #d1d5db;
    }}
    .list li + li {{ margin-top: 6px; }}
    .foot {{
      margin-top: 18px;
      text-align: center;
      font-size: 12px;
      color: #6b7280;
    }}
  </style>
</head>
<body>
  <div class="wrap">
    <div class="card">
      <div class="app-head">
        <div class="app-icon">
          <svg width="34" height="34" viewBox="0 0 24 24" fill="none">
            <path d="M12 2L4 5.5V11.5C4 16.8 7.4 21.6 12 23C16.6 21.6 20 16.8 20 11.5V5.5L12 2Z" stroke="#f3f4f6" stroke-width="1.8" stroke-linejoin="round"/>
            <path d="M10 8.8L15.5 12L10 15.2V8.8Z" fill="#e11d48"/>
          </svg>
        </div>
        <div class="app-title">
          <h1>ReelsVault</h1>
          <div class="app-sub">অফলাইন শর্ট ভিডিও ও রিলস সেভার</div>
        </div>
      </div>

      <div class="meta-row">
        <div class="meta-item"><strong>v{v_name}</strong><span>ভার্সন</span></div>
        <div class="meta-item"><strong>{size_label}</strong><span>ফাইল সাইজ</span></div>
        <div class="meta-item"><strong>Android 8+</strong><span>সাপোর্ট</span></div>
      </div>

      {ref_block}

      <a class="dl-btn" href="/download/apk">
        <svg width="18" height="18" viewBox="0 0 24 24" fill="none">
          <path d="M12 3V15M12 15L7 10M12 15L17 10M4 19H20" stroke="#ffffff" stroke-width="2.1" stroke-linecap="round" stroke-linejoin="round"/>
        </svg>
        ReelsVault APK ডাউনলোড করুন
      </a>
      <div class="platforms">Facebook • YouTube • Instagram • TikTok • Threads • Reddit • LinkedIn</div>
    </div>

    <div class="section">
      <h2>কীভাবে ইনস্টল করবেন</h2>
      <ol class="list">
        <li>উপরের বাটনে চেপে <strong>ReelsVault.apk</strong> ডাউনলোড করুন।</li>
        <li>ফাইলে ট্যাপ করে <em>Install unknown apps</em> অনুমতি দিন।</li>
        <li>অ্যাপ খুলে সাইন-আপ করুন (আমন্ত্রণ কোড থাকলে বসিয়ে নিন)।</li>
      </ol>
    </div>

    <div class="foot">ReelsVault Official Release</div>
  </div>

  <script>
    function copyRef(btn) {{
      var code = document.getElementById('refCode').innerText;
      navigator.clipboard.writeText(code);
      btn.innerText = 'কপি হয়েছে';
      setTimeout(function() {{ btn.innerText = 'কপি করুন'; }}, 1800);
    }}
  </script>
</body>
</html>"""


_APK_ASSET_CACHE: dict = {"ts": 0.0, "asset_url": None, "size": None}


def _resolve_private_release_asset() -> tuple[str | None, int | None]:
    token = (os.environ.get("RV_GITHUB_TOKEN") or "").strip()
    repo = (os.environ.get("RV_GITHUB_REPO") or "").strip()
    if not token or not repo:
        return None, None
    now = time.time()
    if _APK_ASSET_CACHE.get("asset_url") and (now - float(_APK_ASSET_CACHE.get("ts", 0))) < 60:
        return _APK_ASSET_CACHE["asset_url"], _APK_ASSET_CACHE.get("size")
    req = urllib.request.Request(
        f"https://api.github.com/repos/{repo}/releases/latest",
        headers={
            "Authorization": f"Bearer {token}",
            "Accept": "application/vnd.github+json",
            "User-Agent": "ReelsVault-Backend",
        },
    )
    try:
        with urllib.request.urlopen(req, timeout=12) as resp:
            data = json.loads(resp.read().decode("utf-8", "ignore"))
        assets = data.get("assets") or []
        chosen = next((a for a in assets if str(a.get("name", "")).lower() == "reelsvault.apk"), None)
        if chosen is None:
            chosen = next((a for a in assets if str(a.get("name", "")).lower().endswith(".apk")), None)
        if chosen and chosen.get("url"):
            _APK_ASSET_CACHE["ts"] = now
            _APK_ASSET_CACHE["asset_url"] = chosen["url"]
            _APK_ASSET_CACHE["size"] = chosen.get("size")
            return chosen["url"], chosen.get("size")
    except Exception:
        pass
    return None, None


@app.get("/download/apk")
def download_apk():
    cfg = get_remote_config()
    external_url = (cfg.get("appDownloadUrl") or "").strip()
    # Stream APK directly through Render from the private GitHub Release so GitHub is never exposed.
    asset_url, asset_size = _resolve_private_release_asset()
    if asset_url and (not external_url or "/download/apk" in external_url or "github.com" in external_url.lower()):
        token = (os.environ.get("RV_GITHUB_TOKEN") or "").strip()
        req = urllib.request.Request(
            asset_url,
            headers={
                "Authorization": f"Bearer {token}",
                "Accept": "application/octet-stream",
                "User-Agent": "ReelsVault-Backend",
            },
        )
        try:
            upstream = urllib.request.urlopen(req, timeout=45)
        except Exception:
            upstream = None
        if upstream is not None:
            def _iter_apk():
                try:
                    while True:
                        chunk = upstream.read(65536)
                        if not chunk:
                            break
                        yield chunk
                finally:
                    try:
                        upstream.close()
                    except Exception:
                        pass

            headers = {
                "Content-Disposition": 'attachment; filename="ReelsVault.apk"',
                "Cache-Control": "no-store",
            }
            if asset_size:
                headers["Content-Length"] = str(asset_size)
            return StreamingResponse(
                _iter_apk(),
                media_type="application/vnd.android.package-archive",
                headers=headers,
            )

    if external_url.startswith("http") and "/download/apk" not in external_url:
        return RedirectResponse(external_url)

    for candidate in (
        os.path.join(_DATA_DIR, "ReelsVault.apk"),
        os.path.join(os.path.dirname(_DATA_DIR), "ReelsVault.apk"),
    ):
        if os.path.isfile(candidate):
            return FileResponse(
                candidate,
                media_type="application/vnd.android.package-archive",
                filename="ReelsVault.apk",
            )
    raise HTTPException(status_code=404, detail="APK file not found on server")


@app.get("/version")
def app_version_info(request: Request):
    cfg = get_remote_config()
    proto = request.headers.get("x-forwarded-proto") or request.url.scheme or "https"
    host = request.headers.get("host") or request.url.netloc
    return {
        "latestVersionCode": int(cfg.get("latestVersionCode", 33)),
        "latestVersionName": str(cfg.get("latestVersionName") or "1.0.33"),
        "updateNotes": str(cfg.get("updateNotes") or ""),
        "forceUpdate": bool(cfg.get("forceUpdate", False)),
        "downloadUrl": f"{proto}://{host}/download/apk",
    }


@app.get("/health")
def health():
    return {"status": "ok"}


@app.post("/admin/verify", dependencies=[Depends(require_admin)])
def verify_admin():
    return {"ok": True}


@app.post("/admin/login")
def admin_login(req: AdminLoginRequest):
    target_email = req.email.strip().lower()
    users = _load_json(_USERS_FILE, [])
    for u in users:
        if u.get("email", "").lower() == target_email and u.get("isAdmin") is True:
            if _verify_password(req.password, u.get("passwordHash", "")):
                return {
                    "ok": True,
                    "adminKey": _ADMIN_SECRET,
                    "email": u.get("email"),
                    "displayName": u.get("displayName"),
                }
    raise HTTPException(status_code=401, detail="ভুল অ্যাডমিন ইমেইল অথবা পাসওয়ার্ড।")


@app.post("/admin/signup", dependencies=[Depends(require_admin)])
def admin_signup(req: AdminSignupRequest):
    clean_email = req.email.strip().lower()
    if "@" not in clean_email or len(req.password) < 6:
        raise HTTPException(status_code=400, detail="সঠিক ইমেইল এবং কমপক্ষে ৬ অক্ষরের পাসওয়ার্ড দিন।")
    users = _load_json(_USERS_FILE, [])
    for u in users:
        if u.get("email", "").lower() == clean_email:
            raise HTTPException(status_code=400, detail="এই ইমেইল দিয়ে আগেই অ্যাকাউন্ট তৈরি করা আছে।")
    now_ms = int(time.time() * 1000)
    new_admin = {
        "uid": f"admin_{uuid.uuid4().hex[:14]}",
        "email": clean_email,
        "displayName": req.displayName.strip() or "Admin",
        "passwordHash": _hash_password(req.password),
        "activeDeviceId": "",
        "trialEndsAt": 4102444800000,
        "isPaid": True,
        "paidExpiresAt": None,
        "isLifetimeFree": True,
        "monthlyReferrals": 0,
        "referralSharesCount": 0,
        "referralCode": f"RV-ADM{secrets.randbelow(900) + 100}",
        "isBanned": False,
        "isAdmin": True,
        "isOwner": False,
        "createdAtMs": now_ms,
    }
    users.insert(0, new_admin)
    _save_json(_USERS_FILE, users)
    return {
        "ok": True,
        "adminKey": _ADMIN_SECRET,
        "email": clean_email,
        "displayName": new_admin["displayName"],
    }


@app.post("/auth/signup")
def auth_signup(req: AuthSignupRequest):
    clean_email = req.email.strip().lower()
    if "@" not in clean_email or len(req.password) < 6:
        raise HTTPException(status_code=400, detail="সঠিক ইমেইল এবং কমপক্ষে ৬ অক্ষরের পাসওয়ার্ড দিন।")

    users = _load_json(_USERS_FILE, [])
    if any(u.get("email", "").lower() == clean_email for u in users):
        raise HTTPException(status_code=400, detail="এই ইমেইল দিয়ে আগেই অ্যাকাউন্ট তৈরি করা আছে।")

    cfg = get_remote_config()
    trial_days = int(cfg.get("trialDays", 7))
    reward_days = int(cfg.get("referralRewardDays", 30))
    waive_with_ref = bool(cfg.get("referralWaivesInitialFee", True))

    clean_promo = req.promoCode.strip().upper()
    promos = _load_json(_PROMOS_FILE, [])
    promo_item = None
    if clean_promo:
        promo_item = _find_valid_promo(promos, clean_promo)

    devices = _load_json(_DEVICES_FILE, {})
    device_id = (req.deviceId or "local-device").strip() or "local-device"
    device_known_in_users = any(
        (u.get("activeDeviceId") or "").strip() == device_id
        for u in users
    )
    device_used_trial = (device_id in devices) or device_known_in_users
    now_ms = int(time.time() * 1000)
    trial_ends_ms = now_ms if device_used_trial else now_ms + trial_days * 86_400_000

    is_lifetime = False
    is_paid = False
    paid_expires_ms = None
    monthly_price_bdt = int(cfg.get("monthlyPriceBdt", 30))
    if promo_item is not None:
        is_lifetime, is_paid, paid_expires_ms = _compute_promo_effect(promo_item, trial_days, monthly_price_bdt)
        if is_lifetime or is_paid:
            promo_item["usedCount"] = int(promo_item.get("usedCount", 0)) + 1
            _save_json(_PROMOS_FILE, promos)

    # Strict New-Account Referral Rule:
    # Only count when referral is enabled, email is brand new, AND physical deviceId has never had any account.
    # Pure APK downloads and logins into old accounts NEVER count as referrals.
    referral_enabled = bool(cfg.get("referralEnabled", True))
    ref_used = req.referralCodeUsed.strip().upper()
    counted_referrer = ""
    date_key = time.strftime("%Y-%m-%d", time.localtime())
    month_key = date_key[:7]
    if referral_enabled and not device_used_trial and ref_used:
        for u in users:
            if (
                u.get("referralCode", "").upper() == ref_used
                and u.get("email", "").lower() != clean_email
                and u.get("activeDeviceId", "") != device_id
            ):
                if u.get("referralMonth") != month_key:
                    u["monthlyReferrals"] = 0
                    u["referralMonth"] = month_key
                u["monthlyReferrals"] = int(u.get("monthlyReferrals", 0)) + 1
                u["totalReferrals"] = int(u.get("totalReferrals", 0)) + 1
                logs = u.get("referralLogs")
                if not isinstance(logs, list):
                    logs = []
                logs.insert(0, {
                    "email": clean_email,
                    "date": date_key,
                    "month": month_key,
                    "ts": now_ms,
                })
                u["referralLogs"] = logs[:100]
                counted_referrer = ref_used
                if waive_with_ref and not is_paid:
                    is_paid = True
                    paid_expires_ms = now_ms + reward_days * 86_400_000
                break

    req_uid = (req.uid or "").strip()
    uid = req_uid if (req_uid and not any(u.get("uid") == req_uid for u in users)) else uuid.uuid4().hex[:20]
    my_ref_code = _generate_username_ref_code(req.displayName, clean_email, users)
    new_user = {
        "uid": uid,
        "email": clean_email,
        "displayName": req.displayName.strip() or "User",
        "passwordHash": _hash_password(req.password),
        "activeDeviceId": device_id,
        "trialEndsAt": trial_ends_ms,
        "isPaid": is_paid,
        "paidExpiresAt": paid_expires_ms,
        "isLifetimeFree": is_lifetime,
        "monthlyReferrals": 0,
        "totalReferrals": 0,
        "referralMonth": month_key,
        "referralLogs": [],
        "referralSharesCount": 0,
        "shareByDate": {},
        "lastShareDate": "",
        "referralCode": my_ref_code,
        "referredBy": counted_referrer,
        "isBanned": False,
        "isAdmin": False,
        "isOwner": False,
        "createdAtMs": now_ms,
    }
    users.insert(0, new_user)
    _save_json(_USERS_FILE, users)

    if not device_used_trial:
        devices[device_id] = {"firstUid": uid, "createdAtMs": now_ms}
        _save_json(_DEVICES_FILE, devices)

    notifs = _load_json(_NOTIFS_FILE, [])
    notifs.insert(0, {
        "type": "new_signup",
        "title": "নতুন ইউজার যুক্ত হয়েছে",
        "body": f"{clean_email} অ্যাপে সাইন-আপ করেছে।",
        "createdAtMs": now_ms,
    })
    if len(users) == 9000:
        notifs.insert(0, {
            "type": "threshold_9000",
            "title": "সতর্কবার্তা: ৯,০০০ ইউজার পূর্ণ!",
            "body": "মোট ইউজার সংখ্যা ৯,০০০-এ পৌঁছেছে।",
            "createdAtMs": now_ms,
        })
    _save_json(_NOTIFS_FILE, notifs[:50])

    return {"profile": _public_user_dict(new_user)}


@app.post("/auth/login")
def auth_login(req: AuthLoginRequest):
    clean_email = req.email.strip().lower()
    device_id = (req.deviceId or "local-device").strip() or "local-device"
    users = _load_json(_USERS_FILE, [])
    for u in users:
        if u.get("email", "").lower() == clean_email:
            if not _verify_password(req.password, u.get("passwordHash", "")):
                raise HTTPException(status_code=401, detail="ইমেইল বা পাসওয়ার্ড সঠিক নয়।")
            if u.get("isOwner"):
                locked_dev = (u.get("ownerLockedDeviceId") or "").strip()
                if locked_dev and device_id != "local-device" and locked_dev != device_id:
                    raise HTTPException(
                        status_code=403,
                        detail="এই পার্সোনাল ওনার অ্যাকাউন্টটি শুধুমাত্র অনুমোদিত ডিভাইসে লক করা আছে।",
                    )
                if not locked_dev and device_id != "local-device":
                    u["ownerLockedDeviceId"] = device_id
            u["activeDeviceId"] = device_id
            _save_json(_USERS_FILE, users)
            # Mark this device as having used an existing account so future signups on it cannot farm referrals.
            devices = _load_json(_DEVICES_FILE, {})
            if device_id not in devices:
                devices[device_id] = {"firstUid": u.get("uid", ""), "createdAtMs": int(time.time() * 1000)}
                _save_json(_DEVICES_FILE, devices)
            return {"profile": _public_user_dict(u)}
    raise HTTPException(status_code=404, detail="এই ইমেইলের কোনো অ্যাকাউন্ট পাওয়া যায়নি।")


@app.post("/auth/profile")
def auth_profile(req: AuthProfileRequest):
    users = _load_json(_USERS_FILE, [])
    for u in users:
        if u.get("uid") == req.uid:
            return {"profile": _public_user_dict(u)}
    raise HTTPException(status_code=404, detail="Profile not found")


@app.post("/auth/redeem_promo")
def auth_redeem_promo(req: AuthRedeemPromoRequest):
    code = req.code.strip().upper()
    promos = _load_json(_PROMOS_FILE, [])
    promo_item = _find_valid_promo(promos, code)
    cfg = get_remote_config()
    trial_days = int(cfg.get("trialDays", 7))
    monthly_price_bdt = int(cfg.get("monthlyPriceBdt", 30))
    is_lifetime, is_paid, paid_expires_ms = _compute_promo_effect(promo_item, trial_days, monthly_price_bdt)
    if not is_lifetime and not is_paid:
        raise HTTPException(status_code=400, detail="এই প্রমো কোডটি ১০০% ফ্রি আনলক দেয় না।")

    users = _load_json(_USERS_FILE, [])
    for u in users:
        if u.get("uid") == req.uid:
            promo_item["usedCount"] = int(promo_item.get("usedCount", 0)) + 1
            _save_json(_PROMOS_FILE, promos)
            if is_lifetime:
                u["isLifetimeFree"] = True
            if is_paid:
                u["isPaid"] = True
            if paid_expires_ms is not None:
                u["paidExpiresAt"] = paid_expires_ms
            _save_json(_USERS_FILE, users)
            return {"profile": _public_user_dict(u)}
    raise HTTPException(status_code=404, detail="User not found")


@app.post("/auth/track_share")
def auth_track_share(req: AuthTrackShareRequest):
    users = _load_json(_USERS_FILE, [])
    date_key = time.strftime("%Y-%m-%d", time.localtime())
    for u in users:
        if u.get("uid") == req.uid:
            u["referralSharesCount"] = int(u.get("referralSharesCount", 0)) + 1
            share_map = u.get("shareByDate")
            if not isinstance(share_map, dict):
                share_map = {}
            share_map[date_key] = int(share_map.get(date_key, 0)) + 1
            if len(share_map) > 90:
                for old_k in sorted(share_map.keys())[:-90]:
                    share_map.pop(old_k, None)
            u["shareByDate"] = share_map
            u["lastShareDate"] = date_key
            _save_json(_USERS_FILE, users)
            return {"ok": True}
    return {"ok": False}


@app.post("/auth/change_password")
def auth_change_password(req: AuthChangePasswordRequest):
    if len(req.newPassword) < 6:
        raise HTTPException(status_code=400, detail="নতুন পাসওয়ার্ড কমপক্ষে ৬ অক্ষরের হতে হবে।")
    users = _load_json(_USERS_FILE, [])
    for u in users:
        if u.get("uid") == req.uid:
            if not _verify_password(req.currentPassword, u.get("passwordHash", "")):
                raise HTTPException(status_code=401, detail="বর্তমান পাসওয়ার্ড সঠিক নয়।")
            u["passwordHash"] = _hash_password(req.newPassword)
            _save_json(_USERS_FILE, users)
            return {"ok": True}
    raise HTTPException(status_code=404, detail="User not found")


@app.get("/admin/stats", dependencies=[Depends(require_admin)])
def admin_stats():
    users = _load_json(_USERS_FILE, [])
    notifs = _load_json(_NOTIFS_FILE, [])
    payments = _load_json(_PAYMENTS_FILE, [])
    paid_or_vip = sum(1 for u in users if u.get("isPaid") or u.get("isLifetimeFree") or u.get("isOwner"))
    total_refs = sum(int(u.get("monthlyReferrals", 0)) for u in users)
    total_shares = sum(int(u.get("referralSharesCount", 0)) for u in users)
    pending_payments = sum(1 for p in payments if p.get("status") == "pending")
    return {
        "totalUsers": len(users),
        "paidOrVip": paid_or_vip,
        "totalRefs": total_refs,
        "totalShares": total_shares,
        "pendingPayments": pending_payments,
        "notifications": notifs[:15],
    }


@app.get("/admin/users", dependencies=[Depends(require_admin)])
def admin_list_users():
    users = _load_json(_USERS_FILE, [])
    return {
        "items": [
            {
                **_public_user_dict(u),
                "isOwner": bool(u.get("isOwner", False)),
                "referralMonth": u.get("referralMonth", ""),
                "totalReferrals": int(u.get("totalReferrals", u.get("monthlyReferrals", 0))),
                "referralLogs": u.get("referralLogs", [])[:50],
                "shareByDate": u.get("shareByDate", {}),
                "lastShareDate": u.get("lastShareDate", ""),
            }
            for u in users
        ]
    }


@app.post("/admin/users/{uid}/update", dependencies=[Depends(require_admin)])
def admin_update_user(uid: str, req: AdminUserUpdateRequest):
    users = _load_json(_USERS_FILE, [])
    now_ms = int(time.time() * 1000)
    for u in users:
        if u.get("uid") == uid:
            if u.get("isOwner"):
                if req.unlockOwnerDevice:
                    u["ownerLockedDeviceId"] = ""
                    _save_json(_USERS_FILE, users)
                    return {"profile": _public_user_dict(u)}
                raise HTTPException(status_code=400, detail="ওনার অ্যাকাউন্টের আনলিমিটেড ফ্রি স্ট্যাটাস পরিবর্তন করা যাবে না।")
            if req.grantDays is not None:
                if req.grantDays == -1:
                    u["isPaid"] = True
                    u["isLifetimeFree"] = True
                    u["paidExpiresAt"] = None
                elif req.grantDays <= 0:
                    u["isPaid"] = False
                    u["isLifetimeFree"] = False
                    u["paidExpiresAt"] = None
                else:
                    u["isPaid"] = True
                    u["isLifetimeFree"] = False
                    u["paidExpiresAt"] = now_ms + req.grantDays * 86_400_000
            if req.isPaid is not None:
                u["isPaid"] = req.isPaid
            if req.isLifetimeFree is not None:
                u["isLifetimeFree"] = req.isLifetimeFree
            if req.isBanned is not None:
                u["isBanned"] = req.isBanned
            _save_json(_USERS_FILE, users)
            return {"profile": _public_user_dict(u)}
    raise HTTPException(status_code=404, detail="User not found")


@app.get("/broadcasts")
def list_broadcasts():
    items = _load_json(_BROADCASTS_FILE, [])
    return {"items": items[:30]}


_BROADCAST_CLIENTS: set[WebSocket] = set()


@app.websocket("/ws/broadcasts")
async def ws_broadcasts(ws: WebSocket):
    await ws.accept()
    _BROADCAST_CLIENTS.add(ws)
    try:
        while True:
            await ws.receive_text()
    except WebSocketDisconnect:
        pass
    except Exception:
        pass
    finally:
        _BROADCAST_CLIENTS.discard(ws)


@app.post("/broadcasts", dependencies=[Depends(require_admin)])
async def create_broadcast(req: BroadcastCreate):
    body = req.body.strip()
    if not body:
        raise HTTPException(status_code=400, detail="Message body required")
    items = _load_json(_BROADCASTS_FILE, [])
    item = {
        "id": uuid.uuid4().hex[:12],
        "title": req.title.strip() or "Reels Vault আপডেট",
        "body": body,
        "actionUrl": req.actionUrl.strip(),
        "createdAtMs": int(time.time() * 1000),
    }
    items.insert(0, item)
    _save_json(_BROADCASTS_FILE, items[:50])

    dead: list[WebSocket] = []
    payload = json.dumps(item, ensure_ascii=False)
    for client in list(_BROADCAST_CLIENTS):
        try:
            await client.send_text(payload)
        except Exception:
            dead.append(client)
    for d in dead:
        _BROADCAST_CLIENTS.discard(d)
    return item


@app.delete("/broadcasts/{bid}", dependencies=[Depends(require_admin)])
def delete_broadcast(bid: str):
    items = _load_json(_BROADCASTS_FILE, [])
    items = [x for x in items if x.get("id") != bid]
    _save_json(_BROADCASTS_FILE, items)
    return {"ok": True}


def _ensure_owner_seeded() -> None:
    """Seeds the owner account cleanly from RV_OWNER_PASS_HASH on ephemeral hosts."""
    owner_hash = (os.environ.get("RV_OWNER_PASS_HASH") or "").strip()
    owner_email = (os.environ.get("RV_OWNER_EMAIL") or "abdfag8@gmail.com").strip().lower()
    if not owner_hash:
        return
    users = _load_json(_USERS_FILE, [])
    if any(u.get("email", "").lower() == owner_email for u in users):
        return
    users.insert(0, {
        "uid": "owner_fazlul_01",
        "email": owner_email,
        "displayName": "fazlul haque",
        "passwordHash": owner_hash,
        "activeDeviceId": "",
        "trialEndsAt": 4102444800000,
        "isPaid": True,
        "paidExpiresAt": None,
        "isLifetimeFree": True,
        "monthlyReferrals": 0,
        "totalReferrals": 0,
        "referralMonth": time.strftime("%Y-%m", time.localtime()),
        "referralLogs": [],
        "referralSharesCount": 0,
        "shareByDate": {},
        "lastShareDate": "",
        "referralCode": "RV-OWNER1",
        "isBanned": False,
        "isAdmin": True,
        "isOwner": True,
        "createdAtMs": int(time.time() * 1000),
    })
    _save_json(_USERS_FILE, users)


_ensure_owner_seeded()


@app.get("/config")
def get_remote_config():
    defaults = {
        "referralEnabled": True,
        "referralThreshold": int(os.environ.get("RV_DEFAULT_REF_THRESHOLD", "5")),
        "referralRewardDays": 30,
        "referralBaseUrl": (os.environ.get("RV_PUBLIC_URL") or "https://rv-app.onrender.com").strip(),
        "initialFeeBdt": 100,
        "referralWaivesInitialFee": True,
        "trialDays": 7,
        "monthlyPriceBdt": 30,
        "monthlyPriceUsd": 5,
        "bkashNumber": "01302927167",
        "nagadNumber": "01302927167",
        "rocketNumber": "",
        "whatsappNumber": "+8801302927167",
        "tutorialVideoUrl": "",
        "noticeMessage": "",
        "appDownloadUrl": "",
        "latestVersionCode": 33,
        "latestVersionName": "1.0.33",
        "updateNotes": "",
        "forceUpdate": False,
    }
    loaded = _load_json(_CONFIG_FILE, {})
    if isinstance(loaded, dict):
        defaults.update(loaded)
    return defaults


@app.get("/promos", dependencies=[Depends(require_admin)])
def list_promos():
    return {"items": _load_json(_PROMOS_FILE, [])}


@app.post("/promos", dependencies=[Depends(require_admin)])
def create_promo(req: PromoCreate):
    code = req.code.strip().upper()
    if not code:
        raise HTTPException(status_code=400, detail="Promo code required")
    items = _load_json(_PROMOS_FILE, [])
    existing = next((x for x in items if x.get("code") == code), None)
    items = [x for x in items if x.get("code") != code]
    discount_type = req.discountType if req.discountType in ("percent", "fixed") else "percent"
    item = {
        "code": code,
        "appliesTo": req.appliesTo if req.appliesTo in ("initial", "monthly", "both") else "both",
        "discountType": discount_type,
        "discountPercent": max(0, min(100, req.discountPercent)),
        "discountAmountBdt": max(0, req.discountAmountBdt),
        "durationDays": req.durationDays,
        "maxUses": max(1, req.maxUses),
        "usedCount": int(existing.get("usedCount", 0)) if existing else 0,
        "isActive": req.isActive,
        "purpose": req.purpose.strip(),
        "createdAtMs": int(existing.get("createdAtMs", time.time() * 1000)) if existing else int(time.time() * 1000),
    }
    items.insert(0, item)
    _save_json(_PROMOS_FILE, items)
    return item


@app.post("/promos/{code}/toggle", dependencies=[Depends(require_admin)])
def toggle_promo(code: str):
    target = code.strip().upper()
    items = _load_json(_PROMOS_FILE, [])
    for item in items:
        if item.get("code") == target:
            item["isActive"] = not bool(item.get("isActive", True))
            _save_json(_PROMOS_FILE, items)
            return item
    raise HTTPException(status_code=404, detail="কুপন কোড পাওয়া যায়নি।")


@app.post("/payments/submit")
def submit_manual_payment(req: PaymentSubmitRequest):
    trx_clean = req.trxId.strip().upper()
    sender_clean = req.senderNumber.strip()
    if len(trx_clean) < 4 or len(sender_clean) < 6:
        raise HTTPException(status_code=400, detail="সঠিক ট্রানজ্যাকশন আইডি এবং সেন্ডার নম্বর দিন।")
    users = _load_json(_USERS_FILE, [])
    user = next((u for u in users if u.get("uid") == req.uid), None)
    if not user:
        raise HTTPException(status_code=404, detail="ইউজার পাওয়া যায়নি।")
    payments = _load_json(_PAYMENTS_FILE, [])
    if any(p.get("trxId") == trx_clean and p.get("status") != "denied" for p in payments):
        raise HTTPException(status_code=400, detail="এই ট্রানজ্যাকশন আইডিটি ইতিমধ্যে জমা দেওয়া হয়েছে।")
    now_ms = int(time.time() * 1000)
    pid = f"pay_{uuid.uuid4().hex[:12]}"
    item = {
        "id": pid,
        "uid": req.uid,
        "email": user.get("email", ""),
        "displayName": user.get("displayName", "User"),
        "method": req.method.strip() or "bKash",
        "senderNumber": sender_clean,
        "trxId": trx_clean,
        "amountBdt": max(0, int(req.amountBdt)),
        "planType": req.planType if req.planType in ("initial", "monthly", "both") else "monthly",
        "promoCode": req.promoCode.strip().upper(),
        "status": "pending",
        "adminNote": "",
        "createdAtMs": now_ms,
        "resolvedAtMs": None,
    }
    payments.insert(0, item)
    _save_json(_PAYMENTS_FILE, payments[:500])

    notifs = _load_json(_NOTIFS_FILE, [])
    notifs.insert(0, {
        "id": f"n_{uuid.uuid4().hex[:10]}",
        "title": f"নতুন পেমেন্ট ({item['method']} • ৳{item['amountBdt']})",
        "body": f"{item['displayName']} ({item['email']}) • TrxID: {trx_clean}",
        "createdAtMs": now_ms,
    })
    _save_json(_NOTIFS_FILE, notifs[:50])
    return item


@app.get("/payments/my/{uid}")
def get_my_payments(uid: str):
    payments = _load_json(_PAYMENTS_FILE, [])
    return {"items": [p for p in payments if p.get("uid") == uid][:20]}


@app.get("/admin/payments", dependencies=[Depends(require_admin)])
def admin_list_payments():
    payments = _load_json(_PAYMENTS_FILE, [])
    ordered = sorted(payments, key=lambda p: (0 if p.get("status") == "pending" else 1, -int(p.get("createdAtMs", 0))))
    pending_count = sum(1 for p in payments if p.get("status") == "pending")
    return {"items": ordered, "pendingCount": pending_count}


@app.post("/admin/payments/{pid}/action", dependencies=[Depends(require_admin)])
def admin_payment_action(pid: str, req: PaymentActionRequest):
    payments = _load_json(_PAYMENTS_FILE, [])
    target = next((p for p in payments if p.get("id") == pid), None)
    if not target:
        raise HTTPException(status_code=404, detail="পেমেন্ট রিকোয়েস্ট পাওয়া যায়নি।")
    if target.get("status") != "pending":
        raise HTTPException(status_code=400, detail="এই পেমেন্ট রিকোয়েস্টটি আগেই প্রসেস করা হয়েছে।")
    action = req.action.strip().lower()
    if action not in ("approve", "deny"):
        raise HTTPException(status_code=400, detail="অ্যাকশন approve অথবা deny হতে হবে।")
    now_ms = int(time.time() * 1000)
    target["status"] = "approved" if action == "approve" else "denied"
    target["adminNote"] = req.note.strip()
    target["resolvedAtMs"] = now_ms
    _save_json(_PAYMENTS_FILE, payments)

    if action == "approve":
        users = _load_json(_USERS_FILE, [])
        for u in users:
            if u.get("uid") == target.get("uid"):
                if not u.get("isOwner"):
                    days = int(req.durationDays)
                    u["isPaid"] = True
                    if days == -1:
                        u["isLifetimeFree"] = True
                        u["paidExpiresAt"] = None
                    else:
                        d = max(1, days)
                        base_ms = max(now_ms, int(u.get("paidExpiresAt") or 0))
                        u["isLifetimeFree"] = False
                        u["paidExpiresAt"] = base_ms + d * 86_400_000
                    _save_json(_USERS_FILE, users)
                break
    return target


@app.get("/admin/backup_status", dependencies=[Depends(require_admin)])
def admin_backup_status():
    repo, token = _cloud_repo_and_token()
    return {
        "configured": bool(token and repo),
        "repo": repo,
        "branch": _CLOUD_BRANCH,
        "loaded": _CLOUD_LOADED,
        "trackedFiles": sorted(_CLOUD_SHAS.keys()),
        "lastSyncMs": _CLOUD_LAST_SYNC_MS,
        "lastError": _CLOUD_LAST_ERROR,
    }


@app.get("/admin/2fa/status", dependencies=[Depends(require_admin)])
def admin_2fa_status():
    sec = _load_json(_ADMIN_SECURITY_FILE, {})
    return {"enabled": bool(sec.get("enabled", False))}


@app.post("/admin/2fa/toggle", dependencies=[Depends(require_admin)])
def admin_2fa_toggle(req: Admin2FAToggleRequest):
    if req.enabled:
        pin = req.pin.strip()
        if not re.fullmatch(r"\d{6}", pin):
            raise HTTPException(status_code=400, detail="2FA চালু করতে ৬ সংখ্যার পিন দিন।")
        _save_json(_ADMIN_SECURITY_FILE, {"enabled": True, "pinHash": _hash_password(pin)})
        return {"enabled": True}
    _save_json(_ADMIN_SECURITY_FILE, {"enabled": False, "pinHash": ""})
    return {"enabled": False}


@app.post("/admin/2fa/verify", dependencies=[Depends(require_admin)])
def admin_2fa_verify(req: Admin2FAVerifyRequest):
    sec = _load_json(_ADMIN_SECURITY_FILE, {})
    if not sec.get("enabled"):
        return {"ok": True, "enabled": False}
    if not _verify_password(req.code.strip(), sec.get("pinHash", "")):
        raise HTTPException(status_code=401, detail="২এফএ পিন কোডটি সঠিক নয়।")
    return {"ok": True, "enabled": True}


@app.delete("/promos/{code}", dependencies=[Depends(require_admin)])
def delete_promo(code: str):
    target = code.strip().upper()
    items = _load_json(_PROMOS_FILE, [])
    items = [x for x in items if x.get("code") != target]
    _save_json(_PROMOS_FILE, items)
    return {"ok": True}


def _find_valid_promo(items: list, target: str) -> dict:
    for item in items:
        if item.get("code") == target:
            if not item.get("isActive", True):
                raise HTTPException(status_code=400, detail="এই কুপন কোডটি বন্ধ রয়েছে।")
            if item.get("usedCount", 0) >= item.get("maxUses", 1):
                raise HTTPException(status_code=400, detail="এই কুপন কোডের ব্যবহার সীমা শেষ হয়ে গেছে।")
            expires_at = item.get("expiresAt")
            if isinstance(expires_at, (int, float)) and int(time.time() * 1000) > expires_at:
                raise HTTPException(status_code=400, detail="এই কুপন কোডের মেয়াদ শেষ হয়ে গেছে।")
            return item
    raise HTTPException(status_code=404, detail="কুপন কোডটি সঠিক নয়।")


@app.post("/promos/validate")
def validate_promo(req: PromoRedeem):
    target = req.code.strip().upper()
    items = _load_json(_PROMOS_FILE, [])
    return _find_valid_promo(items, target)


@app.post("/promos/redeem")
def redeem_promo(req: PromoRedeem):
    target = req.code.strip().upper()
    items = _load_json(_PROMOS_FILE, [])
    item = _find_valid_promo(items, target)
    item["usedCount"] = int(item.get("usedCount", 0)) + 1
    _save_json(_PROMOS_FILE, items)
    return item


@app.post("/config", dependencies=[Depends(require_admin)])
async def update_remote_config(request: Request):
    incoming = await request.json()
    current = get_remote_config()
    if isinstance(incoming, dict):
        current.update(incoming)
        _save_json(_CONFIG_FILE, current)
        dead: list[WebSocket] = []
        payload = json.dumps({"type": "config_updated", "ts": int(time.time() * 1000)})
        for client in list(_BROADCAST_CLIENTS):
            try:
                await client.send_text(payload)
            except Exception:
                dead.append(client)
        for d in dead:
            _BROADCAST_CLIENTS.discard(d)
    return current


@app.get("/media/{filename}")
def serve_merged_media(filename: str):
    if not re.fullmatch(r"[A-Za-z0-9_-]+\.mp4", filename):
        raise HTTPException(status_code=400, detail="Invalid media filename")
    path = os.path.join(_MEDIA_CACHE_DIR, filename)
    if not os.path.isfile(path):
        raise HTTPException(status_code=404, detail="Media expired or not found")
    return FileResponse(path, media_type="video/mp4", filename=filename)


def _find_ffmpeg() -> str | None:
    found = shutil.which("ffmpeg")
    if found:
        return found
    winget_ffmpeg = os.path.expandvars(r"%LOCALAPPDATA%\Microsoft\WinGet\Links\ffmpeg.exe")
    return winget_ffmpeg if os.path.isfile(winget_ffmpeg) else None


def _cleanup_old_cache(max_age_seconds: int = 1800) -> None:
    now = time.time()
    try:
        for name in os.listdir(_MEDIA_CACHE_DIR):
            p = os.path.join(_MEDIA_CACHE_DIR, name)
            if os.path.isfile(p) and (now - os.path.getmtime(p)) > max_age_seconds:
                try:
                    os.remove(p)
                except OSError:
                    pass
    except OSError:
        pass


def _is_direct_http_video(fmt: dict) -> bool:
    url = str(fmt.get("url") or "")
    proto = str(fmt.get("protocol") or "").lower()
    if not url.startswith("http"):
        return False
    if "m3u8" in proto or ".m3u8" in url.lower() or "dash" in proto:
        return False
    return fmt.get("vcodec") != "none"


def _pick_best_url(info: dict, max_height: int, require_audio: bool = True) -> str | None:
    formats = info.get("formats") or []
    candidates = [f for f in formats if _is_direct_http_video(f)]

    # 1. Progressive MP4 with confirmed audio & video
    av_mp4 = [
        f for f in candidates
        if f.get("ext") == "mp4"
        and f.get("vcodec") not in (None, "none")
        and f.get("acodec") not in (None, "none")
    ]
    # 2. Muxed MP4 where codec metadata is omitted (e.g. Facebook 'hd' / 'sd'), excluding DASH/video-only IDs
    av_untagged_mp4 = [
        f for f in candidates
        if f.get("ext") == "mp4"
        and f.get("acodec") != "none"
        and "dash" not in str(f.get("format_id") or "").lower()
        and "video" not in str(f.get("format_note") or "").lower()
    ]
    # 3. Any progressive stream with confirmed audio & video
    av_any = [
        f for f in candidates
        if f.get("vcodec") not in (None, "none")
        and f.get("acodec") not in (None, "none")
    ]
    pools = (av_mp4, av_untagged_mp4, av_any) if require_audio else (
        av_mp4,
        av_untagged_mp4,
        av_any,
        [f for f in candidates if f.get("ext") == "mp4"],
        candidates,
    )

    for pool in pools:
        if pool:
            under = [f for f in pool if (f.get("height") or 0) <= max_height]
            chosen_pool = under if under else pool
            best = max(
                chosen_pool,
                key=lambda f: (
                    1 if str(f.get("format_id") or "").lower() == "hd" else 0,
                    f.get("height") or 0,
                    f.get("tbr") or 0,
                ),
            )
            return best.get("url")

    req_fmts = info.get("requested_formats") or []
    top_url = info.get("url")
    if (
        isinstance(top_url, str)
        and top_url.startswith("http")
        and ".m3u8" not in top_url.lower()
        and (not require_audio or (info.get("acodec") != "none" and len(req_fmts) <= 1))
    ):
        return top_url
    if not require_audio and req_fmts:
        first_url = req_fmts[0].get("url")
        if isinstance(first_url, str) and first_url.startswith("http") and ".m3u8" not in first_url.lower():
            return first_url
    return None


def _cookie_opener():
    cookie_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "cookies.txt")
    if os.path.isfile(cookie_path):
        cj = http.cookiejar.MozillaCookieJar(cookie_path)
        try:
            cj.load(ignore_discard=True, ignore_expires=True)
            return urllib.request.build_opener(urllib.request.HTTPCookieProcessor(cj))
        except Exception:
            pass
    return urllib.request.build_opener()


def _fetch_text(url: str, ua: str = _BROWSER_UA, extra_headers: dict | None = None, timeout: int = 12, use_cookies: bool = False) -> str:
    headers = {"User-Agent": ua, "Accept-Language": "en-US,en;q=0.9"}
    if ua == _BROWSER_UA:
        headers.update({
            "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,image/avif,image/webp,*/*;q=0.8",
            "Sec-Fetch-Dest": "document",
            "Sec-Fetch-Mode": "navigate",
            "Sec-Fetch-Site": "none",
            "Sec-Fetch-User": "?1",
            "Upgrade-Insecure-Requests": "1",
        })
    if extra_headers:
        headers.update(extra_headers)
    req = urllib.request.Request(url, headers=headers)
    opener = _cookie_opener() if use_cookies else urllib.request.build_opener()
    with opener.open(req, timeout=timeout) as resp:
        return resp.read().decode("utf-8", "ignore")


def _clean_social_title(raw: str | None, fallback: str) -> str:
    if not raw:
        return fallback
    text = raw.replace("\\/", "/").replace('\\"', '"').replace("\\n", " ").replace("\\r", " ")
    text = re.sub(
        r"\\u([0-9a-fA-F]{4})",
        lambda m: chr(int(m.group(1), 16)) if int(m.group(1), 16) >= 32 else " ",
        text,
    )
    for _ in range(2):
        text = html_lib.unescape(text)
    text = re.sub(r"\s+", " ", text).strip()
    m_fb = re.match(
        r"^[0-9.,]+\s*[KMB]?\s+views\s*[·|•\-]+\s*[0-9.,]+\s*[KMB]?\s+(?:reactions|likes)\s*[|·•\-]+\s*(.+)$",
        text,
        re.I,
    )
    if m_fb and m_fb.group(1).strip():
        text = m_fb.group(1).strip()
    text = re.sub(
        r"\s*(?:\||-|•|·|/)\s*(?:Facebook|YouTube|Instagram|TikTok|X|Twitter|Reddit|Snapchat|Pinterest|Threads|LinkedIn|Watch Reels)\s*$",
        "",
        text,
        flags=re.I,
    ).strip()
    if len(text) < 2 or text.lower() in {
        "facebook", "watch", "video", "reels", "instagram", "instagram reel",
        "tiktok", "tiktok - make your day", "youtube", "snapchat", "spotlight",
        "reddit", "pinterest", "threads", "linkedin", "log in", "log into facebook",
        "log in or sign up to view", "sign in", "sign up", "reels vault",
    }:
        return fallback
    return (text[:117].rstrip() + "...") if len(text) > 120 else text


def _extract_html_title(body: str, fallback: str) -> str:
    if not body:
        return fallback
    for key in ("og:title", "twitter:title", "title", "og:description", "description"):
        ek = re.escape(key)
        for rx in (
            rf'<meta[^>]+(?:property|name)\s*=\s*["\']{ek}["\'][^>]+content\s*=\s*["\']([^"\']+)["\']',
            rf'<meta[^>]+content\s*=\s*["\']([^"\']+)["\'][^>]+(?:property|name)\s*=\s*["\']{ek}["\']',
        ):
            m = re.search(rx, body, re.I)
            if m:
                cleaned = _clean_social_title(m.group(1), "")
                if cleaned:
                    return cleaned
    for rx in (
        r'"caption"\s*:\s*\{\s*"text"\s*:\s*"((?:[^"\\]|\\.)+)"',
        r'"message"\s*:\s*\{\s*"text"\s*:\s*"((?:[^"\\]|\\.)+)"',
        r'"title"\s*:\s*"((?:[^"\\]|\\.)+)"',
    ):
        m = re.search(rx, body)
        if m:
            cleaned = _clean_social_title(m.group(1), "")
            if cleaned:
                return cleaned
    t = re.search(r"<title[^>]*>([^<]+)</title>", body, re.I)
    if t:
        cleaned = _clean_social_title(t.group(1), "")
        if cleaned:
            return cleaned
    return fallback


def _fallback_parse(clean_url: str) -> dict | None:
    lower = clean_url.lower()
    # 1. Snapchat Spotlight fallback (Chrome UA first, fallback Discordbot; detect unavailable pages immediately)
    if "snapchat.com" in lower:
        for ua in (_BROWSER_UA, _BOT_UA):
            try:
                body = _fetch_text(clean_url, ua=ua, timeout=8)
                for rx in (
                    r'<meta[^>]+property="og:video(?::secure_url)?"[^>]+content="([^"]+)"',
                    r'"contentUrl"\s*:\s*"(https:[^"]+)"',
                ):
                    m = re.search(rx, body, re.I)
                    if m:
                        u = html_lib.unescape(m.group(1).replace("\\/", "/"))
                        if u.startswith("http") and ".256.IRZXSOY" not in u and "_FMjpeg" not in u:
                            return {"downloadUrl": u, "title": _extract_html_title(body, "Snapchat Spotlight ভিডিও"), "aspectRatio": 0.5625}
                if 'data-resolved="unavailable"' in body:
                    raise HTTPException(
                        status_code=422,
                        detail="এই Snapchat ভিডিওটি প্রাইভেট বা Snapchat ওয়েবে উপলব্ধ নয়।",
                    )
                m = re.search(r'(https://[a-z0-9.-]+\.sc-cdn\.net/d/[^"\s\\<>]+)', body, re.I)
                if m:
                    u = html_lib.unescape(m.group(1).replace("\\/", "/"))
                    if u.startswith("http") and ".256.IRZXSOY" not in u and "_FMjpeg" not in u:
                        return {"downloadUrl": u, "title": _extract_html_title(body, "Snapchat Spotlight ভিডিও"), "aspectRatio": 0.5625}
                bolt = re.search(r"https://cf-st\.sc-cdn\.net/aps/bolt/([A-Za-z0-9_-]+)", body)
                if bolt:
                    b64 = bolt.group(1) + "=" * (-len(bolt.group(1)) % 4)
                    decoded = base64.urlsafe_b64decode(b64).decode("utf-8", "ignore")
                    if decoded.startswith("https://"):
                        return {"downloadUrl": decoded, "title": _extract_html_title(body, "Snapchat Spotlight ভিডিও"), "aspectRatio": 0.5625}
            except HTTPException:
                raise
            except Exception:
                pass

    # 2. Reddit fallback via vxreddit / rxddit
    if "reddit.com" in lower or "redd.it" in lower:
        parsed = urllib.parse.urlparse(clean_url)
        for host in ("vxreddit.com", "www.rxddit.com"):
            try:
                alt = urllib.parse.urlunparse(parsed._replace(netloc=host))
                body = _fetch_text(alt, ua=_BOT_UA)
                m = re.search(r'<meta[^>]+property="og:video(?::secure_url)?"[^>]+content="([^"]+)"', body, re.I)
                if m:
                    u = html_lib.unescape(m.group(1).replace("\\/", "/"))
                    if u.startswith("http"):
                        return {"downloadUrl": u, "title": _extract_html_title(body, "Reddit ভিডিও"), "aspectRatio": 0.5625}
            except Exception:
                pass

    # 3. Instagram via eeinstagram / kkinstagram bot redirect (bypasses login-wall)
    if "instagram.com" in lower or "instagr.am" in lower:
        m = re.search(r"/(?:reel|reels|p|tv)/([A-Za-z0-9_-]+)", clean_url)
        if m:
            sc = m.group(1)
            for candidate in (
                f"https://eeinstagram.com/videos/{sc}/1?audio=1",
                f"https://kkinstagram.com/reel/{sc}/",
            ):
                try:
                    req = urllib.request.Request(
                        candidate,
                        headers={"User-Agent": _BOT_UA, "Range": "bytes=0-64"},
                    )
                    with urllib.request.urlopen(req, timeout=15) as resp:
                        ct = (resp.headers.get("Content-Type") or "").lower()
                        final_url = resp.url
                        if "video" in ct or "octet-stream" in ct:
                            ig_title = "Instagram ভিডিও"
                            try:
                                embed_body = _fetch_text(f"https://www.instagram.com/p/{sc}/embed/captioned/", timeout=5)
                                ig_title = _extract_html_title(embed_body, "Instagram ভিডিও")
                            except Exception:
                                pass
                            return {
                                "downloadUrl": final_url,
                                "title": ig_title,
                                "aspectRatio": 0.5625,
                            }
                except Exception:
                    pass

    # 4. TikTok fallback via tikwm
    if "tiktok.com" in lower:
        try:
            api = f"https://www.tikwm.com/api/?url={urllib.parse.quote(clean_url, safe='')}&hd=1"
            raw = json.loads(_fetch_text(api))
            if raw.get("code") == 0 and isinstance(raw.get("data"), dict):
                dl = raw["data"].get("hdplay") or raw["data"].get("play")
                if isinstance(dl, str) and dl.startswith("http"):
                    return {
                        "downloadUrl": dl,
                        "title": _clean_social_title(raw["data"].get("title"), "TikTok ভিডিও"),
                        "aspectRatio": 0.5625,
                    }
        except Exception:
            pass

    # 5. LinkedIn post / groupPost progressive MP4 extraction (uses cookies.txt li_at)
    if "linkedin.com" in lower or "lnkd.in" in lower:
        try:
            body = _fetch_text(clean_url, ua=_BROWSER_UA, timeout=15, use_cookies=True)
            mp4s = re.findall(
                r'https://dms\.licdn\.com/playlist/vid/[^"\s\\<>]+/mp4-[^"\s\\<>]+',
                body.replace("&amp;", "&").replace("\\/", "/"),
            )
            if mp4s:
                chosen = next((x for x in mp4s if "mp4-720p" in x), mp4s[0])
                return {
                    "downloadUrl": html_lib.unescape(chosen),
                    "title": _extract_html_title(body, "LinkedIn ভিডিও"),
                    "aspectRatio": 1.0,
                }
        except Exception:
            pass

    # 6. Threads / Instagram embed / Pinterest generic HTML video extraction
    targets = [clean_url]
    if "threads.net" in lower or "threads.com" in lower:
        base = clean_url.split("?")[0].rstrip("/")
        targets = [clean_url, f"{base}/embed"]
    elif "instagram.com" in lower:
        m = re.search(r"/(?:reel|reels|p|tv)/([A-Za-z0-9_-]+)", clean_url)
        if m:
            sc = m.group(1)
            targets = [
                f"https://www.instagram.com/p/{sc}/embed/captioned/",
                f"https://www.instagram.com/p/{sc}/embed/",
                clean_url,
            ]

    patterns = (
        r'"video_url"\s*:\s*"([^"]+)"',
        r'"video_versions"\s*:\s*\[\s*\{[^\}]*"url"\s*:\s*"([^"]+)"',
        r'(https://[a-z0-9.-]*pinimg\.com/videos/[^"\s\\<>]+\.mp4[^"\s\\<>]*)',
        r'"src"\s*:\s*"(https://dms\.licdn\.com/[^"]+)"',
        r'(https://dms\.licdn\.com/playlist/vid/[^"\s\\<>]+)',
        r'"contentUrl"\s*:\s*"([^"]+\.mp4[^"]*)"',
        r'<meta[^>]+property="og:video(?::secure_url)?"[^>]+content="([^"]+)"',
    )
    for target in targets:
        for ua in (_BROWSER_UA, _BOT_UA):
            try:
                body = _fetch_text(target, ua=ua)
                for rx in patterns:
                    m = re.search(rx, body, re.I)
                    if m:
                        u = html_lib.unescape(m.group(1).replace("\\/", "/").replace("\\u0026", "&"))
                        if u.startswith("http") and ".m3u8" not in u.lower() and "rsrc.php" not in u.lower():
                            return {"downloadUrl": u, "title": _extract_html_title(body, "Social ভিডিও"), "aspectRatio": 0.5625}
            except Exception:
                pass
    return None


def _merge_with_ffmpeg(clean_url: str, max_height: int, cookie_path: str, has_cookies: bool, request: Request) -> dict | None:
    ffmpeg_bin = _find_ffmpeg()
    if not ffmpeg_bin:
        return None
    _cleanup_old_cache()
    media_id = uuid.uuid4().hex[:16]
    out_tmpl = os.path.join(_MEDIA_CACHE_DIR, f"{media_id}.%(ext)s")
    out_mp4 = os.path.join(_MEDIA_CACHE_DIR, f"{media_id}.mp4")
    merge_opts = {
        "quiet": True,
        "no_warnings": True,
        "noplaylist": True,
        "ffmpeg_location": ffmpeg_bin,
        "format": (
            f"bestvideo[height<={max_height}]+bestaudio/"
            f"best[height<={max_height}]/bestvideo+bestaudio/best"
        ),
        "merge_output_format": "mp4",
        "outtmpl": out_tmpl,
    }
    if has_cookies:
        merge_opts["cookiefile"] = cookie_path
    with yt_dlp.YoutubeDL(merge_opts) as ydl:
        info = ydl.extract_info(clean_url, download=True)
        if "entries" in info and info["entries"]:
            info = next((e for e in info["entries"] if e), info)
    if not os.path.isfile(out_mp4) or os.path.getsize(out_mp4) < 8192:
        return None
    proto = request.headers.get("x-forwarded-proto") or request.url.scheme or "https"
    host = request.headers.get("host") or request.url.netloc
    w = info.get("width") or 720
    h = info.get("height") or 1280
    ratio = round(w / h, 4) if h else 0.5625
    return {
        "downloadUrl": f"{proto}://{host}/media/{media_id}.mp4",
        "title": _clean_social_title(info.get("title"), "Reels Vault ভিডিও"),
        "aspectRatio": ratio,
    }


@app.post("/parse")
def parse_video(req: ParseRequest, request: Request):
    clean_url = _validate_public_http_url(req.url)
    max_height = 1080 if "1080" in req.quality else 480 if "480" in req.quality else 720
    cookie_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "cookies.txt")
    has_cookies = os.path.isfile(cookie_path)

    # Fast-path direct extractors for Snapchat Spotlight, Reddit, Threads & LinkedIn (and Instagram if no cookies.txt)
    lower = clean_url.lower()
    if (
        "snapchat.com" in lower
        or "reddit.com" in lower
        or "redd.it" in lower
        or "threads.net" in lower
        or "threads.com" in lower
        or "linkedin.com" in lower
        or "lnkd.in" in lower
        or (not has_cookies and ("instagram.com" in lower or "instagr.am" in lower))
    ):
        fb = _fallback_parse(clean_url)
        if fb:
            return fb

    ydl_opts = {
        "quiet": True,
        "no_warnings": True,
        "skip_download": True,
        "noplaylist": True,
    }
    if has_cookies:
        ydl_opts["cookiefile"] = cookie_path
    try:
        with yt_dlp.YoutubeDL(ydl_opts) as ydl:
            info = ydl.extract_info(clean_url, download=False)
            if "entries" in info and info["entries"]:
                info = next((e for e in info["entries"] if e), info)
            dl_url = _pick_best_url(info, max_height, require_audio=True)
            if not dl_url:
                merged = _merge_with_ffmpeg(clean_url, max_height, cookie_path, has_cookies, request)
                if merged:
                    return merged
                dl_url = _pick_best_url(info, max_height, require_audio=False)
            if dl_url:
                w = info.get("width") or 720
                h = info.get("height") or 1280
                ratio = round(w / h, 4) if h else 0.5625
                return {
                    "downloadUrl": dl_url,
                    "title": _clean_social_title(info.get("title"), "Reels Vault ভিডিও"),
                    "aspectRatio": ratio,
                }
    except Exception as exc:
        fb = _fallback_parse(clean_url)
        if fb:
            return fb
        raise HTTPException(status_code=400, detail=str(exc))

    fb = _fallback_parse(clean_url)
    if fb:
        return fb
    raise HTTPException(status_code=422, detail="Direct video stream not found")
