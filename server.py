#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
I Eat Apple - Backend server
============================
Handles:
  * Client unlock requests (IMEI registration)
  * Telegram admin notifications + Accept / Reject buttons + admin commands
  * USDT (BEP20 / BNB Smart Chain) payment verification
  * Ed25519-signed unlock entitlements for the desktop client

Run:  python server.py
Config: server_config.json (same folder)
"""

import base64
import json
import os
import re
import secrets
import shutil
import sqlite3
import sys
import tempfile
import threading
import time
import traceback
from datetime import datetime, timezone
from decimal import Decimal
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import urlparse

import requests
from cryptography.hazmat.primitives import serialization
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
CONFIG_PATH = os.environ.get("IEATAPPLE_SERVER_CONFIG") or os.path.join(BASE_DIR, "server_config.json")

DEFAULTS = {
    "host": "0.0.0.0",
    "port": 8080,
    "public_base_url": "http://127.0.0.1:8080",
    "data_dir": "data",
    "database": "data/ieatapple.db",
    "signing_key_file": "server_signing_key.pem",
    "telegram_bot_token": "",
    "telegram_admin_chat_id": "",
    "telegram_channel_id": "",
    "telegram_channel_link": "",
    "usdt_network": "BEP20 (BNB Smart Chain)",
    "usdt_contract": "0x55d398326f99059fF775485246999027B3197955",
    "usdt_wallet": "",
    "usdt_decimals": 18,
    "price_usdt": 19,
    "bsc_rpc_urls": [
        "https://bsc-dataseed.binance.org",
        "https://bsc-dataseed1.defibit.io",
        "https://bsc-dataseed1.ninicoin.io",
    ],
    "bsc_confirmations": 3,
    "entitlement_days": 0,
    "max_requests_per_hour_per_ip": 20,
    "max_requests_per_hour_global": 60,
    "max_payment_attempts_per_10min": 20,
    "trust_proxy": False,
    "max_concurrent_connections": 64,
}

CONFIG = {}
PRIVATE_KEY = None
PUBLIC_KEY_HEX = ""
DB_PATH = ""
DB_LOCK = threading.RLock()
RATE_LOCK = threading.Lock()
RATE_EVENTS = {}
STOP_EVENT = threading.Event()
BACKUP_REPO = ""
BACKUP_TOKEN = ""
BACKUP_FILE = "ieatapple.db"
BACKUP_READY = False
BACKUP_SEQ = 0
BACKUP_DONE_SEQ = 0
BACKUP_COND = threading.Condition()
TRANSFER_TOPIC = "0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef"
ADDRESS_RE = re.compile(r"^0x[0-9a-fA-F]{40}$")
TX_RE = re.compile(r"^0x[0-9a-fA-F]{64}$")
IMEI_RE = re.compile(r"^\d{15}$")

# Support list (keep in sync with new_r1nderpest.py):
# - iPhones/iPads that support iOS 26: iOS 26.1 and older, and 18.7.2 and older
# - iPhones/iPads that don't support iOS 26: iOS 18.7.2 and older
IOS26_SUPPORTED_PRODUCT_RE = re.compile(r"^(?:iPhone1[2-8],\d+|iPad(?:8|1[1-7]),\d+)$", re.IGNORECASE)


def parse_ios_version(version):
    text = str(version or "").strip()
    if not re.fullmatch(r"\d+(?:\.\d+){0,2}", text):
        return None
    parts = [int(p) for p in text.split(".")]
    while len(parts) < 3:
        parts.append(0)
    return tuple(parts[:3])


def check_bypass_support(product_type, ios_version):
    """Validate device + iOS version against the published support list.

    Returns (supported: bool, reason: str, supports_ios26: bool).
    """
    product = str(product_type or "").strip()
    ver_text = str(ios_version or "").strip()
    ver = parse_ios_version(ver_text)
    if not product or not re.fullmatch(r"(?:iPhone|iPad)\d+,\d+", product, re.IGNORECASE):
        return False, "Device model could not be verified.", False
    if ver is None:
        return False, "iOS version could not be verified.", False
    supports_ios26 = bool(IOS26_SUPPORTED_PRODUCT_RE.match(product))
    if supports_ios26:
        if ver <= (18, 7, 2):
            return True, f"iOS {ver_text} is supported (18.7.2 and older).", True
        if (26, 0, 0) <= ver <= (26, 1, 0):
            return True, f"iOS {ver_text} is supported (26.1 and older).", True
        return (
            False,
            f"iOS {ver_text} is not supported on this device. Supported versions: iOS 26.1 and older, iOS 18.7.2 and older.",
            True,
        )
    if ver <= (18, 7, 2):
        return True, f"iOS {ver_text} is supported (18.7.2 and older).", False
    return (
        False,
        f"iOS {ver_text} is not supported on this device. This device supports iOS 18.7.2 and older only.",
        False,
    )


# ----------------------------------------------------------------------------
# Helpers
# ----------------------------------------------------------------------------

def log(msg):
    stamp = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
    try:
        text = str(msg)
        tok = str((globals().get("CONFIG") or {}).get("telegram_bot_token") or "").strip()
        if tok:
            text = text.replace(tok, "***")
        print(f"[{stamp}] {text}", flush=True)
    except Exception:
        pass


def utcnow():
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def load_config():
    global CONFIG, DB_PATH, BACKUP_REPO, BACKUP_TOKEN, BACKUP_FILE
    cfg = dict(DEFAULTS)
    env_cfg = os.environ.get("IEATAPPLE_SERVER_CONFIG_JSON")
    if env_cfg:
        user_cfg = json.loads(env_cfg)
        if isinstance(user_cfg, dict):
            cfg.update(user_cfg)
    elif os.path.exists(CONFIG_PATH):
        with open(CONFIG_PATH, "r", encoding="utf-8-sig") as f:
            user_cfg = json.load(f)
        if isinstance(user_cfg, dict):
            cfg.update(user_cfg)
    else:
        log(f"WARNING: config not found at {CONFIG_PATH}; using defaults")

    # Environment overrides (used by cloud hosting / containers).
    if os.environ.get("IEATAPPLE_HOST"):
        cfg["host"] = os.environ["IEATAPPLE_HOST"]
    if os.environ.get("IEATAPPLE_PORT"):
        cfg["port"] = int(os.environ["IEATAPPLE_PORT"])
    elif os.environ.get("PORT"):
        cfg["port"] = int(os.environ["PORT"])
    if os.environ.get("IEATAPPLE_DATA_DIR"):
        cfg["data_dir"] = os.environ["IEATAPPLE_DATA_DIR"]
    if os.environ.get("IEATAPPLE_DB_PATH"):
        cfg["database"] = os.environ["IEATAPPLE_DB_PATH"]

    CONFIG = cfg
    data_dir = cfg["data_dir"]
    if not os.path.isabs(data_dir):
        data_dir = os.path.join(BASE_DIR, data_dir)
    os.makedirs(data_dir, exist_ok=True)
    db_file = cfg["database"]
    DB_PATH = db_file if os.path.isabs(db_file) else os.path.join(BASE_DIR, db_file)
    os.makedirs(os.path.dirname(DB_PATH), exist_ok=True)

    BACKUP_REPO = str(
        os.environ.get("IEATAPPLE_BACKUP_REPO") or cfg.get("backup_repo") or ""
    ).strip()
    BACKUP_TOKEN = str(
        os.environ.get("IEATAPPLE_HF_TOKEN")
        or os.environ.get("HF_TOKEN")
        or cfg.get("hf_token")
        or ""
    ).strip()
    BACKUP_FILE = str(cfg.get("backup_file") or "ieatapple.db").strip() or "ieatapple.db"
    return cfg


def init_keys():
    global PRIVATE_KEY, PUBLIC_KEY_HEX
    env_key_b64 = (os.environ.get("IEATAPPLE_SIGNING_KEY_B64") or "").strip()
    env_key_pem = os.environ.get("IEATAPPLE_SIGNING_KEY_PEM") or ""
    key_label = ""
    if env_key_b64 or env_key_pem:
        raw_key = base64.b64decode(env_key_b64) if env_key_b64 else env_key_pem.replace("\\n", "\n").encode("utf-8")
        PRIVATE_KEY = serialization.load_pem_private_key(raw_key, password=None)
        key_label = "(from environment secret)"
    else:
        key_path = CONFIG["signing_key_file"]
        if not os.path.isabs(key_path):
            key_path = os.path.join(BASE_DIR, key_path)
        os.makedirs(os.path.dirname(key_path), exist_ok=True)
        if os.path.exists(key_path):
            with open(key_path, "rb") as f:
                PRIVATE_KEY = serialization.load_pem_private_key(f.read(), password=None)
        else:
            PRIVATE_KEY = Ed25519PrivateKey.generate()
            pem = PRIVATE_KEY.private_bytes(
                encoding=serialization.Encoding.PEM,
                format=serialization.PrivateFormat.PKCS8,
                encryption_algorithm=serialization.NoEncryption(),
            )
            with open(key_path, "wb") as f:
                f.write(pem)
            log(f"Generated new signing key: {key_path}")
        try:
            os.chmod(key_path, 0o600)
        except Exception:
            pass
        key_label = key_path
    raw_pub = PRIVATE_KEY.public_key().public_bytes(
        encoding=serialization.Encoding.Raw,
        format=serialization.PublicFormat.Raw,
    )
    PUBLIC_KEY_HEX = raw_pub.hex()
    try:
        with open(os.path.join(BASE_DIR, "public_key.txt"), "w", encoding="utf-8") as f:
            f.write(PUBLIC_KEY_HEX + "\n")
    except Exception:
        pass
    return key_label


def db_conn():
    conn = sqlite3.connect(DB_PATH, timeout=20)
    conn.row_factory = sqlite3.Row
    return conn


def init_db():
    with DB_LOCK:
        conn = db_conn()
        try:
            conn.execute("PRAGMA journal_mode=WAL")
            conn.execute(
                """
                CREATE TABLE IF NOT EXISTS requests (
                    id INTEGER PRIMARY KEY AUTOINCREMENT,
                    code TEXT UNIQUE,
                    imei TEXT NOT NULL,
                    contact TEXT NOT NULL DEFAULT '',
                    udid TEXT NOT NULL DEFAULT '',
                    device_name TEXT NOT NULL DEFAULT '',
                    product_type TEXT NOT NULL DEFAULT '',
                    ios_version TEXT NOT NULL DEFAULT '',
                    storage TEXT NOT NULL DEFAULT '',
                    status TEXT NOT NULL,
                    price_usdt REAL NOT NULL,
                    network TEXT NOT NULL,
                    wallet TEXT NOT NULL,
                    tx_hash TEXT UNIQUE,
                    payment_verified INTEGER NOT NULL DEFAULT 0,
                    payment_amount REAL,
                    payment_from TEXT,
                    payment_block INTEGER,
                    payment_confirmations INTEGER,
                    payment_error TEXT,
                    reject_reason TEXT,
                    created_at TEXT NOT NULL,
                    updated_at TEXT NOT NULL,
                    approved_at TEXT,
                    paid_at TEXT,
                    ip TEXT NOT NULL DEFAULT ''
                )
                """
            )
            # Migrate databases created by older versions of the server.
            existing_cols = {r[1] for r in conn.execute("PRAGMA table_info(requests)").fetchall()}
            for col, ddl in (
                ("device_name", "TEXT NOT NULL DEFAULT ''"),
                ("product_type", "TEXT NOT NULL DEFAULT ''"),
                ("ios_version", "TEXT NOT NULL DEFAULT ''"),
                ("storage", "TEXT NOT NULL DEFAULT ''"),
            ):
                if col not in existing_cols:
                    conn.execute(f"ALTER TABLE requests ADD COLUMN {col} {ddl}")
            conn.execute("CREATE INDEX IF NOT EXISTS idx_requests_imei ON requests(imei)")
            conn.execute("CREATE INDEX IF NOT EXISTS idx_requests_status ON requests(status)")
            conn.commit()
        finally:
            conn.close()


def restore_db_from_backup():
    """Restore the SQLite DB from a private HF dataset when running in the cloud."""
    global BACKUP_READY
    if not BACKUP_REPO:
        BACKUP_READY = False
        return False
    if not BACKUP_TOKEN:
        raise RuntimeError("Backup dataset is configured but no Hugging Face token secret is set.")
    if os.path.exists(DB_PATH) and os.path.getsize(DB_PATH) > 0:
        log("Existing local database found; skipping cloud restore.")
        BACKUP_READY = True
        return False

    headers = {"Authorization": f"Bearer {BACKUP_TOKEN}"}
    repo_resp = requests.get(
        f"https://huggingface.co/api/datasets/{BACKUP_REPO}",
        headers=headers,
        timeout=20,
    )
    if repo_resp.status_code != 200:
        raise RuntimeError(
            f"Backup dataset {BACKUP_REPO} is not accessible (HTTP {repo_resp.status_code})."
        )
    url = f"https://huggingface.co/datasets/{BACKUP_REPO}/resolve/main/{BACKUP_FILE}?download=true"
    resp = requests.get(url, headers=headers, timeout=90)
    if resp.status_code == 404:
        log("No database backup exists yet; starting with a fresh database.")
        BACKUP_READY = True
        return False
    if resp.status_code != 200:
        raise RuntimeError(f"Could not download database backup (HTTP {resp.status_code}).")
    tmp_path = DB_PATH + ".restore.tmp"
    with open(tmp_path, "wb") as f:
        f.write(resp.content)
    conn = sqlite3.connect(tmp_path)
    try:
        check = conn.execute("PRAGMA integrity_check").fetchone()
        if not check or check[0] != "ok":
            raise RuntimeError("Downloaded database backup failed SQLite integrity check.")
    finally:
        conn.close()
    os.replace(tmp_path, DB_PATH)
    BACKUP_READY = True
    log(f"Restored database from cloud backup {BACKUP_REPO}/{BACKUP_FILE} ({len(resp.content)} bytes).")
    return True


def upload_db_backup():
    """Create a consistent SQLite snapshot and upload it to the private backup dataset."""
    fd, tmp_path = tempfile.mkstemp(prefix="iea_backup_", suffix=".db")
    os.close(fd)
    try:
        with DB_LOCK:
            src = db_conn()
            dst = sqlite3.connect(tmp_path)
            try:
                src.backup(dst)
            finally:
                dst.close()
                src.close()
        with open(tmp_path, "rb") as f:
            content_b64 = base64.b64encode(f.read()).decode("ascii")
        header_line = json.dumps(
            {
                "key": "header",
                "value": {
                    "summary": "Sync I Eat Apple database",
                    "description": "Automatic SQLite snapshot from the I Eat Apple backend.",
                },
            }
        )
        file_line = json.dumps(
            {
                "key": "file",
                "value": {
                    "content": content_b64,
                    "path": BACKUP_FILE,
                    "encoding": "base64",
                },
            }
        )
        body = (header_line + "\n" + file_line + "\n").encode("utf-8")
        resp = requests.post(
            f"https://huggingface.co/api/datasets/{BACKUP_REPO}/commit/main",
            headers={
                "Authorization": f"Bearer {BACKUP_TOKEN}",
                "Content-Type": "application/x-ndjson",
            },
            data=body,
            timeout=90,
        )
        if resp.status_code != 200:
            raise RuntimeError(f"HF commit failed (HTTP {resp.status_code})")
    finally:
        try:
            os.remove(tmp_path)
        except Exception:
            pass


def request_backup(wait_timeout=0.0):
    """Schedule a cloud DB backup; optionally wait (bounded) for it to finish."""
    global BACKUP_SEQ
    if not BACKUP_REPO or not BACKUP_READY:
        return
    with BACKUP_COND:
        BACKUP_SEQ += 1
        target = BACKUP_SEQ
        BACKUP_COND.notify_all()
    if wait_timeout and wait_timeout > 0:
        deadline = time.time() + float(wait_timeout)
        with BACKUP_COND:
            while BACKUP_DONE_SEQ < target:
                remaining = deadline - time.time()
                if remaining <= 0:
                    log(f"Cloud database backup still in progress (seq {target}); continuing.")
                    break
                BACKUP_COND.wait(min(remaining, 0.5))


def backup_loop():
    global BACKUP_DONE_SEQ
    log(f"Cloud database backup enabled: {BACKUP_REPO}/{BACKUP_FILE}")
    while not STOP_EVENT.is_set():
        with BACKUP_COND:
            while not STOP_EVENT.is_set() and BACKUP_SEQ <= BACKUP_DONE_SEQ:
                BACKUP_COND.wait(timeout=1.0)
            if STOP_EVENT.is_set():
                break
            target = BACKUP_SEQ
        time.sleep(0.25)  # coalesce quick successive updates
        try:
            upload_db_backup()
            with BACKUP_COND:
                BACKUP_DONE_SEQ = max(BACKUP_DONE_SEQ, target)
                BACKUP_COND.notify_all()
        except Exception as e:
            log(f"Cloud database backup failed ({type(e).__name__}: {e}); retrying in 5s.")
            time.sleep(5)


def row_to_request(row, include_token=False):
    if row is None:
        return None
    data = {
        "ok": True,
        "request_code": row["code"],
        "imei": row["imei"],
        "device_name": row["device_name"] if "device_name" in row.keys() else "",
        "product_type": row["product_type"] if "product_type" in row.keys() else "",
        "ios_version": row["ios_version"] if "ios_version" in row.keys() else "",
        "storage": row["storage"] if "storage" in row.keys() else "",
        "contact": row["contact"],
        "status": row["status"],
        "price_usdt": row["price_usdt"],
        "network": row["network"],
        "wallet": row["wallet"] if row["status"] in ("awaiting_payment", "verifying", "payment_submitted", "paid") else "",
        "tx_hash": row["tx_hash"] or "",
        "payment_verified": bool(row["payment_verified"]),
        "reject_reason": row["reject_reason"] or "",
        "created_at": row["created_at"],
        "updated_at": row["updated_at"],
        "approved_at": row["approved_at"] or "",
        "paid_at": row["paid_at"] or "",
    }
    if include_token and row["status"] == "paid":
        data["entitlement_token"] = sign_entitlement(row["code"], row["imei"])
    return data


def b64url_encode(data: bytes) -> str:
    return base64.urlsafe_b64encode(data).rstrip(b"=").decode("ascii")


def b64url_decode(text: str) -> bytes:
    pad = "=" * ((4 - len(text) % 4) % 4)
    return base64.urlsafe_b64decode(text + pad)


def sign_entitlement(code: str, imei: str) -> str:
    now = int(time.time())
    days = int(CONFIG.get("entitlement_days") or 0)
    exp = 0 if days <= 0 else now + days * 86400
    payload = {"v": 1, "rid": code, "imei": imei, "iat": now, "exp": exp}
    raw = json.dumps(payload, separators=(",", ":"), sort_keys=True).encode("utf-8")
    sig = PRIVATE_KEY.sign(raw)
    return b64url_encode(raw) + "." + b64url_encode(sig)


def verify_entitlement(token: str):
    try:
        if not token or "." not in token:
            return None, "Malformed token"
        raw_b64, sig_b64 = token.split(".", 1)
        raw = b64url_decode(raw_b64)
        sig = b64url_decode(sig_b64)
        PRIVATE_KEY.public_key().verify(sig, raw)
        payload = json.loads(raw.decode("utf-8"))
        exp = int(payload.get("exp") or 0)
        if exp and time.time() > exp:
            return None, "Token expired"
        return payload, None
    except Exception:
        return None, "Invalid token signature"


def get_request_row(conn, code):
    return conn.execute("SELECT * FROM requests WHERE code = ?", (code.upper().strip(),)).fetchone()


def get_request_by_imei_active(conn, imei):
    return conn.execute(
        "SELECT * FROM requests WHERE imei = ? AND status IN ('pending_approval','awaiting_payment','verifying','payment_submitted','paid') ORDER BY id DESC LIMIT 1",
        (imei,),
    ).fetchone()


# ----------------------------------------------------------------------------
# Telegram
# ----------------------------------------------------------------------------

def tg_enabled():
    return bool(str(CONFIG.get("telegram_bot_token") or "").strip())


def tg_api(method):
    return f"https://api.telegram.org/bot{str(CONFIG['telegram_bot_token']).strip()}/{method}"


def tg_call(method, payload=None, timeout=20):
    if not tg_enabled():
        return None
    try:
        r = requests.post(tg_api(method), json=payload or {}, timeout=timeout)
        try:
            data = r.json()
        except Exception:
            data = {"ok": False, "description": r.text[:300]}
        if not data.get("ok"):
            log(f"Telegram {method} error: {data.get('description')}")
        return data
    except Exception as e:
        log(f"Telegram {method} exception: {type(e).__name__}")
        return None


def notify_admin(text, reply_markup=None):
    chat_id = str(CONFIG.get("telegram_admin_chat_id") or "").strip()
    if not tg_enabled():
        log("Telegram disabled (no bot token); admin notification skipped")
        return None
    if not chat_id:
        log("Telegram admin chat id not configured; notification skipped")
        return None
    payload = {"chat_id": chat_id, "text": text, "disable_web_page_preview": True}
    if reply_markup:
        payload["reply_markup"] = reply_markup
    return tg_call("sendMessage", payload)


def notify_channel(text):
    channel_id = str(CONFIG.get("telegram_channel_id") or "").strip()
    if not channel_id or not tg_enabled():
        return None
    return tg_call("sendMessage", {"chat_id": channel_id, "text": text, "disable_web_page_preview": True})


def admin_request_message(row):
    keys = row.keys() if row is not None else []
    device_name = row["device_name"] if "device_name" in keys else ""
    product_type = row["product_type"] if "product_type" in keys else ""
    ios_version = row["ios_version"] if "ios_version" in keys else ""
    storage = row["storage"] if "storage" in keys else ""
    return (
        "New unlock request\n\n"
        f"Order: {row['code']}\n"
        f"IMEI: {row['imei']}\n"
        f"Device: {device_name or '-'} ({product_type or '-'})\n"
        f"iOS: {ios_version or '-'} | Storage: {storage or '-'}\n"
        f"Contact: {row['contact'] or '-'}\n"
        f"Price: {row['price_usdt']:g} USDT ({row['network']})\n"
        f"Created: {row['created_at']}\n\n"
        "Accept this request to let the client pay."
    )


def admin_keyboard(code):
    return {
        "inline_keyboard": [
            [
                {"text": "Accept request", "callback_data": f"approve:{code}"},
                {"text": "Reject", "callback_data": f"reject:{code}"},
            ]
        ]
    }


def payment_confirmed_message(row):
    return (
        "Payment confirmed\n\n"
        f"Order: {row['code']}\n"
        f"IMEI: {row['imei']}\n"
        f"Contact: {row['contact'] or '-'}\n"
        f"Amount: {row['payment_amount']} USDT ({row['network']})\n"
        f"TX: {row['tx_hash']}\n\n"
        "Client unlock is now authorized."
    )


def admin_approve(code):
    now = utcnow()
    with DB_LOCK:
        conn = db_conn()
        try:
            row = get_request_row(conn, code)
            if row is None:
                return False, "Request not found.", None
            if row["status"] != "pending_approval":
                return False, f"Request {row['code']} is already '{row['status']}'.", row
            conn.execute(
                "UPDATE requests SET status='awaiting_payment', approved_at=?, updated_at=? WHERE id=?",
                (now, now, row["id"]),
            )
            conn.commit()
            request_backup(wait_timeout=5)
            row = get_request_row(conn, code)
            return True, f"Request {row['code']} accepted. Client can now pay {row['price_usdt']:g} USDT.", row
        finally:
            conn.close()


def admin_reject(code, reason="Rejected by admin"):
    now = utcnow()
    with DB_LOCK:
        conn = db_conn()
        try:
            row = get_request_row(conn, code)
            if row is None:
                return False, "Request not found.", None
            if row["status"] == "paid":
                return False, f"Request {row['code']} is already paid and cannot be rejected.", row
            if row["status"] == "rejected":
                return False, f"Request {row['code']} is already rejected.", row
            conn.execute(
                "UPDATE requests SET status='rejected', reject_reason=?, updated_at=? WHERE id=?",
                ((reason or "Rejected by admin")[:300], now, row["id"]),
            )
            conn.commit()
            request_backup(wait_timeout=5)
            row = get_request_row(conn, code)
            return True, f"Request {row['code']} rejected.", row
        finally:
            conn.close()


def admin_mark_paid(code):
    now = utcnow()
    with DB_LOCK:
        conn = db_conn()
        try:
            row = get_request_row(conn, code)
            if row is None:
                return False, "Request not found.", None
            if row["status"] == "paid":
                return False, f"Request {row['code']} is already paid.", row
            if row["status"] not in ("awaiting_payment", "verifying", "payment_submitted"):
                return False, f"Request {row['code']} is '{row['status']}' and cannot be marked paid.", row
            conn.execute(
                "UPDATE requests SET status='paid', payment_verified=1, paid_at=?, updated_at=?, payment_error=NULL WHERE id=?",
                (now, now, row["id"]),
            )
            conn.commit()
            request_backup(wait_timeout=5)
            row = get_request_row(conn, code)
            return True, f"Request {row['code']} manually marked as PAID. Client unlock authorized.", row
        finally:
            conn.close()


def handle_admin_command(chat_id, text):
    text = (text or "").strip()
    if not text.startswith("/"):
        return
    parts = text.split()
    cmd = parts[0].split("@")[0].lower()
    args = parts[1:]

    if cmd == "/id":
        tg_call("sendMessage", {"chat_id": chat_id, "text": f"chat_id: {chat_id}"})
        return

    admin_id = str(CONFIG.get("telegram_admin_chat_id") or "").strip()
    if not admin_id:
        tg_call(
            "sendMessage",
            {
                "chat_id": chat_id,
                "text": (
                    f"Your chat_id is: {chat_id}\n\n"
                    "Put this number in server_config.json as telegram_admin_chat_id and restart the server."
                ),
            },
        )
        return
    if str(chat_id) != admin_id:
        return

    if cmd in ("/start", "/help"):
        reply = (
            "I Eat Apple admin bot\n\n"
            "/pending - list open requests\n"
            "/status CODE - show request details\n"
            "/approve CODE - accept a request\n"
            "/reject CODE [reason] - reject a request\n"
            "/markpaid CODE - manually mark as paid\n"
            "/stats - totals\n"
            "/id - show chat id"
        )
        tg_call("sendMessage", {"chat_id": chat_id, "text": reply})
        return

    if cmd == "/pending":
        conn = db_conn()
        try:
            rows = conn.execute(
                "SELECT * FROM requests WHERE status IN ('pending_approval','awaiting_payment','verifying') ORDER BY id DESC LIMIT 25"
            ).fetchall()
        finally:
            conn.close()
        if not rows:
            tg_call("sendMessage", {"chat_id": chat_id, "text": "No open requests."})
            return
        lines = ["Open requests:"]
        for r in rows:
            lines.append(f"{r['code']} | {r['status']} | IMEI {r['imei']} | {r['price_usdt']:g} USDT")
        tg_call("sendMessage", {"chat_id": chat_id, "text": "\n".join(lines)})
        return

    if cmd == "/status":
        if not args:
            tg_call("sendMessage", {"chat_id": chat_id, "text": "Usage: /status CODE"})
            return
        conn = db_conn()
        try:
            row = get_request_row(conn, args[0])
        finally:
            conn.close()
        if row is None:
            tg_call("sendMessage", {"chat_id": chat_id, "text": "Request not found."})
            return
        reply = (
            f"Order: {row['code']}\n"
            f"Status: {row['status']}\n"
            f"IMEI: {row['imei']}\n"
            f"Contact: {row['contact'] or '-'}\n"
            f"Price: {row['price_usdt']:g} USDT ({row['network']})\n"
            f"TX: {row['tx_hash'] or '-'}\n"
            f"Reject reason: {row['reject_reason'] or '-'}\n"
            f"Created: {row['created_at']}\n"
            f"Paid: {row['paid_at'] or '-'}"
        )
        tg_call("sendMessage", {"chat_id": chat_id, "text": reply})
        return

    if cmd == "/approve":
        if not args:
            tg_call("sendMessage", {"chat_id": chat_id, "text": "Usage: /approve CODE"})
            return
        ok, msg, row = admin_approve(args[0])
        tg_call("sendMessage", {"chat_id": chat_id, "text": msg})
        return

    if cmd == "/reject":
        if not args:
            tg_call("sendMessage", {"chat_id": chat_id, "text": "Usage: /reject CODE [reason]"})
            return
        reason = " ".join(args[1:]).strip() or "Rejected by admin"
        ok, msg, row = admin_reject(args[0], reason)
        tg_call("sendMessage", {"chat_id": chat_id, "text": msg})
        return

    if cmd == "/markpaid":
        if not args:
            tg_call("sendMessage", {"chat_id": chat_id, "text": "Usage: /markpaid CODE"})
            return
        ok, msg, row = admin_mark_paid(args[0])
        tg_call("sendMessage", {"chat_id": chat_id, "text": msg})
        if ok and row is not None:
            notify_channel(f"Payment confirmed for order {row['code']} - {row['price_usdt']:g} USDT ({row['network']}).")
        return

    if cmd == "/stats":
        conn = db_conn()
        try:
            rows = conn.execute("SELECT status, COUNT(*) AS c FROM requests GROUP BY status").fetchall()
            paid = conn.execute("SELECT COUNT(*) AS c, COALESCE(SUM(payment_amount),0) AS s FROM requests WHERE status='paid'").fetchone()
        finally:
            conn.close()
        by_status = ", ".join(f"{r['status']}={r['c']}" for r in rows) or "none"
        reply = (
            "Stats\n"
            f"By status: {by_status}\n"
            f"Paid orders: {paid['c']}\n"
            f"Total received: {paid['s']:g} USDT"
        )
        tg_call("sendMessage", {"chat_id": chat_id, "text": reply})
        return


def handle_callback_query(cb):
    cb_id = cb.get("id")
    data = cb.get("data") or ""
    msg = cb.get("message") or {}
    chat_id = (msg.get("chat") or {}).get("id")
    admin_id = str(CONFIG.get("telegram_admin_chat_id") or "").strip()
    if not admin_id or str(chat_id) != admin_id:
        tg_call("answerCallbackQuery", {"callback_query_id": cb_id, "text": "Not authorized."})
        return
    if ":" not in data:
        tg_call("answerCallbackQuery", {"callback_query_id": cb_id, "text": "Invalid action."})
        return
    action, code = data.split(":", 1)
    if action == "approve":
        ok, text, row = admin_approve(code)
    elif action == "reject":
        ok, text, row = admin_reject(code, "Rejected by admin")
    else:
        ok, text, row = False, "Unknown action.", None
    tg_call("answerCallbackQuery", {"callback_query_id": cb_id, "text": text[:200]})
    if msg.get("message_id") is not None:
        old_text = msg.get("text") or ""
        marker = "\n\n[Handled]" if "[Handled]" in old_text else ""
        new_text = old_text.replace(marker, "") + f"\n\n[Handled] {text}"
        tg_call(
            "editMessageText",
            {
                "chat_id": chat_id,
                "message_id": msg["message_id"],
                "text": new_text[:4000],
                "reply_markup": {"inline_keyboard": []},
            },
        )
    if ok and row is not None and action == "approve":
        # client will see awaiting_payment on next poll
        pass


def handle_telegram_update(update):
    if "callback_query" in update:
        handle_callback_query(update["callback_query"])
        return
    msg = update.get("message") or update.get("channel_post")
    if not msg:
        return
    chat = msg.get("chat") or {}
    chat_id = chat.get("id")
    text = msg.get("text") or ""
    if chat.get("type") == "channel":
        log(f"Telegram channel activity: chat_id={chat_id}")
        return
    if text.startswith("/id"):
        tg_call("sendMessage", {"chat_id": chat_id, "text": f"chat_id: {chat_id}"})
        return
    handle_admin_command(chat_id, text)


def telegram_bot_loop():
    log("Telegram bot polling started")
    offset = None
    # Set command list once (non fatal)
    try:
        tg_call(
            "setMyCommands",
            {
                "commands": [
                    {"command": "pending", "description": "List open requests"},
                    {"command": "status", "description": "Show request details: /status CODE"},
                    {"command": "approve", "description": "Accept request: /approve CODE"},
                    {"command": "reject", "description": "Reject request: /reject CODE reason"},
                    {"command": "markpaid", "description": "Manually mark paid: /markpaid CODE"},
                    {"command": "stats", "description": "Show totals"},
                    {"command": "id", "description": "Show your chat id"},
                    {"command": "help", "description": "Show help"},
                ]
            },
        )
    except Exception:
        pass
    while not STOP_EVENT.is_set():
        try:
            params = {"timeout": 25, "allowed_updates": json.dumps(["message", "callback_query", "channel_post"])}
            if offset is not None:
                params["offset"] = offset
            r = requests.get(tg_api("getUpdates"), params=params, timeout=35)
            data = r.json()
            if not data.get("ok"):
                log(f"Telegram getUpdates error: {data.get('description')}")
                time.sleep(5)
                continue
            for upd in data.get("result", []):
                offset = int(upd["update_id"]) + 1
                try:
                    handle_telegram_update(upd)
                except Exception:
                    log("Error handling Telegram update:\n" + traceback.format_exc())
        except requests.RequestException:
            time.sleep(3)
        except Exception:
            log("Telegram loop error:\n" + traceback.format_exc())
            time.sleep(3)


# ----------------------------------------------------------------------------
# BSC USDT verification
# ----------------------------------------------------------------------------

class PaymentError(Exception):
    pass


def bsc_rpc(method, params):
    urls = CONFIG.get("bsc_rpc_urls") or DEFAULTS["bsc_rpc_urls"]
    if isinstance(urls, str):
        urls = [urls]
    last_err = None
    for url in urls:
        try:
            r = requests.post(
                url,
                json={"jsonrpc": "2.0", "id": 1, "method": method, "params": params},
                timeout=10,
            )
            data = r.json()
            if "result" in data:
                return data["result"]
            if "error" in data:
                last_err = data["error"].get("message") if isinstance(data["error"], dict) else str(data["error"])
            else:
                last_err = "empty RPC response"
        except Exception as e:
            last_err = str(e)
            continue
    raise PaymentError(f"BNB Smart Chain RPC unavailable ({last_err})")


def verify_bsc_usdt_tx(tx_hash, wallet, min_amount, contract):
    wallet_hex = wallet.lower().replace("0x", "")
    contract_l = contract.lower()
    receipt = bsc_rpc("eth_getTransactionReceipt", [tx_hash])
    if not receipt:
        raise PaymentError("Transaction not found on BNB Smart Chain yet. Wait a moment and try again.")
    status = int(str(receipt.get("status") or "0x0"), 16)
    if status != 1:
        raise PaymentError("This transaction failed on BNB Smart Chain.")
    try:
        block_num = int(str(receipt["blockNumber"]), 16)
    except Exception:
        raise PaymentError("Could not read transaction block.")
    latest_hex = bsc_rpc("eth_getBlockByNumber", ["latest", False])
    if not latest_hex or not latest_hex.get("number"):
        raise PaymentError("Could not read latest BSC block.")
    latest = int(str(latest_hex["number"]), 16)
    confirmations = latest - block_num + 1
    needed = int(CONFIG.get("bsc_confirmations") or 3)
    if confirmations < needed:
        raise PaymentError(f"Waiting for confirmations ({confirmations}/{needed}). Please try again shortly.")

    decimals = int(CONFIG.get("usdt_decimals") or 18)
    total_raw = 0
    payer = ""
    for lg in receipt.get("logs") or []:
        if str(lg.get("address") or "").lower() != contract_l:
            continue
        topics = lg.get("topics") or []
        if len(topics) < 3:
            continue
        if str(topics[0]).lower() != TRANSFER_TOPIC:
            continue
        to_topic = str(topics[2]).lower().replace("0x", "")
        if to_topic[-40:] != wallet_hex:
            continue
        try:
            value = int(str(lg.get("data") or "0x0"), 16)
        except Exception:
            continue
        total_raw += value
        from_topic = str(topics[1]).lower().replace("0x", "")
        if not payer and len(from_topic) >= 40:
            payer = "0x" + from_topic[-40:]
    if total_raw <= 0:
        raise PaymentError("No USDT transfer to the configured wallet was found in this transaction.")
    amount = Decimal(total_raw) / (Decimal(10) ** decimals)
    required = Decimal(str(min_amount))
    if amount < required:
        raise PaymentError(f"Payment too low: received {amount.normalize()} USDT, required {required} USDT.")
    return {
        "amount": float(amount),
        "from": payer,
        "block": block_num,
        "confirmations": confirmations,
    }


# ----------------------------------------------------------------------------
# HTTP API
# ----------------------------------------------------------------------------

def client_ip(handler):
    if CONFIG.get("trust_proxy"):
        # Use the RIGHTMOST X-Forwarded-For entry: that is the address appended by
        # the closest trusted proxy. Entries supplied by the client are ignored.
        xff = handler.headers.get("X-Forwarded-For")
        if xff:
            candidate = xff.split(",")[-1].strip()
            if candidate:
                return candidate[:64]
        real_ip = handler.headers.get("X-Real-IP")
        if real_ip and real_ip.strip():
            return real_ip.strip()[:64]
    return handler.client_address[0]


def rate_limit_hit(bucket, limit, window_seconds):
    """Record an event for `bucket`. Returns True if allowed, False if over limit."""
    try:
        limit = int(limit)
    except Exception:
        limit = 0
    if limit <= 0:
        return True
    now = time.time()
    with RATE_LOCK:
        # Keep memory bounded even under a flood of distinct IPs.
        if len(RATE_EVENTS) > 5000:
            cutoff = now - 3600
            for key in list(RATE_EVENTS.keys()):
                ev = [t for t in RATE_EVENTS.get(key, ()) if now - t < cutoff]
                if ev:
                    RATE_EVENTS[key] = ev
                else:
                    RATE_EVENTS.pop(key, None)
            if len(RATE_EVENTS) > 10000:
                RATE_EVENTS.clear()
        events = [t for t in RATE_EVENTS.get(bucket, ()) if now - t < window_seconds]
        if len(events) >= limit:
            RATE_EVENTS[bucket] = events
            return False
        events.append(now)
        RATE_EVENTS[bucket] = events
        return True


class ApiHandler(BaseHTTPRequestHandler):
    server_version = "I Eat Apple"
    sys_version = ""
    # Close idle/slow connections instead of holding a worker forever.
    timeout = 15

    def log_message(self, fmt, *args):
        return

    def _send_json(self, status, obj):
        body = json.dumps(obj, ensure_ascii=False).encode("utf-8")
        self.send_response(status)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-store")
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header("X-Frame-Options", "DENY")
        self.send_header("Referrer-Policy", "no-referrer")
        self.send_header("Content-Security-Policy", "default-src 'none'")
        self.end_headers()
        self.wfile.write(body)

    def _read_json(self):
        try:
            length = int(self.headers.get("Content-Length") or "0")
        except Exception:
            return None, "Invalid Content-Length"
        if length <= 0 or length > 16384:
            return None, "Invalid request body"
        try:
            raw = self.rfile.read(length)
            data = json.loads(raw.decode("utf-8"))
        except Exception:
            return None, "Invalid JSON"
        if not isinstance(data, dict):
            return None, "JSON object expected"
        return data, None

    def do_GET(self):
        try:
            path = urlparse(self.path).path.rstrip("/") or "/"
            if path == "/" or path == "/api/health":
                self._send_json(200, {"ok": True, "service": "I Eat Apple", "time": utcnow()})
                return
            m = re.match(r"^/api/requests/([A-Za-z0-9\-]+)$", path)
            if m:
                if not rate_limit_hit(f"get:{client_ip(self)}", 240, 60):
                    self._send_json(429, {"ok": False, "error": "Too many requests. Please slow down."})
                    return
                code = m.group(1).upper()
                conn = db_conn()
                try:
                    row = get_request_row(conn, code)
                finally:
                    conn.close()
                if row is None:
                    self._send_json(404, {"ok": False, "error": "Request not found."})
                    return
                self._send_json(200, row_to_request(row, include_token=True))
                return
            self._send_json(404, {"ok": False, "error": "Not found."})
        except Exception:
            log("GET error:\n" + traceback.format_exc())
            self._send_json(500, {"ok": False, "error": "Server error."})

    def do_POST(self):
        try:
            # Desktop client only: reject browser-originated requests (blocks
            # drive-by form/fetch spam from web pages).
            if self.headers.get("Origin") or self.headers.get("Sec-Fetch-Site"):
                self._send_json(403, {"ok": False, "error": "Browser requests are not allowed."})
                return
            path = urlparse(self.path).path.rstrip("/")
            if path == "/api/requests":
                self._handle_create_request()
                return
            m = re.match(r"^/api/requests/([A-Za-z0-9\-]+)/payment$", path)
            if m:
                self._handle_submit_payment(m.group(1).upper())
                return
            if path == "/api/entitlement/validate":
                self._handle_validate_token()
                return
            self._send_json(404, {"ok": False, "error": "Not found."})
        except Exception:
            log("POST error:\n" + traceback.format_exc())
            self._send_json(500, {"ok": False, "error": "Server error."})

    def _handle_create_request(self):
        ip = client_ip(self)
        data, err = self._read_json()
        if err:
            self._send_json(400, {"ok": False, "error": err})
            return
        imei = re.sub(r"\s+", "", str(data.get("imei") or ""))
        contact = str(data.get("contact") or "").strip()[:120]
        udid = str(data.get("udid") or "").strip()[:80]
        device_name = str(data.get("device_name") or "").strip()[:80]
        product_type = str(data.get("product_type") or "").strip()[:40]
        ios_version = str(data.get("ios_version") or "").strip()[:20]
        storage = str(data.get("storage") or "").strip()[:40]
        if not IMEI_RE.match(imei):
            self._send_json(400, {"ok": False, "error": "IMEI must be exactly 15 digits."})
            return
        if not product_type or not ios_version:
            self._send_json(
                400,
                {
                    "ok": False,
                    "error": "Device model and iOS version are required. Connect your iPhone and run the device check before registering an IMEI.",
                },
            )
            return
        supported, support_reason, _ = check_bypass_support(product_type, ios_version)
        if not supported:
            self._send_json(400, {"ok": False, "error": support_reason})
            return
        wallet = str(CONFIG.get("usdt_wallet") or "").strip()
        if not ADDRESS_RE.match(wallet):
            self._send_json(503, {"ok": False, "error": "Payment wallet is not configured on the server."})
            return
        now = utcnow()
        with DB_LOCK:
            conn = db_conn()
            try:
                existing = get_request_by_imei_active(conn, imei)
                if existing is not None:
                    self._send_json(200, row_to_request(existing, include_token=True))
                    return
                # Only count valid, new requests against quotas so malformed spam
                # cannot exhaust a legitimate customer's allowance.
                if not rate_limit_hit(
                    f"create_ip:{ip}", CONFIG.get("max_requests_per_hour_per_ip"), 3600
                ):
                    self._send_json(429, {"ok": False, "error": "Too many requests. Please try again later."})
                    return
                if not rate_limit_hit(
                    "create_global", CONFIG.get("max_requests_per_hour_global"), 3600
                ):
                    self._send_json(429, {"ok": False, "error": "Server is busy. Please try again later."})
                    return
                cur = conn.execute(
                    """
                    INSERT INTO requests (
                        imei, contact, udid, device_name, product_type, ios_version, storage,
                        status, price_usdt, network, wallet, created_at, updated_at, ip
                    )
                    VALUES (?, ?, ?, ?, ?, ?, ?, 'pending_approval', ?, ?, ?, ?, ?, ?)
                    """,
                    (
                        imei,
                        contact,
                        udid,
                        device_name,
                        product_type,
                        ios_version,
                        storage,
                        float(CONFIG.get("price_usdt") or 19),
                        str(CONFIG.get("usdt_network") or "BEP20 (BNB Smart Chain)"),
                        wallet,
                        now,
                        now,
                        ip,
                    ),
                )
                new_id = cur.lastrowid
                # Unguessable order code (the code is the client's capability to poll/pay).
                code = "IEA-" + secrets.token_hex(8).upper()
                while conn.execute("SELECT 1 FROM requests WHERE code = ?", (code,)).fetchone() is not None:
                    code = "IEA-" + secrets.token_hex(8).upper()
                conn.execute("UPDATE requests SET code=? WHERE id=?", (code, new_id))
                conn.commit()
                row = get_request_row(conn, code)
            finally:
                conn.close()
        log(f"New request {row['code']} IMEI={imei} ip={ip}")
        request_backup(wait_timeout=5)
        threading.Thread(
            target=lambda: notify_admin(admin_request_message(row), admin_keyboard(row["code"])),
            daemon=True,
        ).start()
        self._send_json(200, row_to_request(row))

    def _handle_submit_payment(self, code):
        data, err = self._read_json()
        if err:
            self._send_json(400, {"ok": False, "error": err})
            return
        tx_hash = str(data.get("tx_hash") or "").strip().lower()
        if not TX_RE.match(tx_hash):
            self._send_json(400, {"ok": False, "error": "Invalid transaction hash (must be 0x + 64 hex characters)."})
            return
        if not rate_limit_hit(
            f"pay:{code}", CONFIG.get("max_payment_attempts_per_10min"), 600
        ):
            self._send_json(429, {"ok": False, "error": "Too many payment attempts for this order. Please wait a few minutes."})
            return
        now = utcnow()
        with DB_LOCK:
            conn = db_conn()
            try:
                row = get_request_row(conn, code)
                if row is None:
                    self._send_json(404, {"ok": False, "error": "Request not found."})
                    return
                if row["status"] == "paid":
                    self._send_json(200, row_to_request(row, include_token=True))
                    return
                if row["status"] != "awaiting_payment":
                    self._send_json(400, {"ok": False, "error": f"Request is '{row['status']}' and cannot accept payment right now."})
                    return
                dup = conn.execute("SELECT code FROM requests WHERE tx_hash = ? AND id != ?", (tx_hash, row["id"])).fetchone()
                if dup is not None:
                    self._send_json(400, {"ok": False, "error": "This transaction hash was already used."})
                    return
                conn.execute(
                    "UPDATE requests SET status='verifying', tx_hash=?, updated_at=?, payment_error=NULL WHERE id=?",
                    (tx_hash, now, row["id"]),
                )
                conn.commit()
                request_backup(wait_timeout=5)
                wallet = row["wallet"]
                price = row["price_usdt"]
            finally:
                conn.close()

        try:
            result = verify_bsc_usdt_tx(tx_hash, wallet, price, str(CONFIG["usdt_contract"]))
        except PaymentError as e:
            with DB_LOCK:
                conn = db_conn()
                try:
                    conn.execute(
                        "UPDATE requests SET status='awaiting_payment', tx_hash=NULL, payment_error=?, updated_at=? WHERE code=? AND status='verifying'",
                        (str(e)[:300], utcnow(), code),
                    )
                    conn.commit()
                    request_backup(wait_timeout=5)
                finally:
                    conn.close()
            self._send_json(400, {"ok": False, "error": str(e)})
            return
        except Exception:
            log("Payment verification error:\n" + traceback.format_exc())
            with DB_LOCK:
                conn = db_conn()
                try:
                    conn.execute(
                        "UPDATE requests SET status='awaiting_payment', tx_hash=NULL, payment_error=?, updated_at=? WHERE code=? AND status='verifying'",
                        ("Verification temporarily unavailable.", utcnow(), code),
                    )
                    conn.commit()
                    request_backup(wait_timeout=5)
                finally:
                    conn.close()
            self._send_json(503, {"ok": False, "error": "Verification temporarily unavailable. Please try again."})
            return

        with DB_LOCK:
            conn = db_conn()
            try:
                row = get_request_row(conn, code)
                if row is None:
                    self._send_json(404, {"ok": False, "error": "Request not found."})
                    return
                if row["status"] == "paid":
                    self._send_json(200, row_to_request(row, include_token=True))
                    return
                if row["status"] != "verifying":
                    self._send_json(409, {"ok": False, "error": f"Request state changed to '{row['status']}'."})
                    return
                now = utcnow()
                conn.execute(
                    """
                    UPDATE requests
                    SET status='paid', payment_verified=1, payment_amount=?, payment_from=?,
                        payment_block=?, payment_confirmations=?, paid_at=?, updated_at=?, payment_error=NULL
                    WHERE id=?
                    """,
                    (
                        result["amount"],
                        result["from"],
                        result["block"],
                        result["confirmations"],
                        now,
                        now,
                        row["id"],
                    ),
                )
                conn.commit()
                row = get_request_row(conn, code)
            finally:
                conn.close()
        log(f"Payment confirmed {row['code']} amount={row['payment_amount']} tx={row['tx_hash']}")
        request_backup(wait_timeout=8)
        threading.Thread(target=lambda: notify_admin(payment_confirmed_message(row)), daemon=True).start()
        threading.Thread(
            target=lambda: notify_channel(
                f"Payment confirmed for order {row['code']} - {row['price_usdt']:g} USDT ({row['network']})."
            ),
            daemon=True,
        ).start()
        self._send_json(200, row_to_request(row, include_token=True))

    def _handle_validate_token(self):
        if not rate_limit_hit(f"validate:{client_ip(self)}", 120, 60):
            self._send_json(429, {"ok": False, "valid": False, "error": "Too many requests. Please try again later."})
            return
        data, err = self._read_json()
        if err:
            self._send_json(400, {"ok": False, "error": err})
            return
        token = str(data.get("token") or "").strip()
        payload, verr = verify_entitlement(token)
        if verr:
            self._send_json(400, {"ok": False, "valid": False, "error": verr})
            return
        conn = db_conn()
        try:
            row = get_request_row(conn, str(payload.get("rid") or ""))
        finally:
            conn.close()
        if row is None or row["status"] != "paid" or row["imei"] != payload.get("imei"):
            self._send_json(400, {"ok": False, "valid": False, "error": "Entitlement is no longer active."})
            return
        self._send_json(200, {"ok": True, "valid": True, "request_code": row["code"], "imei": row["imei"], "exp": payload.get("exp", 0)})


# ----------------------------------------------------------------------------
# Startup
# ----------------------------------------------------------------------------

def validate_config():
    wallet = str(CONFIG.get("usdt_wallet") or "").strip()
    if not ADDRESS_RE.match(wallet):
        log("WARNING: usdt_wallet is not a valid 0x BSC address. API will refuse new requests until configured.")
    if not tg_enabled():
        log("WARNING: telegram_bot_token is empty. Bot notifications are disabled.")
    else:
        if not str(CONFIG.get("telegram_admin_chat_id") or "").strip():
            log("WARNING: telegram_admin_chat_id is empty. Send /id to your bot after starting the server.")


class BoundedThreadingHTTPServer(ThreadingHTTPServer):
    """HTTP server with a hard cap on concurrent worker threads."""

    daemon_threads = True
    request_queue_size = 64

    def __init__(self, *args, **kwargs):
        try:
            self.max_workers = max(4, int(CONFIG.get("max_concurrent_connections") or 64))
        except Exception:
            self.max_workers = 64
        self._worker_sem = threading.BoundedSemaphore(self.max_workers)
        super().__init__(*args, **kwargs)

    def process_request(self, request, client_address):
        if not self._worker_sem.acquire(blocking=False):
            try:
                self.shutdown_request(request)
            except Exception:
                pass
            return
        try:
            super().process_request(request, client_address)
        except Exception:
            self._worker_sem.release()
            raise

    def process_request_thread(self, request, client_address):
        try:
            super().process_request_thread(request, client_address)
        finally:
            self._worker_sem.release()

    def handle_error(self, request, client_address):
        # Proxies/clients dropping idle connections are normal; don't dump noisy
        # tracebacks (or request data) to the error log.
        err = sys.exc_info()[1]
        if isinstance(err, (ConnectionError, TimeoutError, OSError)):
            return
        log(f"Request handler error: {type(err).__name__ if err is not None else 'unknown'}")


def main():
    load_config()
    restore_db_from_backup()
    init_keys()
    init_db()
    validate_config()
    log(f"Signing public key (put in client_config.json): {PUBLIC_KEY_HEX}")
    if BACKUP_REPO and BACKUP_READY:
        threading.Thread(target=backup_loop, daemon=True).start()
    if tg_enabled():
        threading.Thread(target=telegram_bot_loop, daemon=True).start()
    host = str(CONFIG.get("host") or "127.0.0.1")
    port = int(CONFIG.get("port") or 8080)
    httpd = BoundedThreadingHTTPServer((host, port), ApiHandler)
    log(f"I Eat Apple server listening on http://{host}:{port}")
    log(f"Database: {DB_PATH}")
    try:
        httpd.serve_forever()
    except KeyboardInterrupt:
        log("Shutting down...")
    finally:
        STOP_EVENT.set()
        httpd.server_close()


if __name__ == "__main__":
    main()
