# -*- coding: utf-8 -*-
"""
VORAX MONO — TikTok İndirici v6.3 (Crimson Performance edition)
Tema: AMOLED Black + tek Crimson vurgu — sade, düşük GPU yükü
Hesap: açık kaynak (public) hesap dosyası — profil + gönderiler + türetilmiş metrikler + ham döküm
Ölçüm: canlı hız, kalan süre geri sayımı, geçen süre, hız grafiği, bant genişliği testi
Navigasyon: VoraxSpatialSidebar / VoraxSpatialAccordion
Kurulum : pip install flask flask-limiter flask-wtf waitress "requests>=2.32.5,<3" "urllib3>=1.26.20,<3" "charset-normalizer>=3,<4" "chardet<6"
Çalıştır: python VORAX_MONO_v6_2.py --host 0.0.0.0 --port 5000
Prod    : waitress-serve --host=0.0.0.0 --port=5000 VORAX_MONO_v6_2:app
ENV: SECRET_KEY, TRUST_PROXY=1, HTTPS=1, RATELIMIT_STORAGE_URI, MAX_DOWNLOAD_BYTES,
CACHE_TTL_SECONDS, ACCOUNT_TTL_SECONDS, POSTS_TTL_SECONDS, TIKWM_MIN_INTERVAL,
FFMPEG_CONVERT=0, PROBE_BYTES, RETENTION_DAYS, HOST, PORT
"""
import os
import re
import sys
import json
import time
import uuid
import signal
import shutil
import socket
import secrets
import sqlite3
import hashlib
import logging
import argparse
import ipaddress
import threading
import subprocess
import traceback
from datetime import datetime, timedelta
from pathlib import Path
from urllib.parse import urlparse, urljoin, quote
from logging.handlers import RotatingFileHandler

import requests
from requests.adapters import HTTPAdapter
from urllib3.util.retry import Retry
from flask import (Flask, request, jsonify, render_template_string,
                   g, session, Response)
from flask_limiter import Limiter
from flask_limiter.util import get_remote_address
from flask_wtf.csrf import CSRFProtect, CSRFError
from werkzeug.middleware.proxy_fix import ProxyFix

try:
    from waitress import serve as waitress_serve
except ImportError:
    waitress_serve = None

# ------------------------------------------------------------------ yollar
IS_FROZEN = getattr(sys, 'frozen', False)
BASE_DIR = Path(sys.executable).resolve().parent if IS_FROZEN else Path(__file__).resolve().parent
DATABASE = str(BASE_DIR / 'vorax.db')
TEMP_FOLDER = str(BASE_DIR / 'temp')
LOG_FILE = str(BASE_DIR / 'vorax.log')
SECRET_KEY_FILE = BASE_DIR / '.secret_key'
os.makedirs(TEMP_FOLDER, exist_ok=True)

MAX_DOWNLOAD_BYTES = int(os.environ.get('MAX_DOWNLOAD_BYTES', 100 * 1024 * 1024))
CACHE_TTL_SECONDS = int(os.environ.get('CACHE_TTL_SECONDS', 3600))
ACCOUNT_TTL_SECONDS = int(os.environ.get('ACCOUNT_TTL_SECONDS', 1800))
POSTS_TTL_SECONDS = int(os.environ.get('POSTS_TTL_SECONDS', 900))
RETENTION_DAYS = int(os.environ.get('RETENTION_DAYS', 30))
API_MIN_INTERVAL = max(0.0, min(5.0, float(os.environ.get('TIKWM_MIN_INTERVAL', '0.65'))))
PROBE_BYTES = max(65536, min(4 * 1024 * 1024, int(os.environ.get('PROBE_BYTES', 512 * 1024))))
# Shorter bounded timeouts keep a stalled upstream from tying up a worker for too long.
API_TIMEOUT = (7, 18)
MEDIA_TIMEOUT = (8, 45)
MAX_MEDIA_REDIRECTS = 5
FFMPEG_CONVERT = os.environ.get('FFMPEG_CONVERT', '1') == '1'
ALLOWED_QUALITIES = {'hd', 'sd', 'low'}
ALLOWED_TYPES = {'mp4', 'mp3', 'image'}
ALLOWED_TIKTOK_HOSTS = {'tiktok.com', 'www.tiktok.com', 'm.tiktok.com', 'vm.tiktok.com', 'vt.tiktok.com'}
UNIQUE_ID_RE = re.compile(r'^[A-Za-z0-9._]{1,64}$')
RANGE_RE = re.compile(r'^bytes=(?:\d{1,15}-\d{0,15}|-\d{1,15})$')
PROBE_PAYLOAD = os.urandom(PROBE_BYTES)
USER_AGENT = ('Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 '
              '(KHTML, like Gecko) Chrome/120.0.0.0 Safari/537.36')
API_HEADERS = {'User-Agent': USER_AGENT, 'Accept': 'application/json',
               'Accept-Language': 'tr-TR,tr;q=0.9,en-US;q=0.8,en;q=0.7',
               'Referer': 'https://tikwm.com/'}
MEDIA_HEADERS = {'User-Agent': USER_AGENT, 'Referer': 'https://www.tiktok.com/'}

logging.basicConfig(
    level=logging.INFO,
    format='%(asctime)s - %(name)s - %(levelname)s - %(message)s',
    handlers=[RotatingFileHandler(LOG_FILE, maxBytes=5 * 1024 * 1024, backupCount=3, encoding='utf-8'),
              logging.StreamHandler()])
logger = logging.getLogger(__name__)


def load_or_create_secret_key():
    env_key = os.environ.get('SECRET_KEY')
    if env_key:
        return env_key
    try:
        if SECRET_KEY_FILE.exists():
            stored = SECRET_KEY_FILE.read_text(encoding='utf-8').strip()
            if len(stored) >= 32:
                return stored
        new_key = secrets.token_hex(32)
        try:
            fd = os.open(str(SECRET_KEY_FILE), os.O_CREAT | os.O_EXCL | os.O_WRONLY, 0o600)
            with os.fdopen(fd, 'w', encoding='utf-8') as fh:
                fh.write(new_key)
            return new_key
        except FileExistsError:
            stored = SECRET_KEY_FILE.read_text(encoding='utf-8').strip()
            if len(stored) >= 32:
                return stored
            tmp = SECRET_KEY_FILE.with_suffix('.tmp')
            tmp.write_text(new_key, encoding='utf-8')
            os.chmod(tmp, 0o600)
            os.replace(tmp, SECRET_KEY_FILE)
            return new_key
    except OSError as exc:
        logger.warning('SECRET_KEY dosyası hatası (%s); geçici anahtar', exc)
        return secrets.token_hex(32)


app = Flask(__name__)
app.config['SECRET_KEY'] = load_or_create_secret_key()
app.config['SESSION_COOKIE_SECURE'] = os.environ.get('HTTPS', '0') == '1'
app.config['SESSION_COOKIE_HTTPONLY'] = True
app.config['SESSION_COOKIE_SAMESITE'] = 'Lax'
app.config['MAX_CONTENT_LENGTH'] = 1 * 1024 * 1024
app.config['WTF_CSRF_ENABLED'] = True
app.config['WTF_CSRF_TIME_LIMIT'] = None
app.permanent_session_lifetime = timedelta(days=7)
if os.environ.get('TRUST_PROXY', '0') == '1':
    app.wsgi_app = ProxyFix(app.wsgi_app, x_for=1, x_proto=1, x_host=1, x_prefix=1)
csrf = CSRFProtect(app)
limiter = Limiter(app=app, key_func=get_remote_address, default_limits=[],
                  storage_uri=os.environ.get('RATELIMIT_STORAGE_URI', 'memory://'))


@app.before_request
def prepare_request():
    g.csp_nonce = secrets.token_urlsafe(16)
    session.permanent = True


@app.after_request
def set_security_headers(response):
    nonce = getattr(g, 'csp_nonce', '')
    response.headers['X-Content-Type-Options'] = 'nosniff'
    response.headers['X-Frame-Options'] = 'SAMEORIGIN'
    response.headers['Referrer-Policy'] = 'strict-origin-when-cross-origin'
    response.headers['Permissions-Policy'] = 'camera=(), microphone=(), geolocation=()'
    response.headers['Content-Security-Policy'] = (
        "default-src 'self'; "
        f"script-src 'self' 'nonce-{nonce}'; "
        f"style-src 'self' 'nonce-{nonce}'; "
        "font-src 'self' data:; img-src 'self' data: https:; media-src 'self' blob:; "
        "connect-src 'self'; manifest-src 'self'; worker-src 'self'; "
        "object-src 'none'; base-uri 'self'; form-action 'self'; frame-ancestors 'self'")
    return response


# ------------------------------------------------------------------ veritabanı
def get_db():
    if 'db' not in g:
        g.db = sqlite3.connect(DATABASE, timeout=8, check_same_thread=True)
        g.db.row_factory = sqlite3.Row
        g.db.execute('PRAGMA foreign_keys=ON')
        g.db.execute('PRAGMA synchronous=NORMAL')
        g.db.execute('PRAGMA busy_timeout=8000')
        g.db.execute('PRAGMA temp_store=MEMORY')
    return g.db


@app.teardown_appcontext
def close_db(exception):
    db = g.pop('db', None)
    if db is not None:
        db.close()


def sqlite_timestamp(value=None):
    """Return a sortable SQLite timestamp string without deprecated adapters."""
    value = value or datetime.now()
    return value.isoformat(sep=' ', timespec='microseconds')


def init_db():
    with app.app_context():
        db = get_db()
        db.execute('PRAGMA journal_mode=WAL')
        db.execute("""CREATE TABLE IF NOT EXISTS downloads (
            id INTEGER PRIMARY KEY AUTOINCREMENT, url TEXT NOT NULL, type TEXT NOT NULL,
            quality TEXT DEFAULT 'hd', video_title TEXT, author_name TEXT, author_avatar TEXT,
            duration INTEGER, file_size INTEGER, transfer_ms INTEGER, ip_address TEXT,
            user_agent TEXT, created_at TIMESTAMP DEFAULT CURRENT_TIMESTAMP)""")
        db.execute("""CREATE TABLE IF NOT EXISTS analytics (
            id INTEGER PRIMARY KEY AUTOINCREMENT, event_type TEXT NOT NULL, event_category TEXT,
            details TEXT, ip_address TEXT, created_at TIMESTAMP DEFAULT CURRENT_TIMESTAMP)""")
        db.execute("""CREATE TABLE IF NOT EXISTS cache (
            url_hash TEXT PRIMARY KEY, media_url TEXT, media_type TEXT, quality TEXT,
            video_data TEXT, expires_at TIMESTAMP)""")
        try:
            db.execute('ALTER TABLE downloads ADD COLUMN transfer_ms INTEGER')
        except sqlite3.Error:
            pass
        db.execute('CREATE INDEX IF NOT EXISTS idx_downloads_url ON downloads(url)')
        db.execute('CREATE INDEX IF NOT EXISTS idx_downloads_created ON downloads(created_at)')
        db.execute('CREATE INDEX IF NOT EXISTS idx_downloads_type ON downloads(type)')
        db.execute('CREATE INDEX IF NOT EXISTS idx_cache_expires ON cache(expires_at)')
        db.execute('CREATE INDEX IF NOT EXISTS idx_analytics_created ON analytics(created_at)')
        db.commit()


def clean_cache():
    try:
        with app.app_context():
            db = get_db()
            db.execute('DELETE FROM cache WHERE expires_at < ?', (sqlite_timestamp(),))
            db.commit()
    except sqlite3.Error as exc:
        logger.error('Önbellek temizleme hatası: %s', exc)


def purge_old_records():
    try:
        with app.app_context():
            db = get_db()
            cutoff = sqlite_timestamp(datetime.now() - timedelta(days=RETENTION_DAYS))
            db.execute('DELETE FROM downloads WHERE created_at < ?', (cutoff,))
            db.execute('DELETE FROM analytics WHERE created_at < ?', (cutoff,))
            db.commit()
    except sqlite3.Error as exc:
        logger.error('Kayıt budama hatası: %s', exc)


def cleanup_temp(max_age_hours=2):
    cutoff = time.time() - max_age_hours * 3600
    try:
        with os.scandir(TEMP_FOLDER) as entries:
            for entry in entries:
                try:
                    if entry.is_file() and entry.stat().st_mtime < cutoff:
                        os.remove(entry.path)
                except OSError:
                    pass
    except OSError as exc:
        logger.warning('Temp temizliği hatası: %s', exc)


def _silent_remove(path):
    try:
        if path and os.path.exists(path):
            os.remove(path)
    except OSError:
        pass


# ------------------------------------------------------------------ yardımcılar
class UserFacingError(Exception):
    def __init__(self, message, code='server_error', status=500):
        super().__init__(message)
        self.message = message
        self.code = code
        self.status = status


def json_error(message, code, status):
    return jsonify({'error': message, 'code': code}), status


def normalize_tiktok_url(raw):
    if not isinstance(raw, str):
        return ''
    url = raw.strip()
    if not url or len(url) > 2048 or any(ch.isspace() for ch in url):
        return ''
    if not re.match(r'^https?://', url, re.IGNORECASE):
        url = 'https://' + url
    return url


def is_tiktok_url(url):
    try:
        parsed = urlparse(url)
    except ValueError:
        return False
    if parsed.scheme not in ('http', 'https'):
        return False
    if parsed.username or parsed.password:
        return False
    return (parsed.hostname or '').lower() in ALLOWED_TIKTOK_HOSTS


def assert_public_media_url(url):
    """SSRF kalkanı: yalnızca http/https, kimlik bilgisiz, global (public) IP'ye çözümlenen hostlar."""
    try:
        parsed = urlparse(url)
    except ValueError:
        raise UserFacingError('Güvensiz medya adresi engellendi', 'blocked', 502)
    if parsed.scheme not in ('http', 'https') or parsed.username or parsed.password or not parsed.hostname:
        raise UserFacingError('Güvensiz medya adresi engellendi', 'blocked', 502)
    try:
        infos = socket.getaddrinfo(parsed.hostname, None)
    except socket.gaierror:
        raise UserFacingError('Medya hostu çözümlenemedi', 'network', 502)
    ips = {info[4][0] for info in infos}
    if not ips:
        raise UserFacingError('Medya hostu çözümlenemedi', 'network', 502)
    for raw_ip in ips:
        try:
            addr = ipaddress.ip_address(raw_ip)
        except ValueError:
            raise UserFacingError('Güvensiz medya adresi engellendi', 'blocked', 502)
        if not addr.is_global:
            logger.warning('SSRF engellendi: %s -> %s', parsed.hostname, raw_ip)
            raise UserFacingError('Güvensiz medya adresi engellendi', 'blocked', 502)
    return True


def get_client_ip():
    return request.remote_addr or '127.0.0.1'


def clean_text(value, limit=300):
    if not isinstance(value, str):
        return ''
    return re.sub(r'[\x00-\x08\x0b\x0c\x0e-\x1f\x7f]', '', value).strip()[:limit]


def format_file_size(bytes_size):
    if not bytes_size:
        return '0 B'
    size = float(bytes_size)
    for unit in ['B', 'KB', 'MB', 'GB']:
        if size < 1024:
            return f'{size:.1f} {unit}'
        size /= 1024
    return f'{size:.1f} TB'


def build_download_name(data, file_id, ext):
    author = (data.get('author') or {})
    author_part = author.get('unique_id') or author.get('nickname') or ''
    title = data.get('title') or ''
    slug = re.sub(r'[^\w\s-]', '', f'{author_part} {title}'.strip(), flags=re.UNICODE)
    slug = re.sub(r'[\s_-]+', '_', slug).strip('_-')[:60]
    base = f'tiktok_{slug}' if slug else 'tiktok'
    return f'{base}_{file_id[:8]}.{ext}'


_tls = threading.local()


def get_http():
    sess = getattr(_tls, 'http', None)
    if sess is None:
        sess = requests.Session()
        # urllib3 1.26.x (common on Android/Pydroid) does not accept
        # backoff_max in Retry.__init__. Keep the retry policy conservative and
        # compatible with both urllib3 1.26 and 2.x.
        retry_options = {
            'total': 1, 'connect': 1, 'read': 0, 'status': 1,
            'backoff_factor': 0.20,
            'status_forcelist': (500, 502, 503, 504),
            'allowed_methods': frozenset(['GET']),
            'respect_retry_after_header': True,
            'raise_on_status': False
        }
        try:
            retry = Retry(**retry_options)
        except TypeError as retry_error:
            # Compatibility with older urllib3 releases before allowed_methods.
            if 'allowed_methods' not in str(retry_error):
                raise
            retry_options['method_whitelist'] = retry_options.pop('allowed_methods')
            retry = Retry(**retry_options)
        # pool_block=False prevents a worker from waiting indefinitely for a
        # pooled connection when Android networking is under pressure.
        adapter = HTTPAdapter(max_retries=retry, pool_connections=4, pool_maxsize=8, pool_block=False)
        sess.mount('https://', adapter)
        sess.mount('http://', adapter)
        sess.headers.update({'User-Agent': USER_AGENT})
        _tls.http = sess
    return sess


_api_pace_lock = threading.Lock()
_api_next_slot = 0.0


def _pace_api():
    """Reserve a rate-limit slot without sleeping while holding the global lock."""
    global _api_next_slot
    with _api_pace_lock:
        now = time.monotonic()
        slot = max(now, _api_next_slot)
        _api_next_slot = slot + API_MIN_INTERVAL
    delay = slot - now
    if delay > 0:
        time.sleep(delay)


# ------------------------------------------------------------------ tikwm
class TikTokAPI:
    BASE_URL = 'https://tikwm.com/api/'
    USER_INFO_URL = 'https://tikwm.com/api/user/info'
    USER_POSTS_URL = 'https://tikwm.com/api/user/posts'

    @staticmethod
    def _cache_key(a, b):
        return hashlib.sha256(f'data|{a}|{b}'.encode('utf-8')).hexdigest()

    @staticmethod
    def _read_cache(a, b, allow_expired=False):
        try:
            if allow_expired:
                row = get_db().execute(
                    'SELECT video_data FROM cache WHERE url_hash = ?',
                    (TikTokAPI._cache_key(a, b),)).fetchone()
            else:
                row = get_db().execute(
                    'SELECT video_data FROM cache WHERE url_hash = ? AND expires_at > ?',
                    (TikTokAPI._cache_key(a, b), sqlite_timestamp())).fetchone()
            if row and row['video_data']:
                return json.loads(row['video_data'])
        except (sqlite3.Error, json.JSONDecodeError) as exc:
            logger.warning('Önbellek okuma hatası: %s', exc)
        return None

    @staticmethod
    def _write_cache(a, b, data, ttl=None):
        try:
            db = get_db()
            db.execute(
                'INSERT OR REPLACE INTO cache (url_hash, media_url, media_type, quality, video_data, expires_at) '
                'VALUES (?, ?, ?, ?, ?, ?)',
                (TikTokAPI._cache_key(a, b), '', 'meta', b,
                 json.dumps(data, ensure_ascii=False),
                 sqlite_timestamp(datetime.now() + timedelta(seconds=ttl if ttl is not None else CACHE_TTL_SECONDS))))
            db.commit()
        except sqlite3.Error as exc:
            logger.warning('Önbellek yazma hatası: %s', exc)

    @staticmethod
    def _api_json(url, params, not_found_code='api_error'):
        _pace_api()
        try:
            with get_http().get(url, params=params, headers=API_HEADERS,
                                timeout=API_TIMEOUT) as resp:
                if resp.status_code == 429:
                    retry_after = resp.headers.get('Retry-After', '')
                    suffix = f' (Retry-After: {retry_after}s)' if retry_after.isdigit() else ''
                    raise UserFacingError(
                        'API istek limiti aşıldı, biraz bekleyin' + suffix,
                        'api_rate_limited', 503)
                if resp.status_code in (401, 403):
                    raise UserFacingError('API erişimi reddedildi', 'api_error', 502)
                if resp.status_code >= 500:
                    raise UserFacingError(f'API geçici HTTP {resp.status_code} hatası',
                                           'api_error', 502)
                if resp.status_code >= 400:
                    raise UserFacingError(f'API HTTP {resp.status_code} hatası',
                                           'api_error', 502)
                try:
                    payload = resp.json()
                except (ValueError, requests.exceptions.JSONDecodeError):
                    raise UserFacingError('API geçersiz JSON yanıtı döndürdü',
                                           'api_error', 502)
        except UserFacingError:
            raise
        except requests.exceptions.Timeout:
            raise UserFacingError('API zaman aşımına uğradı; önbellek varsa kullanılacak',
                                   'timeout', 504)
        except requests.exceptions.RequestException as exc:
            logger.warning('API bağlantı hatası: %s', exc)
            raise UserFacingError('API sunucusuna bağlanılamadı',
                                   'network', 502)

        if not isinstance(payload, dict):
            raise UserFacingError('API beklenmeyen yanıt biçimi döndürdü',
                                   'api_error', 502)
        api_code = payload.get('code')
        if api_code not in (0, '0', None) or not isinstance(payload.get('data', {}), dict):
            msg = str(payload.get('msg') or payload.get('message') or 'Bilinmeyen API hatası')
            low = msg.lower()
            if any(k in low for k in ('rate', 'limit', 'frequent', 'too many')):
                raise UserFacingError('API istek limiti aşıldı, biraz bekleyin',
                                       'api_rate_limited', 503)
            if any(k in low for k in ('not found', 'removed', 'private', 'unavailable', 'no user')):
                raise UserFacingError(f'API hatası: {msg}', not_found_code, 404)
            raise UserFacingError(f'API hatası: {msg}', 'api_error', 502)
        return payload.get('data') or {}

    @staticmethod
    def _transient_error(exc):
        return exc.code in {'timeout', 'network', 'api_error', 'api_rate_limited'}

    @staticmethod
    def get_data(url, quality='hd', refresh=False):
        cached = TikTokAPI._read_cache(url, quality) if not refresh else None
        if cached is not None:
            return cached
        try:
            data = TikTokAPI._api_json(
                TikTokAPI.BASE_URL,
                {'url': url, 'hd': 1 if quality == 'hd' else 0}, 'not_found')
        except UserFacingError as exc:
            stale = TikTokAPI._read_cache(url, quality, allow_expired=True)
            if stale is not None and TikTokAPI._transient_error(exc):
                logger.warning('TikWM geçici hata verdi; eski video önbelleği kullanılıyor (%s)', exc.code)
                return stale
            raise
        if not data:
            raise UserFacingError('Video verisi bulunamadı', 'not_found', 404)
        TikTokAPI._write_cache(url, quality, data)
        return data

    @staticmethod
    def resolve_media(url, media_type, quality='hd', refresh=False):
        data = TikTokAPI.get_data(url, quality, refresh)
        if media_type == 'video':
            if quality == 'hd':
                media_url = data.get('hdplay') or data.get('play') or data.get('wmplay')
            else:
                media_url = data.get('play') or data.get('wmplay')
            if not media_url:
                raise UserFacingError('Video bağlantısı bulunamadı', 'media_not_found', 404)
        elif media_type == 'audio':
            music_info = data.get('music_info') or {}
            media_url = data.get('music') or music_info.get('play')
            if not media_url:
                raise UserFacingError('Bu içerikte ses parçası bulunamadı', 'no_audio', 404)
        elif media_type == 'image':
            images = data.get('images') or []
            if not images or not isinstance(images[0], str):
                raise UserFacingError('Bu içerik bir görsel gönderisi değil', 'no_images', 404)
            media_url = images[0]
        else:
            raise UserFacingError('Geçersiz medya tipi', 'invalid_type', 400)
        if isinstance(media_url, str) and media_url.startswith('/'):
            media_url = 'https://tikwm.com' + media_url
        return media_url, data

    @staticmethod
    def get_video_info(url):
        data = TikTokAPI.get_data(url, 'hd')
        author = data.get('author') or {}
        return {
            'title': data.get('title', 'Başlıksız'),
            'author': author.get('nickname', 'Bilinmeyen'),
            'author_unique_id': author.get('unique_id', ''),
            'author_id': author.get('id', ''),
            'author_avatar': author.get('avatar', ''),
            'plays': data.get('play_count', 0),
            'likes': data.get('digg_count', 0),
            'comments': data.get('comment_count', 0),
            'shares': data.get('share_count', 0),
            'duration': data.get('duration', 0),
            'create_time': data.get('create_time', 0),
            'has_images': bool(data.get('images')),
            'has_music': bool(data.get('music')),
            'cover': data.get('cover', ''),
            'size': data.get('size') or 0,
            'hd_size': data.get('hd_size') or 0,
            'wm_size': data.get('wm_size') or 0,
        }

    @staticmethod
    def get_user_info(unique_id, refresh=False):
        uid = (unique_id or '').strip().lstrip('@')
        if not UNIQUE_ID_RE.match(uid):
            raise UserFacingError('Geçersiz kullanıcı adı', 'invalid_request', 400)
        if not refresh:
            cached = TikTokAPI._read_cache(uid, 'account')
            if cached is not None:
                return cached
        try:
            data = TikTokAPI._api_json(TikTokAPI.USER_INFO_URL,
                                       {'unique_id': uid}, 'account_not_found')
        except UserFacingError as exc:
            stale = TikTokAPI._read_cache(uid, 'account', allow_expired=True)
            if stale is not None and TikTokAPI._transient_error(exc):
                logger.warning('TikWM hesap API geçici hatası; eski profil önbelleği kullanılıyor')
                return stale
            raise
        user = data.get('user') or {}
        stats = data.get('stats') or {}
        if not user:
            raise UserFacingError('Hesap bulunamadı', 'account_not_found', 404)
        bio = user.get('bioLink') or {}
        result = {
            'unique_id': user.get('uniqueId') or uid,
            'nickname': clean_text(user.get('nickname') or uid, 80),
            'avatar': user.get('avatarLarger') or user.get('avatarMedium') or user.get('avatarThumb') or '',
            'signature': clean_text(user.get('signature', ''), 400),
            'verified': bool(user.get('verified')),
            'private_account': bool(user.get('privateAccount')),
            'region': clean_text(user.get('region') or '', 8),
            'create_time': user.get('createTime') or 0,
            'user_id': str(user.get('id') or ''),
            'sec_uid': clean_text(user.get('secUid') or '', 120),
            'bio_link': clean_text(bio.get('link') or '', 200),
            'bio_link_risk': bio.get('risk'),
            'followers': stats.get('followerCount'),
            'following': stats.get('followingCount'),
            'hearts': stats.get('heartCount') if stats.get('heartCount') is not None else stats.get('heart'),
            'videos': stats.get('videoCount'),
            'digg_count': stats.get('diggCount'),
            'partial': False,
        }
        TikTokAPI._write_cache(uid, 'account', result, ACCOUNT_TTL_SECONDS)
        return result

    @staticmethod
    def get_user_posts(unique_id, count=12, refresh=False):
        uid = (unique_id or '').strip().lstrip('@')
        if not UNIQUE_ID_RE.match(uid):
            raise UserFacingError('Geçersiz kullanıcı adı', 'invalid_request', 400)
        count = max(1, min(35, int(count)))
        key = f'{uid}|{count}'
        if not refresh:
            cached = TikTokAPI._read_cache(key, 'posts')
            if cached is not None:
                return cached
        try:
            data = TikTokAPI._api_json(
                TikTokAPI.USER_POSTS_URL,
                {'unique_id': uid, 'count': count, 'cursor': 0}, 'posts_unavailable')
        except UserFacingError as exc:
            stale = TikTokAPI._read_cache(key, 'posts', allow_expired=True)
            if stale is not None and TikTokAPI._transient_error(exc):
                logger.warning('TikWM gönderi API geçici hatası; eski gönderi önbelleği kullanılıyor')
                return stale
            raise
        out = []
        for v in (data.get('videos') or [])[:count]:
            out.append({
                'id': str(v.get('video_id') or v.get('id') or ''),
                'title': clean_text(v.get('title', ''), 160),
                'cover': v.get('cover') or v.get('origin_cover') or '',
                'plays': v.get('play_count') or 0,
                'likes': v.get('digg_count') or 0,
                'comments': v.get('comment_count') or 0,
                'shares': v.get('share_count') or 0,
                'duration': v.get('duration') or 0,
                'create_time': v.get('create_time') or 0,
                'is_photo': bool(v.get('images')),
            })
        TikTokAPI._write_cache(key, 'posts', out, POSTS_TTL_SECONDS)
        return out


def compute_account_metrics(info, posts):
    n = len(posts)
    tp = sum(p.get('plays') or 0 for p in posts)
    tl = sum(p.get('likes') or 0 for p in posts)
    tc = sum(p.get('comments') or 0 for p in posts)
    ts = sum(p.get('shares') or 0 for p in posts)
    fol, fog = info.get('followers'), info.get('following')
    hearts, videos = info.get('hearts'), info.get('videos')
    ct = info.get('create_time') or 0
    return {
        'posts_sampled': n,
        'sample_plays': tp,
        'sample_likes': tl,
        'avg_plays': round(tp / n) if n else None,
        'avg_likes': round(tl / n) if n else None,
        'engagement_rate': round((tl + tc + ts) / tp * 100, 2) if tp else None,
        'follower_ratio': round(fol / fog, 2) if (fol is not None and fog) else None,
        'likes_per_video': round(hearts / videos) if (hearts is not None and videos) else None,
        'account_age_days': int((time.time() - ct) / 86400) if ct else None,
    }


def fetch_media_stream(media_url, extra_headers=None):
    """SSRF korumalı, yönlendirmeleri tek tek doğrulayan medya akışı."""
    headers = dict(MEDIA_HEADERS)
    if extra_headers:
        headers.update(extra_headers)
    url = media_url
    for _ in range(MAX_MEDIA_REDIRECTS + 1):
        assert_public_media_url(url)
        try:
            resp = get_http().get(url, headers=headers, stream=True,
                                  timeout=MEDIA_TIMEOUT, allow_redirects=False)
        except requests.exceptions.Timeout:
            raise UserFacingError('Medya sunucusu zaman aşımına uğradı', 'timeout', 504)
        except requests.exceptions.RequestException as exc:
            logger.error('Medya bağlantı hatası: %s', exc)
            raise UserFacingError('Medya sunucusuna bağlanılamadı', 'network', 502)
        if resp.status_code in (301, 302, 303, 307, 308):
            loc = resp.headers.get('Location')
            resp.close()
            if not loc:
                raise UserFacingError('Medya yönlendirmesi geçersiz', 'network', 502)
            url = urljoin(url, loc)
            continue
        if resp.status_code == 429:
            resp.close()
            raise UserFacingError('Medya sunucusu istek sınırına ulaştı; sonra tekrar deneyin',
                                   'api_rate_limited', 503)
        if resp.status_code >= 500:
            resp.close()
            raise UserFacingError(f'Medya sunucusu geçici HTTP {resp.status_code} hatası',
                                   'network', 502)
        return resp
    raise UserFacingError('Çok fazla medya yönlendirmesi', 'network', 502)


def fetch_media_with_refresh(url, media_type, quality, extra_headers=None):
    media_url, data = TikTokAPI.resolve_media(url, media_type, quality)
    resp = fetch_media_stream(media_url, extra_headers)
    if resp.status_code in (403, 410):
        resp.close()
        media_url, data = TikTokAPI.resolve_media(url, media_type, quality, refresh=True)
        resp = fetch_media_stream(media_url, extra_headers)
    return resp, data


class MediaConverter:
    _ffmpeg_available = None

    @staticmethod
    def is_ffmpeg_available():
        if MediaConverter._ffmpeg_available is None:
            MediaConverter._ffmpeg_available = shutil.which('ffmpeg') is not None
        return MediaConverter._ffmpeg_available

    @staticmethod
    def convert_to_mp3(input_path, output_path, bitrate='192k'):
        try:
            subprocess.run(['ffmpeg', '-hide_banner', '-loglevel', 'error', '-i', input_path,
                            '-vn', '-acodec', 'libmp3lame', '-ab', bitrate, '-ar', '44100',
                            '-y', output_path], check=True, capture_output=True, timeout=180)
            return os.path.exists(output_path) and os.path.getsize(output_path) > 0
        except (subprocess.SubprocessError, OSError) as exc:
            logger.warning('MP3 dönüştürme hatası: %s', exc)
            return False


# ------------------------------------------------------------------ arayüz
HTML_TEMPLATE = r"""<!DOCTYPE html>
<html lang="tr" data-theme="black">
<head>
<meta charset="UTF-8">
<meta name="viewport" content="width=device-width, initial-scale=1.0, viewport-fit=cover">
<meta name="description" content="VORAX MONO — TikTok video, ses, görsel indirme ve açık hesap istihbaratı konsolu">
<meta name="theme-color" content="#000000" id="metaTheme">
<meta name="csrf-token" content="{{ csrf_token() }}">
<title>VORAX MONO — TikTok İndirici</title>
<link rel="manifest" href="/static/manifest.json">
<link rel="icon" href="/favicon.ico" type="image/svg+xml">
<style nonce="{{ csp_nonce }}">
:root{
--bg:#000000;--s1:#070707;--s2:#0D0D0D;--s3:#151515;--s4:#1D1D1D;
--ink:#F5F5F5;--ink2:rgba(245,245,245,.62);--ink3:rgba(245,245,245,.38);--ink4:rgba(245,245,245,.20);
--line:rgba(255,255,255,.09);--line2:rgba(255,255,255,.17);--line3:rgba(255,255,255,.28);
--acc:#FFFFFF;--acc-ink:#050505;--acc-soft:rgba(255,255,255,.08);--acc-glow:rgba(255,255,255,.10);
--glass:rgba(255,255,255,.035);--glass2:rgba(255,255,255,.055);
--hi:rgba(255,255,255,.10);
--metal-hair:rgba(255,255,255,.045);
--metal-sheen:linear-gradient(105deg,transparent 40%,rgba(255,255,255,.09) 50%,transparent 60%);
--metal-face:linear-gradient(180deg,rgba(255,255,255,.07),rgba(255,255,255,.015) 16%,transparent 52%,rgba(0,0,0,.36));
--metal-edge:inset 0 1px 0 rgba(255,255,255,.13),inset 0 0 0 1px rgba(255,255,255,.03);
--metal-deep:inset 0 -1px 0 rgba(0,0,0,.5),0 14px 30px rgba(0,0,0,.5);
--brush:repeating-linear-gradient(90deg,var(--metal-hair) 0 1px,transparent 1px 4px);
--brush-v:repeating-linear-gradient(0deg,var(--metal-hair) 0 1px,transparent 1px 5px);
--chrome:linear-gradient(180deg,#FFFFFF,#D8D8D8 48%,#9C9C9C 52%,#C9C9C9);
--chrome-ink:#0A0A0A;
--groove:inset 0 1px 3px rgba(0,0,0,.55),inset 0 0 0 1px var(--line);
--frost:blur(12px) saturate(1.08);
--shadow:var(--metal-edge),0 18px 44px rgba(0,0,0,.62);
--lift:var(--metal-edge),0 26px 64px rgba(0,0,0,.78),0 0 40px var(--acc-glow);
--spot:rgba(255,255,255,.07);--scrim:rgba(0,0,0,.72);
--sbw:288px;--topbar:64px;
--r1:10px;--r2:14px;--r3:18px;--r4:24px;
--d1:150ms;--d2:200ms;--d3:250ms;--d4:350ms;--d5:420ms;
--ease:cubic-bezier(.22,1,.36,1);--spring:cubic-bezier(.34,1.56,.64,1);
--font:-apple-system,BlinkMacSystemFont,"SF Pro Display","Segoe UI",Inter,Roboto,sans-serif;
}
[data-theme="white"]{
--bg:#FFFFFF;--s1:#F6F6F6;--s2:#EFEFEF;--s3:#E7E7E7;--s4:#DEDEDE;
--ink:#0A0A0A;--ink2:rgba(10,10,10,.64);--ink3:rgba(10,10,10,.42);--ink4:rgba(10,10,10,.22);
--line:rgba(0,0,0,.10);--line2:rgba(0,0,0,.18);--line3:rgba(0,0,0,.30);
--acc:#0A0A0A;--acc-ink:#FFFFFF;--acc-soft:rgba(0,0,0,.06);--acc-glow:rgba(0,0,0,.07);
--glass:rgba(0,0,0,.028);--glass2:rgba(0,0,0,.05);
--hi:rgba(255,255,255,.85);
--metal-hair:rgba(0,0,0,.05);
--metal-sheen:linear-gradient(105deg,transparent 40%,rgba(255,255,255,.65) 50%,transparent 60%);
--metal-face:linear-gradient(180deg,#FFFFFF,#ECECEC 16%,#F6F6F6 60%,#DCDCDC);
--metal-edge:inset 0 1px 0 #FFFFFF,inset 0 0 0 1px rgba(0,0,0,.05);
--metal-deep:inset 0 -1px 0 rgba(0,0,0,.10),0 10px 22px rgba(0,0,0,.12);
--chrome:linear-gradient(180deg,#4E4E4E,#1D1D1D 48%,#000000 52%,#2A2A2A);
--chrome-ink:#FFFFFF;
--groove:inset 0 1px 3px rgba(0,0,0,.16),inset 0 0 0 1px var(--line);
--shadow:var(--metal-edge),0 14px 36px rgba(0,0,0,.10);
--lift:var(--metal-edge),0 22px 52px rgba(0,0,0,.16),0 0 32px var(--acc-glow);
--spot:rgba(0,0,0,.05);--scrim:rgba(255,255,255,.72);
}
*{margin:0;padding:0;box-sizing:border-box}
html{color-scheme:dark}
[data-theme="white"]{color-scheme:light}
body{background:var(--bg);color:var(--ink);font-family:var(--font);line-height:1.5;min-height:100vh;
overflow-x:hidden;-webkit-font-smoothing:antialiased;
transition:background-color var(--d5) var(--ease),color var(--d5) var(--ease)}
[hidden]{display:none!important}
:focus-visible{outline:2px solid var(--acc);outline-offset:2px;border-radius:6px}
::selection{background:var(--acc);color:var(--acc-ink)}
::-webkit-scrollbar{width:10px;height:10px}
::-webkit-scrollbar-track{background:var(--s1);border-left:1px solid var(--line)}
::-webkit-scrollbar-thumb{background:linear-gradient(180deg,var(--s4),var(--s2));border:2px solid var(--s1);border-radius:99px}
::-webkit-scrollbar-thumb:hover{background:var(--ink4)}
*{scrollbar-width:thin;scrollbar-color:var(--s4) var(--s1)}
.mb10{margin-bottom:10px}.mb14{margin-bottom:14px}.mt8{margin-top:8px}.mt10{margin-top:10px}.mt15{margin-top:15px}
.gap8{gap:8px}.sect-inline{margin:16px 0 9px}
.atmos{position:fixed;inset:-60px;z-index:0;pointer-events:none;will-change:transform;
background:radial-gradient(680px 460px at 8% -8%, var(--acc-glow),transparent 62%),
radial-gradient(760px 560px at 106% 110%,var(--glass2),transparent 60%),
radial-gradient(460px 340px at 78% 12%,var(--glass),transparent 66%)}
.grain{position:fixed;inset:0;z-index:0;pointer-events:none;opacity:.10;
background-image:radial-gradient(circle at 13% 18%,rgba(255,255,255,.22) 0 1px,transparent 1.4px),
radial-gradient(circle at 76% 38%,rgba(255,255,255,.16) 0 1px,transparent 1.5px),
radial-gradient(circle at 43% 82%,rgba(255,255,255,.13) 0 1px,transparent 1.5px),
repeating-linear-gradient(0deg,rgba(255,255,255,.012) 0 1px,transparent 1px 4px)}
.vx-icon{display:inline-block;vertical-align:middle;flex:none;color:var(--ink)}
.i2{color:var(--ink2)}.i3{color:var(--ink3)}.i4{color:var(--ink4)}.ia{color:var(--acc)}
.box{display:inline-flex;align-items:center;justify-content:center;flex:none;border:1px solid var(--line2);
border-radius:var(--r2);background:var(--metal-face),var(--brush),linear-gradient(180deg,var(--s3),var(--s2));
box-shadow:var(--metal-edge);
transition:border-color var(--d2) var(--ease),transform var(--d2) var(--ease),box-shadow var(--d2) var(--ease)}
.b40{width:40px;height:40px}.b48{width:48px;height:48px}.b56{width:56px;height:56px;border-radius:var(--r3)}
.bfeat{box-shadow:var(--metal-edge),0 0 26px var(--acc-glow)}
.card{position:relative;border:1px solid var(--line2);border-radius:var(--r3);
background:var(--metal-sheen),var(--metal-face),var(--brush),linear-gradient(180deg,var(--glass2),var(--glass));
backdrop-filter:var(--frost);-webkit-backdrop-filter:var(--frost);box-shadow:var(--shadow);
transition:transform var(--d3) var(--ease),box-shadow var(--d3) var(--ease),border-color var(--d3) var(--ease)}
.card::before{content:"";position:absolute;inset:0;border-radius:inherit;pointer-events:none;opacity:0;
background:radial-gradient(340px 240px at var(--mx,50%) var(--my,0%),var(--spot),transparent 70%);
transition:opacity var(--d3) var(--ease)}
.card.spot:hover::before{opacity:1}
.card.hov:hover{transform:translateY(-2px);box-shadow:var(--lift);border-color:var(--line3)}
.ibtn{display:inline-flex;align-items:center;justify-content:center;width:40px;height:40px;flex:none;
border:1px solid var(--line2);border-radius:12px;cursor:pointer;color:var(--ink2);
background:var(--metal-face),var(--glass);backdrop-filter:blur(8px);-webkit-backdrop-filter:blur(8px);
box-shadow:var(--metal-edge);
transition:background var(--d2) ease,border-color var(--d2) ease,transform var(--d2) var(--spring),color var(--d2) ease}
.ibtn:hover{background:var(--metal-face),var(--glass2);border-color:var(--line3);color:var(--ink)}
.ibtn:active{transform:scale(.96)}
.ibtn.sm{width:32px;height:32px;border-radius:9px}
.btn{display:inline-flex;align-items:center;justify-content:center;gap:8px;padding:11px 18px;border-radius:12px;
font:600 13px/1 var(--font);cursor:pointer;border:1px solid var(--line2);color:var(--ink);
background:var(--brush),var(--metal-face),linear-gradient(180deg,var(--s3),var(--s1));
box-shadow:var(--metal-edge);position:relative;overflow:hidden;
transition:background var(--d2) ease,border-color var(--d2) ease,transform var(--d2) var(--spring),filter var(--d2) ease}
.btn:hover{border-color:var(--line3);filter:brightness(1.08)}
.btn:active{transform:scale(.97)}
.btn.pri{background:var(--brush),var(--chrome);color:var(--chrome-ink);border-color:var(--line3);
box-shadow:var(--metal-edge),0 6px 18px rgba(0,0,0,.45)}
.btn.pri .vx-icon{color:var(--chrome-ink)}
.btn.pri:hover{filter:brightness(.93)}
[data-theme="white"] .btn.pri:hover{filter:brightness(1.3)}
.btn .vx-icon{color:inherit}
.btn:disabled{opacity:.4;cursor:not-allowed;transform:none}
.chip{display:inline-flex;align-items:center;gap:6px;padding:6px 11px;border-radius:99px;border:1px solid var(--line2);
background:var(--metal-face),var(--glass);backdrop-filter:blur(8px);-webkit-backdrop-filter:blur(8px);
box-shadow:var(--metal-edge);font:600 11px/1 var(--font);color:var(--ink2);white-space:nowrap}
.chip.on{border-color:var(--line3);color:var(--ink)}
.num{font-variant-numeric:tabular-nums}
/* ---------- sidebar ---------- */
.app{position:relative;z-index:1;padding-left:var(--sbw);transition:padding-left var(--d5) var(--ease)}
.vsb{position:fixed;left:0;top:0;bottom:0;width:var(--sbw);z-index:60;display:flex;flex-direction:column;
background:var(--metal-face),var(--brush-v),linear-gradient(180deg,color-mix(in srgb,var(--s2) 88%,transparent),color-mix(in srgb,var(--s1) 92%,transparent));
backdrop-filter:blur(18px) saturate(1.1);-webkit-backdrop-filter:blur(18px) saturate(1.1);
border-right:1px solid var(--line2);
transition:width var(--d5) var(--ease),transform var(--d5) var(--ease);will-change:transform}
.vsb.resizing{transition:none}
.vsb-head{display:flex;align-items:center;gap:11px;padding:16px 16px 12px;min-height:var(--topbar)}
.vsb-brand{min-width:0;flex:1}
.vsb-brand h1{font:800 15px/1.1 var(--font);letter-spacing:.6px}
.vsb-brand span{font:600 9px/1.3 var(--font);letter-spacing:1.4px;color:var(--ink3)}
.vsb-search{display:flex;align-items:center;gap:9px;margin:0 14px 10px;padding:9px 12px;border-radius:11px;
border:1px solid var(--line2);background:var(--metal-face),var(--glass);box-shadow:var(--metal-edge);
backdrop-filter:blur(8px);-webkit-backdrop-filter:blur(8px);
transition:border-color var(--d2) ease,box-shadow var(--d2) ease}
.vsb-search:focus-within{border-color:var(--line3);box-shadow:var(--metal-edge),0 0 0 3px var(--acc-soft)}
.vsb-search input{flex:1;min-width:0;background:none;border:none;outline:none;color:var(--ink);font:400 12.5px/1.4 var(--font)}
.vsb-search input::placeholder{color:var(--ink3)}
.vsb-scroll{flex:1;overflow-y:auto;overflow-x:hidden;padding:2px 12px 12px}
.vsb-foot{border-top:1px solid var(--line);padding:11px 14px;display:flex;flex-wrap:wrap;gap:7px}
.vsb-group{margin-bottom:3px;border-radius:var(--r2);position:relative}
.vsb-ghead{display:flex;align-items:center;gap:10px;width:100%;padding:10px 11px;border:1px solid transparent;
border-radius:var(--r2);background:none;color:var(--ink2);font:600 12.5px/1.2 var(--font);text-align:left;
cursor:pointer;position:relative;overflow:hidden;
transition:background var(--d2) ease,color var(--d2) ease,border-color var(--d2) ease}
.vsb-ghead::after{content:"";position:absolute;inset:0;pointer-events:none;transform:translateX(-110%);
background:linear-gradient(100deg,transparent,var(--acc-soft) 45%,transparent 78%);
transition:transform 520ms var(--ease)}
.vsb-ghead:hover::after{transform:translateX(110%)}
.vsb-ghead:hover{background:var(--glass);color:var(--ink);border-color:var(--line)}
.vsb-ghead .gi{color:var(--ink3);transition:color var(--d3) var(--ease),transform var(--d3) var(--spring)}
.vsb-group.open .vsb-ghead{color:var(--ink);background:var(--glass)}
.vsb-group.open .vsb-ghead .gi,.vsb-group.hasactive .vsb-ghead .gi{color:var(--acc)}
.vsb-gtitle{flex:1;min-width:0;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
.vsb-badge{font:700 10px/1 var(--font);color:var(--ink3);padding:4px 7px;border-radius:99px;border:1px solid var(--line);
transition:transform var(--d3) var(--spring),color var(--d3) ease,border-color var(--d3) ease}
.vsb-group.open .vsb-badge{transform:scale(1.04);color:var(--ink2);border-color:var(--line2)}
.vsb-chev{color:var(--ink3);transition:transform var(--d4) var(--spring),opacity var(--d3) ease}
.vsb-group.open .vsb-chev{transform:rotate(90deg) scale(1.06);opacity:1}
.vsb-ghead:hover .vsb-chev{transform:scale(1.08)}
.vsb-group.open .vsb-ghead:hover .vsb-chev{transform:rotate(90deg) scale(1.12)}
.vsb-bar{position:absolute;left:2px;top:12px;width:2px;height:18px;border-radius:2px;background:var(--acc);
transform:scaleY(0);transform-origin:top;opacity:0;box-shadow:0 0 10px var(--acc-glow);
transition:transform var(--d4) var(--ease),opacity var(--d3) ease}
.vsb-group.open .vsb-bar,.vsb-group.hasactive .vsb-bar{transform:scaleY(1);opacity:.9}
.vsb-body{display:grid;grid-template-rows:0fr;transition:grid-template-rows var(--d5) var(--ease)}
.vsb-group.open .vsb-body{grid-template-rows:1fr}
.vsb-inner{overflow:hidden;min-height:0}
.vsb-tree{position:relative;margin:2px 0 6px 21px;padding-left:15px}
.vsb-tree::before{content:"";position:absolute;left:0;top:0;width:1px;height:0;opacity:0;
background:linear-gradient(180deg,var(--line3),var(--line));
transition:height var(--d5) var(--ease) 40ms,opacity var(--d3) ease 40ms}
.vsb-group.open .vsb-tree::before{height:100%;opacity:1}
.vsb-tree::after{content:"";position:absolute;left:-1px;top:0;width:3px;height:22px;border-radius:3px;
background:linear-gradient(180deg,transparent,var(--acc),transparent);opacity:0;filter:blur(.4px)}
.vsb-group.opening .vsb-tree::after{animation:treelight 620ms var(--ease) 90ms 1}
@keyframes treelight{0%{opacity:0;transform:translateY(-10px)}25%{opacity:.5}100%{opacity:0;transform:translateY(var(--treeh,120px))}}
.vsb-item{display:flex;align-items:center;gap:10px;width:100%;padding:8px 10px;border-radius:10px;border:1px solid transparent;
background:none;color:var(--ink2);font:500 12.5px/1.25 var(--font);text-align:left;cursor:pointer;position:relative;
overflow:hidden;opacity:0;transform:translateX(-6px) scale(.985);
transition:opacity var(--d3) var(--ease) var(--dl,0ms),transform var(--d4) var(--ease) var(--dl,0ms),
background var(--d2) ease,color var(--d2) ease,border-color var(--d2) ease}
.vsb-group.open .vsb-item{opacity:1;transform:none}
.vsb-item::before{content:"";position:absolute;left:-15px;top:50%;width:11px;height:1px;background:var(--line2);
transform:scaleX(0);transform-origin:left;transition:transform var(--d3) var(--ease),background var(--d2) ease}
.vsb-group.open .vsb-item::before{transform:scaleX(1)}
.vsb-item:hover::before{background:var(--line3)}
.vsb-node{position:absolute;left:-19px;top:50%;width:5px;height:5px;margin-top:-2.5px;border-radius:50%;
background:var(--ink4);transform:scale(.8);
transition:transform var(--d3) var(--spring),background var(--d2) ease,box-shadow var(--d3) ease}
.vsb-item:hover .vsb-node{transform:scale(1.25);background:var(--ink2)}
.vsb-item.active .vsb-node{transform:scale(1.35);background:var(--acc);box-shadow:0 0 0 4px var(--acc-soft)}
.vsb-item::after{content:"";position:absolute;inset:0;pointer-events:none;transform:translateX(-110%);
background:linear-gradient(100deg,transparent,var(--acc-soft) 48%,transparent 80%);transition:transform 560ms var(--ease)}
.vsb-item:hover::after{transform:translateX(110%)}
.vsb-item:hover{background:var(--glass);color:var(--ink);border-color:var(--line);transform:translateX(3px)}
.vsb-item.active{background:var(--glass2);color:var(--ink);border-color:var(--line2);
box-shadow:var(--metal-edge),-2px 0 0 var(--acc)}
.vsb-item.active:hover{transform:none}
.vsb-item .vx-icon{color:inherit;opacity:.85}
.vsb-label{flex:1;min-width:0;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
.vsb-kbd{font:600 9px/1 var(--font);color:var(--ink3);border:1px solid var(--line);border-radius:5px;padding:3px 5px}
.vsb-dot{width:5px;height:5px;border-radius:50%;background:var(--acc);opacity:.75;flex:none}
.vsb-item mark{background:var(--acc);color:var(--acc-ink);border-radius:3px;padding:0 2px}
.vsb-empty{padding:16px 12px;font:400 11.5px/1.5 var(--font);color:var(--ink3);text-align:center}
.vsb-resize{position:absolute;right:-3px;top:0;bottom:0;width:7px;cursor:col-resize;z-index:5;
display:flex;align-items:center;justify-content:center}
.vsb-resize::after{content:"";width:2px;height:44px;border-radius:2px;background:var(--line2);opacity:0;
transition:opacity var(--d2) ease,background var(--d2) ease,height var(--d2) ease}
.vsb-resize:hover::after,.vsb-resize.drag::after{opacity:1;background:var(--acc);height:72px}
.vsb-scrim{position:fixed;inset:0;z-index:55;background:var(--scrim);backdrop-filter:blur(14px);
-webkit-backdrop-filter:blur(14px);opacity:0;pointer-events:none;transition:opacity var(--d4) var(--ease)}
.vsb-scrim.on{opacity:1;pointer-events:auto}
.vsb-preview{position:fixed;z-index:70;min-width:212px;max-width:264px;padding:10px;border-radius:var(--r2);
border:1px solid var(--line2);background:var(--metal-face),var(--brush),linear-gradient(180deg,var(--s3),var(--s2));
backdrop-filter:blur(24px);-webkit-backdrop-filter:blur(24px);box-shadow:var(--lift);
opacity:0;transform:translateX(-6px) scale(.97);pointer-events:none;
transition:opacity var(--d2) var(--ease),transform var(--d3) var(--spring)}
.vsb-preview.on{opacity:1;transform:none;pointer-events:auto}
.vsb-preview h4{font:700 10px/1 var(--font);letter-spacing:1px;text-transform:uppercase;color:var(--ink3);padding:4px 8px 8px}
.vsb-preview button{display:flex;align-items:center;gap:9px;width:100%;padding:8px;border:none;border-radius:9px;
background:none;color:var(--ink2);font:500 12px/1.2 var(--font);text-align:left;cursor:pointer}
.vsb-preview button:hover{background:var(--glass2);color:var(--ink)}
[data-rail="1"] .vsb-brand,[data-rail="1"] .vsb-search,[data-rail="1"] .vsb-gtitle,
[data-rail="1"] .vsb-badge,[data-rail="1"] .vsb-chev,[data-rail="1"] .vsb-body,
[data-rail="1"] .vsb-foot,[data-rail="1"] .vsb-resize,[data-rail="1"] .vsb-bar{display:none}
[data-rail="1"] .vsb-head{justify-content:center;padding:16px 8px 12px}
[data-rail="1"] .vsb-scroll{padding:2px 8px}
[data-rail="1"] .vsb-ghead{justify-content:center;padding:11px 0}
[data-rail="1"] .vsb-group{margin-bottom:5px}
/* ---------- topbar ---------- */
.topbar{position:sticky;top:0;z-index:40;display:flex;align-items:center;gap:10px;padding:12px 22px;
min-height:var(--topbar);border-bottom:1px solid var(--line2);
background:color-mix(in srgb,var(--bg) 72%,transparent);backdrop-filter:blur(22px) saturate(1.2);
-webkit-backdrop-filter:blur(22px) saturate(1.2);transition:padding var(--d3) var(--ease),box-shadow var(--d3) ease}
.topbar.tight{padding:8px 22px;box-shadow:0 10px 30px rgba(0,0,0,.28)}
.topbar .grow{flex:1}
.tb-title{font:700 13px/1.2 var(--font);letter-spacing:.3px;display:flex;align-items:center;gap:9px;min-width:0}
.tb-title span{overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
.menu-btn{display:none}
/* ---------- content ---------- */
.wrap{max-width:1080px;margin:0 auto;padding:26px 22px 72px}
.hero{display:flex;align-items:flex-end;gap:18px;margin-bottom:22px;flex-wrap:wrap}
.hero-txt{flex:1;min-width:240px}
.hero h2{font:800 30px/1.1 var(--font);letter-spacing:-.8px}
.hero p{font:400 13px/1.6 var(--font);color:var(--ink2);margin-top:7px;max-width:56ch}
.hero-stats{display:flex;gap:8px;flex-wrap:wrap}
.grid{display:grid;gap:14px}
.g2{grid-template-columns:1.15fr .85fr}
.g3{grid-template-columns:repeat(3,1fr)}
.g4{grid-template-columns:repeat(4,1fr)}
.pad{padding:20px}
.sect{margin-top:16px}
.sect-h{display:flex;align-items:center;gap:9px;margin-bottom:11px}
.sect-h h3{font:700 11px/1 var(--font);letter-spacing:1.3px;text-transform:uppercase;color:var(--ink3);flex:1;
display:flex;align-items:center;gap:8px}
.seg{display:flex;gap:5px;padding:5px;border:1px solid var(--line2);border-radius:13px;
background:var(--metal-face),var(--glass);box-shadow:var(--metal-edge);
backdrop-filter:blur(8px);-webkit-backdrop-filter:blur(8px)}
.seg button{flex:1;padding:9px 8px;border:none;border-radius:9px;background:none;color:var(--ink2);
font:600 12px/1 var(--font);cursor:pointer;transition:background var(--d2) ease,color var(--d2) ease}
.seg button:hover{color:var(--ink)}
.seg button.on{background:var(--chrome);color:var(--chrome-ink);box-shadow:var(--metal-edge)}
.urlrow{display:flex;align-items:center;gap:10px;padding:7px 7px 7px 14px;border:1px solid var(--line2);
border-radius:16px;background:var(--metal-face),var(--glass);box-shadow:var(--metal-edge);
backdrop-filter:blur(10px);-webkit-backdrop-filter:blur(10px);
transition:border-color var(--d2) ease,box-shadow var(--d2) ease,transform var(--d3) var(--ease)}
.urlrow:focus-within{border-color:var(--line3);box-shadow:var(--metal-edge),0 0 0 4px var(--acc-soft);transform:translateY(-1px)}
.urlrow input{flex:1;min-width:0;background:none;border:none;outline:none;color:var(--ink);font:400 14px/1.4 var(--font);padding:10px 0}
.urlrow input::placeholder{color:var(--ink3)}
.acts{display:grid;grid-template-columns:repeat(3,1fr);gap:10px;margin-top:12px}
.act{display:flex;align-items:center;gap:12px;padding:15px;cursor:pointer;text-align:left;color:var(--ink);
border:1px solid var(--line2);border-radius:var(--r3);
background:var(--metal-sheen),var(--metal-face),var(--brush),linear-gradient(180deg,var(--glass2),var(--glass));
backdrop-filter:blur(12px);-webkit-backdrop-filter:blur(12px);
box-shadow:var(--shadow);position:relative;overflow:hidden;
transition:transform var(--d3) var(--ease),box-shadow var(--d3) var(--ease),border-color var(--d3) ease}
.act:hover{transform:translateY(-3px);box-shadow:var(--lift);border-color:var(--line3)}
.act:hover .box{transform:translateY(-2px);border-color:var(--line3)}
.act:active{transform:scale(.985)}
.act:disabled{opacity:.42;cursor:not-allowed;transform:none;box-shadow:var(--shadow)}
.act.pri{border-color:var(--line3)}
.act-l{font:700 13px/1.2 var(--font);display:block}
.act-h{font:400 11px/1.3 var(--font);color:var(--ink3);margin-top:2px;display:block}
.preview{overflow:hidden}
.pv-media{width:100%;max-height:320px;background:var(--s1);display:block;object-fit:cover}
.pv-body{padding:16px}
.pv-title{font:600 14px/1.45 var(--font);overflow-wrap:anywhere}
.pv-author{font:400 12px/1.4 var(--font);color:var(--ink3);margin-top:3px;display:flex;align-items:center;gap:7px}
.pv-stats{display:flex;flex-wrap:wrap;gap:8px;margin-top:12px}
.badge{display:inline-flex;align-items:center;gap:6px;padding:4px 10px;border-radius:99px;border:1px solid var(--line2);
background:var(--glass2);box-shadow:var(--metal-edge);font:600 10.5px/1 var(--font);color:var(--ink2)}
/* transfer */
.transfer{padding:18px}
.eta-row{display:flex;align-items:center;gap:16px;flex-wrap:wrap;margin-bottom:14px}
.eta{display:flex;align-items:baseline;gap:6px}
.eta-v{font:800 40px/1 var(--font);letter-spacing:-1.5px;font-variant-numeric:tabular-nums}
.eta-u{font:600 12px/1 var(--font);color:var(--ink3)}
.eta-l{font:600 9.5px/1 var(--font);letter-spacing:1.2px;text-transform:uppercase;color:var(--ink3);margin-bottom:6px}
.eta-metrics{display:flex;gap:16px;flex-wrap:wrap;margin-left:auto}
.metric{text-align:right}
.metric-v{font:700 15px/1.2 var(--font);font-variant-numeric:tabular-nums}
.metric-l{font:500 9.5px/1 var(--font);letter-spacing:.9px;text-transform:uppercase;color:var(--ink3);margin-top:3px}
.spark{width:100%;height:38px;display:block;margin-bottom:10px;border-radius:8px;background:var(--glass);box-shadow:var(--metal-edge)}
.barw{height:7px;border-radius:99px;background:var(--s2);box-shadow:var(--groove);overflow:hidden;margin-bottom:8px}
.bar{height:100%;width:0%;background:var(--chrome);border-radius:99px;box-shadow:0 0 12px var(--acc-glow);transition:width var(--d2) linear}
.bar.indet{width:100%!important}
.bart{display:flex;justify-content:space-between;font:500 11px/1 var(--font);color:var(--ink3);font-variant-numeric:tabular-nums}
.tl{list-style:none;margin-top:16px;padding-top:14px;border-top:1px solid var(--line)}
.tl li{display:grid;grid-template-columns:28px 1fr;gap:12px;position:relative;padding-bottom:14px}
.tl li:last-child{padding-bottom:0}
.tl li::before{content:"";position:absolute;left:13.5px;top:28px;bottom:0;width:1px;background:var(--line2)}
.tl li:last-child::before{display:none}
.tl-n{width:28px;height:28px;border-radius:50%;display:flex;align-items:center;justify-content:center;position:relative;z-index:1;
border:1px solid var(--line2);background:var(--metal-face),var(--s2);color:var(--ink3);box-shadow:var(--metal-edge);
transition:background var(--d3) ease,border-color var(--d3) ease,color var(--d3) ease}
.tl-n.done{background:var(--chrome);border-color:var(--line3);color:var(--chrome-ink)}
.tl-n.cur{border-color:var(--acc);color:var(--acc)}
.tl-n.err{border-color:var(--ink2);color:var(--ink);background:var(--glass2)}
.tl-ring{position:absolute;inset:-5px;border-radius:50%;border:1px solid var(--acc);opacity:0;pointer-events:none}
.tl-t{font:600 12px/1.3 var(--font)}
.tl-m{font:400 11px/1.4 var(--font);color:var(--ink3);font-variant-numeric:tabular-nums}
.alert{display:flex;align-items:flex-start;gap:10px;padding:13px 15px;border-radius:var(--r2);
font:500 12.5px/1.5 var(--font);border:1px solid var(--line2);background:var(--metal-face),var(--glass);
box-shadow:var(--metal-edge);backdrop-filter:blur(8px);-webkit-backdrop-filter:blur(8px);overflow-wrap:anywhere}
.alert.ok{border-left:3px solid var(--acc)}
.alert.err{border-left:3px solid var(--ink3);background:var(--metal-face),var(--glass2)}
.loading{display:none;align-items:center;gap:10px;padding:12px 15px;border-radius:var(--r2);
border:1px solid var(--line2);background:var(--metal-face),var(--glass);box-shadow:var(--metal-edge);
color:var(--ink2);font:500 12px/1 var(--font)}
.loading.on{display:flex}
/* account */
.acct-top{display:flex;align-items:center;gap:14px}
.avatar{width:66px;height:66px;border-radius:17px;object-fit:cover;border:1px solid var(--line2);background:var(--s2);flex:none;filter:grayscale(1);box-shadow:var(--metal-edge)}
.avatar-f{width:66px;height:66px;border-radius:17px;flex:none}
.acct-id{flex:1;min-width:0}
.acct-name{display:flex;align-items:center;gap:7px;font:700 16px/1.3 var(--font);overflow-wrap:anywhere}
.acct-handle{font:400 12px/1.4 var(--font);color:var(--ink3);display:flex;align-items:center;gap:7px;margin-top:2px}
.acct-bio{font:400 12.5px/1.6 var(--font);color:var(--ink2);margin-top:13px;white-space:pre-line;overflow-wrap:anywhere}
.stat{padding:13px 10px;border:1px solid var(--line2);border-radius:var(--r2);
background:var(--metal-face),var(--glass);box-shadow:var(--metal-edge);
backdrop-filter:blur(8px);-webkit-backdrop-filter:blur(8px);text-align:center}
.stat-v{font:800 17px/1.2 var(--font);margin-top:7px;font-variant-numeric:tabular-nums}
.stat-l{font:500 9.5px/1 var(--font);letter-spacing:.7px;text-transform:uppercase;color:var(--ink3);margin-top:4px}
.kv{display:flex;align-items:center;gap:9px;padding:9px 11px;border:1px solid var(--line2);border-radius:11px;
background:var(--metal-face),var(--glass);box-shadow:var(--metal-edge);
backdrop-filter:blur(8px);-webkit-backdrop-filter:blur(8px)}
.kv-k{font:600 10px/1 var(--font);letter-spacing:.8px;text-transform:uppercase;color:var(--ink3);flex:none}
.kv-v{font:500 12px/1.3 var(--font);flex:1;min-width:0;overflow:hidden;text-overflow:ellipsis;white-space:nowrap;font-variant-numeric:tabular-nums}
.posts{display:grid;grid-template-columns:repeat(6,1fr);gap:8px}
.post{position:relative;border:1px solid var(--line2);border-radius:12px;overflow:hidden;background:var(--s2);
cursor:pointer;aspect-ratio:9/14;padding:0;display:block;box-shadow:var(--metal-edge);
transition:transform var(--d3) var(--ease),border-color var(--d2) ease,box-shadow var(--d3) ease}
.post:hover{transform:translateY(-3px);border-color:var(--line3);box-shadow:var(--lift)}
.post img{width:100%;height:100%;object-fit:cover;display:block;filter:grayscale(1) contrast(1.03)}
.post-f{position:absolute;inset:0;display:flex;align-items:center;justify-content:center;color:var(--ink4)}
.post-m{position:absolute;left:0;right:0;bottom:0;padding:14px 7px 6px;display:flex;align-items:center;gap:4px;
font:700 10px/1 var(--font);color:#fff;font-variant-numeric:tabular-nums;
background:linear-gradient(180deg,transparent,rgba(0,0,0,.82))}
.raw{margin-top:12px;border:1px solid var(--line2);border-radius:var(--r2);overflow:hidden;
background:var(--metal-face),linear-gradient(180deg,var(--s2),var(--s1));box-shadow:var(--metal-edge)}
.raw-h{display:flex;align-items:center;gap:9px;padding:10px 12px;border-bottom:1px solid var(--line)}
.raw-h span{flex:1;font:600 10.5px/1 var(--font);letter-spacing:1px;text-transform:uppercase;color:var(--ink3)}
.raw pre{margin:0;padding:13px;max-height:280px;overflow:auto;font:400 11px/1.65 ui-monospace,SFMono-Regular,Menlo,monospace;
color:var(--ink2);white-space:pre-wrap;word-break:break-word}
/* history */
.hlist{display:flex;flex-direction:column;gap:8px;max-height:300px;overflow-y:auto}
.hitem{display:flex;align-items:center;gap:12px;padding:10px 11px;border:1px solid var(--line2);border-radius:var(--r2);
background:var(--metal-face),var(--glass);box-shadow:var(--metal-edge);cursor:pointer;
backdrop-filter:blur(6px);-webkit-backdrop-filter:blur(6px);
transition:background var(--d2) ease,border-color var(--d2) ease,transform var(--d2) var(--ease)}
.hitem:hover{background:var(--metal-face),var(--glass2);border-color:var(--line3);transform:translateX(2px)}
.hmain{flex:1;min-width:0}
.hurl{font:500 12px/1.3 var(--font);overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
.hmeta{font:400 10px/1.4 var(--font);color:var(--ink3);margin-top:2px;font-variant-numeric:tabular-nums}
.empty{display:flex;flex-direction:column;align-items:center;gap:11px;padding:36px 20px;text-align:center}
.empty .vx-icon{color:var(--ink4)}
.empty-t{font:600 13px/1.3 var(--font);color:var(--ink2)}
.empty-s{font:400 11.5px/1.6 var(--font);color:var(--ink3);max-width:320px}
.foot{margin-top:26px;padding-top:16px;border-top:1px solid var(--line);text-align:center;
font:400 10.5px/1.8 var(--font);color:var(--ink3)}
kbd{display:inline-block;padding:2px 6px;border:1px solid var(--line2);border-bottom-width:2px;border-radius:5px;
background:var(--glass2);box-shadow:var(--metal-edge);font:600 9px/1.2 var(--font);color:var(--ink2)}
/* toast + tooltip + palette */
.toasts{position:fixed;top:16px;right:16px;z-index:120;display:flex;flex-direction:column;gap:9px;
pointer-events:none;max-width:min(370px,calc(100vw - 32px))}
.toast{display:flex;align-items:flex-start;gap:10px;padding:12px 15px;border-radius:var(--r2);pointer-events:auto;cursor:pointer;
border:1px solid var(--line2);background:var(--metal-face),var(--brush),linear-gradient(180deg,var(--s3),var(--s2));
backdrop-filter:blur(20px);-webkit-backdrop-filter:blur(20px);box-shadow:var(--lift);
font:500 12px/1.45 var(--font);animation:tin var(--d4) var(--ease),tout var(--d3) ease 3.1s forwards}
.toast.ok{border-left:3px solid var(--acc)}.toast.err{border-left:3px solid var(--ink3)}
.toast.warn{border-left:3px solid var(--ink4)}.toast.info{border-left:3px solid var(--line3)}
@keyframes tin{from{transform:translateX(110%);opacity:0}to{transform:none;opacity:1}}
@keyframes tout{to{transform:translateX(110%);opacity:0}}
.tip{position:fixed;z-index:130;pointer-events:none;padding:6px 10px;border-radius:8px;max-width:250px;
background:var(--metal-face),var(--s4);border:1px solid var(--line2);color:var(--ink);font:500 11px/1.35 var(--font);
box-shadow:var(--lift);backdrop-filter:blur(12px);-webkit-backdrop-filter:blur(12px);
opacity:0;transform:translateY(4px);transition:opacity var(--d1) ease,transform var(--d1) ease}
.tip.on{opacity:1;transform:none}
.pal-wrap{position:fixed;inset:0;z-index:140;background:var(--scrim);backdrop-filter:blur(18px);
-webkit-backdrop-filter:blur(18px);display:flex;align-items:flex-start;justify-content:center;
padding:13vh 18px 18px;opacity:0;pointer-events:none;transition:opacity var(--d3) ease}
.pal-wrap.on{opacity:1;pointer-events:auto}
.pal{width:100%;max-width:580px;overflow:hidden;transform:translateY(-10px) scale(.985);
transition:transform var(--d4) var(--spring)}
.pal-wrap.on .pal{transform:none}
.pal-in{display:flex;align-items:center;gap:11px;padding:15px 16px;border-bottom:1px solid var(--line)}
.pal-in input{flex:1;background:none;border:none;outline:none;color:var(--ink);font:400 14.5px/1.4 var(--font)}
.pal-in input::placeholder{color:var(--ink3)}
.pal-list{max-height:340px;overflow-y:auto;padding:8px}
.pal-i{display:flex;align-items:center;gap:11px;width:100%;padding:10px 12px;border:none;border-radius:11px;
background:none;color:var(--ink2);font:500 13px/1.2 var(--font);text-align:left;cursor:pointer}
.pal-i.on{background:var(--acc-soft);color:var(--ink);box-shadow:inset 0 0 0 1px var(--line2)}
.pal-i .vx-icon{color:inherit}
.pal-i kbd{margin-left:auto}
.pal-g{font:700 9px/1 var(--font);letter-spacing:1.2px;text-transform:uppercase;color:var(--ink4);padding:10px 12px 6px}
.noscript{position:fixed;left:18px;right:18px;bottom:18px;z-index:200;padding:14px;border-radius:var(--r2);
background:var(--acc);color:var(--acc-ink);text-align:center;font:600 13px/1.4 var(--font)}
/* ---------- VORAX Liquid Chrome / static 3D glints ---------- */
.card{
  background:
    radial-gradient(circle at 9% 13%,rgba(255,255,255,.78) 0 1px,transparent 1.8px),
    radial-gradient(circle at 87% 19%,rgba(255,255,255,.44) 0 .8px,transparent 1.7px),
    radial-gradient(circle at 72% 86%,rgba(255,255,255,.34) 0 .8px,transparent 1.7px),
    linear-gradient(145deg,rgba(255,255,255,.065),transparent 27%,rgba(255,255,255,.018) 62%,transparent),
    var(--metal-sheen),var(--metal-face),var(--brush),
    linear-gradient(180deg,rgba(255,255,255,.045),rgba(255,255,255,.012));
  border-color:rgba(255,255,255,.20);
  box-shadow:inset 0 1px 0 rgba(255,255,255,.20),inset 0 0 0 1px rgba(255,255,255,.035),
             inset 0 -18px 28px rgba(0,0,0,.22),0 14px 36px rgba(0,0,0,.58);
}
.btn,.act,.box,.ibtn,.chip,.urlrow,.seg,.hitem,.stat,.kv{
  border-color:var(--line2);
  box-shadow:inset 0 1px 0 rgba(255,255,255,.14),inset 0 0 0 1px rgba(255,255,255,.025),
             0 7px 20px rgba(0,0,0,.22);
}
.topbar{
  background:linear-gradient(180deg,rgba(30,30,30,.78),rgba(5,5,5,.78));
  border-bottom-color:rgba(255,255,255,.17);
  backdrop-filter:blur(14px) saturate(1.12);
  -webkit-backdrop-filter:blur(14px) saturate(1.12);
}
.vsb{
  background:linear-gradient(155deg,rgba(28,28,28,.96),rgba(3,3,3,.96) 62%);
  border-right:1px solid rgba(255,255,255,.17);
  box-shadow:inset -1px 0 0 rgba(255,255,255,.035),18px 0 46px rgba(0,0,0,.34);
  backdrop-filter:blur(12px) saturate(1.08);
  -webkit-backdrop-filter:blur(12px) saturate(1.08);
}
.act{
  background:
    radial-gradient(circle at 12% 16%,rgba(255,255,255,.30) 0 1px,transparent 1.8px),
    linear-gradient(135deg,rgba(255,255,255,.075),transparent 38%),
    var(--metal-sheen),var(--metal-face),var(--brush),linear-gradient(180deg,var(--glass2),var(--glass));
}
.btn.pri{
  background-image:linear-gradient(180deg,rgba(255,255,255,.38),transparent 48%),var(--chrome);
  box-shadow:inset 0 1px 0 rgba(255,255,255,.75),inset 0 -2px 0 rgba(0,0,0,.26),
             0 8px 22px rgba(0,0,0,.45);
}
/* Lower GPU/compositing cost on touch devices while retaining glass-like surfaces. */
@media (max-width:760px){
  .grain{display:none}
  .atmos{inset:0;will-change:auto;transform:none!important;opacity:.55}
  .card,.act,.ibtn,.chip,.urlrow,.seg,.hitem,.stat,.kv,.vsb,.topbar{
    backdrop-filter:blur(4px) saturate(1.02);
    -webkit-backdrop-filter:blur(4px) saturate(1.02);
  }
  .card::before{display:none}
  .card.hov:hover,.act:hover,.post:hover,.hitem:hover{transform:none;box-shadow:var(--shadow)}
  .card,.act,.post{transition:border-color 120ms ease,background-color 120ms ease}
}
@media (prefers-reduced-motion:reduce){
  .atmos,.grain{display:none!important}
  .card,.act,.post,.hitem,.btn,.ibtn{transition:none!important}
}

@media (max-width:1180px){.g2{grid-template-columns:1fr}.posts{grid-template-columns:repeat(4,1fr)}}
@media (max-width:1023px){
.app{padding-left:0}
.vsb{transform:translateX(-100%);width:min(320px,88vw);box-shadow:var(--lift)}
.vsb.open{transform:none}
.vsb-resize{display:none}
.menu-btn{display:inline-flex}
[data-rail="1"] .vsb-brand,[data-rail="1"] .vsb-search,[data-rail="1"] .vsb-gtitle,
[data-rail="1"] .vsb-badge,[data-rail="1"] .vsb-chev,[data-rail="1"] .vsb-body,[data-rail="1"] .vsb-foot{display:revert}
[data-rail="1"] .vsb-head{justify-content:flex-start;padding:16px 16px 12px}
[data-rail="1"] .vsb-ghead{justify-content:flex-start;padding:10px 11px}
[data-rail="1"] .vsb-scroll{padding:2px 12px 12px}
}
@media (max-width:760px){
.wrap{padding:18px 14px 60px}
.topbar{padding:10px 14px}
.hero h2{font-size:23px}
.g3,.g4,.acts{grid-template-columns:1fr}
.acts .act{flex-direction:row}
.g4{grid-template-columns:repeat(2,1fr)}
.posts{grid-template-columns:repeat(3,1fr)}
.eta-v{font-size:32px}
.eta-metrics{margin-left:0;width:100%;justify-content:space-between}
.metric{text-align:left}
.urlrow .btn span{display:none}
.urlrow .btn{padding:11px 13px}
}
@media (max-width:400px){.g4{grid-template-columns:1fr}.posts{grid-template-columns:repeat(2,1fr)}}
@media (max-width:760px){
  body{min-height:100dvh}
  .wrap{padding-bottom:max(60px,env(safe-area-inset-bottom))}
  .topbar{padding-top:max(10px,env(safe-area-inset-top))}
  .btn,.act,.ibtn,.vsb-ghead,.vsb-item{touch-action:manipulation}
  .urlrow{gap:7px;padding-left:10px}
  .urlrow input{font-size:16px}
  .seg button{min-height:40px}
  .act{min-height:58px}
  .vsb{padding-bottom:env(safe-area-inset-bottom)}
}
@media (hover:none){
  .card.hov:hover,.act:hover,.post:hover,.hitem:hover{transform:none}
}
@media (prefers-reduced-motion:reduce){
*,*::before,*::after{animation-duration:.01ms!important;animation-iteration-count:1!important;transition-duration:.01ms!important}
.vsb-item{opacity:1;transform:none}
.vsb-tree::before{height:100%;opacity:1}
.card.hov:hover,.act:hover,.post:hover,.hitem:hover{transform:none}
}

/* VORAX v6.3 — CRIMSON AMOLED / LOW-GPU SKIN */
:root{
 --bg:#000000;--s1:#050505;--s2:#090909;--s3:#101010;--s4:#181818;
 --ink:#F4F4F4;--ink2:#A6A6A6;--ink3:#707070;--ink4:#494949;
 --line:rgba(255,255,255,.075);--line2:rgba(255,255,255,.12);--line3:rgba(255,255,255,.19);
 --acc:#B5122A;--acc-ink:#FFFFFF;--acc-soft:rgba(181,18,42,.13);--acc-glow:rgba(181,18,42,.10);
 --glass:#090909;--glass2:#0D0D0D;--hi:#141414;
 --metal-hair:transparent;--metal-sheen:none;--metal-face:none;
 --metal-edge:inset 0 1px 0 rgba(255,255,255,.045);
 --metal-deep:none;--brush:none;--brush-v:none;
 --chrome:#B5122A;--chrome-ink:#FFFFFF;--groove:none;
 --frost:none;--shadow:0 2px 8px rgba(0,0,0,.28);--lift:0 3px 10px rgba(0,0,0,.34);
 --spot:transparent;--scrim:rgba(0,0,0,.82);
 --d1:100ms;--d2:120ms;--d3:120ms;--d4:140ms;--d5:160ms;
 --ease:linear;--spring:linear;
 color-scheme:dark;
}
html,body{background:#000!important;color:var(--ink)}
body{transition:none!important}
[data-theme="white"]{color-scheme:dark!important}
/* One accent only: all controls, focus states and progress use crimson. */
:focus-visible{outline:2px solid #B5122A!important;outline-offset:2px}
::selection{background:#B5122A;color:#fff}
.ia,.i2,.i3,.i4{color:var(--ink2)}
.btn.pri,.seg button.on,.bar{background:#B5122A!important;color:#fff!important;border-color:#B5122A!important}
.btn.pri .vx-icon{color:#fff!important}
.card,.act,.ibtn,.chip,.urlrow,.seg,.hitem,.stat,.kv,.vsb,.topbar,
.modal,.pal-box,.vsb-preview,.toast,.alert{
 background:#080808!important;
 backdrop-filter:none!important;-webkit-backdrop-filter:none!important;
 box-shadow:none!important;
}
.card,.act,.ibtn,.chip,.urlrow,.seg,.hitem,.stat,.kv,.vsb,.toast,.alert{
 border-color:#242424!important;
}
.card::before,.atmos,.grain{display:none!important}
.card.hov:hover,.act:hover,.post:hover,.hitem:hover{transform:none!important;box-shadow:none!important}
.btn,.ibtn,.act,.card,.post,.hitem,.vsb,.vsb-item,.vsb-ghead,.topbar,.app,
.urlrow,.seg,.chip,.pal-wrap,.pal-box,.toast,.alert{
 transition:none!important;animation:none!important;filter:none!important;
}
.vsb{background:#050505!important;will-change:auto!important}
.topbar{background:#000!important}
.vsb-item.active,.vsb-item.active .vsb-node{background:#160609!important;color:#fff!important}
.vsb-item.active{border-left:2px solid #B5122A!important}
.vsb-item.active .vsb-node{background:#B5122A!important}
.vsb-ghead:hover,.vsb-item:hover,.ibtn:hover,.btn:hover,.act:hover{background:#111!important}
.bar{box-shadow:none!important}
.spark{display:none!important}
#fpsChip,#themeBtn{display:none!important}
.spin-js{animation:none!important}
@media(max-width:760px){
 .wrap{padding:14px 12px max(52px,env(safe-area-inset-bottom))!important}
 .topbar{padding:9px 12px!important}
 .card,.act,.ibtn,.chip,.urlrow,.seg,.hitem,.stat,.kv,.vsb,.topbar{backdrop-filter:none!important;-webkit-backdrop-filter:none!important}
 .g3,.g4,.acts{gap:9px!important}
}
@media(prefers-reduced-motion:reduce){*,*::before,*::after{animation:none!important;transition:none!important;scroll-behavior:auto!important}}

</style>
</head>
<body>
<div class="atmos" id="atmos" aria-hidden="true"></div>
<div class="grain" aria-hidden="true"></div>
<div class="toasts" id="toasts" role="status" aria-live="polite"></div>
<div class="app" id="app" data-rail="0">
<aside class="vsb" id="vsb" aria-label="Ana navigasyon">
<div class="vsb-head">
<span class="box b40 bfeat"><i data-vx-icon="vorax-core" data-size="21" data-label="VORAX"></i></span>
<div class="vsb-brand"><h1>VORAX</h1><span>MONO v6.2</span></div>
<button type="button" class="ibtn sm" id="railBtn" aria-label="Kenar çubuğunu daralt" title="Daralt" data-tip="Daralt"><i data-vx-icon="panel-left" data-size="15"></i></button>
</div>
<div class="vsb-search">
<i data-vx-icon="search" data-size="15" class="i3"></i>
<input type="text" id="sbSearch" placeholder="Ara..." aria-label="Navigasyonda ara" autocomplete="off" spellcheck="false">
<kbd>/</kbd>
</div>
<div class="vsb-scroll" id="sbScroll"></div>
<div class="vsb-foot">
<span class="chip num" id="fpsChip" data-tip="Arayüz hareketleri en fazla 24 FPS ile sınırlı"><i data-vx-icon="activity" data-size="12"></i><span id="fpsVal">24 FPS</span></span>
<span class="chip num" id="bwChip" hidden><i data-vx-icon="gauge" data-size="12"></i><span id="bwVal">—</span></span>
<span class="chip" id="auditChip"><i data-vx-icon="clipboard-check" data-size="12"></i><span id="auditVal">—</span></span>
</div>
<div class="vsb-resize" id="sbResize" role="separator" aria-orientation="vertical" aria-label="Kenar çubuğu genişliği" tabindex="0"></div>
</aside>
<div class="vsb-scrim" id="sbScrim" aria-hidden="true"></div>
<div class="vsb-preview" id="sbPreview" aria-hidden="true"></div>
<div>
<header class="topbar" id="topbar">
<button type="button" class="ibtn menu-btn" id="menuBtn" aria-label="Menüyü aç" aria-expanded="false" aria-controls="vsb"><i data-vx-icon="sliders" data-size="18"></i></button>
<div class="tb-title"><i data-vx-icon="vorax-core" data-size="16"></i><span>VORAX MONO</span></div>
<div class="grow"></div>
<span class="chip num" id="tbSpeed" hidden><i data-vx-icon="download" data-size="12"></i><span id="tbSpeedVal">—</span></span>
<button type="button" class="ibtn" id="palBtn" aria-label="Komut paleti" title="Komut paleti" data-tip="Komut paleti · Ctrl K"><i data-vx-icon="command" data-size="17"></i></button>
<button type="button" class="ibtn" id="themeBtn" aria-label="Tema değiştir" title="Tema değiştir" data-tip="Tema değiştir"><i data-vx-icon="sun" data-size="17"></i></button>
</header>
<main class="wrap">
<section class="hero">
<div class="hero-txt">
<h2 data-i18n="heroTitle">İndir. Ölç. Hesabı çöz.</h2>
<p data-i18n="heroSub">Filigransız HD video, ses ve görsel indirme; canlı hız ölçümü ve kalan süre geri sayımı; açık kaynak hesap dosyası — takipçi, gönderi, etkileşim ve ham veri dökümü.</p>
</div>
<div class="hero-stats">
<span class="chip num" id="heroTotal"><i data-vx-icon="files" data-size="12"></i><span>0</span></span>
<span class="chip num" id="heroToday"><i data-vx-icon="calendar-days" data-size="12"></i><span>0</span></span>
<button type="button" class="chip" id="probeBtn"><i data-vx-icon="gauge" data-size="12"></i><span data-i18n="speedTest">Hız testi</span></button>
</div>
</section>
<div class="grid g2">
<section class="card spot pad" id="dropZone">
<div class="seg mb10" role="group" aria-label="Kalite">
<button type="button" class="on" data-quality="hd" aria-pressed="true">HD 1080p</button>
<button type="button" data-quality="sd" aria-pressed="false">SD 720p</button>
<button type="button" data-quality="low" aria-pressed="false">480p</button>
</div>
<div class="seg mb14" role="group" aria-label="Dil">
<button type="button" class="on" data-lang="tr" aria-pressed="true">Türkçe</button>
<button type="button" data-lang="en" aria-pressed="false">English</button>
</div>
<div class="urlrow">
<i data-vx-icon="link" data-size="17" class="i3"></i>
<input type="text" id="urlInput" placeholder="https://vm.tiktok.com/..." inputmode="url"
autocomplete="off" autocapitalize="off" spellcheck="false" aria-label="TikTok bağlantısı"
data-i18n-ph="urlPh" data-i18n-aria="urlAria">
<button type="button" class="btn pri" id="pasteBtn"><i data-vx-icon="clipboard" data-size="15"></i><span data-i18n="paste">Yapıştır</span></button>
</div>
<div class="acts">
<button type="button" class="act pri" id="btnMp4">
<span class="box b40"><i data-vx-icon="film" data-size="19"></i></span>
<span><span class="act-l" data-i18n="mp4">MP4 Video</span><span class="act-h" data-i18n="mp4h">HD · filigransız</span></span>
</button>
<button type="button" class="act" id="btnMp3">
<span class="box b40"><i data-vx-icon="music" data-size="19"></i></span>
<span><span class="act-l" data-i18n="mp3">MP3 Ses</span><span class="act-h" data-i18n="mp3h">Ses parçası</span></span>
</button>
<button type="button" class="act" id="btnImg">
<span class="box b40"><i data-vx-icon="image" data-size="19"></i></span>
<span><span class="act-l" data-i18n="img">Görsel</span><span class="act-h" data-i18n="imgh">Fotoğraf gönderisi</span></span>
</button>
</div>
<div id="estimate" class="pv-stats" hidden></div>
<div class="sect" id="resultArea" aria-live="polite"></div>
<div class="loading" id="loading"><i data-vx-icon="loader-circle" data-size="16" class="spin-js"></i><span data-i18n="working">İşleniyor...</span></div>
</section>
<section class="card spot preview" id="preview" hidden>
<video class="pv-media" id="pvVideo" controls playsinline preload="metadata"></video>
<img class="pv-media" id="pvCover" alt="" hidden referrerpolicy="no-referrer">
<div class="pv-body">
<div class="pv-title" id="pvTitle">—</div>
<div class="pv-author" id="pvAuthor">—</div>
<div class="pv-stats" id="pvStats"></div>
</div>
</section>
</div>
<section class="card transfer sect" id="transfer" hidden>
<div class="eta-row">
<div>
<div class="eta-l" data-i18n="etaLabel">Kalan süre</div>
<div class="eta"><span class="eta-v num" id="etaVal">—</span><span class="eta-u" id="etaUnit" data-i18n="sec">sn</span></div>
</div>
<div class="eta-metrics">
<div class="metric"><div class="metric-v num" id="mSpeed">—</div><div class="metric-l" data-i18n="speed">Hız</div></div>
<div class="metric"><div class="metric-v num" id="mElapsed">0.0 sn</div><div class="metric-l" data-i18n="elapsed">Geçen</div></div>
<div class="metric"><div class="metric-v num" id="mPeak">—</div><div class="metric-l" data-i18n="peak">Tepe</div></div>
</div>
</div>
<canvas class="spark" id="spark" aria-hidden="true"></canvas>
<div class="barw"><div class="bar" id="bar"></div></div>
<div class="bart"><span id="barPct">%0</span><span id="barSize">0 B / ?</span></div>
<ul class="tl" id="timeline"></ul>
</section>
<section class="sect" id="accountSection" hidden>
<div class="sect-h">
<h3><i data-vx-icon="user" data-size="14"></i><span data-i18n="acctTitle">Açık hesap dosyası</span></h3>
<span class="chip" id="srcChip"><i data-vx-icon="database" data-size="12"></i><span>tikwm · public</span></span>
<span class="chip" id="partialChip" hidden><i data-vx-icon="info" data-size="12"></i><span data-i18n="partial">Kısmi</span></span>
<button type="button" class="ibtn sm" id="acctRefresh" aria-label="Hesabı yenile" title="Yenile" data-tip="Yenile"><i data-vx-icon="refresh-cw" data-size="14"></i></button>
</div>
<div id="acctBody"></div>
</section>
<section class="sect" id="historySection">
<div class="sect-h">
<h3><i data-vx-icon="history" data-size="14"></i><span data-i18n="recent">Son indirilenler</span></h3>
<span class="chip num" id="histCount">0</span>
<button type="button" class="ibtn sm" id="clearHist" aria-label="Geçmişi temizle" title="Geçmişi temizle" data-tip="Geçmişi temizle"><i data-vx-icon="trash-2" data-size="14"></i></button>
</div>
<div class="hlist" id="histList"></div>
</section>
<footer class="foot">
<div>VORAX MONO v6.3 · <span data-i18n="engine">Flask + tikwm açık veri motoru</span></div>
<div><kbd>Ctrl</kbd>+<kbd>V</kbd> · <kbd>Ctrl</kbd>+<kbd>1/2/3</kbd> · <kbd>Ctrl</kbd>+<kbd>K</kbd> · <kbd>Ctrl</kbd>+<kbd>B</kbd> · <kbd>/</kbd> · <kbd>Esc</kbd></div>
<div data-i18n="legal">Yalnızca kişisel kullanım içindir; içerik sahiplerinin haklarına saygı gösterin.</div>
</footer>
</main>
</div>
</div>
<div class="pal-wrap" id="palWrap" aria-hidden="true">
<div class="card pal" role="dialog" aria-modal="true" aria-label="Komut paleti">
<div class="pal-in">
<i data-vx-icon="search" data-size="17" class="i3"></i>
<input type="text" id="palInput" placeholder="Komut ara..." aria-label="Komut ara" data-i18n-ph="palPh" role="combobox" aria-expanded="true" aria-controls="palList">
<kbd>Esc</kbd>
</div>
<div class="pal-list" id="palList" role="listbox"></div>
</div>
</div>
<noscript><div class="noscript">Bu uygulama JavaScript gerektirir. / This application requires JavaScript.</div></noscript>
<script nonce="{{ csp_nonce }}">
'use strict';
/* ============ VXIcon ============ */
const VXIcon=(()=>{
const NS='http://www.w3.org/2000/svg';
const R={
'vorax-core':'<path d="M12 2 20 6.5v11L12 22 4 17.5v-11Z"/><path d="m8.5 9 3.5 7 3.5-7"/>',
'layout-dashboard':'<rect x="3" y="3" width="7" height="9" rx="1.5"/><rect x="14" y="3" width="7" height="5" rx="1.5"/><rect x="14" y="12" width="7" height="9" rx="1.5"/><rect x="3" y="16" width="7" height="5" rx="1.5"/>',
'panel-left':'<rect x="3" y="4" width="18" height="16" rx="2"/><path d="M9 4v16"/>',
'command':'<path d="M15 6v12a3 3 0 1 0 3-3H6a3 3 0 1 0 3 3V6a3 3 0 1 0-3 3h12a3 3 0 1 0-3-3"/>',
'search':'<circle cx="11" cy="11" r="7"/><path d="m20 20-3.8-3.8"/>',
'search-x':'<circle cx="11" cy="11" r="7"/><path d="m20 20-3.8-3.8"/><path d="m8.8 8.8 4.4 4.4M13.2 8.8l-4.4 4.4"/>',
'search-check':'<circle cx="11" cy="11" r="7"/><path d="m20 20-3.8-3.8"/><path d="m8.3 11.2 1.9 1.9 3.5-3.7"/>',
'x':'<path d="M6 6l12 12M18 6 6 18"/>',
'plus':'<path d="M12 5v14M5 12h14"/>',
'chevron-right':'<path d="m9 6 6 6-6 6"/>',
'chevron-left':'<path d="m15 6-6 6 6 6"/>',
'chevron-down':'<path d="m6 9 6 6 6-6"/>',
'arrow-right':'<path d="M5 12h14"/><path d="m12 5 7 7-7 7"/>',
'arrow-up-down':'<path d="m21 16-4 4-4-4"/><path d="M17 20V4"/><path d="m3 8 4-4 4 4"/><path d="M7 4v16"/>',
'more-horizontal':'<path d="M5 12h.01M12 12h.01M19 12h.01"/>',
'sliders':'<path d="M4 6h8M16 6h4M4 12h2M10 12h10M4 18h10M18 18h2"/><circle cx="14" cy="6" r="2"/><circle cx="8" cy="12" r="2"/><circle cx="16" cy="18" r="2"/>',
'grip-vertical':'<path d="M9 5h.01M9 12h.01M9 19h.01M15 5h.01M15 12h.01M15 19h.01"/>',
'external-link':'<path d="M15 3h6v6"/><path d="M10 14 21 3"/><path d="M21 14v5a2 2 0 0 1-2 2H5a2 2 0 0 1-2-2V5a2 2 0 0 1 2-2h5"/>',
'copy':'<rect x="9" y="9" width="12" height="12" rx="2"/><path d="M5 15H4a2 2 0 0 1-2-2V4a2 2 0 0 1 2-2h9a2 2 0 0 1 2 2v1"/>',
'download':'<path d="M21 15v4a2 2 0 0 1-2 2H5a2 2 0 0 1-2-2v-4"/><path d="m7 10 5 5 5-5"/><path d="M12 15V3"/>',
'upload':'<path d="M21 15v4a2 2 0 0 1-2 2H5a2 2 0 0 1-2-2v-4"/><path d="m7 8 5-5 5 5"/><path d="M12 3v12"/>',
'check':'<path d="m4.5 12.5 5 5 10-11"/>',
'refresh-cw':'<path d="M3 12a9 9 0 0 1 15-6.7L21 8"/><path d="M21 3v5h-5"/><path d="M21 12a9 9 0 0 1-15 6.7L3 16"/><path d="M3 21v-5h5"/>',
'eye':'<path d="M2 12s3.5-7 10-7 10 7 10 7-3.5 7-10 7-10-7-10-7Z"/><circle cx="12" cy="12" r="3"/>',
'list-filter':'<path d="M3 6h18M7 12h10M10 18h4"/>',
'pencil':'<path d="M17 3a2.8 2.8 0 1 1 4 4L7.5 20.5 2 22l1.5-5.5Z"/><path d="m15 5 4 4"/>',
'save':'<path d="M19 21H5a2 2 0 0 1-2-2V5a2 2 0 0 1 2-2h11l5 5v11a2 2 0 0 1-2 2Z"/><path d="M17 21v-8H7v8"/><path d="M7 3v5h8"/>',
'trash-2':'<path d="M3 6h18"/><path d="M8 6V4a2 2 0 0 1 2-2h4a2 2 0 0 1 2 2v2"/><path d="m19 6-1 14a2 2 0 0 1-2 2H8a2 2 0 0 1-2-2L5 6"/><path d="M10 11v6M14 11v6"/>',
'share-2':'<circle cx="18" cy="5" r="2.5"/><circle cx="6" cy="12" r="2.5"/><circle cx="18" cy="19" r="2.5"/><path d="m8.3 10.8 7.4-4.6M8.3 13.2l7.4 4.6"/>',
'star':'<path d="m12 3 2.7 5.6 6.1.9-4.4 4.3 1 6.1-5.4-2.9-5.4 2.9 1-6.1L3.2 9.5l6.1-.9Z"/>',
'pin':'<path d="M12 17v5"/><path d="M9 3h6l-1 6 3 3v2H7v-2l3-3Z"/>',
'clock':'<circle cx="12" cy="12" r="9"/><path d="M12 7v5l3 2"/>',
'clock-3':'<circle cx="12" cy="12" r="9"/><path d="M12 7v5h4"/>',
'history':'<path d="M3 12a9 9 0 1 0 3-6.7L3 8"/><path d="M3 3v5h5"/><path d="M12 7v5l3 3"/>',
'timer':'<path d="M10 2h4"/><path d="M12 14v-4"/><circle cx="12" cy="14" r="8"/>',
'gauge':'<path d="m12 14 4-4"/><path d="M3.3 19a10 10 0 1 1 17.4 0"/>',
'activity':'<path d="M22 12h-4l-3 9L9 3l-3 9H2"/>',
'bolt':'<path d="M13 2 4 14h6l-1 8 9-12h-6Z"/>',
'hard-drive':'<rect x="3" y="13" width="18" height="7" rx="2"/><path d="M5.5 13 7.5 5h9l2 8"/><path d="M7 16.5h.01M11 16.5h.01"/>',
'languages':'<path d="M2 5h12"/><path d="M7 2v3"/><path d="m4 14 6-9"/><path d="m5 8 6 6"/><path d="m22 22-5-10-5 10"/><path d="M14 18h6"/>',
'moon':'<path d="M20.4 14.5A8.5 8.5 0 1 1 9.5 3.6a7 7 0 0 0 10.9 10.9Z"/>',
'sun':'<circle cx="12" cy="12" r="4"/><path d="M12 2v2M12 20v2M4.9 4.9l1.4 1.4M17.7 17.7l1.4 1.4M2 12h2M20 12h2M4.9 19.1l1.4-1.4M17.7 6.3l1.4-1.4"/>',
'bell':'<path d="M6 8a6 6 0 0 1 12 0c0 7 3 8 3 8H3s3-1 3-8"/><path d="M10.3 21a1.9 1.9 0 0 0 3.4 0"/>',
'bell-off':'<path d="M8.7 3.6A6 6 0 0 1 18 8c0 4.2 1 6.3 1.9 7.5"/><path d="M17 17H3s3-1 3-8c0-.7.1-1.3.3-1.9"/><path d="M10.3 21a1.9 1.9 0 0 0 3.4 0"/><path d="m2 2 20 20"/>',
'info':'<circle cx="12" cy="12" r="9"/><path d="M12 11v5"/><path d="M12 8h.01"/>',
'circle-help':'<circle cx="12" cy="12" r="9"/><path d="M9.3 9a2.8 2.8 0 0 1 5.4 1c0 1.8-2.7 2.3-2.7 3.5"/><path d="M12 17h.01"/>',
'settings':'<path d="M12.22 2h-.44a2 2 0 0 0-2 2v.18a2 2 0 0 1-1 1.73l-.43.25a2 2 0 0 1-2 0l-.15-.08a2 2 0 0 0-2.73.73l-.22.38a2 2 0 0 0 .73 2.73l.15.1a2 2 0 0 1 1 1.72v.51a2 2 0 0 1-1 1.74l-.15.09a2 2 0 0 0-.73 2.73l.22.38a2 2 0 0 0 2.73.73l.15-.08a2 2 0 0 1 2 0l.43.25a2 2 0 0 1 1 1.73V20a2 2 0 0 0 2 2h.44a2 2 0 0 0 2-2v-.18a2 2 0 0 1 1-1.73l.43-.25a2 2 0 0 1 2 0l.15.08a2 2 0 0 0 2.73-.73l.22-.39a2 2 0 0 0-.73-2.73l-.15-.08a2 2 0 0 1-1-1.74v-.5a2 2 0 0 1 1-1.74l.15-.09a2 2 0 0 0 .73-2.73l-.22-.38a2 2 0 0 0-2.73-.73l-.15.08a2 2 0 0 1-2 0l-.43-.25a2 2 0 0 1-1-1.73V4a2 2 0 0 0-2-2z"/><circle cx="12" cy="12" r="3"/>',
'shield':'<path d="M12 2 4 5.5V12c0 5.2 3.4 8.6 8 10 4.6-1.4 8-4.8 8-10V5.5Z"/>',
'shield-check':'<path d="M12 2 4 5.5V12c0 5.2 3.4 8.6 8 10 4.6-1.4 8-4.8 8-10V5.5Z"/><path d="m9 11.5 2 2 4-4.5"/>',
'shield-alert':'<path d="M12 2 4 5.5V12c0 5.2 3.4 8.6 8 10 4.6-1.4 8-4.8 8-10V5.5Z"/><path d="M12 8v4"/><path d="M12 15.5h.01"/>',
'lock':'<rect x="5" y="11" width="14" height="9" rx="2"/><path d="M8 11V7a4 4 0 0 1 8 0v4"/>',
'unlock':'<rect x="5" y="11" width="14" height="9" rx="2"/><path d="M8 11V7a4 4 0 0 1 7.7-1.5"/>',
'key-round':'<circle cx="16.5" cy="7.5" r="4.5"/><path d="m13.3 10.7-9.8 9.8"/><path d="m6 18 2 2M9 15l2 2"/>',
'fingerprint':'<path d="M12 11a4 4 0 0 0-4 4c0 1.5-.3 3-.8 4.3"/><path d="M16 15c0 2-.2 3.9-.7 5.5"/><path d="M8.5 7.6A6 6 0 0 1 18 12c0 .9 0 1.8-.1 2.6"/><path d="M5.5 10A8 8 0 0 1 12 4a8 8 0 0 1 6.3 3"/><path d="M12 15c0 1.7-.3 3.4-.9 5"/>',
'badge-check':'<path d="M3.85 8.62a4 4 0 0 1 4.78-4.77 4 4 0 0 1 6.74 0 4 4 0 0 1 4.78 4.78 4 4 0 0 1 0 6.74 4 4 0 0 1-4.77 4.78 4 4 0 0 1-6.75 0 4 4 0 0 1-4.78-4.77 4 4 0 0 1 0-6.76Z"/><path d="m9 12 2 2 4-4"/>',
'circle-check':'<circle cx="12" cy="12" r="9"/><path d="m8.5 12.2 2.3 2.3 4.7-5"/>',
'circle-x':'<circle cx="12" cy="12" r="9"/><path d="m15 9-6 6M9 9l6 6"/>',
'circle-alert':'<circle cx="12" cy="12" r="9"/><path d="M12 8v4"/><path d="M12 16h.01"/>',
'triangle-alert':'<path d="m10.3 3.9-8 14A2 2 0 0 0 4 21h16a2 2 0 0 0 1.7-3.1l-8-14a2 2 0 0 0-3.4 0Z"/><path d="M12 9v4"/><path d="M12 17h.01"/>',
'loader-circle':'<path d="M12 3a9 9 0 1 0 9 9"/>',
'scan-search':'<path d="M4 8V6a2 2 0 0 1 2-2h2M16 4h2a2 2 0 0 1 2 2v2M20 16v2a2 2 0 0 1-2 2h-2M8 20H6a2 2 0 0 1-2-2v-2"/><circle cx="11.5" cy="11.5" r="3"/><path d="m16 16-2.3-2.3"/>',
'ban':'<circle cx="12" cy="12" r="9"/><path d="m5.6 5.6 12.8 12.8"/>',
'inbox':'<path d="M22 12h-6l-2 3h-4l-2-3H2"/><path d="M5.4 5.1 2 12v6a2 2 0 0 0 2 2h16a2 2 0 0 0 2-2v-6l-3.4-6.9A2 2 0 0 0 16.8 4H7.2a2 2 0 0 0-1.8 1.1Z"/>',
'files':'<path d="M20 7h-3a2 2 0 0 1-2-2V2"/><path d="M9 18a2 2 0 0 1-2-2V4a2 2 0 0 1 2-2h7l4 4v10a2 2 0 0 1-2 2Z"/><path d="M3 7v10a2 2 0 0 0 2 2h10"/>',
'file':'<path d="M15 2H6a2 2 0 0 0-2 2v16a2 2 0 0 0 2 2h12a2 2 0 0 0 2-2V7Z"/><path d="M15 2v5h5"/>',
'file-text':'<path d="M15 2H6a2 2 0 0 0-2 2v16a2 2 0 0 0 2 2h12a2 2 0 0 0 2-2V7Z"/><path d="M15 2v5h5"/><path d="M9 13h6M9 17h6"/>',
'clipboard':'<rect x="8" y="2" width="8" height="4" rx="1"/><path d="M16 4h2a2 2 0 0 1 2 2v14a2 2 0 0 1-2 2H6a2 2 0 0 1-2-2V6a2 2 0 0 1 2-2h2"/>',
'clipboard-check':'<rect x="8" y="2" width="8" height="4" rx="1"/><path d="M16 4h2a2 2 0 0 1 2 2v14a2 2 0 0 1-2 2H6a2 2 0 0 1-2-2V6a2 2 0 0 1 2-2h2"/><path d="m9 13 2 2 4-4"/>',
'paperclip':'<path d="m21.4 11.05-9.19 9.19a6 6 0 0 1-8.49-8.49l8.57-8.57A4 4 0 1 1 18 8.84l-8.59 8.57a2 2 0 0 1-2.83-2.83l8.49-8.48"/>',
'folder':'<path d="M4 20h16a2 2 0 0 0 2-2V8a2 2 0 0 0-2-2h-7.9a2 2 0 0 1-1.7-.9L9.2 3.9A2 2 0 0 0 7.5 3H4a2 2 0 0 0-2 2v13a2 2 0 0 0 2 2Z"/>',
'archive':'<rect x="2" y="3" width="20" height="5" rx="1"/><path d="M4 8v11a2 2 0 0 0 2 2h12a2 2 0 0 0 2-2V8"/><path d="M10 12h4"/>',
'image':'<rect x="3" y="3" width="18" height="18" rx="2"/><circle cx="9" cy="9" r="2"/><path d="m21 15-4.6-4.6a1.5 1.5 0 0 0-2.1 0L5 20"/>',
'film':'<rect x="3" y="3" width="18" height="18" rx="2"/><path d="M7 3v18M17 3v18M3 8h4M3 16h4M17 8h4M17 16h4"/>',
'music':'<path d="M9 18V5l12-2v13"/><circle cx="6" cy="18" r="3"/><circle cx="18" cy="16" r="3"/>',
'video':'<path d="m16 10 5-3v10l-5-3"/><rect x="3" y="6" width="13" height="12" rx="2"/>',
'play':'<path d="m6 4 14 8-14 8Z"/>',
'heart':'<path d="M19.5 12.6 12 20l-7.5-7.4A5 5 0 1 1 12 6.3a5 5 0 1 1 7.5 6.3Z"/>',
'message-circle':'<path d="M21 11.5a8.5 8.5 0 0 1-8.5 8.5c-1.5 0-3-.4-4.2-1.1L3 20l1.1-5.3A8.5 8.5 0 1 1 21 11.5Z"/>',
'user':'<circle cx="12" cy="8" r="4"/><path d="M4 21a8 8 0 0 1 16 0"/>',
'users':'<circle cx="9" cy="8" r="3.5"/><path d="M2.5 20a6.5 6.5 0 0 1 13 0"/><path d="M16 4.6a3.5 3.5 0 0 1 0 6.8"/><path d="M17.5 13.6c2.3.8 4 2.9 4 6.4"/>',
'user-plus':'<circle cx="9" cy="8" r="3.5"/><path d="M2.5 20a6.5 6.5 0 0 1 13 0"/><path d="M19 8v6M16 11h6"/>',
'at-sign':'<circle cx="12" cy="12" r="4"/><path d="M16 8v5a3 3 0 0 0 6 0v-1a10 10 0 1 0-4 8"/>',
'hash':'<path d="M4 9h16M4 15h16M10 3 8 21M16 3l-2 18"/>',
'database':'<ellipse cx="12" cy="5" rx="8" ry="3"/><path d="M4 5v6c0 1.7 3.6 3 8 3s8-1.3 8-3V5"/><path d="M4 11v6c0 1.7 3.6 3 8 3s8-1.3 8-3v-6"/>',
'layers':'<path d="m12 2 9 5-9 5-9-5Z"/><path d="m3 12 9 5 9-5"/><path d="m3 17 9 5 9-5"/>',
'trending-up':'<path d="m3 17 6-6 4 4 8-8"/><path d="M15 7h6v6"/>',
'percent':'<path d="m19 5-14 14"/><circle cx="6.5" cy="6.5" r="2.5"/><circle cx="17.5" cy="17.5" r="2.5"/>',
'braces':'<path d="M8 3H7a2 2 0 0 0-2 2v4a2 2 0 0 1-2 2 2 2 0 0 1 2 2v4a2 2 0 0 0 2 2h1"/><path d="M16 3h1a2 2 0 0 1 2 2v4a2 2 0 0 0 2 2 2 2 0 0 0-2 2v4a2 2 0 0 1-2 2h-1"/>',
'globe-2':'<circle cx="12" cy="12" r="9"/><path d="M3 12h18"/><path d="M12 3c2.8 2.4 4.5 5.4 4.5 9s-1.7 6.6-4.5 9c-2.8-2.4-4.5-5.4-4.5-9S9.2 5.4 12 3Z"/>',
'calendar-days':'<rect x="3" y="5" width="18" height="16" rx="2"/><path d="M8 3v4M16 3v4M3 10h18"/><path d="M8 14h.01M12 14h.01M16 14h.01M8 17.5h.01M12 17.5h.01"/>',
'map-pin':'<path d="M20 10c0 6-8 12-8 12S4 16 4 10a8 8 0 0 1 16 0Z"/><circle cx="12" cy="10" r="3"/>',
'link':'<path d="M10 13a5 5 0 0 0 7.5.5l3-3a5 5 0 0 0-7-7l-1.7 1.7"/><path d="M14 11a5 5 0 0 0-7.5-.5l-3 3a5 5 0 0 0 7 7l1.7-1.7"/>',
'mail':'<rect x="2" y="4" width="20" height="16" rx="2"/><path d="m2 7 10 6 10-6"/>',
'wifi-off':'<path d="m2 2 20 20"/><path d="M8.5 16.5a5 5 0 0 1 7 0"/><path d="M2 8.8a15 15 0 0 1 4.2-2.6"/><path d="M10.7 5.1A15 15 0 0 1 22 8.8"/><path d="M5 12.5a10 10 0 0 1 3-2"/><path d="M13.5 10.6a10 10 0 0 1 5.5 1.9"/><path d="M12 20h.01"/>',
'align-left':'<path d="M4 6h16M4 10h10M4 14h16M4 18h10"/>'
};
const SEM={media:{mp4:'film',mp3:'music',image:'image'},
notify:{success:'circle-check',info:'info',warning:'triangle-alert',error:'circle-x'},
account:{followers:'users',following:'user-plus',hearts:'heart',videos:'video',digg:'heart',engagement:'percent',
avgplays:'play',avglikes:'trending-up',ratio:'arrow-up-down',age:'timer',perVideo:'layers',
verified:'badge-check',private:'lock',region:'globe-2',joined:'calendar-days',id:'hash',sec:'fingerprint',bio:'link'},
empty:{history:'inbox',search:'search-x',account:'user',posts:'layers'}};
function sw(s){return s<=16?1.75:(s>=32?2:1.8);}
function create(name,o){
o=o||{};const p=R[name];
if(!p){console.warn('[VXIcon]',name);if(name==='circle-alert')return null;return create('circle-alert',o);}
const size=typeof o.size==='number'?o.size:20;
const s=document.createElementNS(NS,'svg');
s.setAttribute('width',String(size));s.setAttribute('height',String(size));
s.setAttribute('viewBox','0 0 24 24');s.setAttribute('fill','none');s.setAttribute('stroke','currentColor');
s.setAttribute('stroke-width',String(o.strokeWidth||sw(size)));
s.setAttribute('stroke-linecap','round');s.setAttribute('stroke-linejoin','round');
s.setAttribute('focusable','false');s.setAttribute('class','vx-icon'+(o.className?' '+o.className:''));
s.innerHTML=p;
if(o.label){s.setAttribute('role','img');s.setAttribute('aria-label',o.label);
const t=document.createElementNS(NS,'title');t.textContent=o.label;s.insertBefore(t,s.firstChild);}
else s.setAttribute('aria-hidden','true');
return s;}
function hydrate(root){(root||document).querySelectorAll('[data-vx-icon]').forEach(h=>{
const el=create(h.getAttribute('data-vx-icon'),{size:parseInt(h.getAttribute('data-size'),10)||20,
label:h.getAttribute('data-label')||undefined,className:h.getAttribute('class')||''});
if(el){if(h.id)el.id=h.id;h.replaceWith(el);}});}
function resolve(g,k){const m=SEM[g];return m&&m[k]?m[k]:null;}
return{create,hydrate,resolve,registry:R,semantic:SEM,has:n=>Object.prototype.hasOwnProperty.call(R,n),names:()=>Object.keys(R)};
})();

/* ============ VXMotion — 24 FPS ============ */
const VXMotion=(()=>{
const FPS=20,B=1000/FPS,tasks=new Map(),subs=new Set();
const rm=window.matchMedia('(prefers-reduced-motion: reduce)');
let raf=0,last=0,acc=0,frames=0,mark=0,fps=0,enabled=true;
function hasRunnableTasks(){
  if(!tasks.size)return false;
  if(!rm.matches)return true;
  return Array.from(tasks.keys()).some(k=>k==='progress'||k==='eta');
}
function syncVisibility(){
  if(document.hidden){stop();return;}
  if(rm.matches){Array.from(tasks.keys()).forEach(k=>{if(k!=='progress'&&k!=='eta')tasks.delete(k);});}
  if(hasRunnableTasks())start();
}
document.addEventListener('visibilitychange',syncVisibility);
if(rm.addEventListener)rm.addEventListener('change',syncVisibility);else if(rm.addListener)rm.addListener(syncVisibility);
function tick(now){
raf=requestAnimationFrame(tick);
if(!last){last=now;mark=now;return;}
acc+=now-last;last=now;
if(acc<B)return;
acc%=B;frames++;
if(now-mark>=500){fps=Math.round(frames*1000/(now-mark));frames=0;mark=now;subs.forEach(f=>{try{f(fps);}catch(e){}});}
tasks.forEach(f=>{try{f(now);}catch(e){console.error('[VXMotion]',e);}});
if(!tasks.size)stop();}
function start(){if(!raf&&!document.hidden&&hasRunnableTasks()){last=0;acc=0;frames=0;mark=0;raf=requestAnimationFrame(tick);}}
function stop(){if(raf){cancelAnimationFrame(raf);raf=0;}fps=0;subs.forEach(f=>{try{f(0);}catch(e){}});}
function add(id,fn,o){if((rm.matches||!enabled)&&!(o&&o.essential))return()=>{};tasks.set(id,fn);start();return()=>tasks.delete(id);}
function remove(id){tasks.delete(id);}
return{FPS,add,remove,onFps(f){subs.add(f);return()=>subs.delete(f);},
get reduced(){return rm.matches;},get enabled(){return enabled;},
set enabled(v){enabled=!!v;if(!enabled){Array.from(tasks.keys()).forEach(k=>{const essential=k==='progress'||k==='eta';if(!essential)tasks.delete(k);});if(!tasks.size)stop();}}};
})();

/* ============ VXTooltip ============ */
const VXTooltip=(()=>{
let tip=null,timer=null,cur=null,seq=0;
const coarse=window.matchMedia('(pointer: coarse)');
function ensure(){if(!tip){tip=document.createElement('div');tip.className='tip';tip.id='vx-tip';tip.setAttribute('role','tooltip');document.body.appendChild(tip);}return tip;}
function show(t){const txt=t.getAttribute('data-tip');if(!txt)return;const el=ensure();el.textContent=txt;cur=t;
t.setAttribute('aria-describedby','vx-tip');el.classList.add('on');
const r=t.getBoundingClientRect(),b=el.getBoundingClientRect();
let x=r.left+r.width/2-b.width/2,y=r.top-b.height-8;
x=Math.max(8,Math.min(x,innerWidth-b.width-8));if(y<8)y=r.bottom+8;
el.style.left=x+'px';el.style.top=y+'px';}
function hide(){clearTimeout(timer);timer=null;seq++;if(cur)cur.removeAttribute('aria-describedby');cur=null;if(tip)tip.classList.remove('on');}
document.addEventListener('mouseover',e=>{const t=e.target.closest?e.target.closest('[data-tip]'):null;
if(!t||coarse.matches)return;if(e.relatedTarget&&t.contains(e.relatedTarget))return;
clearTimeout(timer);const my=++seq;timer=setTimeout(()=>{if(my===seq)show(t);},300);});
document.addEventListener('mouseout',e=>{const t=e.target.closest?e.target.closest('[data-tip]'):null;
if(!t||(e.relatedTarget&&t.contains(e.relatedTarget)))return;hide();});
document.addEventListener('focusin',e=>{const t=e.target.closest?e.target.closest('[data-tip]'):null;if(t){clearTimeout(timer);seq++;show(t);}});
document.addEventListener('focusout',hide);
document.addEventListener('click',hide);
addEventListener('scroll',hide,true);addEventListener('resize',hide);
return{hide};
})();

/* ============ ortak yardımcılar ============ */
const CSRF=document.querySelector('meta[name="csrf-token"]').getAttribute('content');
const store={get(k){try{return localStorage.getItem(k);}catch(e){return null;}},
set(k,v){try{localStorage.setItem(k,v);}catch(e){}},del(k){try{localStorage.removeItem(k);}catch(e){}}};
const $=id=>document.getElementById(id);
function el(tag,cls,txt){const n=document.createElement(tag);if(cls)n.className=cls;if(txt!==undefined)n.textContent=txt;return n;}
function iconBtn(icon,label,cls,size){const b=el('button','ibtn'+(cls?' '+cls:''));b.type='button';
b.setAttribute('aria-label',label);b.title=label;b.setAttribute('data-tip',label);
b.appendChild(VXIcon.create(icon,{size:size||16}));return b;}
function fmtNum(n){const v=Number(n);if(!isFinite(v))return '—';
if(v>=1e9)return(v/1e9).toFixed(1)+'B';if(v>=1e6)return(v/1e6).toFixed(1)+'M';
if(v>=1e3)return(v/1e3).toFixed(1)+'K';return String(Math.round(v));}
function fmtBytes(b){let s=Number(b)||0;const u=['B','KB','MB','GB'];
for(let i=0;i<u.length;i++){if(s<1024||i===u.length-1)return s.toFixed(s<10&&i>0?1:0)+' '+u[i];s/=1024;}return s.toFixed(1)+' GB';}
function fmtSpeed(bps){return fmtBytes(bps)+'/s';}
function fmtDur(s){const t=Math.max(0,Math.floor(Number(s)||0));return Math.floor(t/60)+':'+String(t%60).padStart(2,'0');}
function fmtSecs(s){if(!isFinite(s)||s<0)return '—';if(s<10)return s.toFixed(1);if(s<60)return String(Math.round(s));
const m=Math.floor(s/60);return m+':'+String(Math.round(s%60)).padStart(2,'0');}
function fmtDate(d){const t=new Date(d);if(isNaN(t.getTime()))return '';const diff=Date.now()-t.getTime();
if(diff<60000)return L==='tr'?'az önce':'just now';
if(diff<3600000)return Math.floor(diff/60000)+(L==='tr'?' dk':'m');
if(diff<86400000)return Math.floor(diff/3600000)+(L==='tr'?' sa':'h');
return t.toLocaleDateString(L==='tr'?'tr-TR':'en-US');}
function trunc(s,n){s=String(s||'');return s.length>n?s.slice(0,n)+'…':s;}
const HOSTS=['tiktok.com','www.tiktok.com','m.tiktok.com','vm.tiktok.com','vt.tiktok.com'];
function validUrl(v){try{const c=/^https?:\/\//i.test(v)?v:'https://'+v;const p=new URL(c);
return(p.protocol==='https:'||p.protocol==='http:')&&HOSTS.includes(p.hostname.toLowerCase())&&!p.username&&!p.password;}catch(e){return false;}}
function extractUrl(t){const m=String(t||'').match(/https?:\/\/(?:[a-z0-9-]+\.)*tiktok\.com\/[^\s"'<>]+/i);
return m&&validUrl(m[0])?m[0]:null;}
function debounce(fn,ms){let t;return function(){const a=arguments;clearTimeout(t);t=setTimeout(()=>fn.apply(null,a),ms);};}
function lower(s){return String(s||'').toLocaleLowerCase(L==='tr'?'tr':'en');}

/* ============ i18n ============ */
const T={
tr:{heroTitle:'İndir. Ölç. Hesabı çöz.',heroSub:'Filigransız HD video, ses ve görsel indirme; canlı hız ölçümü ve kalan süre geri sayımı; açık kaynak hesap dosyası — takipçi, gönderi, etkileşim ve ham veri dökümü.',
speedTest:'Hız testi',paste:'Yapıştır',mp4:'MP4 Video',mp3:'MP3 Ses',img:'Görsel',mp4h:'HD · filigransız',mp3h:'Ses parçası',imgh:'Fotoğraf gönderisi',
urlPh:'https://vm.tiktok.com/...',urlAria:'TikTok bağlantısı',working:'İşleniyor...',etaLabel:'Kalan süre',sec:'sn',speed:'Hız',elapsed:'Geçen',peak:'Tepe',
acctTitle:'Açık hesap dosyası',partial:'Kısmi',recent:'Son indirilenler',engine:'Flask + tikwm açık veri motoru',
legal:'Yalnızca kişisel kullanım içindir; içerik sahiplerinin haklarına saygı gösterin.',palPh:'Komut ara...',
gDownload:'İndirme',gAccount:'Hesap',gLibrary:'Kütüphane',gView:'Görünüm',gSystem:'Sistem',gFav:'Favoriler',gRecent:'Son gezinme',
cMp4:'MP4 video indir',cMp3:'MP3 ses indir',cImg:'Görsel indir',cPaste:'Panodan yapıştır',cAcct:'Hesap dosyasını getir',cRaw:'Ham veri dökümü',
cPosts:'Son gönderiler',cHist:'Geçmişi göster',cFav:'Favorilere ekle',cTheme:'Tema değiştir',cLang:'Dil değiştir',cMotion:'Animasyonları aç/kapat',
cProbe:'Bant genişliği testi',cStats:'İstatistikleri yenile',cPal:'Komut paleti',cNotif:'Bildirimleri aç/kapat',cRail:'Kenar çubuğunu daralt/genişlet',cAbout:'Hakkında',cClear:'Geçmişi temizle',
followers:'Takipçi',following:'Takip',hearts:'Beğeni',videos:'Video',digg:'Beğenilen',engagement:'Etkileşim',avgplays:'Ort. izlenme',
avglikes:'Ort. beğeni',ratio:'Takip oranı',age:'Hesap yaşı',perVideo:'Video başı beğeni',verified:'Doğrulanmış',private:'Gizli hesap',
region:'Bölge',joined:'Katılım',id:'Kullanıcı ID',secuid:'secUid',bio:'Bio bağlantısı',days:'gün',years:'yıl',
openProfile:'Profili aç',copyId:'ID kopyala',copyJson:'JSON kopyala',dlJson:'JSON indir',rawTitle:'Ham açık veri dökümü',
postsTitle:'Son gönderiler',metricsTitle:'Türetilmiş metrikler',identityTitle:'Kimlik ve açık alanlar',
noHist:'Henüz indirme yok',noHistSub:'İlk indirmeniz burada listelenir; yıldızlayarak favorilere ekleyebilirsiniz.',
noFav:'Favori yok',noRecent:'Son gezinme yok',noPosts:'Gönderi verisi yok',noAcct:'Hesap verisi yok',
searchNone:'Eşleşme yok',loadingAcct:'Açık hesap verileri getiriliyor...',postsFail:'Gönderi listesi alınamadı',
privateNote:'Bu hesap gizli; gönderi dökümü alınamaz.',partialNote:'Hesap detay API yanıt vermedi; video meta verisinden temel alanlar gösteriliyor.',
etaCalc:'ölçülüyor',etaDone:'tamamlandı',etaUnknown:'bilinmiyor',est:'Tahmini',estSize:'Boyut',estTime:'Süre',estNeed:'Hız testi gerekli',
sumTitle:'Aktarım özeti',sumTotal:'Toplam süre',sumAvg:'Ortalama',sumPeak:'Tepe hız',sumSize:'Boyut',
stResolve:'Bağlantı',stTransfer:'Aktarım',stDone:'Tamamlandı',resolving:'Çözümleniyor...',resolved:'Hazır',downloading:'İndiriliyor...',saved:'Kaydedildi',
done:'İndirme tamamlandı',pasted:'Bağlantı yapıştırıldı',dropped:'Bağlantı bırakıldı',cleared:'Geçmiş temizlendi',removed:'Kayıt silindi',
favAdd:'Favorilere eklendi',favDel:'Favorilerden çıkarıldı',noUrl:'Bir TikTok bağlantısı yapıştırın',badUrl:'Geçersiz TikTok bağlantısı',
fail:'İndirme başarısız',clipErr:'Panoya erişilemedi',clipHttp:'Pano HTTP üzerinde kısıtlı; Ctrl+V kullanın',
themeSet:'Tema değiştirildi',motionOn:'Animasyonlar açık',motionOff:'Animasyonlar kapalı',langSet:'Dil değiştirildi',
notifOn:'Bildirimler açık',notifOff:'Bildirimler kapalı',notifNo:'Tarayıcı bildirimleri desteklemiyor',notifDeny:'Bildirim izni verilmedi',
probeRun:'Bant genişliği ölçülüyor...',probeDone:'Bant genişliği',probeFail:'Hız testi başarısız',
copied:'Kopyalandı',copyFail:'Kopyalanamadı',jsonDl:'JSON indirildi',offline:'Bağlantı kesildi',online:'Bağlantı geri geldi',
about:'VORAX MONO v6.3 — AMOLED Black + Crimson sade performans arayüzü, açık hesap istihbaratı, canlı aktarım ölçümü.',
auditOk:'Denetim temiz',auditBad:'denetim sorunu',refresh:'Yenile',delete:'Sil',fav:'Favorile',collapse:'Daralt',expand:'Genişlet',menu:'Menü',
err_invalid_request:'Geçersiz istek',err_url_required:'Bağlantı gerekli',err_invalid_url:'Geçersiz TikTok bağlantısı',
err_invalid_type:'Geçersiz dosya tipi',err_invalid_quality:'Geçersiz kalite',err_not_found:'İçerik bulunamadı',
err_api_error:'API hatası, tekrar deneyin',err_api_rate_limited:'API yoğun, biraz bekleyin',err_timeout:'Zaman aşımı',
err_network:'Bağlantı hatası',err_too_large:'Dosya çok büyük (100 MB sınırı)',err_media_not_found:'Medya bağlantısı yok',
err_no_audio:'Ses parçası yok',err_no_images:'Bu bir fotoğraf gönderisi değil',err_account_not_found:'Hesap bulunamadı',
err_posts_unavailable:'Gönderiler alınamadı',err_csrf:'Oturum doğrulaması başarısız, sayfayı yenileyin',
err_rate_limited:'Çok fazla istek, biraz bekleyin',err_server_error:'Sunucu hatası',err_download_failed:'İndirme başarısız',
err_blocked:'Güvensiz medya adresi engellendi'},
en:{heroTitle:'Download. Measure. Resolve the account.',heroSub:'Watermark-free HD video, audio and image downloads; live throughput measurement with a remaining-time countdown; open-source account dossier — followers, posts, engagement and raw data dump.',
speedTest:'Speed test',paste:'Paste',mp4:'MP4 Video',mp3:'MP3 Audio',img:'Image',mp4h:'HD · no watermark',mp3h:'Audio track',imgh:'Photo post',
urlPh:'https://vm.tiktok.com/...',urlAria:'TikTok link',working:'Working...',etaLabel:'Time remaining',sec:'sec',speed:'Speed',elapsed:'Elapsed',peak:'Peak',
acctTitle:'Open account dossier',partial:'Partial',recent:'Recent downloads',engine:'Flask + tikwm open data engine',
legal:'For personal use only; respect the rights of content owners.',palPh:'Search commands...',
gDownload:'Download',gAccount:'Account',gLibrary:'Library',gView:'Appearance',gSystem:'System',gFav:'Favorites',gRecent:'Recent navigation',
cMp4:'Download MP4 video',cMp3:'Download MP3 audio',cImg:'Download image',cPaste:'Paste from clipboard',cAcct:'Fetch account dossier',cRaw:'Raw data dump',
cPosts:'Recent posts',cHist:'Show history',cFav:'Add to favorites',cTheme:'Change theme',cLang:'Switch language',cMotion:'Toggle animations',
cProbe:'Bandwidth test',cStats:'Refresh stats',cPal:'Command palette',cNotif:'Toggle notifications',cRail:'Collapse/expand sidebar',cAbout:'About',cClear:'Clear history',
followers:'Followers',following:'Following',hearts:'Likes',videos:'Videos',digg:'Liked',engagement:'Engagement',avgplays:'Avg views',
avglikes:'Avg likes',ratio:'Follow ratio',age:'Account age',perVideo:'Likes per video',verified:'Verified',private:'Private account',
region:'Region',joined:'Joined',id:'User ID',secuid:'secUid',bio:'Bio link',days:'days',years:'yrs',
openProfile:'Open profile',copyId:'Copy ID',copyJson:'Copy JSON',dlJson:'Download JSON',rawTitle:'Raw open data dump',
postsTitle:'Recent posts',metricsTitle:'Derived metrics',identityTitle:'Identity and public fields',
noHist:'No downloads yet',noHistSub:'Your first download appears here; star it to add to favorites.',
noFav:'No favorites',noRecent:'No recent navigation',noPosts:'No post data',noAcct:'No account data',
searchNone:'No matches',loadingAcct:'Fetching open account data...',postsFail:'Post list unavailable',
privateNote:'This account is private; post dump is unavailable.',partialNote:'Account detail API did not respond; showing basic fields from video metadata.',
etaCalc:'measuring',etaDone:'complete',etaUnknown:'unknown',est:'Estimated',estSize:'Size',estTime:'Time',estNeed:'Speed test needed',
sumTitle:'Transfer summary',sumTotal:'Total time',sumAvg:'Average',sumPeak:'Peak speed',sumSize:'Size',
stResolve:'Connection',stTransfer:'Transfer',stDone:'Complete',resolving:'Resolving...',resolved:'Ready',downloading:'Downloading...',saved:'Saved',
done:'Download complete',pasted:'Link pasted',dropped:'Link dropped',cleared:'History cleared',removed:'Entry removed',
favAdd:'Added to favorites',favDel:'Removed from favorites',noUrl:'Paste a TikTok link',badUrl:'Invalid TikTok link',
fail:'Download failed',clipErr:'Clipboard unavailable',clipHttp:'Clipboard restricted over HTTP; use Ctrl+V',
themeSet:'Theme changed',motionOn:'Animations on',motionOff:'Animations off',langSet:'Language changed',
notifOn:'Notifications on',notifOff:'Notifications off',notifNo:'Browser does not support notifications',notifDeny:'Notification permission denied',
probeRun:'Measuring bandwidth...',probeDone:'Bandwidth',probeFail:'Speed test failed',
copied:'Copied',copyFail:'Copy failed',jsonDl:'JSON downloaded',offline:'Connection lost',online:'Back online',
about:'VORAX MONO v6.3 — AMOLED Black + Crimson performance interface, open account intelligence, live transfer measurement.',
auditOk:'Audit clean',auditBad:'audit issues',refresh:'Refresh',delete:'Delete',fav:'Favorite',collapse:'Collapse',expand:'Expand',menu:'Menu',
err_invalid_request:'Invalid request',err_url_required:'Link required',err_invalid_url:'Invalid TikTok link',
err_invalid_type:'Invalid file type',err_invalid_quality:'Invalid quality',err_not_found:'Content not found',
err_api_error:'API error, retry',err_api_rate_limited:'API busy, wait a moment',err_timeout:'Timeout',
err_network:'Connection error',err_too_large:'File too large (100 MB limit)',err_media_not_found:'Media link missing',
err_no_audio:'No audio track',err_no_images:'Not a photo post',err_account_not_found:'Account not found',
err_posts_unavailable:'Posts unavailable',err_csrf:'Session verification failed, refresh the page',
err_rate_limited:'Too many requests, wait a bit',err_server_error:'Server error',err_download_failed:'Download failed',
err_blocked:'Unsafe media address blocked'}
};
let L=store.get('lang')==='en'?'en':'tr';
function t(k){const d=T[L]||T.tr;return d[k]||T.tr[k]||k;}

/* ============ durum ============ */
let quality=['hd','sd','low'].includes(store.get('quality'))?store.get('quality'):'hd';
let theme='black';
let downloading=false,notifOn=store.get('notif')==='1';
let infoAbort=null,infoSeq=0;const infoCache=new Map();
let acctAbort=null,acctSeq=0;const acctCache=new Map();
let lastInfo=null,lastAcct=null,lastUrl='',bandwidth=Number(store.get('bw'))||0;
let palOpen=false,palIdx=0,palRows=[],activeCmd='';
let progressPending=null,countSeq=0;
const stages=[];
const HK='vorax_history_v1',FK='vorax_favs_v1',RK='vorax_recent_v1',LIMIT=60;
const transfer={t0:0,total:0,received:0,samples:[],speed:0,peak:0,series:[],done:false};

/* ============ toast ============ */
function toast(msg,type){
type=type||'success';
const n=el('div','toast '+(type==='success'?'ok':type==='error'?'err':type==='warning'?'warn':'info'));
n.appendChild(VXIcon.create(VXIcon.resolve('notify',type)||'info',{size:16}));
n.appendChild(el('span',null,msg));
n.addEventListener('click',()=>n.remove());
$('toasts').appendChild(n);
setTimeout(()=>{if(n.parentNode)n.remove();},3500);}

/* ============ tema ============ */
function applyTheme(v){
theme='black';
document.documentElement.setAttribute('data-theme','black');
$('metaTheme').setAttribute('content','#000000');
const b=$('themeBtn');
if(b){b.setAttribute('aria-label','AMOLED Black · Crimson');b.title='AMOLED Black · Crimson';b.setAttribute('data-tip','AMOLED Black · Crimson');}
store.set('theme','black');}
function toggleTheme(){applyTheme('black');}

/* ============ komut kaydı (sidebar + palette ortak) ============ */
function commands(){return[
{id:'mp4',g:'download',icon:'film',label:t('cMp4'),kbd:'Ctrl 1',run:()=>download('mp4')},
{id:'mp3',g:'download',icon:'music',label:t('cMp3'),kbd:'Ctrl 2',run:()=>download('mp3')},
{id:'image',g:'download',icon:'image',label:t('cImg'),kbd:'Ctrl 3',run:()=>download('image')},
{id:'paste',g:'download',icon:'clipboard',label:t('cPaste'),kbd:'Ctrl V',run:pasteClip},
{id:'acct',g:'account',icon:'user',label:t('cAcct'),run:()=>requestAccount(true)},
{id:'raw',g:'account',icon:'braces',label:t('cRaw'),run:toggleRaw},
{id:'posts',g:'account',icon:'layers',label:t('cPosts'),run:()=>scrollToId('postsBlock')},
{id:'hist',g:'library',icon:'history',label:t('cHist'),kbd:'Ctrl H',run:()=>scrollToId('historySection')},
{id:'fav',g:'library',icon:'star',label:t('cFav'),run:favCurrent},
{id:'clear',g:'library',icon:'trash-2',label:t('cClear'),run:clearHistory},
{id:'theme',g:'view',icon:theme==='black'?'sun':'moon',label:t('cTheme'),run:toggleTheme},
{id:'lang',g:'view',icon:'languages',label:t('cLang'),run:()=>setLang(L==='tr'?'en':'tr')},
{id:'motion',g:'view',icon:'activity',label:t('cMotion'),run:toggleMotion},
{id:'probe',g:'system',icon:'gauge',label:t('cProbe'),run:runProbe},
{id:'stats',g:'system',icon:'refresh-cw',label:t('cStats'),run:loadStats},
{id:'pal',g:'system',icon:'command',label:t('cPal'),kbd:'Ctrl K',run:openPal},
{id:'notif',g:'system',icon:notifOn?'bell':'bell-off',label:t('cNotif'),run:toggleNotif},
{id:'rail',g:'system',icon:'panel-left',label:t('cRail'),kbd:'Ctrl B',run:()=>Sidebar.toggleRail()},
{id:'about',g:'system',icon:'info',label:t('cAbout'),run:()=>toast(t('about'),'info')}
];}
const GROUPS=[{id:'download',icon:'download'},{id:'account',icon:'user'},{id:'library',icon:'archive'},
{id:'view',icon:'sliders'},{id:'system',icon:'settings'}];
const GKEY={download:'gDownload',account:'gAccount',library:'gLibrary',view:'gView',system:'gSystem'};

/* ============ VoraxSpatialSidebar ============ */
const Sidebar=(()=>{
const root=$('vsb'),scroll=$('sbScroll'),scrim=$('sbScrim'),preview=$('sbPreview'),appEl=$('app');
let expanded=new Set(JSON.parse(store.get('sb_groups')||'["download","account"]'));
let rail=store.get('sb_rail')==='1',width=Math.min(400,Math.max(240,Number(store.get('sb_w'))||288));
let query='',previewTimer=null,mobile=false;
function isMobile(){return innerWidth<1024;}
function setWidth(w){width=Math.min(400,Math.max(240,Math.round(w)));
document.documentElement.style.setProperty('--sbw',(rail?74:width)+'px');store.set('sb_w',String(width));}
function setRail(v){rail=!!v;appEl.setAttribute('data-rail',rail?'1':'0');
document.documentElement.style.setProperty('--sbw',(rail?74:width)+'px');
store.set('sb_rail',rail?'1':'0');
const b=$('railBtn'),lbl=rail?t('expand'):t('collapse');
b.setAttribute('aria-label',lbl);b.title=lbl;b.setAttribute('data-tip',lbl);
hidePreview();render();}
function toggleRail(){setRail(!rail);}
function openMobile(){if(!isMobile())return;root.classList.add('open');scrim.classList.add('on');
$('menuBtn').setAttribute('aria-expanded','true');document.body.style.overflow='hidden';
const f=root.querySelector('button,input');if(f)setTimeout(()=>f.focus(),80);}
function closeMobile(){root.classList.remove('open');scrim.classList.remove('on');
$('menuBtn').setAttribute('aria-expanded','false');document.body.style.overflow='';}
function toggleGroup(id,force){
const open=force===undefined?!expanded.has(id):!!force;
if(open)expanded.add(id);else expanded.delete(id);
store.set('sb_groups',JSON.stringify(Array.from(expanded)));
const node=scroll.querySelector('[data-group="'+id+'"]');
if(node){node.classList.toggle('open',open);
const head=node.querySelector('.vsb-ghead');if(head)head.setAttribute('aria-expanded',String(open));
if(open){node.classList.add('opening');
const tree=node.querySelector('.vsb-tree');
if(tree)node.style.setProperty('--treeh',Math.max(60,tree.scrollHeight)+'px');
setTimeout(()=>node.classList.remove('opening'),700);}
applyStagger(node,open);}}
function applyStagger(node,open){
const items=node.querySelectorAll('.vsb-item');
const n=items.length;
items.forEach((it,i)=>{const idx=open?i:(n-1-i);const d=Math.min(idx*35,210);it.style.setProperty('--dl',d+'ms');});}
function mark(label,q){
const frag=document.createDocumentFragment();
if(!q){frag.appendChild(document.createTextNode(label));return frag;}
const low=lower(label),needle=lower(q);let i=0,pos=low.indexOf(needle);
if(pos<0){frag.appendChild(document.createTextNode(label));return frag;}
while(pos>=0){frag.appendChild(document.createTextNode(label.slice(i,pos)));
const m=el('mark',null,label.slice(pos,pos+needle.length));frag.appendChild(m);
i=pos+needle.length;pos=low.indexOf(needle,i);}
frag.appendChild(document.createTextNode(label.slice(i)));return frag;}
function itemNode(cmd,q){
const b=el('button','vsb-item'+(activeCmd===cmd.id?' active':''));b.type='button';
b.setAttribute('data-cmd',cmd.id);
b.appendChild(el('span','vsb-node'));
b.appendChild(VXIcon.create(cmd.icon,{size:16}));
const lab=el('span','vsb-label');lab.appendChild(mark(cmd.label,q));b.appendChild(lab);
if(cmd.kbd)b.appendChild(el('span','vsb-kbd',cmd.kbd));
if(cmd.dot)b.appendChild(el('span','vsb-dot'));
b.addEventListener('click',()=>{activeCmd=cmd.id;runCommand(cmd);});
return b;}
function groupNode(gid,icon,title,items,q,forceOpen){
const wrap=el('div','vsb-group');wrap.setAttribute('data-group',gid);
const open=forceOpen||expanded.has(gid);
if(open)wrap.classList.add('open');
if(items.some(i=>i.id===activeCmd))wrap.classList.add('hasactive');
wrap.appendChild(el('span','vsb-bar'));
const head=el('button','vsb-ghead');head.type='button';
head.setAttribute('aria-expanded',String(open));head.setAttribute('aria-controls','grp-'+gid);
head.setAttribute('data-ghead',gid);
head.appendChild(VXIcon.create(icon,{size:17,className:'gi'}));
const ttl=el('span','vsb-gtitle');ttl.appendChild(mark(title,q));head.appendChild(ttl);
head.appendChild(el('span','vsb-badge',String(items.length)));
head.appendChild(VXIcon.create('chevron-right',{size:14,className:'vsb-chev'}));
head.addEventListener('click',()=>{if(rail&&!isMobile()){setRail(false);expanded.add(gid);
store.set('sb_groups',JSON.stringify(Array.from(expanded)));render();return;}toggleGroup(gid);});
head.addEventListener('mouseenter',()=>{if(rail&&!isMobile())showPreview(gid,title,items,head);});
head.addEventListener('mouseleave',scheduleHide);
wrap.appendChild(head);
const body=el('div','vsb-body');body.id='grp-'+gid;body.setAttribute('role','region');
const inner=el('div','vsb-inner');const tree=el('div','vsb-tree');
if(items.length)items.forEach(c=>tree.appendChild(itemNode(c,q)));
else tree.appendChild(el('div','vsb-empty',t('searchNone')));
inner.appendChild(tree);body.appendChild(inner);wrap.appendChild(body);
applyStagger(wrap,open);
return wrap;}
function dynamicItems(){
const favs=readJSON(FK).slice(0,8).map((f,i)=>({id:'fav'+i,icon:'star',label:f.title||trunc(f.url,34),
run:()=>{closeMobile();loadUrl(f.url);}}));
const rec=readJSON(RK).slice(0,6).map((r,i)=>({id:'rec'+i,icon:'clock',label:r.label,dot:i===0,
run:()=>{closeMobile();if(r.url)loadUrl(r.url);else if(r.cmd){const c=commands().find(x=>x.id===r.cmd);if(c)runCommand(c);}}}));
return{favs,rec};}
function render(){
const cmds=commands();const q=query.trim();
scroll.textContent='';
const dyn=dynamicItems();
let shown=0;
GROUPS.forEach(g=>{
const items=cmds.filter(c=>c.g===g.id&&(!q||lower(c.label).includes(lower(q))));
if(q&&!items.length)return;
shown+=items.length;
scroll.appendChild(groupNode(g.id,g.icon,t(GKEY[g.id]),items,q,!!q));});
if(!q||lower(t('gFav')).includes(lower(q))||dyn.favs.some(f=>lower(f.label).includes(lower(q)))){
const items=q?dyn.favs.filter(f=>lower(f.label).includes(lower(q))):dyn.favs;
if(items.length||!q){scroll.appendChild(groupNode('favs','star',t('gFav'),items,q,false));shown+=items.length;}}
if(!q||dyn.rec.some(r=>lower(r.label).includes(lower(q)))){
const items=q?dyn.rec.filter(r=>lower(r.label).includes(lower(q))):dyn.rec;
if(items.length||!q){scroll.appendChild(groupNode('recent','clock',t('gRecent'),items,q,false));shown+=items.length;}}
if(!shown&&q)scroll.appendChild(el('div','vsb-empty',t('searchNone')));}
function showPreview(gid,title,items,anchor){
clearTimeout(previewTimer);
preview.textContent='';preview.appendChild(el('h4',null,title));
items.slice(0,8).forEach(c=>{const b=el('button');b.type='button';
b.appendChild(VXIcon.create(c.icon,{size:15}));b.appendChild(el('span',null,c.label));
b.addEventListener('click',()=>{hidePreview();activeCmd=c.id;runCommand(c);});preview.appendChild(b);});
const r=anchor.getBoundingClientRect();
preview.style.left=(r.right+10)+'px';
preview.style.top=Math.min(Math.max(8,r.top-6),innerHeight-260)+'px';
preview.classList.add('on');preview.setAttribute('aria-hidden','false');}
function scheduleHide(){clearTimeout(previewTimer);previewTimer=setTimeout(hidePreview,180);}
function hidePreview(){clearTimeout(previewTimer);preview.classList.remove('on');preview.setAttribute('aria-hidden','true');}
function runCommand(cmd){
pushRecent({label:cmd.label,cmd:cmd.id});
if(isMobile())closeMobile();
try{cmd.run();}catch(e){console.error(e);}
render();}
function initResize(){
const h=$('sbResize');let dragging=false,startX=0,startW=0;
h.addEventListener('pointerdown',e=>{if(rail||isMobile())return;
dragging=true;startX=e.clientX;startW=width;root.classList.add('resizing');h.classList.add('drag');
h.setPointerCapture(e.pointerId);e.preventDefault();});
h.addEventListener('pointermove',e=>{if(!dragging)return;setWidth(startW+(e.clientX-startX));});
const end=e=>{if(!dragging)return;dragging=false;root.classList.remove('resizing');h.classList.remove('drag');
try{h.releasePointerCapture(e.pointerId);}catch(err){}};
h.addEventListener('pointerup',end);h.addEventListener('pointercancel',end);
h.addEventListener('keydown',e=>{
if(e.key==='ArrowLeft'){e.preventDefault();setWidth(width-16);}
else if(e.key==='ArrowRight'){e.preventDefault();setWidth(width+16);}});}
function initSwipe(){
let sx=0,sy=0,active=false,edge=false;
document.addEventListener('touchstart',e=>{if(!isMobile()||e.touches.length!==1)return;
const p=e.touches[0];sx=p.clientX;sy=p.clientY;edge=sx<26;active=edge||root.classList.contains('open');},{passive:true});
document.addEventListener('touchmove',e=>{if(!active||!isMobile()||e.touches.length!==1)return;
const p=e.touches[0],dx=p.clientX-sx,dy=p.clientY-sy;
if(Math.abs(dy)>Math.abs(dx)*1.4){active=false;return;}
if(edge&&dx>0&&!root.classList.contains('open')){
root.style.transition='none';root.style.transform='translateX('+Math.min(0,-320+dx)+'px)';}
else if(root.classList.contains('open')&&dx<0){
root.style.transition='none';root.style.transform='translateX('+Math.max(-320,dx)+'px)';}},{passive:true});
document.addEventListener('touchend',e=>{if(!active||!isMobile())return;active=false;
const p=(e.changedTouches&&e.changedTouches[0])||null;const dx=p?p.clientX-sx:0;
root.style.transition='';root.style.transform='';
if(edge&&dx>70)openMobile();else if(root.classList.contains('open')&&dx<-60)closeMobile();},{passive:true});}
function initKeys(){
root.addEventListener('keydown',e=>{
if(e.key==='Escape'){if(query){$('sbSearch').value='';query='';render();return;}closeMobile();return;}
if(e.key!=='ArrowDown'&&e.key!=='ArrowUp')return;
const list=Array.from(root.querySelectorAll('.vsb-ghead,.vsb-group.open .vsb-item')).filter(n=>n.offsetParent!==null);
if(!list.length)return;
const i=list.indexOf(document.activeElement);
e.preventDefault();
const next=e.key==='ArrowDown'?(i+1)%list.length:(i<=0?list.length-1:i-1);
list[next].focus();});}
function init(){
mobile=isMobile();
setWidth(width);setRail(rail&&!isMobile()?rail:false);
$('railBtn').addEventListener('click',toggleRail);
$('menuBtn').addEventListener('click',()=>{root.classList.contains('open')?closeMobile():openMobile();});
scrim.addEventListener('click',closeMobile);
preview.addEventListener('mouseenter',()=>clearTimeout(previewTimer));
preview.addEventListener('mouseleave',scheduleHide);
$('sbSearch').addEventListener('input',debounce(function(){query=this.value;render();},130));
initResize();initSwipe();initKeys();
addEventListener('resize',debounce(()=>{const m=isMobile();
if(m!==mobile){mobile=m;if(!m){closeMobile();setWidth(width);}else{document.documentElement.style.setProperty('--sbw',width+'px');appEl.setAttribute('data-rail','0');}
render();}},160));
render();}
return{init,render,toggleRail,openMobile,closeMobile,setActive(id){activeCmd=id;render();},
clearSearch(){$('sbSearch').value='';query='';render();}};
})();

/* ============ JSON depolama ============ */
function readJSON(k){try{const v=JSON.parse(store.get(k)||'[]');return Array.isArray(v)?v:[];}catch(e){return[];}}
function writeJSON(k,v){store.set(k,JSON.stringify(v.slice(0,LIMIT)));}
function pushRecent(entry){
const list=readJSON(RK).filter(r=>r.label!==entry.label);
list.unshift(entry);writeJSON(RK,list.slice(0,10));}
function readHistory(){
const raw=readJSON(HK);
if(raw.length)return raw.filter(i=>i&&typeof i.url==='string'&&validUrl(i.url)&&['mp4','mp3','image'].includes(i.type));
const legacy=readJSON('tt_history_v1');
if(legacy.length){const m=legacy.filter(i=>i&&typeof i.url==='string'&&validUrl(i.url));writeJSON(HK,m);return m;}
return[];}
function addHistory(url,type,bytes,ms){
const list=readHistory();
list.unshift({url,type,quality,date:new Date().toISOString(),title:lastInfo?lastInfo.title:'',
author:lastInfo?lastInfo.author:'',uid:lastInfo?lastInfo.author_unique_id:'',bytes:bytes||0,ms:ms||0});
writeJSON(HK,list);renderHistory();Sidebar.render();}
function toggleFav(url){
const list=readJSON(FK);const i=list.findIndex(f=>f.url===url);
if(i>=0){list.splice(i,1);writeJSON(FK,list);toast(t('favDel'),'info');}
else{const h=readHistory().find(x=>x.url===url)||{};
list.unshift({url,title:h.title||trunc(url,40),author:h.author||'',date:new Date().toISOString()});
writeJSON(FK,list);toast(t('favAdd'),'success');}
renderHistory();Sidebar.render();}
function favCurrent(){
const u=extractUrl($('urlInput').value)||$('urlInput').value.trim();
if(!u||!validUrl(u)){toast(t('noUrl'),'error');return;}toggleFav(u);}
function clearHistory(){store.del(HK);renderHistory();Sidebar.render();toast(t('cleared'),'info');}
function renderHistory(){
const list=readHistory(),favs=readJSON(FK);
$('histCount').textContent=String(list.length);
const box=$('histList');box.textContent='';
if(!list.length){
const e=el('div','empty');
e.appendChild(VXIcon.create(VXIcon.resolve('empty','history'),{size:52}));
e.appendChild(el('div','empty-t',t('noHist')));
e.appendChild(el('div','empty-s',t('noHistSub')));
box.appendChild(e);return;}
list.forEach((item,idx)=>{
const row=el('div','hitem');row.tabIndex=0;row.setAttribute('role','button');
row.setAttribute('aria-label',trunc(item.title||item.url,60));
const b=el('span','box b40');b.appendChild(VXIcon.create(VXIcon.resolve('media',item.type)||'file',{size:17}));
row.appendChild(b);
const main=el('div','hmain');
main.appendChild(el('div','hurl',item.title?trunc(item.title,52):trunc(item.url,52)));
const meta=[fmtDate(item.date),String(item.quality||'hd').toUpperCase()];
if(item.bytes)meta.push(fmtBytes(item.bytes));
if(item.ms)meta.push((item.ms/1000).toFixed(1)+' sn');
if(item.author)meta.push('@'+item.author);
main.appendChild(el('div','hmeta',meta.join(' · ')));
row.appendChild(main);
const isFav=favs.some(f=>f.url===item.url);
const star=iconBtn('star',isFav?t('favDel'):t('fav'),'sm'+(isFav?' on':''),14);
if(isFav)star.style.color='var(--ink)';
star.addEventListener('click',e=>{e.stopPropagation();toggleFav(item.url);});
row.appendChild(star);
const del=iconBtn('trash-2',t('delete'),'sm',14);
del.addEventListener('click',e=>{e.stopPropagation();const l=readHistory();l.splice(idx,1);writeJSON(HK,l);
renderHistory();Sidebar.render();toast(t('removed'),'info');});
row.appendChild(del);
const act=()=>loadUrl(item.url);
row.addEventListener('click',act);
row.addEventListener('keydown',e=>{if(e.key==='Enter'||e.key===' '){e.preventDefault();act();}});
box.appendChild(row);});}
function loadUrl(u){$('urlInput').value=u;pushRecent({label:trunc(u,38),url:u});fetchInfo(u);
scrollToId('dropZone');}
function scrollToId(id){const n=$(id);if(n)n.scrollIntoView({behavior:VXMotion.reduced?'auto':'smooth',block:'center'});}

/* ============ önizleme ============ */
async function fetchInfo(url){
const hit=infoCache.get(url);
if(hit&&Date.now()-hit.t<300000){lastInfo=hit.d;renderPreview(hit.d,url);requestAccount(false,hit.d.author_unique_id,url);return;}
if(infoAbort)infoAbort.abort();
infoAbort=new AbortController();const seq=++infoSeq;
try{
const r=await fetch('/api/video-info',{method:'POST',headers:{'Content-Type':'application/json','X-CSRFToken':CSRF},
body:JSON.stringify({url}),signal:infoAbort.signal});
if(seq!==infoSeq)return;
if(!r.ok){
let p={};try{p=await r.json();}catch(e){}
hidePreview();
if(p.code==='api_rate_limited'||p.code==='timeout'||p.code==='network')
toast(errMsg(p),'warning');
return;}
const d=await r.json();infoCache.set(url,{t:Date.now(),d});lastInfo=d;
renderPreview(d,url);requestAccount(false,d.author_unique_id,url);
}catch(e){if(e.name!=='AbortError')hidePreview();}}
function statChip(icon,text){const c=el('span','chip num');c.appendChild(VXIcon.create(icon,{size:12}));
c.appendChild(el('span',null,text));return c;}
function renderPreview(d,url){
lastUrl=url;
$('preview').hidden=false;
$('pvTitle').textContent=d.title||'—';
const au=$('pvAuthor');au.textContent='';
au.appendChild(VXIcon.create('at-sign',{size:13}));
au.appendChild(el('span',null,d.author_unique_id||d.author||'—'));
if(d.has_images){const b=el('span','badge');b.appendChild(VXIcon.create('image',{size:11}));
b.appendChild(el('span',null,t('imgh')));au.appendChild(b);}
const st=$('pvStats');st.textContent='';
st.appendChild(statChip('play',fmtNum(d.plays)));
st.appendChild(statChip('heart',fmtNum(d.likes)));
st.appendChild(statChip('message-circle',fmtNum(d.comments)));
st.appendChild(statChip('share-2',fmtNum(d.shares)));
st.appendChild(statChip('clock-3',fmtDur(d.duration)));
const size=estimateBytes(d);
if(size)st.appendChild(statChip('hard-drive',fmtBytes(size)));
const v=$('pvVideo'),c=$('pvCover');
if(d.has_images){stopVideo();v.hidden=true;
if(d.cover){c.src=d.cover;c.alt=d.title||'';c.hidden=false;}else c.hidden=true;}
else{c.hidden=true;v.hidden=false;v.poster=d.cover||'';
const src='/api/preview?url='+encodeURIComponent(url)+'&quality='+encodeURIComponent(quality);
if(v.dataset.src!==src){v.dataset.src=src;v.src=src;}}
renderEstimate();}
function stopVideo(){const v=$('pvVideo');try{v.pause();v.removeAttribute('src');delete v.dataset.src;v.load();}catch(e){}}
function hidePreview(){$('preview').hidden=true;stopVideo();$('estimate').hidden=true;}
function estimateBytes(d){
if(!d)return 0;
if(d.has_images)return 0;
return quality==='hd'?(d.hd_size||d.size||0):(d.size||d.hd_size||0);}
function renderEstimate(){
const box=$('estimate');box.textContent='';
const size=estimateBytes(lastInfo);
if(!size){box.hidden=true;return;}
box.hidden=false;
box.appendChild(statChip('hard-drive',t('estSize')+': '+fmtBytes(size)));
if(bandwidth>0){
const secs=size/bandwidth;
box.appendChild(statChip('timer',t('est')+' '+t('estTime')+': ~'+fmtSecs(secs)+' '+t('sec')));
box.appendChild(statChip('gauge',fmtSpeed(bandwidth)));}
else{const c=el('button','chip');c.type='button';c.appendChild(VXIcon.create('gauge',{size:12}));
c.appendChild(el('span',null,t('estNeed')));c.addEventListener('click',runProbe);box.appendChild(c);}}

/* ============ açık hesap dosyası ============ */
async function requestAccount(force,uid,url){
url=url||lastUrl||extractUrl($('urlInput').value)||$('urlInput').value.trim();
uid=uid||(lastInfo?lastInfo.author_unique_id:'');
if(!uid&&(!url||!validUrl(url))){if(force)toast(t('noUrl'),'error');return;}
const key=uid||url;
const hit=acctCache.get(key);
if(!force&&hit&&Date.now()-hit.t<600000){lastAcct=hit.d;renderAccount(hit.d);return;}
if(acctAbort)acctAbort.abort();
acctAbort=new AbortController();const seq=++acctSeq;
showAccountLoading();
try{
const r=await fetch('/api/account-info',{method:'POST',headers:{'Content-Type':'application/json','X-CSRFToken':CSRF},
body:JSON.stringify(uid?{unique_id:uid,url:validUrl(url)?url:'',refresh:!!force}:{url,refresh:!!force}),signal:acctAbort.signal});
if(seq!==acctSeq)return;
if(!r.ok){let p={};try{p=await r.json();}catch(e){}
$('accountSection').hidden=true;
if(force||p.code==='api_rate_limited'||p.code==='timeout'||p.code==='network')
toast(errMsg(p),'warning');
return;}
const d=await r.json();acctCache.set(key,{t:Date.now(),d});lastAcct=d;renderAccount(d);
}catch(e){if(e.name!=='AbortError'){$('accountSection').hidden=true;if(force)toast(t('err_network'),'error');}}}
function showAccountLoading(){
$('accountSection').hidden=false;$('partialChip').hidden=true;
const b=$('acctBody');b.textContent='';
const row=el('div','loading on');
row.appendChild(VXIcon.create('loader-circle',{size:16,className:'spin-js'}));
row.appendChild(el('span',null,t('loadingAcct')));
b.appendChild(row);ensureSpin();}
function kvNode(icon,key,value,copyable){
const n=el('div','kv');
n.appendChild(VXIcon.create(icon,{size:14,className:'i3'}));
n.appendChild(el('span','kv-k',key));
n.appendChild(el('span','kv-v',value));
if(copyable&&value&&value!=='—'){const c=iconBtn('copy',t('copyId'),'sm',13);
c.addEventListener('click',()=>copyText(value));n.appendChild(c);}
return n;}
function statNode(icon,value,label,animate){
const n=el('div','stat');
n.appendChild(VXIcon.create(icon,{size:15,className:'i2'}));
const v=el('div','stat-v num');
if(value===null||value===undefined||value==='—')v.textContent='—';
else if(animate&&typeof value==='number'){v.textContent='0';countUp(v,value,fmtNum);}
else v.textContent=typeof value==='number'?fmtNum(value):String(value);
n.appendChild(v);n.appendChild(el('div','stat-l',label));return n;}
function renderAccount(d){
const p=d.profile||{},m=d.metrics||{},posts=d.posts||[];
$('accountSection').hidden=false;
$('partialChip').hidden=!p.partial;
if(p.partial){$('partialChip').setAttribute('data-tip',t('partialNote'));$('partialChip').title=t('partialNote');}
const body=$('acctBody');body.textContent='';
const card=el('div','card spot pad');
const top=el('div','acct-top');
if(p.avatar){const img=el('img','avatar');img.src=p.avatar;img.alt=p.nickname||p.unique_id||'';
img.loading='lazy';img.decoding='async';img.referrerPolicy='no-referrer';
img.addEventListener('error',()=>{const f=el('span','box avatar-f');
f.appendChild(VXIcon.create('user',{size:28,className:'i4'}));img.replaceWith(f);});
top.appendChild(img);}
else{const f=el('span','box avatar-f');f.appendChild(VXIcon.create('user',{size:28,className:'i4'}));top.appendChild(f);}
const id=el('div','acct-id');
const nm=el('div','acct-name',p.nickname||p.unique_id||'—');
if(p.verified)nm.appendChild(VXIcon.create('badge-check',{size:16,label:t('verified')}));
id.appendChild(nm);
const hd=el('div','acct-handle');
hd.appendChild(VXIcon.create('at-sign',{size:13}));
hd.appendChild(el('span',null,p.unique_id||'—'));
if(p.private_account){const b=el('span','badge');b.appendChild(VXIcon.create('lock',{size:11}));
b.appendChild(el('span',null,t('private')));hd.appendChild(b);}
id.appendChild(hd);top.appendChild(id);
if(p.unique_id){const a=el('a','ibtn');a.href='https://www.tiktok.com/@'+encodeURIComponent(p.unique_id);
a.target='_blank';a.rel='noopener noreferrer';a.setAttribute('aria-label',t('openProfile'));
a.title=t('openProfile');a.setAttribute('data-tip',t('openProfile'));
a.appendChild(VXIcon.create('external-link',{size:16}));top.appendChild(a);}
card.appendChild(top);
if(p.signature)card.appendChild(el('p','acct-bio',p.signature));
const sg=el('div','grid g4 mt15');
sg.appendChild(statNode(VXIcon.resolve('account','followers'),p.followers,t('followers'),true));
sg.appendChild(statNode(VXIcon.resolve('account','following'),p.following,t('following'),true));
sg.appendChild(statNode(VXIcon.resolve('account','hearts'),p.hearts,t('hearts'),true));
sg.appendChild(statNode(VXIcon.resolve('account','videos'),p.videos,t('videos'),true));
card.appendChild(sg);
const sg2=el('div','grid g4 mt8');
sg2.appendChild(statNode('heart',p.digg_count,t('digg'),true));
sg2.appendChild(statNode('percent',m.engagement_rate!==null&&m.engagement_rate!==undefined?m.engagement_rate+'%':'—',t('engagement'),false));
sg2.appendChild(statNode('play',m.avg_plays,t('avgplays'),true));
sg2.appendChild(statNode('trending-up',m.avg_likes,t('avglikes'),true));
card.appendChild(sg2);
const idh=el('div','sect-h sect-inline');
idh.appendChild(VXIcon.create('fingerprint',{size:14,className:'i3'}));
idh.appendChild(el('h3',null,t('identityTitle')));
card.appendChild(idh);
const kvg=el('div','grid g2 gap8');
kvg.appendChild(kvNode('hash',t('id'),p.user_id||'—',true));
kvg.appendChild(kvNode('globe-2',t('region'),p.region||'—',false));
const joined=p.create_time?new Date(p.create_time*1000).toLocaleDateString(L==='tr'?'tr-TR':'en-US'):'—';
const age=m.account_age_days?(m.account_age_days>=365?(m.account_age_days/365).toFixed(1)+' '+t('years'):m.account_age_days+' '+t('days')):'';
kvg.appendChild(kvNode('calendar-days',t('joined'),joined+(age?' · '+age:''),false));
kvg.appendChild(kvNode('arrow-up-down',t('ratio'),m.follower_ratio!==null&&m.follower_ratio!==undefined?String(m.follower_ratio):'—',false));
kvg.appendChild(kvNode('layers',t('perVideo'),m.likes_per_video!==null&&m.likes_per_video!==undefined?fmtNum(m.likes_per_video):'—',false));
kvg.appendChild(kvNode('fingerprint',t('secuid'),p.sec_uid?trunc(p.sec_uid,26):'—',!!p.sec_uid));
if(p.bio_link){
const bio=kvNode('link',t('bio'),trunc(p.bio_link,34),true);
if(p.bio_link_risk!==null&&p.bio_link_risk!==undefined&&Number(p.bio_link_risk)>0){
const w=el('span','badge');w.appendChild(VXIcon.create('triangle-alert',{size:11}));
w.appendChild(el('span',null,'risk '+p.bio_link_risk));bio.appendChild(w);}
kvg.appendChild(bio);}
card.appendChild(kvg);
body.appendChild(card);
const pb=el('div','card pad sect');pb.id='postsBlock';
const ph=el('div','sect-h');
ph.appendChild(VXIcon.create('layers',{size:14,className:'i3'}));
const pht=el('h3',null,t('postsTitle'));ph.appendChild(pht);
ph.appendChild(el('span','chip num',String(posts.length)));
pb.appendChild(ph);
if(p.private_account){pb.appendChild(el('div','empty-s',t('privateNote')));}
else if(!posts.length){
const e=el('div','empty');e.appendChild(VXIcon.create(VXIcon.resolve('empty','posts'),{size:44}));
e.appendChild(el('div','empty-t',d.posts_error?t('postsFail'):t('noPosts')));
pb.appendChild(e);}
else{
const grid=el('div','posts');
posts.forEach(post=>{
const b=el('button','post');b.type='button';
const label=(post.title||'')+' · '+fmtNum(post.plays);
b.setAttribute('aria-label',trunc(label,80));b.title=trunc(post.title||'',90);
if(post.cover){const img=el('img');img.src=post.cover;img.alt='';img.loading='lazy';
img.decoding='async';img.referrerPolicy='no-referrer';
img.addEventListener('error',()=>{img.remove();const f=el('span','post-f');
f.appendChild(VXIcon.create(post.is_photo?'image':'film',{size:22}));b.insertBefore(f,b.firstChild);});
b.appendChild(img);}
else{const f=el('span','post-f');f.appendChild(VXIcon.create(post.is_photo?'image':'film',{size:22}));b.appendChild(f);}
const mt=el('span','post-m');mt.appendChild(VXIcon.create('play',{size:10}));
mt.appendChild(el('span',null,fmtNum(post.plays)));b.appendChild(mt);
b.addEventListener('click',()=>{
if(!post.id||!p.unique_id)return;
loadUrl('https://www.tiktok.com/@'+p.unique_id+'/video/'+post.id);});
grid.appendChild(b);});
pb.appendChild(grid);}
body.appendChild(pb);
const raw=el('div','raw');raw.id='rawBlock';
const rh=el('div','raw-h');
rh.appendChild(VXIcon.create('braces',{size:14,className:'i3'}));
rh.appendChild(el('span',null,t('rawTitle')));
const cj=iconBtn('copy',t('copyJson'),'sm',13);cj.addEventListener('click',()=>copyText(JSON.stringify(d,null,2)));
rh.appendChild(cj);
const dj=iconBtn('download',t('dlJson'),'sm',13);
dj.addEventListener('click',()=>{
const blob=new Blob([JSON.stringify(d,null,2)],{type:'application/json'});
const u=URL.createObjectURL(blob),a=document.createElement('a');
a.href=u;a.download='vorax-account-'+(p.unique_id||'data')+'.json';
document.body.appendChild(a);a.click();a.remove();setTimeout(()=>URL.revokeObjectURL(u),1500);
toast(t('jsonDl'),'success');});
rh.appendChild(dj);
raw.appendChild(rh);
const pre=el('pre');pre.textContent=JSON.stringify(d,null,2);
raw.appendChild(pre);
body.appendChild(raw);
pushRecent({label:'@'+(p.unique_id||'account'),url:lastUrl||''});
Sidebar.render();}
function toggleRaw(){
if(!lastAcct){requestAccount(true);return;}
const n=$('rawBlock');if(n)n.scrollIntoView({behavior:VXMotion.reduced?'auto':'smooth',block:'center'});}
async function copyText(txt){
try{if(navigator.clipboard&&navigator.clipboard.writeText){await navigator.clipboard.writeText(txt);toast(t('copied'),'success');return;}
throw new Error('no clipboard');}
catch(e){
try{const ta=document.createElement('textarea');ta.value=txt;ta.style.position='fixed';ta.style.opacity='0';
document.body.appendChild(ta);ta.select();document.execCommand('copy');ta.remove();toast(t('copied'),'success');}
catch(err){toast(t('copyFail'),'error');}}}

/* ============ animasyon görevleri ============ */
function ensureSpin(){/* Static loading indicator: no continuous JS rotation. */}
function ensurePulse(){/* Disabled: progress indicators stay static until the next response. */}
function countUp(node,target,fmt){
const f=fmt||(v=>String(Math.round(v)));
if(VXMotion.reduced||!VXMotion.enabled||!isFinite(target)){node.textContent=f(target);return;}
const id='c'+(++countSeq),t0=performance.now();
VXMotion.add(id,now=>{const k=Math.min(1,(now-t0)/500),e=1-Math.pow(1-k,3);
node.textContent=f(target*e);if(k>=1)VXMotion.remove(id);});}
function initAtmos(){/* Disabled: static background avoids continuous GPU/compositor work. */}
function initSpotlight(){/* Disabled: pointer tracking is unnecessary for the compact interface. */}

/* ============ transfer / ETA ============ */
const STAGES=[{icon:'link',key:'stResolve'},{icon:'download',key:'stTransfer'},{icon:'circle-check',key:'stDone'}];
function buildTimeline(){
const tl=$('timeline');tl.textContent='';stages.length=0;
STAGES.forEach(s=>{
const li=el('li');
const n=el('span','tl-n');n.appendChild(el('span','tl-ring'));
const ih=el('span');n.appendChild(ih);li.appendChild(n);
const b=el('div');const tt=el('div','tl-t',t(s.key));const mm=el('div','tl-m');
b.appendChild(tt);b.appendChild(mm);li.appendChild(b);tl.appendChild(li);
stages.push({n,ih,tt,mm});});}
function setStage(i,state,meta){
const s=stages[i];if(!s)return;
s.n.className='tl-n'+(state!=='pending'?' '+state:'');
s.ih.textContent='';
s.ih.appendChild(VXIcon.create(state==='err'?'circle-x':STAGES[i].icon,{size:13}));
s.tt.textContent=t(STAGES[i].key);
s.mm.textContent=meta||'';
if(state==='cur')ensurePulse();}
function resetTransfer(total){
transfer.t0=performance.now();transfer.total=total||0;transfer.received=0;
transfer.samples=[];transfer.speed=0;transfer.peak=0;transfer.series=[];transfer.done=false;
$('etaVal').textContent='—';$('etaUnit').textContent=t('sec');
$('mSpeed').textContent='—';$('mElapsed').textContent='0.0 '+t('sec');$('mPeak').textContent='—';
$('bar').classList.remove('indet');$('bar').style.width='0%';$('bar').style.opacity='';
$('barPct').textContent='%0';$('barSize').textContent='0 B / '+(total?fmtBytes(total):'?');
const c=$('spark');const dpr=Math.min(2,devicePixelRatio||1);
c.width=Math.max(1,Math.floor(c.clientWidth*dpr));c.height=Math.max(1,Math.floor(38*dpr));
const ctx=c.getContext('2d');if(ctx)ctx.clearRect(0,0,c.width,c.height);
VXMotion.add('eta',etaTick,{essential:true});}
function pushTransfer(received,total){
transfer.received=received;if(total)transfer.total=total;
const now=performance.now();
transfer.samples.push({t:now,b:received});
while(transfer.samples.length>2&&now-transfer.samples[0].t>1400)transfer.samples.shift();
const first=transfer.samples[0],dt=(now-first.t)/1000,db=received-first.b;
if(dt>0.12){const inst=db/dt;
transfer.speed=transfer.speed?transfer.speed*0.72+inst*0.28:inst;
if(transfer.speed>transfer.peak)transfer.peak=transfer.speed;
transfer.series.push(transfer.speed);
if(transfer.series.length>90)transfer.series.shift();}
progressPending={received,total:transfer.total};}
function etaTick(now){
if(!$('transfer').hidden){
const el0=(now-transfer.t0)/1000;
$('mElapsed').textContent=el0.toFixed(1)+' '+t('sec');
if(transfer.speed>0){
$('mSpeed').textContent=fmtSpeed(transfer.speed);
$('mPeak').textContent=fmtSpeed(transfer.peak);
$('tbSpeedVal').textContent=fmtSpeed(transfer.speed);
if(transfer.total>0&&!transfer.done){
const remain=Math.max(0,(transfer.total-transfer.received)/transfer.speed);
$('etaVal').textContent=fmtSecs(remain);
$('etaUnit').textContent=remain>=60?(L==='tr'?'dk:sn':'m:s'):t('sec');}
else if(!transfer.done){$('etaVal').textContent='~';$('etaUnit').textContent=t('etaCalc');}
}else if(!transfer.done){$('etaVal').textContent='~';$('etaUnit').textContent=t('etaCalc');}
drawSpark();}
if(progressPending){
const p=progressPending;progressPending=null;
const pct=p.total>0?Math.min(100,p.received/p.total*100):0;
const bar=$('bar');
if(p.total>0){bar.classList.remove('indet');bar.style.width=pct.toFixed(1)+'%';$('barPct').textContent='%'+Math.round(pct);}
else{bar.classList.add('indet');ensurePulse();$('barPct').textContent=fmtBytes(p.received);}
$('barSize').textContent=fmtBytes(p.received)+' / '+(p.total?fmtBytes(p.total):'?');}
if(transfer.done&&!downloading)VXMotion.remove('eta');}
function drawSpark(){/* Disabled on mobile/desktop: avoid repeated canvas redraws during transfers. */}

function finishTransfer(bytes){
transfer.done=true;
const secs=(performance.now()-transfer.t0)/1000;
const avg=secs>0?bytes/secs:0;
$('etaVal').textContent='0';$('etaUnit').textContent=t('sec');
$('mSpeed').textContent=fmtSpeed(avg);
$('mPeak').textContent=fmtSpeed(transfer.peak||avg);
$('mElapsed').textContent=secs.toFixed(1)+' '+t('sec');
$('bar').classList.remove('indet');$('bar').style.width='100%';$('bar').style.opacity='';
$('barPct').textContent='%100';$('barSize').textContent=fmtBytes(bytes)+' / '+fmtBytes(bytes);
$('tbSpeed').hidden=true;
if(avg>0){bandwidth=Math.round(bandwidth?bandwidth*0.5+avg*0.5:avg);store.set('bw',String(bandwidth));updateBwChip();renderEstimate();}
return{secs,avg};}
function updateBwChip(){
const c=$('bwChip');
if(bandwidth>0){c.hidden=false;$('bwVal').textContent=fmtSpeed(bandwidth);}
else c.hidden=true;}

/* ============ indirme ============ */
function errMsg(p){
if(p&&p.code){const k='err_'+p.code;const v=t(k);if(v!==k)return v;}
if(p&&p.error)return p.error;
return t('fail');}
function showAlert(msg,type){
const box=$('resultArea');box.textContent='';
const a=el('div','alert '+(type==='success'?'ok':'err'));
a.appendChild(VXIcon.create(VXIcon.resolve('notify',type)||'info',{size:16}));
a.appendChild(el('span',null,msg));box.appendChild(a);}
function summaryNode(bytes,secs,avg,peak){
const c=el('div','card pad mt10');
const h=el('div','sect-h');
h.appendChild(VXIcon.create('timer',{size:14,className:'i3'}));
h.appendChild(el('h3',null,t('sumTitle')));c.appendChild(h);
const g=el('div','grid g4');
g.appendChild(statNode('hard-drive',fmtBytes(bytes),t('sumSize'),false));
g.appendChild(statNode('clock',secs.toFixed(1)+' '+t('sec'),t('sumTotal'),false));
g.appendChild(statNode('gauge',fmtSpeed(avg),t('sumAvg'),false));
g.appendChild(statNode('bolt',fmtSpeed(peak||avg),t('sumPeak'),false));
c.appendChild(g);return c;}
function filenameFrom(r,fb){
const cd=r.headers.get('Content-Disposition')||'';
const m=cd.match(/filename\*=UTF-8''([^;]+)/i);
if(m){try{return decodeURIComponent(m[1]);}catch(e){}}
const m2=cd.match(/filename="?([^";]+)"?/i);
return m2?m2[1]:fb;}
function saveBlob(blob,name){
const u=URL.createObjectURL(blob),a=document.createElement('a');
a.href=u;a.download=name;document.body.appendChild(a);a.click();a.remove();
setTimeout(()=>URL.revokeObjectURL(u),1500);}
function setBusy(v){downloading=v;['btnMp4','btnMp3','btnImg'].forEach(id=>{$(id).disabled=v;});}
async function download(type){
if(downloading)return;
const raw=$('urlInput').value.trim();
const url=extractUrl(raw)||raw;
if(!url){toast(t('noUrl'),'error');return;}
if(!validUrl(url)){toast(t('badUrl'),'error');return;}
$('urlInput').value=url;lastUrl=url;
setBusy(true);
$('resultArea').textContent='';
$('loading').classList.add('on');ensureSpin();
$('transfer').hidden=false;
$('tbSpeed').hidden=false;$('tbSpeedVal').textContent='—';
buildTimeline();
setStage(0,'cur',t('resolving'));setStage(1,'pending');setStage(2,'pending');
const preSize=type==='mp4'?estimateBytes(lastInfo):0;
resetTransfer(preSize);
let stage=0;
const ext=type==='mp4'?'mp4':(type==='mp3'?'mp3':'jpg');
let fileHandle=null;
try{
if(window.showSaveFilePicker){
try{
fileHandle=await window.showSaveFilePicker({suggestedName:'tiktok_'+Date.now()+'.'+ext,
types:[{description:'TikTok media',accept:{'application/octet-stream':['.'+ext]}}]});
}catch(pickErr){
if(pickErr&&pickErr.name==='AbortError')throw new Error('Kaydetme iptal edildi');
}}
const r=await fetch('/api/download',{method:'POST',headers:{'Content-Type':'application/json','X-CSRFToken':CSRF},
body:JSON.stringify({url,type,quality})});
if(!r.ok){let p={};try{p=await r.json();}catch(e){}throw new Error(errMsg(p));}
stage=1;
setStage(0,'done',t('resolved'));setStage(1,'cur',t('downloading'));
const total=parseInt(r.headers.get('Content-Length')||'0',10)||preSize||0;
transfer.total=total;
const name=filenameFrom(r,'tiktok_'+Date.now()+'.'+ext);
let blob=null,got=0,writable=null;
if(fileHandle&&r.body&&typeof r.body.getReader==='function'){
try{writable=await fileHandle.createWritable();}
catch(fileErr){console.warn('[VORAX] Direct file writing unavailable; using browser download.',fileErr);}
}
if(r.body&&typeof r.body.getReader==='function'){
const reader=r.body.getReader(),chunks=[];
try{
for(;;){const res=await reader.read();if(res.done)break;
const part=res.value;got+=part.byteLength;pushTransfer(got,total);
if(writable)await writable.write(part);else chunks.push(part);}
if(writable){await writable.close();writable=null;}
else blob=new Blob(chunks,{type:r.headers.get('Content-Type')||'application/octet-stream'});
}catch(streamErr){
try{await reader.cancel();}catch(e){}
if(writable){try{await writable.abort();}catch(e){}writable=null;}
throw streamErr;
}}
else{blob=await r.blob();got=blob.size;pushTransfer(got,got);}
if(blob)saveBlob(blob,name);
const actualBytes=got||(blob?blob.size:0);
const sum=finishTransfer(actualBytes);
setStage(1,'done',fmtBytes(actualBytes)+' · '+sum.secs.toFixed(1)+' '+t('sec'));
setStage(2,'done',t('saved'));
showAlert(t('done'),'success');
$('resultArea').appendChild(summaryNode(actualBytes,sum.secs,sum.avg,transfer.peak));
toast(t('done'),'success');
notify(t('done'),trunc(url,46));
addHistory(url,type,actualBytes,Math.round(sum.secs*1000));
loadStats();
requestAccount(false,lastInfo?lastInfo.author_unique_id:'',url);
setTimeout(()=>{if(!$('accountSection').hidden)scrollToId('accountSection');},450);
}catch(err){
const msg=err&&err.message?err.message:t('fail');
setStage(stage,'err',msg);
transfer.done=true;$('etaVal').textContent='—';$('etaUnit').textContent=t('etaUnknown');
$('bar').classList.remove('indet');$('bar').style.opacity='';
$('tbSpeed').hidden=true;
VXMotion.remove('pulse');
showAlert(msg,'error');toast(msg,'error');
}finally{
setBusy(false);
$('loading').classList.remove('on');
setTimeout(()=>{VXMotion.remove('pulse');},2200);}}

/* ============ hız testi ============ */
async function runProbe(){
const btn=$('probeBtn');btn.disabled=true;
toast(t('probeRun'),'info');
try{
const t0=performance.now();
const r=await fetch('/api/speedprobe',{cache:'no-store'});
if(!r.ok)throw new Error('probe');
let bytes=0;
if(r.body&&typeof r.body.getReader==='function'){
const rd=r.body.getReader();
for(;;){const x=await rd.read();if(x.done)break;bytes+=x.value.length;}}
else{const b=await r.blob();bytes=b.size;}
const secs=(performance.now()-t0)/1000;
if(bytes>0&&secs>0.02){
const bps=bytes/secs;
bandwidth=Math.round(bandwidth?bandwidth*0.4+bps*0.6:bps);
store.set('bw',String(bandwidth));updateBwChip();renderEstimate();
toast(t('probeDone')+': '+fmtSpeed(bandwidth),'success');}
else throw new Error('short');
}catch(e){toast(t('probeFail'),'error');}
finally{btn.disabled=false;}}

/* ============ istatistik ============ */
async function loadStats(){
try{
const r=await fetch('/api/stats');if(!r.ok)return;
const s=await r.json();
const set=(id,v)=>{const n=$(id).querySelector('span:last-child');
if(n&&n.dataset.v!==String(v)){n.dataset.v=String(v);countUp(n,Number(v)||0,x=>String(Math.round(x)));}};
set('heroTotal',s.total||0);set('heroToday',s.today||0);
}catch(e){}}

/* ============ bildirim ============ */
function updateNotifUI(){Sidebar.render();}
async function toggleNotif(){
if(!('Notification' in window)){toast(t('notifNo'),'warning');return;}
if(!notifOn){let p=Notification.permission;
if(p!=='granted'){try{p=await Notification.requestPermission();}catch(e){p='denied';}}
if(p!=='granted'){toast(t('notifDeny'),'warning');return;}
notifOn=true;toast(t('notifOn'),'success');}
else{notifOn=false;toast(t('notifOff'),'info');}
store.set('notif',notifOn?'1':'0');updateNotifUI();}
function notify(title,body){
if(!notifOn)return;
if('Notification' in window&&Notification.permission==='granted'){try{new Notification(title,{body});}catch(e){}}}

/* ============ komut paleti ============ */
function renderPal(q){
const needle=lower(q||'');
const cmds=commands().filter(c=>!needle||lower(c.label).includes(needle));
palRows=cmds;
const list=$('palList');list.textContent='';
if(!cmds.length){list.appendChild(el('div','empty-s',t('searchNone')));return;}
palIdx=Math.min(palIdx,cmds.length-1);
let lastG='';
cmds.forEach((c,i)=>{
if(c.g!==lastG){lastG=c.g;list.appendChild(el('div','pal-g',t(GKEY[c.g])));}
const b=el('button','pal-i'+(i===palIdx?' on':''));b.type='button';
b.setAttribute('role','option');b.setAttribute('aria-selected',String(i===palIdx));
b.appendChild(VXIcon.create(c.icon,{size:16}));
b.appendChild(el('span',null,c.label));
if(c.kbd)b.appendChild(el('kbd',null,c.kbd));
b.addEventListener('click',()=>{closePal();Sidebar.setActive(c.id);pushRecent({label:c.label,cmd:c.id});c.run();});
b.addEventListener('mousemove',()=>{if(palIdx!==i){palIdx=i;renderPal($('palInput').value);}});
list.appendChild(b);});}
function openPal(){palOpen=true;palIdx=0;$('palWrap').classList.add('on');
$('palWrap').setAttribute('aria-hidden','false');$('palInput').value='';renderPal('');
setTimeout(()=>$('palInput').focus(),40);}
function closePal(){if(!palOpen)return;palOpen=false;$('palWrap').classList.remove('on');
$('palWrap').setAttribute('aria-hidden','true');}

/* ============ pano / sürükle ============ */
async function pasteClip(){
if(!navigator.clipboard||!navigator.clipboard.readText){toast(t('clipHttp'),'warning');$('urlInput').focus();return;}
try{
const txt=await navigator.clipboard.readText();
const u=extractUrl(txt);
$('urlInput').value=u||String(txt||'').trim();
$('resultArea').textContent='';
toast(t('pasted'),'success');
if(u)fetchInfo(u);else hidePreview();
}catch(e){toast(t('clipErr'),'error');}}
function initDrop(){
const z=$('dropZone');let depth=0;
z.addEventListener('dragenter',e=>{e.preventDefault();depth++;z.style.borderColor='var(--line3)';});
z.addEventListener('dragover',e=>e.preventDefault());
z.addEventListener('dragleave',()=>{depth=Math.max(0,depth-1);if(!depth)z.style.borderColor='';});
z.addEventListener('drop',e=>{
e.preventDefault();depth=0;z.style.borderColor='';
const txt=e.dataTransfer.getData('text/plain')||e.dataTransfer.getData('text/uri-list');
const u=extractUrl(txt);
if(u){$('urlInput').value=u;fetchInfo(u);toast(t('dropped'),'success');}
else if(txt&&txt.trim())toast(t('badUrl'),'error');});}

/* ============ dil / hareket ============ */
function setLang(v){
L=v==='en'?'en':'tr';store.set('lang',L);
document.documentElement.lang=L;
document.querySelectorAll('[data-lang]').forEach(b=>{const on=b.dataset.lang===L;
b.classList.toggle('on',on);b.setAttribute('aria-pressed',String(on));});
document.querySelectorAll('[data-i18n]').forEach(n=>{n.textContent=t(n.getAttribute('data-i18n'));});
document.querySelectorAll('[data-i18n-ph]').forEach(n=>{n.placeholder=t(n.getAttribute('data-i18n-ph'));});
document.querySelectorAll('[data-i18n-aria]').forEach(n=>{n.setAttribute('aria-label',t(n.getAttribute('data-i18n-aria')));});
applyTheme(theme);buildTimeline();renderHistory();Sidebar.render();renderEstimate();
if(lastInfo)renderPreview(lastInfo,lastUrl);
if(lastAcct)renderAccount(lastAcct);
if(palOpen)renderPal($('palInput').value);
updateBwChip();}
function toggleMotion(){
VXMotion.enabled=!VXMotion.enabled;
store.set('motion',VXMotion.enabled?'1':'0');
toast(VXMotion.enabled?t('motionOn'):t('motionOff'),'info');}

/* ============ denetim ============ */
function audit(){
try{
const issues=[];
VXIcon.names().forEach(n=>{if(/<svg|viewBox|stroke|fill=/i.test(VXIcon.registry[n]))issues.push('registry:'+n);});
Object.keys(VXIcon.semantic).forEach(g=>{const m=VXIcon.semantic[g];
Object.keys(m).forEach(k=>{if(!VXIcon.has(m[k]))issues.push('semantic:'+g+'.'+k);});});
document.querySelectorAll('button').forEach(b=>{
if(b.querySelector('svg')&&!b.textContent.trim()&&!b.getAttribute('aria-label'))issues.push('a11y-label');});
const re=/[\u{1F000}-\u{1FAFF}\u{2600}-\u{27BF}\u{2B00}-\u{2BFF}\u{FE0F}]/u;
const w=document.createTreeWalker(document.body,NodeFilter.SHOW_TEXT);let node;
while((node=w.nextNode())){if(re.test(node.textContent))issues.push('emoji');}
const chip=$('auditChip'),val=$('auditVal');
if(!issues.length){val.textContent=t('auditOk');chip.classList.add('on');}
else{val.textContent=issues.length+' '+t('auditBad');console.warn('[audit]',issues);}
}catch(e){console.warn('[audit]',e);}}

/* ============ kısayollar ============ */
function initKeys(){
document.addEventListener('keydown',e=>{
const mod=e.ctrlKey||e.metaKey;
const ae=document.activeElement;
const typing=ae&&/^(INPUT|TEXTAREA)$/.test(ae.tagName);
if(e.key==='Escape'){
if(palOpen){closePal();return;}
if($('sbSearch').value){Sidebar.clearSearch();return;}
Sidebar.closeMobile();VXTooltip.hide();return;}
if(palOpen){
if(e.key==='ArrowDown'){e.preventDefault();palIdx=Math.min(palIdx+1,palRows.length-1);renderPal($('palInput').value);}
else if(e.key==='ArrowUp'){e.preventDefault();palIdx=Math.max(palIdx-1,0);renderPal($('palInput').value);}
else if(e.key==='Enter'){e.preventDefault();const c=palRows[palIdx];
if(c){closePal();Sidebar.setActive(c.id);pushRecent({label:c.label,cmd:c.id});c.run();}}
return;}
if(mod&&e.key.toLowerCase()==='k'){e.preventDefault();openPal();return;}
if(mod&&e.key.toLowerCase()==='b'){e.preventDefault();Sidebar.toggleRail();return;}
if(mod&&e.key.toLowerCase()==='v'&&!typing){e.preventDefault();pasteClip();return;}
if(mod&&e.key.toLowerCase()==='h'){e.preventDefault();scrollToId('historySection');return;}
if(mod&&e.key==='1'){e.preventDefault();download('mp4');return;}
if(mod&&e.key==='2'){e.preventDefault();download('mp3');return;}
if(mod&&e.key==='3'){e.preventDefault();download('image');return;}
if(e.key==='/'&&!typing){e.preventDefault();Sidebar.openMobile();$('sbSearch').focus();}
});
$('urlInput').addEventListener('keydown',e=>{if(e.key==='Enter'){e.preventDefault();download('mp4');}});}

/* ============ başlat ============ */
function init(){
VXIcon.hydrate(document);
if(store.get('motion')==='0')VXMotion.enabled=false;
applyTheme(theme);
document.querySelectorAll('[data-quality]').forEach(b=>{
const on=b.dataset.quality===quality;b.classList.toggle('on',on);b.setAttribute('aria-pressed',String(on));
b.addEventListener('click',()=>{quality=b.dataset.quality;store.set('quality',quality);
document.querySelectorAll('[data-quality]').forEach(x=>{const a=x.dataset.quality===quality;
x.classList.toggle('on',a);x.setAttribute('aria-pressed',String(a));});
renderEstimate();
if(lastInfo&&lastUrl&&!lastInfo.has_images){const v=$('pvVideo');
const src='/api/preview?url='+encodeURIComponent(lastUrl)+'&quality='+encodeURIComponent(quality);
v.dataset.src=src;v.src=src;}});});
document.querySelectorAll('[data-lang]').forEach(b=>b.addEventListener('click',()=>setLang(b.dataset.lang)));
setLang(L);
Sidebar.init();
buildTimeline();
$('themeBtn').addEventListener('click',toggleTheme);
$('palBtn').addEventListener('click',openPal);
$('pasteBtn').addEventListener('click',pasteClip);
$('btnMp4').addEventListener('click',()=>download('mp4'));
$('btnMp3').addEventListener('click',()=>download('mp3'));
$('btnImg').addEventListener('click',()=>download('image'));
$('probeBtn').addEventListener('click',runProbe);
$('clearHist').addEventListener('click',clearHistory);
$('acctRefresh').addEventListener('click',()=>requestAccount(true));
$('palInput').addEventListener('input',()=>{palIdx=0;renderPal($('palInput').value);});
$('palWrap').addEventListener('click',e=>{if(e.target===$('palWrap'))closePal();});
$('urlInput').addEventListener('input',debounce(()=>{
const raw=$('urlInput').value.trim();const u=extractUrl(raw)||raw;
if(u&&validUrl(u))fetchInfo(u);else{hidePreview();}
},850));
$('pvVideo').addEventListener('error',()=>{
const v=$('pvVideo');if(!v.getAttribute('src'))return;
v.hidden=true;
if(v.poster){const c=$('pvCover');c.src=v.poster;c.hidden=false;}});
initDrop();initKeys();initAtmos();initSpotlight();
VXMotion.onFps(f=>{$('fpsVal').textContent=(f||VXMotion.FPS)+' FPS';});
addEventListener('scroll',()=>{$('topbar').classList.toggle('tight',scrollY>12);},{passive:true});
renderHistory();loadStats();updateBwChip();
if('serviceWorker' in navigator){navigator.serviceWorker.register('/sw.js').catch(()=>{});}
addEventListener('offline',()=>toast(t('offline'),'warning'));
addEventListener('online',()=>toast(t('online'),'success'));
setTimeout(audit,120);}
if(document.readyState==='loading')document.addEventListener('DOMContentLoaded',init);else init();
</script>
</body>
</html>
"""


# ------------------------------------------------------------------ rotalar
@app.route('/')
def index():
    return render_template_string(HTML_TEMPLATE, csp_nonce=g.csp_nonce)


@app.route('/api/video-info', methods=['POST'])
@limiter.limit("30 per minute")
def video_info():
    payload = request.get_json(silent=True)
    if not isinstance(payload, dict):
        return json_error('Geçersiz istek gövdesi', 'invalid_request', 400)
    url = normalize_tiktok_url(payload.get('url', ''))
    if not url or not is_tiktok_url(url):
        return json_error('Geçersiz TikTok bağlantısı', 'invalid_url', 400)
    try:
        return jsonify(TikTokAPI.get_video_info(url))
    except UserFacingError as exc:
        return json_error(exc.message, exc.code, exc.status)
    except Exception as exc:
        logger.error('Video bilgisi hatası: %s\n%s', exc, traceback.format_exc())
        return json_error('Video bilgileri alınamadı', 'server_error', 500)


@app.route('/api/download', methods=['POST'])
@limiter.limit("30 per minute")
def download():
    payload = request.get_json(silent=True)
    if not isinstance(payload, dict):
        return json_error('Geçersiz istek gövdesi', 'invalid_request', 400)
    url = normalize_tiktok_url(payload.get('url', ''))
    file_type = str(payload.get('type', 'mp4')).lower()
    quality = str(payload.get('quality', 'hd')).lower()
    if not url:
        return json_error('Bağlantı gerekli', 'url_required', 400)
    if not is_tiktok_url(url):
        return json_error('Geçersiz TikTok bağlantısı', 'invalid_url', 400)
    if file_type not in ALLOWED_TYPES:
        return json_error('Geçersiz dosya tipi', 'invalid_type', 400)
    if quality not in ALLOWED_QUALITIES:
        return json_error('Geçersiz kalite seçimi', 'invalid_quality', 400)
    media_type = {'mp4': 'video', 'mp3': 'audio', 'image': 'image'}[file_type]
    file_id = uuid.uuid4().hex
    temp_path = os.path.join(TEMP_FOLDER, file_id + '.bin')
    final_path = temp_path
    started = time.monotonic()
    try:
        upstream, data = fetch_media_with_refresh(url, media_type, quality)
        try:
            if upstream.status_code >= 400:
                raise UserFacingError(f'Medya indirilemedi (HTTP {upstream.status_code})', 'network', 502)
            content_type = (upstream.headers.get('Content-Type') or '').split(';')[0].strip().lower()
            expected = {'video': 'video/', 'audio': 'audio/', 'image': 'image/'}[media_type]
            if (content_type and not content_type.startswith(expected)
                    and content_type not in ('application/octet-stream', 'binary/octet-stream')):
                raise UserFacingError('Beklenen medya türü alınamadı', 'media_not_found', 502)
            try:
                declared = int(upstream.headers.get('Content-Length') or 0)
            except ValueError:
                declared = 0
            if declared > MAX_DOWNLOAD_BYTES:
                raise UserFacingError(f'Dosya çok büyük (maks {format_file_size(MAX_DOWNLOAD_BYTES)})', 'too_large', 413)
            written = 0
            with open(temp_path, 'wb') as fh:
                for chunk in upstream.iter_content(chunk_size=64 * 1024):
                    if not chunk:
                        continue
                    written += len(chunk)
                    if written > MAX_DOWNLOAD_BYTES:
                        raise UserFacingError(f'Dosya çok büyük (maks {format_file_size(MAX_DOWNLOAD_BYTES)})',
                                              'too_large', 413)
                    fh.write(chunk)
            if written == 0:
                raise UserFacingError('Boş medya yanıtı alındı', 'media_not_found', 502)
            source_url = upstream.url or ''
        finally:
            upstream.close()
        if media_type == 'video':
            ext, mime = 'mp4', 'video/mp4'
        elif media_type == 'image':
            ext = {'image/png': 'png', 'image/webp': 'webp', 'image/gif': 'gif'}.get(content_type, 'jpg')
            mime = content_type if content_type.startswith('image/') else 'image/jpeg'
        else:
            is_m4a = content_type == 'audio/mp4' or '.m4a' in urlparse(source_url).path.lower()
            ext, mime = ('m4a', 'audio/mp4') if is_m4a else ('mp3', 'audio/mpeg')
            if FFMPEG_CONVERT and MediaConverter.is_ffmpeg_available():
                mp3_path = os.path.join(TEMP_FOLDER, file_id + '.mp3')
                if MediaConverter.convert_to_mp3(temp_path, mp3_path):
                    _silent_remove(temp_path)
                    final_path = mp3_path
                    ext, mime = 'mp3', 'audio/mpeg'
                    written = os.path.getsize(mp3_path)
                else:
                    _silent_remove(mp3_path)
        elapsed_ms = int((time.monotonic() - started) * 1000)
        author = data.get('author') or {}
        try:
            db = get_db()
            db.execute(
                'INSERT INTO downloads (url, type, quality, video_title, author_name, author_avatar, '
                'duration, file_size, transfer_ms, ip_address, user_agent) VALUES (?,?,?,?,?,?,?,?,?,?,?)',
                (url, file_type, quality, data.get('title', ''), author.get('nickname', ''),
                 author.get('avatar', ''), data.get('duration', 0), written, elapsed_ms,
                 get_client_ip(), request.headers.get('User-Agent', '')[:512]))
            db.execute('INSERT INTO analytics (event_type, event_category, details, ip_address) VALUES (?,?,?,?)',
                       ('download', file_type,
                        json.dumps({'url': url, 'quality': quality, 'file_size': written, 'ms': elapsed_ms}),
                        get_client_ip()))
            db.commit()
        except sqlite3.Error as db_error:
            logger.error('Veritabanı kaydı başarısız: %s', db_error)
        logger.info('İndirme: %s %s (%s, %d ms)', file_type, url[:60], format_file_size(written), elapsed_ms)
        # RAM'e yüklemeden diskten akıt; istemci kopsa bile finally temizler.
        size = os.path.getsize(final_path)
        name = build_download_name(data, file_id, ext)
        ascii_name = name.encode('ascii', 'ignore').decode('ascii') or f'tiktok_{file_id[:8]}.{ext}'
        disposition = f"attachment; filename=\"{ascii_name}\"; filename*=UTF-8''{quote(name)}"
        cleanup_paths = {temp_path, final_path}

        def generate():
            try:
                with open(final_path, 'rb') as fh:
                    while True:
                        chunk = fh.read(64 * 1024)
                        if not chunk:
                            break
                        yield chunk
            finally:
                for path in cleanup_paths:
                    _silent_remove(path)

        return Response(generate(), mimetype=mime, headers={
            'Content-Disposition': disposition,
            'Content-Length': str(size),
            'Cache-Control': 'no-store',
            'Accept-Ranges': 'none',
            'X-Transfer-Ms': str(elapsed_ms)})
    except UserFacingError as exc:
        _silent_remove(temp_path)
        _silent_remove(final_path)
        logger.warning('İndirme hatası [%s]: %s', exc.code, exc.message)
        return json_error(exc.message, exc.code, exc.status)
    except Exception as exc:
        _silent_remove(temp_path)
        _silent_remove(final_path)
        logger.error('Beklenmeyen indirme hatası: %s\n%s', exc, traceback.format_exc())
        return json_error('Sunucu hatası, lütfen tekrar deneyin', 'server_error', 500)


@app.route('/api/preview')
@limiter.limit("120 per hour")
def preview():
    url = normalize_tiktok_url(request.args.get('url', ''))
    quality = str(request.args.get('quality', 'hd')).lower()
    if not url or not is_tiktok_url(url):
        return json_error('Geçersiz TikTok bağlantısı', 'invalid_url', 400)
    if quality not in ALLOWED_QUALITIES:
        return json_error('Geçersiz kalite seçimi', 'invalid_quality', 400)
    extra = {}
    rng = request.headers.get('Range')
    if rng:
        if not RANGE_RE.match(rng.strip()):
            return json_error('Geçersiz Range başlığı', 'invalid_request', 400)
        extra['Range'] = rng.strip()
    upstream = None
    try:
        upstream, _ = fetch_media_with_refresh(url, 'video', quality, extra_headers=extra)
        if upstream.status_code not in (200, 206):
            status = upstream.status_code
            upstream.close()
            raise UserFacingError(f'Önizleme alınamadı (HTTP {status})', 'media_not_found', 502)
        ctype = (upstream.headers.get('Content-Type') or 'video/mp4').split(';')[0].strip().lower()
        if not ctype.startswith('video/') and ctype not in ('application/octet-stream', 'binary/octet-stream'):
            upstream.close()
            raise UserFacingError('Video önizlemesi yok', 'media_not_found', 404)
        try:
            declared = int(upstream.headers.get('Content-Length') or 0)
        except ValueError:
            declared = 0
        if upstream.status_code == 200 and declared > MAX_DOWNLOAD_BYTES:
            upstream.close()
            raise UserFacingError('Önizleme dosyası çok büyük', 'too_large', 413)

        def generate():
            sent = 0
            try:
                for chunk in upstream.iter_content(chunk_size=64 * 1024):
                    if not chunk:
                        continue
                    sent += len(chunk)
                    if sent > MAX_DOWNLOAD_BYTES:
                        break
                    yield chunk
            finally:
                upstream.close()

        headers = {'Content-Type': ctype if ctype.startswith('video/') else 'video/mp4',
                   'Accept-Ranges': 'bytes', 'Cache-Control': 'no-store'}
        for h in ('Content-Length', 'Content-Range'):
            v = upstream.headers.get(h)
            if v:
                headers[h] = v
        return Response(generate(), status=upstream.status_code, headers=headers)
    except UserFacingError as exc:
        if upstream is not None:
            upstream.close()
        return json_error(exc.message, exc.code, exc.status)
    except Exception as exc:
        if upstream is not None:
            upstream.close()
        logger.error('Önizleme hatası: %s', exc)
        return json_error('Önizleme alınamadı', 'server_error', 500)


@app.route('/api/account-info', methods=['POST'])
@limiter.limit("30 per minute")
def account_info():
    """Açık (public) hesap dosyası: profil + gönderiler + türetilmiş metrikler."""
    payload = request.get_json(silent=True)
    if not isinstance(payload, dict):
        return json_error('Geçersiz istek gövdesi', 'invalid_request', 400)
    uid = str(payload.get('unique_id', '')).strip().lstrip('@')
    url = normalize_tiktok_url(payload.get('url', ''))
    refresh = bool(payload.get('refresh'))
    try:
        data = None
        if not uid:
            if not url or not is_tiktok_url(url):
                return json_error('URL veya kullanıcı adı gerekli', 'invalid_request', 400)
            data = TikTokAPI.get_data(url, 'hd')
            uid = ((data.get('author') or {}).get('unique_id') or '').strip()
            if not uid:
                return json_error('Hesap adı çözümlenemedi', 'account_not_found', 404)
        if not UNIQUE_ID_RE.match(uid):
            return json_error('Geçersiz kullanıcı adı', 'invalid_request', 400)
        profile = None
        profile_error = None
        try:
            profile = TikTokAPI.get_user_info(uid, refresh)
        except UserFacingError as exc:
            profile_error = exc
            logger.warning('Hesap detayı alınamadı (%s), kısmi veri', exc.code)
        if profile is None and url and is_tiktok_url(url):
            try:
                if data is None:
                    data = TikTokAPI.get_data(url, 'hd')
                a = data.get('author') or {}
                if a.get('unique_id'):
                    profile = {
                        'unique_id': a['unique_id'], 'nickname': a.get('nickname') or a['unique_id'],
                        'avatar': a.get('avatar') or '', 'signature': '', 'verified': False,
                        'private_account': False, 'region': '', 'create_time': 0,
                        'user_id': str(a.get('id') or ''), 'sec_uid': '', 'bio_link': '',
                        'bio_link_risk': None, 'followers': None, 'following': None,
                        'hearts': None, 'videos': None, 'digg_count': None, 'partial': True}
            except UserFacingError:
                profile = None
        if profile is None:
            if profile_error is not None:
                return json_error(profile_error.message, profile_error.code, profile_error.status)
            return json_error('Hesap verisi alınamadı', 'account_not_found', 404)
        posts, posts_error = [], None
        if not profile.get('private_account') and not profile.get('partial'):
            try:
                posts = TikTokAPI.get_user_posts(uid, 12, refresh)
            except UserFacingError as exc:
                posts_error = exc.code
                logger.info('Gönderi listesi alınamadı (%s)', exc.code)
        return jsonify({
            'profile': profile, 'posts': posts, 'posts_error': posts_error,
            'metrics': compute_account_metrics(profile, posts),
            'source': 'tikwm-public', 'fetched_at': datetime.now().isoformat()})
    except UserFacingError as exc:
        return json_error(exc.message, exc.code, exc.status)
    except Exception as exc:
        logger.error('Hesap dosyası hatası: %s\n%s', exc, traceback.format_exc())
        return json_error('Hesap verileri alınamadı', 'server_error', 500)


@app.route('/api/speedprobe')
@limiter.limit("12 per hour")
def speedprobe():
    return Response(PROBE_PAYLOAD, mimetype='application/octet-stream',
                    headers={'Cache-Control': 'no-store',
                             'Content-Length': str(len(PROBE_PAYLOAD)),
                             'X-Probe-Bytes': str(len(PROBE_PAYLOAD))})


@app.route('/api/stats')
@limiter.limit("60 per hour")
def stats():
    try:
        db = get_db()
        total = db.execute('SELECT COUNT(*) c FROM downloads').fetchone()['c']
        today = db.execute('SELECT COUNT(*) c FROM downloads WHERE date(created_at)=date(?)',
                           (datetime.now().strftime('%Y-%m-%d'),)).fetchone()['c']
        popular = db.execute('SELECT type, COUNT(*) c FROM downloads GROUP BY type ORDER BY c DESC LIMIT 1').fetchone()
        avg = db.execute('SELECT AVG(transfer_ms) a FROM downloads WHERE transfer_ms > 0').fetchone()['a']
        return jsonify({'total': total, 'today': today,
                        'popularType': popular['type'] if popular else 'mp4',
                        'avgMs': int(avg) if avg else 0})
    except sqlite3.Error as exc:
        logger.error('İstatistik hatası: %s', exc)
        return jsonify({'total': 0, 'today': 0, 'popularType': 'mp4', 'avgMs': 0})


@app.route('/healthz')
def healthz():
    return jsonify({'status': 'ok', 'time': datetime.now().isoformat()})


SW_JS = r"""
const CACHE='vorax-mono-v6.3-crimson';
const OFF='<!doctype html><meta charset="utf-8"><title>VORAX</title><body style="font-family:sans-serif;background:#000000;color:#F5F5F5;display:flex;align-items:center;justify-content:center;height:100vh;margin:0"><div style="text-align:center"><h1>VORAX MONO</h1><p>Baglantinizi kontrol edip sayfayi yenileyin.</p></div></body>';
self.addEventListener('install',()=>self.skipWaiting());
self.addEventListener('activate',e=>{e.waitUntil((async()=>{
const keys=await caches.keys();
await Promise.all(keys.filter(k=>k!==CACHE).map(k=>caches.delete(k)));
await self.clients.claim();})());});
self.addEventListener('fetch',e=>{
const req=e.request;
if(req.method!=='GET')return;
const url=new URL(req.url);
if(url.pathname.startsWith('/api/')){
if(url.pathname==='/api/stats'){
e.respondWith((async()=>{try{const f=await fetch(req);
if(f.ok){const c=await caches.open(CACHE);c.put(req,f.clone());}return f;}
catch(err){const c=await caches.match(req);
return c||new Response(JSON.stringify({total:0,today:0,popularType:'mp4',avgMs:0}),{headers:{'Content-Type':'application/json'}});}})());}
return;}
if(req.mode==='navigate'){
e.respondWith((async()=>{try{const f=await fetch(req);
if(f.ok){const c=await caches.open(CACHE);c.put(req,f.clone());}return f;}
catch(err){const c=await caches.match(req);
return c||new Response(OFF,{headers:{'Content-Type':'text/html; charset=utf-8'}});}})());
return;}
if(url.origin!==self.location.origin)return;
e.respondWith((async()=>{const c=await caches.match(req);
const n=fetch(req).then(async f=>{if(f&&f.ok){const cc=await caches.open(CACHE);cc.put(req,f.clone());}return f;}).catch(()=>null);
return c||(await n)||new Response('',{status:504});})());});
"""


@app.route('/sw.js')
@app.route('/static/sw.js')
def service_worker():
    return app.response_class(SW_JS, mimetype='application/javascript',
                              headers={'Cache-Control': 'public, max-age=0', 'Service-Worker-Allowed': '/'})


@app.route('/static/manifest.json')
def manifest():
    return jsonify({
        "id": "/", "name": "VORAX MONO", "short_name": "VORAX",
        "description": "AMOLED Black + Crimson TikTok indirme ve açık hesap konsolu",
        "start_url": "/", "scope": "/", "display": "standalone", "orientation": "any",
        "background_color": "#000000", "theme_color": "#000000",
        "categories": ["utilities", "productivity"], "lang": "tr",
        "icons": [{"src": "/favicon.ico", "sizes": "any", "type": "image/svg+xml", "purpose": "any maskable"}]})


@app.route('/favicon.ico')
def favicon():
    svg = ('<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 32 32">'
           '<rect width="32" height="32" rx="7" fill="#000000"/>'
           '<path d="M16 4 26 9.5v13L16 28 6 22.5v-13Z" fill="none" stroke="#B5122A" stroke-width="1.8" stroke-linejoin="round"/>'
           '<path d="m11.5 12 4.5 9 4.5-9" fill="none" stroke="#B5122A" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"/></svg>')
    return app.response_class(svg, mimetype='image/svg+xml',
                              headers={'Cache-Control': 'public, max-age=86400'})


NOT_FOUND_TEMPLATE = r"""<!DOCTYPE html><html lang="tr"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1"><title>404 — VORAX MONO</title>
<style nonce="{{ csp_nonce }}">
body{font-family:-apple-system,BlinkMacSystemFont,'Segoe UI',sans-serif;background:#000000;color:#F5F5F5;
display:flex;align-items:center;justify-content:center;min-height:100vh;margin:0}
.b{text-align:center}h1{font-size:58px;margin:0 0 6px;letter-spacing:-2px}
p{color:rgba(245,245,245,.6);margin:0 0 22px;font-size:14px}
a{color:#050505;background:linear-gradient(180deg,#FFFFFF,#D8D8D8 48%,#9C9C9C 52%,#C9C9C9);
padding:11px 26px;border-radius:12px;text-decoration:none;font-weight:600;font-size:13px;
box-shadow:inset 0 1px 0 rgba(255,255,255,.6),0 10px 24px rgba(0,0,0,.5)}
</style></head><body><div class="b"><h1>404</h1><p>Sayfa bulunamadı.</p><a href="/">Ana sayfa</a></div></body></html>"""


@app.errorhandler(CSRFError)
def handle_csrf_error(exc):
    logger.warning('CSRF hatası: %s', exc.description)
    return json_error('Oturum doğrulaması başarısız, sayfayı yenileyin', 'csrf', 400)


@app.errorhandler(404)
def not_found(exc):
    if request.path.startswith('/api/'):
        return json_error('Endpoint bulunamadı', 'not_found', 404)
    return render_template_string(NOT_FOUND_TEMPLATE, csp_nonce=getattr(g, 'csp_nonce', '')), 404


@app.errorhandler(413)
def request_too_large(exc):
    return json_error('İstek gövdesi çok büyük', 'too_large', 413)


@app.errorhandler(429)
def ratelimit_error(exc):
    return json_error('Çok fazla istek, lütfen biraz bekleyin', 'rate_limited', 429)


@app.errorhandler(500)
def internal_error(exc):
    logger.error('500 hatası: %s', exc)
    return json_error('Sunucu hatası, lütfen tekrar deneyin', 'server_error', 500)


# ------------------------------------------------------------------ bakım / kapanış
_maintenance_lock = threading.Lock()
_maintenance_started = False


def start_maintenance():
    global _maintenance_started
    with _maintenance_lock:
        if _maintenance_started:
            return
        _maintenance_started = True

        def loop():
            while True:
                time.sleep(3600)
                clean_cache()
                cleanup_temp()
                purge_old_records()

        threading.Thread(target=loop, name='maintenance', daemon=True).start()


init_db()
clean_cache()
cleanup_temp()
purge_old_records()
start_maintenance()


def graceful_cleanup():
    logger.info('Kapanış temizliği...')
    clean_cache()
    cleanup_temp(max_age_hours=1)


def _sigterm_handler(sig, frame):
    raise KeyboardInterrupt


def start_key_listener():
    if sys.stdin is None:
        return
    try:
        if not sys.stdin.isatty():
            return
    except (ValueError, OSError):
        return

    def trigger():
        print("\n[q] Kapatılıyor...")
        graceful_cleanup()
        logging.shutdown()
        os._exit(0)

    if os.name == 'nt':
        def loop():
            import msvcrt
            while True:
                try:
                    if msvcrt.kbhit():
                        if msvcrt.getwch().lower() == 'q':
                            trigger()
                    time.sleep(0.15)
                except Exception:
                    return
    else:
        def loop():
            import termios
            import tty
            import select
            try:
                fd = sys.stdin.fileno()
                old = termios.tcgetattr(fd)
            except (termios.error, ValueError, OSError):
                return
            try:
                tty.setcbreak(fd)
                while True:
                    r, _, _ = select.select([sys.stdin], [], [], 0.3)
                    if r and sys.stdin.read(1).lower() == 'q':
                        trigger()
            except Exception:
                pass
            finally:
                try:
                    termios.tcsetattr(fd, termios.TCSADRAIN, old)
                except Exception:
                    pass

    threading.Thread(target=loop, name='key-listener', daemon=True).start()


def parse_args():
    p = argparse.ArgumentParser(description='VORAX MONO v6.3')
    p.add_argument('--host', default=os.environ.get('HOST', '0.0.0.0'))
    p.add_argument('--port', type=int, default=int(os.environ.get('PORT', '5000')))
    return p.parse_args()


if __name__ == '__main__':
    args = parse_args()
    signal.signal(signal.SIGTERM, _sigterm_handler)
    start_key_listener()
    print("=" * 64)
    print("  VORAX MONO v6.3 — AMOLED Black + Crimson / Performance")
    print(f"  Veri    : {BASE_DIR}")
    print(f"  Yerel   : http://localhost:{args.port}")
    if args.host == '0.0.0.0':
        print(f"  Ag      : http://0.0.0.0:{args.port}")
    print("-" * 64)
    print("  [+] Tek tema: AMOLED siyah + Crimson vurgu; sade ve dusuk GPU yuklu arayuz")
    print("  [+] Acik hesap dosyasi: profil + gonderiler + metrikler + ham JSON")
    print("  [+] Canli hiz olcumu, kalan sure geri sayimi, hiz grafigi")
    print("  [+] Bant genisligi testi + indirme suresi tahmini")
    print("  [+] VoraxSpatialSidebar / VoraxSpatialAccordion")
    print("  [+] Mobil + masaustu, CSRF/CSP/SSRF, akis indirme + 20 FPS sinirli animasyon; dekoratif animasyonlar kapali")
    print("-" * 64)
    print("  Kisayol: Ctrl+V | Ctrl+1/2/3 | Ctrl+K | Ctrl+B | / | Esc")
    print("  Durdur : Ctrl+C veya 'q'")
    print("=" * 64)
    print("  [OK] FFmpeg aktif" if MediaConverter.is_ffmpeg_available() else "  [!] FFmpeg yok — ses dogal formatta")
    print("  Prod: waitress-serve --host=0.0.0.0 --port=5000 VORAX_MONO_v6_2:app")
    print("=" * 64)
    try:
        if waitress_serve is not None:
            print("  Sunucu: Waitress / cok is parcacikli WSGI")
            waitress_serve(app, host=args.host, port=args.port, threads=6,
                           connection_limit=48, channel_timeout=45)
        else:
            print("  Sunucu: Flask gelistirme sunucusu (Waitress kurulu degil)")
            app.run(host=args.host, port=args.port, debug=False,
                    use_reloader=False, threaded=True)
    except KeyboardInterrupt:
        pass
    finally:
        print("\nKapatildi.")
        graceful_cleanup()