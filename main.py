"""Run Rezko as a standalone Bothost app."""

import os
import threading
from http.server import ThreadingHTTPServer

# Bothost mounts persistent storage here.
os.environ.setdefault("REZKO_DATA", os.environ.get("DATA_DIR", "/app/data"))

"""Private Rezko catalog, release signing and order delivery API."""

import ast
import base64
import hashlib
import hmac
import io
import json
import os
import re
import secrets
import sqlite3
import time
import zipfile
from contextlib import contextmanager
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

from cryptography.hazmat.primitives import serialization
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey

MAX_PACKAGE = 12 * 1024 * 1024
MAX_COVER = 2 * 1024 * 1024
DATA = Path(os.environ.get("REZKO_DATA", "data"))
TOKEN = re.compile(r"[A-Za-z0-9_-]{20,128}")
SLUG = re.compile(r"[a-z][a-z0-9_-]{0,39}")
VERSION = re.compile(r"[0-9][A-Za-z0-9.+_-]{0,31}")
LEASE_SECONDS = 120


class Problem(Exception):
    def __init__(self, status, message):
        super().__init__(message)
        self.status = status


@contextmanager
def database():
    connection = sqlite3.connect(DATA / "rezko.sqlite3", timeout=15, isolation_level=None)
    connection.row_factory = sqlite3.Row
    try:
        connection.execute("PRAGMA foreign_keys=ON")
        connection.execute("BEGIN IMMEDIATE")
        yield connection
        connection.commit()
    except Exception:
        connection.rollback()
        raise
    finally:
        connection.close()


def setup():
    DATA.mkdir(mode=0o700, parents=True, exist_ok=True)
    with database() as db:
        db.execute("""CREATE TABLE IF NOT EXISTS signing (id INTEGER PRIMARY KEY, seed BLOB NOT NULL)""")
        db.execute("""CREATE TABLE IF NOT EXISTS plugins (
            slug TEXT PRIMARY KEY, name TEXT NOT NULL, latest TEXT NOT NULL,
            node TEXT NOT NULL, title TEXT NOT NULL, UNIQUE(node, title))""")
        if "active" not in {row["name"] for row in db.execute("PRAGMA table_info(plugins)")}:
            db.execute("ALTER TABLE plugins ADD COLUMN active INTEGER NOT NULL DEFAULT 1")
        if "offer_id" not in {row["name"] for row in db.execute("PRAGMA table_info(plugins)")}:
            db.execute("ALTER TABLE plugins ADD COLUMN offer_id TEXT")
        db.execute("""CREATE UNIQUE INDEX IF NOT EXISTS unique_active_offer ON plugins(offer_id)
                      WHERE offer_id IS NOT NULL AND active=1""")
        db.execute("""CREATE TABLE IF NOT EXISTS covers (
            slug TEXT PRIMARY KEY REFERENCES plugins(slug), photo BLOB NOT NULL)""")
        db.execute("""CREATE TABLE IF NOT EXISTS releases (
            slug TEXT REFERENCES plugins(slug), version TEXT, package BLOB NOT NULL,
            signature TEXT NOT NULL, PRIMARY KEY(slug,version))""")
        db.execute("""CREATE TABLE IF NOT EXISTS orders (
            id TEXT PRIMARY KEY, slug TEXT REFERENCES plugins(slug), key TEXT UNIQUE NOT NULL,
            chat TEXT NOT NULL, installation TEXT, revoked INTEGER DEFAULT 0,
            delivered INTEGER DEFAULT 0, lease TEXT, expires INTEGER DEFAULT 0,
            attempted INTEGER DEFAULT 0)""")
        if "retry_priority" not in {row["name"] for row in db.execute("PRAGMA table_info(orders)")}:
            db.execute("ALTER TABLE orders ADD COLUMN retry_priority INTEGER NOT NULL DEFAULT 0")
        db.execute("""CREATE TABLE IF NOT EXISTS manual_keys (
            slug TEXT PRIMARY KEY REFERENCES plugins(slug),
            order_id TEXT NOT NULL UNIQUE REFERENCES orders(id))""")
        migrate_releases(db)
        db.execute("INSERT OR IGNORE INTO signing VALUES (1, ?)", (os.urandom(32),))


# V2 records are deliberately separate from the legacy "latest" pointer.
KNOWN_UUIDS = {
    "autosmm": "0991d193-9aac-4aac-8c5e-64ecb55c6ecf",
    "autorentsteam": "14541d0c-eb93-4409-a562-771b9c84b0a8",
}
from uuid import UUID as PluginUUID
from packaging.version import Version, InvalidVersion
from packaging.specifiers import SpecifierSet, InvalidSpecifier


def migrate_releases(db):
    db.execute("""CREATE TABLE IF NOT EXISTS release_catalog(
        id INTEGER PRIMARY KEY AUTOINCREMENT, slug TEXT NOT NULL REFERENCES plugins(slug),
        version TEXT NOT NULL, channel TEXT NOT NULL, manifest TEXT NOT NULL,
        signature TEXT NOT NULL, package BLOB NOT NULL, UNIQUE(slug,version))""")
    db.execute("""CREATE TABLE IF NOT EXISTS buyer_channels(
        installation TEXT NOT NULL, recipient INTEGER NOT NULL, beta INTEGER NOT NULL,
        PRIMARY KEY(installation,recipient))""")
    cols = {r["name"] for r in db.execute("PRAGMA table_info(orders)")}
    for name in ("recipient", "activated_at"):
        if name not in cols:
            db.execute("ALTER TABLE orders ADD COLUMN " + name + " INTEGER")
    db.execute("CREATE INDEX IF NOT EXISTS licenses_by_install ON orders(installation,recipient,slug)")


def recipient_id(body):
    chat = body.get("recipient")
    if type(chat) is not int or not 0 < chat < 2**53:
        raise Problem(400, "Нужен личный чат владельца.")
    return chat


def build_identity(package):
    entry = validate_package(package)
    with zipfile.ZipFile(io.BytesIO(package)) as archive:
        if archive.testzip() is not None:
            raise Problem(400, "Нарушена целостность ZIP.")
        for path in archive.namelist():
            if path.endswith(".py"):
                try:
                    compile(archive.read(path), path, "exec")
                except (ValueError, SyntaxError) as error:
                    raise Problem(400, "Ошибка синтаксиса Python в сборке.") from error
        tree = ast.parse(archive.read(entry))
    values = {}
    for node in tree.body:
        targets = node.targets if isinstance(node, ast.Assign) else [node.target] if isinstance(node, ast.AnnAssign) else []
        for target in targets:
            if isinstance(target, ast.Name) and target.id in {"UUID", "VERSION"}:
                if target.id in values or not isinstance(node.value, ast.Constant) or not isinstance(node.value.value, str):
                    raise Problem(400, "UUID и VERSION должны быть однозначными строковыми константами.")
                values[target.id] = node.value.value
    try:
        if str(PluginUUID(values["UUID"])) != values["UUID"]:
            raise ValueError
        return values["UUID"], values["VERSION"]
    except (ValueError, KeyError):
        raise Problem(400, "В сборке нужны корректные UUID и VERSION.") from None


def canonical(manifest):
    return json.dumps(manifest, sort_keys=True, separators=(",", ":"), ensure_ascii=True)


def publish_release(body):
    slug = require_text(body, "slug", 40)
    version = require_text(body, "version", 32)
    channel = require_text(body, "channel", 8)
    if not SLUG.fullmatch(slug) or not VERSION.fullmatch(version) or channel not in {"stable", "test"}:
        raise Problem(400, "Проверьте код, версию и канал релиза.")
    meta = {k: require_text(body, k, n) for k,n in
            (("changes", 900), ("cardinal", 96), ("loader", 96), ("rollback", 32))}
    try:
        parsed = Version(version)
        if channel == "stable" and (parsed.is_prerelease or parsed.is_devrelease):
            raise Problem(400, "Предварительной версии нужен тестовый канал.")
        for name in ("cardinal", "loader"):
            SpecifierSet(meta[name])
        if meta["rollback"] not in ("unknown", "irreversible"):
            if Version(meta["rollback"]) >= parsed:
                raise Problem(400, "Для отката укажите более раннюю версию.")
    except (InvalidVersion, InvalidSpecifier):
        raise Problem(400, "Проверьте диапазоны совместимости и номера версий.") from None
    try:
        package = base64.b64decode(require_text(body, "package", MAX_PACKAGE*2), validate=True)
    except ValueError:
        raise Problem(400, "Повреждён файл сборки.") from None
    if len(package) > MAX_PACKAGE:
        raise Problem(413, "Сборка больше 12 МБ.")
    try:
        uid, code_version = build_identity(package)
    except (RuntimeError, ValueError, OSError, zipfile.BadZipFile, EOFError):
        raise Problem(400, "Повреждён ZIP или исходный код.") from None
    if code_version != version:
        raise Problem(400, "VERSION сборки отличается от версии релиза.")
    manifest = dict(meta, slug=slug, version=version, channel=channel, uuid=uid,
                    sha256=hashlib.sha256(package).hexdigest())
    encoded = canonical(manifest)
    with database() as db:
        product = db.execute("SELECT latest FROM plugins WHERE slug=? AND active=1", (slug,)).fetchone()
        if not product:
            raise Problem(404, "Выберите существующий активный товар.")
        existing = db.execute("SELECT id,manifest FROM release_catalog WHERE slug=? AND version=?", (slug,version)).fetchone()
        if existing:
            if existing["manifest"] != encoded:
                raise Problem(409, "Версия уже занята другой сборкой или карточкой.")
            return {"id":existing["id"]}
        expected = KNOWN_UUIDS.get(slug)
        older = db.execute("SELECT manifest FROM release_catalog WHERE slug=? LIMIT 1", (slug,)).fetchone()
        if older:
            expected = json.loads(older[0])["uuid"]
        if not expected:
            legacy = db.execute("SELECT package FROM releases WHERE slug=? AND version=?", (slug,product["latest"])).fetchone()
            if not legacy:
                raise Problem(409, "У товара нет исходной сборки для сверки UUID.")
            expected, _ = build_identity(legacy[0])
        if uid != expected:
            raise Problem(400, "UUID сборки не соответствует выбранному товару.")
        original = db.execute("SELECT package FROM releases WHERE slug=? AND version=?", (slug,version)).fetchone()
        if original and hashlib.sha256(original[0]).hexdigest() != manifest["sha256"]:
            raise Problem(409, "Для изменённой сборки нужен новый номер версии.")
        if body.get("newer_only") and parsed <= Version(product["latest"]):
            raise Problem(409, "Номер обновления должен быть выше текущей версии товара.")
        for r in db.execute("SELECT version,channel FROM release_catalog WHERE slug=?", (slug,)):
            if Version(r[0]) == parsed:
                raise Problem(409, "Эквивалентный номер версии уже опубликован.")
            if body.get("newer_only") and r[1] == "stable" and Version(r[0]) > parsed:
                raise Problem(409, "В стабильном канале уже есть более новая версия.")
        sig = signer(db).sign(b"rezko-v2\n" + encoded.encode("ascii"))
        cur = db.execute("INSERT INTO release_catalog(slug,version,channel,manifest,signature,package) VALUES(?,?,?,?,?,?)",
                         (slug,version,channel,encoded,base64.b64encode(sig).decode(),package))
        return {"id": cur.lastrowid}


def licensed_catalog(db, installation, body, route):
    chat = recipient_id(body)
    if route == "bind-legacy":
        sql = "UPDATE orders SET recipient=? WHERE installation=? AND recipient IS NULL AND revoked=0"
        args = [chat, installation]
        if "order" in body:
            sql += " AND id=?"
            args.append(require_text(body, "order", 40))
        db.execute(sql, args)
        return {}
    if route == "channel":
        if type(body.get("test")) is not bool:
            raise Problem(400, "Выберите канал.")
        db.execute("""INSERT INTO buyer_channels VALUES(?,?,?) ON CONFLICT(installation,recipient)
                      DO UPDATE SET beta=excluded.beta""", (installation, chat, body["test"]))
    pref = db.execute("SELECT beta FROM buyer_channels WHERE installation=? AND recipient=?", (installation,chat)).fetchone()
    beta = bool(pref and pref[0])
    if route == "build":
        if type(body.get("id")) is not int or not 0 < body["id"] < 2**63:
            raise Problem(400,"Некорректный ID релиза.")
        row = db.execute("""SELECT r.manifest,r.signature,r.package FROM release_catalog r JOIN plugins p USING(slug)
             WHERE r.id=? AND p.active=1 AND (r.channel='stable' OR ?)
             AND EXISTS (SELECT 1 FROM orders o WHERE o.slug=r.slug AND o.installation=?
                         AND o.recipient=? AND o.revoked=0)""", (body.get("id"),beta,installation,chat)).fetchone()
        if not row:
            raise Problem(403, "Релиз недоступен. Проверьте лицензию и канал.")
        return dict(manifest=json.loads(row[0]), signature=row[1], package=base64.b64encode(row[2]).decode())
    items = []
    for row in db.execute("""SELECT p.slug,p.name,p.active,MIN(o.activated_at) AS activated_at FROM orders o
              JOIN plugins p USING(slug) WHERE o.installation=? AND o.recipient=? AND o.revoked=0
              GROUP BY p.slug ORDER BY p.name""", (installation,chat)):
        item = dict(row)
        releases = db.execute("""SELECT id,manifest FROM release_catalog WHERE slug=?
                     AND (channel='stable' OR ?)""", (row["slug"],beta)) if row["active"] else []
        item["releases"] = sorted([dict(json.loads(r[1]), id=r[0]) for r in releases],
                                  key=lambda r: Version(r["version"]), reverse=True)
        items.append(item)
    return {"test":beta,"plugins":items}


def signer(db):
    seed = db.execute("SELECT seed FROM signing WHERE id=1").fetchone()[0]
    return Ed25519PrivateKey.from_private_bytes(seed)


def require_text(obj, name, maximum):
    value = obj.get(name)
    if not isinstance(value, str) or not value.strip() or len(value) > maximum:
        raise Problem(400, f"Неверное поле {name}.")
    return value.strip()


def payload_signature(slug, version, package):
    return f"rezko-v1\n{slug}\n{version}\n{hashlib.sha256(package).hexdigest()}".encode("ascii")


def validate_package(package):
    try:
        with zipfile.ZipFile(io.BytesIO(package)) as archive:
            members = archive.infolist()
            if not members or len(members) > 160 or sum(m.file_size for m in members) > 24 * 1024 * 1024:
                raise ValueError
            names = set()
            path_types = {}
            entrypoints = []
            for member in members:
                name = member.filename.rstrip("/")
                components = name.split("/")
                if (not name or name.casefold() in names or (member.external_attr >> 16) & 0o170000 == 0o120000
                        or any(not re.fullmatch(r"[A-Za-z0-9_][A-Za-z0-9_.-]*", part)
                               or part.endswith(".") or re.fullmatch(
                                   r"(CON|PRN|AUX|NUL|COM[1-9]|LPT[1-9])(?:\..*)?", part, re.I)
                               for part in components)):
                    raise ValueError
                for depth in range(1,len(components)+1):
                    prefix = "/".join(components[:depth])
                    kind = "directory" if depth < len(components) or member.is_dir() else "file"
                    key = prefix.casefold()
                    if key in path_types and path_types[key] != (prefix,kind):
                        raise ValueError
                    path_types[key] = (prefix,kind)
                names.add(name.casefold())
                if not member.is_dir() and len(components) == 1 and name.endswith(".py"):
                    entrypoints.append(name)
            if len(entrypoints) != 1:
                raise ValueError
            ast.parse(archive.read(entrypoints[0]).decode("utf-8-sig"))
            return entrypoints[0]
    except (ValueError, SyntaxError, RuntimeError, zipfile.BadZipFile, NotImplementedError, OSError) as error:
        raise Problem(400, "Нужен безопасный ZIP с одним входным .py в корне и файлами в подпапках.") from error


def read_cover(value):
    try:
        if not isinstance(value, str) or len(value) > (MAX_COVER + 2) // 3 * 4:
            raise ValueError
        data = base64.b64decode(value, validate=True)
        if len(data) > MAX_COVER or not (data.startswith(b"\xff\xd8\xff") or data.startswith(b"\x89PNG\r\n\x1a\n")):
            raise ValueError
    except ValueError:
        raise Problem(400, "Обложка должна быть фото JPG или PNG до 2 МБ.") from None
    return data


def cover_for(db, slug):
    row = db.execute("SELECT photo FROM covers WHERE slug=?", (slug,)).fetchone()
    return base64.b64encode(row["photo"]).decode("ascii") if row else None


def write_cover(db, slug, cover):
    db.execute("""INSERT INTO covers VALUES (?,?) ON CONFLICT(slug) DO UPDATE SET photo=excluded.photo""",
               (slug, cover))


def normalize_offer(value):
    match = re.fullmatch(r"(?:https://(?:www\.)?funpay\.com/lots/offer/?\?id=)?([0-9]{1,15})", value.strip())
    if not match or int(match[1]) <= 0:
        raise Problem(400, "Введите ID лота или ссылку https://funpay.com/lots/offer?id=123.")
    return str(int(match[1]))


def publish(body):
    slug = require_text(body, "slug", 40)
    version = require_text(body, "version", 32)
    name = require_text(body, "name", 80)
    offer_id = normalize_offer(require_text(body, "offer_id", 160)) if body.get("offer_id") else None
    node = "offer" if offer_id else require_text(body, "node", 20)
    title = offer_id if offer_id else require_text(body, "title", 500)
    if not SLUG.fullmatch(slug) or not VERSION.fullmatch(version) or (
            not offer_id and not re.fullmatch(r"(lot|chip)-[0-9]+", node)):
        raise Problem(400, "Проверьте код плагина, версию и категорию лота.")
    try:
        package = base64.b64decode(require_text(body, "package", MAX_PACKAGE * 2), validate=True)
    except ValueError as error:
        raise Problem(400, "Не удалось прочитать файл.") from error
    if len(package) > MAX_PACKAGE:
        raise Problem(413, "Архив больше 12 МБ.")
    validate_package(package)
    cover = read_cover(body["cover"]) if "cover" in body else None
    with database() as db:
        if body.get("new_product") and db.execute("SELECT 1 FROM plugins WHERE slug=? AND active=1",(slug,)).fetchone():
            raise Problem(409, "Для существующего товара выберите «Опубликовать релиз» в карточке.")
        signature = base64.b64encode(signer(db).sign(payload_signature(slug, version, package))).decode()
        try:
            db.execute("""INSERT INTO plugins(slug,name,latest,node,title,offer_id) VALUES (?, ?, ?, ?, ?, ?)
                ON CONFLICT(slug) DO UPDATE SET name=excluded.name, latest=excluded.latest,
                node=excluded.node, title=excluded.title, active=1,
                offer_id=COALESCE(excluded.offer_id,plugins.offer_id)""", (slug, name, version, node, title, offer_id))
            db.execute("INSERT INTO releases VALUES (?, ?, ?, ?)", (slug, version, package, signature))
            if cover is not None:
                write_cover(db, slug, cover)
        except sqlite3.IntegrityError as error:
            raise Problem(409, "Версия уже опубликована или этот лот привязан к другому плагину.") from error
    return {"slug": slug, "version": version}


def license_info(db, key):
    row = db.execute("""SELECT o.*, p.name, p.latest, p.active FROM orders o
                        JOIN plugins p USING(slug) WHERE o.key=?""", (key,)).fetchone()
    if not row or row["revoked"]:
        raise Problem(404, "Ключ недоступен.")
    if not row["active"]:
        raise Problem(410, "Плагин удалён с сервера.")
    return row


def next_manual_key(db, slug):
    order = "manual_" + secrets.token_hex(12)
    key = "RZ-" + secrets.token_urlsafe(24)
    db.execute("INSERT INTO orders(id,slug,key,chat,delivered) VALUES(?,?,?,?,1)",
               (order, slug, key, ""))
    db.execute("""INSERT INTO manual_keys VALUES (?,?)
                  ON CONFLICT(slug) DO UPDATE SET order_id=excluded.order_id""", (slug, order))
    return key


def buyer_call(route, body, installation):
    with database() as db:
        if route in {"library","channel","build","bind-legacy"}:
            return licensed_catalog(db, installation, body, route)
        if route == "shop":
            key = signer(db).public_key().public_bytes(serialization.Encoding.Raw, serialization.PublicFormat.Raw)
            return {"public_key": base64.b64encode(key).decode()}
        if route == "plugins":
            rows = db.execute("""SELECT DISTINCT p.slug, p.name, p.latest,
                              (p.active=1 AND r.version IS NOT NULL) AS available FROM orders o
                              JOIN plugins p USING(slug)
                              LEFT JOIN releases r ON r.slug=p.slug AND r.version=p.latest
                              WHERE o.installation=? AND o.revoked=0 ORDER BY p.name""", (installation,))
            return {"plugins": [dict(row) for row in rows]}
        if route == "cover":
            slug = require_text(body, "slug", 40)
            if not db.execute("SELECT 1 FROM orders JOIN plugins USING(slug) WHERE slug=? AND installation=? AND revoked=0 AND active=1",
                              (slug, installation)).fetchone():
                raise Problem(403, "Для плагина нет активной лицензии.")
            return {"cover": cover_for(db, slug)}
        if route == "download":
            slug = require_text(body, "slug", 40)
            rel = db.execute("""SELECT p.latest, p.active, r.package, r.signature FROM orders o
                JOIN plugins p USING(slug) LEFT JOIN releases r ON r.slug=p.slug AND r.version=p.latest
                WHERE o.installation=? AND o.revoked=0 AND o.slug=? LIMIT 1""", (installation, slug)).fetchone()
            if not rel:
                raise Problem(403, "Для плагина нет активной лицензии.")
            if not rel["active"] or rel["package"] is None:
                raise Problem(410, "Лицензия активна. Плагин сейчас недоступен для скачивания на сервере.")
            return {"version": rel["latest"], "package": base64.b64encode(rel["package"]).decode(),
                    "signature": rel["signature"]}
        row = license_info(db, require_text(body, "key", 128))
        if row["installation"]:
            message = ("Ключ уже использован. Плагин можно установить через «Мои плагины»."
                       if row["installation"] == installation else "Ключ уже использован.")
            raise Problem(409, message)
        if route in {"activate", "activate-owner"}:
            chat = recipient_id(body) if route == "activate-owner" else None
            db.execute("UPDATE orders SET installation=?,recipient=?,activated_at=? WHERE id=?",
                       (installation,chat,int(time.time()),row["id"]))
            if db.execute("SELECT 1 FROM manual_keys WHERE order_id=?", (row["id"],)).fetchone():
                next_manual_key(db, row["slug"])
        item = {key: row[key] for key in ("slug", "name", "latest")}
        if route == "preview":
            item["cover"] = cover_for(db, row["slug"])
        return item


def seller_call(route, body):
    if route == "publish-release":
        return publish_release(body)
    if route == "publish":
        return publish(body)
    with database() as db:
        if route == "legacy-package":
            slug = require_text(body,"slug",40)
            r = db.execute("""SELECT r.package,r.version,r.signature FROM releases r JOIN plugins p USING(slug)
                              WHERE r.slug=? AND p.active=1 AND r.version=p.latest""",(slug,)).fetchone()
            if not r:
                raise Problem(404, "Архив исходной версии недоступен.")
            from cryptography.exceptions import InvalidSignature
            try:
                signer(db).public_key().verify(base64.b64decode(r["signature"],validate=True),
                                               payload_signature(slug,r["version"],r["package"]))
            except (InvalidSignature, ValueError):
                raise Problem(409, "Старая подпись архива не прошла проверку.") from None
            return {"package":base64.b64encode(r["package"]).decode(),"version":r["version"]}
        if route == "public-key":
            raw = signer(db).public_key().public_bytes(serialization.Encoding.Raw, serialization.PublicFormat.Raw)
            return {"public_key": base64.b64encode(raw).decode()}
        if route == "catalog":
            products = []
            for row in db.execute("SELECT slug,name,latest,node,title,offer_id FROM plugins WHERE active=1 ORDER BY name"):
                item = dict(row)
                published = list(db.execute("SELECT id,version,channel FROM release_catalog WHERE slug=?",(row["slug"],)))
                item["revision"] = max((r["id"] for r in published), default=0)
                for channel in ("stable","test"):
                    item[channel] = max((r["version"] for r in published if r["channel"]==channel),key=Version, default=None)
                products.append(item)
            return {"plugins": products}
        if route == "set-offer":
            slug = require_text(body, "slug", 40)
            offer_id = normalize_offer(require_text(body, "offer_id", 160))
            try:
                updated = db.execute("UPDATE plugins SET offer_id=?,node='offer',title=? WHERE slug=? AND active=1",
                                     (offer_id, offer_id, slug)).rowcount
            except sqlite3.IntegrityError as error:
                raise Problem(409, "Этот ID уже привязан к другому плагину.") from error
            if not updated:
                raise Problem(404, "Плагин не опубликован.")
            return {"offer_id": offer_id}
        if route == "delete-plugin":
            slug = require_text(body, "slug", 40)
            expected = require_text(body, "version", 32)
            plugin = db.execute("SELECT latest FROM plugins WHERE slug=? AND active=1", (slug,)).fetchone()
            if not plugin:
                raise Problem(404, "Плагин уже удалён или не найден.")
            revision = db.execute("SELECT COALESCE(MAX(id),0) FROM release_catalog WHERE slug=?",(slug,)).fetchone()[0]
            if plugin["latest"] != expected or body.get("revision",revision) != revision:
                raise Problem(409, "Версия изменилась. Откройте карточку и подтвердите удаление снова.")
            db.execute("DELETE FROM release_catalog WHERE slug=?", (slug,))
            db.execute("DELETE FROM releases WHERE slug=?", (slug,))
            db.execute("DELETE FROM covers WHERE slug=?", (slug,))
            db.execute("UPDATE plugins SET active=0, node='deleted', title=slug, offer_id=NULL WHERE slug=?", (slug,))
            return {}
        if route in {"seller-cover", "set-cover"}:
            slug = require_text(body, "slug", 40)
            if not db.execute("SELECT 1 FROM plugins WHERE slug=? AND active=1", (slug,)).fetchone():
                raise Problem(404, "Плагин не опубликован.")
            if route == "set-cover":
                write_cover(db, slug, read_cover(body.get("cover")))
                return {}
            return {"cover": cover_for(db, slug)}
        if route == "manual-key":
            slug = require_text(body, "slug", 40)
            if not db.execute("SELECT 1 FROM plugins WHERE slug=? AND active=1", (slug,)).fetchone():
                raise Problem(404, "Плагин не опубликован.")
            reserved = db.execute("""SELECT o.key FROM manual_keys m JOIN orders o ON o.id=m.order_id
                WHERE m.slug=? AND o.revoked=0 AND o.installation IS NULL""", (slug,)).fetchone()
            return {"key": reserved["key"] if reserved else next_manual_key(db, slug)}
        if route == "sales":
            rows = db.execute("""SELECT id,slug,attempted,(chat = '') AS manual,CASE WHEN revoked THEN 3 WHEN installation IS NOT NULL THEN 2
                              ELSE delivered END AS state FROM orders
                              WHERE id NOT IN (SELECT order_id FROM manual_keys) ORDER BY rowid DESC LIMIT 25""")
            issues = db.execute("SELECT COUNT(*) FROM orders WHERE attempted=1 AND delivered=0 AND revoked=0").fetchone()[0]
            return {"orders": [dict(row) for row in rows], "issues": issues}
        if route == "pending":
            rows = db.execute("""SELECT id FROM orders JOIN plugins USING(slug) WHERE delivered=0 AND revoked=0 AND active=1
                                 AND expires<=? ORDER BY retry_priority DESC, orders.rowid LIMIT 100""", (int(time.time()),))
            return {"orders": [row["id"] for row in rows]}
        order = require_text(body, "id", 40)
        if route in {"revoke", "reset"}:
            fields = "revoked=1, installation=NULL" if route == "revoke" else "revoked=0, installation=NULL, key=?"
            values = (order,) if route == "revoke" else ("RZ-" + secrets.token_urlsafe(24), order)
            row = db.execute(f"UPDATE orders SET {fields} WHERE id=? AND delivered=1 RETURNING key", values).fetchone()
            if not row:
                raise Problem(404, "Доставленный заказ не найден.")
            return {"key": row["key"] if route == "reset" else None}
        row = db.execute("SELECT o.*, p.active FROM orders o JOIN plugins p USING(slug) WHERE o.id=?", (order,)).fetchone()
        if route == "order-key":
            if not row or row["revoked"] or not row["active"]:
                raise Problem(404, "Ключ заказа недоступен.")
            if row["installation"]:
                raise Problem(409, "Этот ключ уже активирован.")
            return {"key": row["key"]}
        if route == "retry-order":
            if not row or not row["active"]:
                raise Problem(409, "Плагин удалён с сервера или заказ не найден.")
            changed = db.execute("UPDATE orders SET retry_priority=1 WHERE id=? AND delivered=0 AND revoked=0",
                                 (order,)).rowcount
            if not changed:
                raise Problem(409, "Заказ уже выдан, отозван или не найден.")
            return {}
        if route == "cancel-order":
            db.execute("UPDATE orders SET revoked=1, installation=NULL WHERE id=? AND delivered=0", (order,))
            return {}
        if route == "delivered":
            db.execute("UPDATE orders SET delivered=1 WHERE id=? AND lease=?", (order, body.get("lease")))
            return {}
        if route == "issue":
            if row:
                return {"matched": bool(row["active"])}
            plugin = None
            if body.get("offer_id"):
                offer_id = normalize_offer(require_text(body, "offer_id", 160))
                plugin = db.execute("SELECT slug FROM plugins WHERE offer_id=? AND active=1", (offer_id,)).fetchone()
            if not plugin and body.get("node") and body.get("title"):
                node = require_text(body, "node", 20)
                title = require_text(body, "title", 500)
                plugin = db.execute("""SELECT slug FROM plugins WHERE node=? AND title=? AND active=1
                                     AND offer_id IS NULL""", (node, title)).fetchone()
            if not plugin:
                return {"matched": False}
            chat = require_text(body, "chat", 120)
            db.execute("INSERT INTO orders(id,slug,key,chat) VALUES(?,?,?,?)",
                       (order, plugin["slug"], "RZ-" + secrets.token_urlsafe(24), chat))
            return {"matched": True}
        now = int(time.time())
        if not row or not row["active"] or row["delivered"] or row["revoked"] or row["expires"] > now:
            return {"claimed": False}
        lease = secrets.token_urlsafe(18)
        db.execute("UPDATE orders SET lease=?, expires=?, attempted=1, retry_priority=0 WHERE id=?", (lease, now + LEASE_SECONDS, order))
        return {"claimed": True, "key": row["key"], "chat": row["chat"], "lease": lease,
                "retry": bool(row["attempted"])}


SELLER = {"legacy-package", "publish-release", "issue", "pending", "claim", "delivered", "publish", "public-key", "revoke", "reset", "catalog", "sales", "cancel-order", "retry-order", "manual-key", "order-key", "seller-cover", "set-cover", "delete-plugin", "set-offer"}
BUYER = {"library","channel","build","bind-legacy","activate-owner","shop", "preview", "activate", "plugins", "download", "cover"}


class API(BaseHTTPRequestHandler):
    def log_message(self, *_):
        pass

    def do_GET(self):
        if self.path == "/health":
            self.reply(200, {"ok": True, "service": "rezko-licenses", "release_api": 2, "version": "2.1.2"})
        else:
            self.reply(404, {"error": "Маршрут не найден."})

    def do_POST(self):
        try:
            route = self.path.removeprefix("/v1/")
            if self.path != "/v1/" + route or route not in SELLER | BUYER:
                raise Problem(404, "Маршрут не найден.")
            scheme, _, credential = self.headers.get("Authorization", "").partition(" ")
            if scheme.lower() != "bearer":
                raise Problem(401, "Нет доступа.")
            if not TOKEN.fullmatch(credential):
                raise Problem(401, "Нет доступа.")
            if route in SELLER and not hmac.compare_digest(credential, self.server.seller_token):
                raise Problem(401, "Нет доступа.")
            length = int(self.headers.get("Content-Length", "0"))
            limit = {"publish-release": MAX_PACKAGE * 2, "publish": MAX_PACKAGE * 2, "set-cover": MAX_COVER * 2}.get(route, 8192)
            if not 0 < length <= limit:
                raise Problem(413, "Некорректный размер запроса.")
            body = json.loads(self.rfile.read(length))
            if not isinstance(body, dict):
                raise Problem(400, "Неверный формат запроса.")
            result = seller_call(route, body) if route in SELLER else buyer_call(route, body, credential)
        except Problem as error:
            self.reply(error.status, {"error": str(error)})
        except (ValueError, UnicodeError):
            self.reply(400, {"error": "Неверный формат запроса."})
        else:
            self.reply(200, result)

    def reply(self, status, body):
        raw = json.dumps(body, ensure_ascii=False).encode()
        self.send_response(status)
        self.send_header("Content-Type", "application/json")
        self.send_header("Cache-Control", "no-store")
        self.send_header("Content-Length", str(len(raw)))
        self.end_headers()
        self.wfile.write(raw)

# noplug
"""JSON transport shared by the shop and Cardinal plugins."""

import json
import os
from urllib.error import HTTPError
from urllib.parse import urlsplit
from urllib.request import HTTPRedirectHandler, Request, build_opener


class APIError(Exception):
    pass


class NoRedirect(HTTPRedirectHandler):
    def redirect_request(self, *args, **kwargs):
        return None


def call(route, body, token, *, base=None):
    base = (base or os.environ.get("REZKO_URL", "")).rstrip("/")
    url = urlsplit(base)
    if (url.username or url.password or url.query or url.fragment or not url.hostname
            or not (url.scheme == "https" or (
                url.scheme == "http" and url.hostname in ("localhost", "127.0.0.1", "::1")))):
        raise APIError("Укажите адрес магазина REZKO_URL с HTTPS.")
    if not token:
        raise APIError("Не задан ключ подключения к магазину.")
    request = Request(base + "/v1/" + route, json.dumps(body).encode(), {
        "Authorization": "Bearer " + token, "Content-Type": "application/json",
    })
    try:
        with build_opener(NoRedirect()).open(request, timeout=25) as response:
            data = response.read(25 * 1024 * 1024 + 1)
            if len(data) > 25 * 1024 * 1024:
                raise ValueError
            return json.loads(data)
    except HTTPError as error:
        with error:
            try:
                explanation = json.loads(error.read(8192))["error"]
            except (ValueError, KeyError, TypeError):
                explanation = f"Ошибка магазина ({error.code})."
        raise APIError(explanation) from None
    except (OSError, ValueError):
        raise APIError("Не удалось получить ответ от магазина Rezko.") from None

"""Single-panel seller UI for Rezko."""

import ast
import base64
import io
import json
import os
import re
import sqlite3
import zipfile
from contextlib import closing
from pathlib import PurePosixPath

from telebot import TeleBot, types
from telebot.apihelper import ApiTelegramException


FIELDS = ("slug", "name", "version", "node", "title")
LABELS = dict(zip(FIELDS, ("Код плагина", "Название", "Версия", "Категория", "Название лота")))
HINTS = dict(zip(FIELDS, ("например, autosmm", "например, AutoSMM", "например, 4.0.4",
                          "например, lot-1392 или ссылка /lots/1392/", "точное название из заказа FunPay")))
LABELS["offer_id"] = "ID лота FunPay"
HINTS["offer_id"] = "ID или ссылка https://funpay.com/lots/offer?id=123"


RELEASE_FIELDS = ("version", "channel", "changes", "cardinal", "loader", "rollback")
LABELS.update(channel="Канал", changes="Список изменений", cardinal="Версии Cardinal",
              loader="Версии Loader", rollback="Совместимость отката")
HINTS.update(channel="stable или test", changes="до 900 символов", cardinal="например >=0.1.15,<0.2",
             loader="например >=2.0,<3", rollback="точная предыдущая версия, unknown или irreversible")


def normalize_node(value):
    match = re.fullmatch(r"(?:https://(?:www\.)?funpay\.com)?/(lots|chips)/([0-9]+)/?", value)
    if not match:
        match = re.fullmatch(r"(lot[s]?|chip[s]?)-([0-9]+)", value)
    return f"{match[1].removesuffix('s')}-{match[2]}" if match else value


def field_errors(fields):
    errors = {}
    checks = {"slug": lambda v: SLUG.fullmatch(v), "name": lambda v: 0 < len(v) <= 80,
              "version": lambda v: VERSION.fullmatch(v),
              "node": lambda v: len(v) <= 20 and re.fullmatch(r"(lot|chip)-[0-9]+", v),
              "title": lambda v: 0 < len(v) <= 500}
    for key in FIELDS[:3]:
        if not checks[key](fields.get(key, "")):
            errors[key] = HINTS[key]
    if fields.get("offer_id"):
        try:
            normalize_offer(fields["offer_id"])
        except Problem:
            errors["offer_id"] = HINTS["offer_id"]
    elif not all(checks[key](fields.get(key, "")) for key in FIELDS[3:]):
        errors["offer_id"] = HINTS["offer_id"]
    if fields.get("release"):
        for key in RELEASE_FIELDS:
            value = fields.get(key, "")
            try:
                if key in {"cardinal", "loader"}:
                    if not value or len(value) > 96:
                        raise ValueError
                    SpecifierSet(value)
                elif key == "changes" and not 0 < len(value.strip()) <= 900:
                    raise ValueError
                elif key == "channel" and value not in {"stable", "test"}:
                    raise ValueError
                elif key == "rollback" and value not in {"irreversible", "unknown"}:
                    Version(value)
            except ValueError:
                errors[key] = HINTS[key]
    return errors


def package_file(filename, data):
    name = PurePosixPath(filename)
    if len(data) > MAX_PACKAGE or name.suffix.lower() not in {".py", ".zip"}:
        raise APIError("Отправьте .py или ZIP до 12 МБ.")
    if name.suffix.lower() == ".py":
        output = io.BytesIO()
        stem = re.sub(r"[^a-zA-Z0-9_]+", "_", name.stem).strip("_") or "plugin"
        with zipfile.ZipFile(output, "w", zipfile.ZIP_DEFLATED) as archive:
            archive.writestr(stem + ".py", data)
        data = output.getvalue()
    if len(data) > MAX_PACKAGE:
        raise APIError("Упакованный файл больше 12 МБ.")
    try:
        entry = validate_package(data)
    except Problem as error:
        raise APIError(str(error)) from None
    with zipfile.ZipFile(io.BytesIO(data)) as archive:
        tree = ast.parse(archive.read(entry).decode("utf-8-sig"))
    metadata = {}
    for statement in tree.body:
        if isinstance(statement, ast.Assign) and isinstance(statement.value, ast.Constant):
            for target in statement.targets:
                if isinstance(target, ast.Name) and target.id in {"NAME", "VERSION"}:
                    if isinstance(statement.value.value, str):
                        metadata[target.id] = statement.value.value[:80].strip()
    return data, metadata


class Drafts:
    def __init__(self, path):
        self.path = path
        path.parent.mkdir(parents=True, exist_ok=True)
        with closing(sqlite3.connect(path)) as db, db:
            db.execute("""CREATE TABLE IF NOT EXISTS drafts (
                       id INTEGER PRIMARY KEY AUTOINCREMENT, filename TEXT NOT NULL, fields TEXT NOT NULL,
                       package BLOB NOT NULL)""")
            if "cover" not in {row[1] for row in db.execute("PRAGMA table_info(drafts)")}:
                db.execute("ALTER TABLE drafts ADD COLUMN cover TEXT")
            db.execute("CREATE TABLE IF NOT EXISTS panel (chat INTEGER PRIMARY KEY, message INTEGER NOT NULL)")

    def add(self, filename, fields, package):
        with closing(sqlite3.connect(self.path)) as db, db:
            count = db.execute("SELECT COUNT(*) FROM drafts").fetchone()[0]
            if count >= 12:
                raise APIError("Сохранено 12 черновиков. Опубликуйте или удалите один из них.")
            return db.execute("INSERT INTO drafts(filename,fields,package) VALUES(?,?,?)",
                              (filename, json.dumps(fields), package)).lastrowid

    def list(self):
        with closing(sqlite3.connect(self.path)) as db:
            return [(i, f, json.loads(data)) for i, f, data in
                    db.execute("SELECT id,filename,fields FROM drafts ORDER BY id DESC")]

    def get(self, draft, include_package=False):
        with closing(sqlite3.connect(self.path)) as db:
            columns = "filename,fields,package" if include_package else "filename,fields,NULL"
            row = db.execute(f"SELECT {columns} FROM drafts WHERE id=?", (draft,)).fetchone()
        if not row:
            raise APIError("Черновик уже опубликован или удалён.")
        return row[0], json.loads(row[1]), row[2]

    def cover(self, draft, photo=None):
        with closing(sqlite3.connect(self.path)) as db, db:
            if photo is not None:
                db.execute("UPDATE drafts SET cover=? WHERE id=?", (photo, draft))
                return photo
            row = db.execute("SELECT cover FROM drafts WHERE id=?", (draft,)).fetchone()
            return row[0] if row else None

    def edit(self, draft, fields):
        with closing(sqlite3.connect(self.path)) as db, db:
            db.execute("UPDATE drafts SET fields=? WHERE id=?", (json.dumps(fields), draft))

    def remove(self, draft):
        with closing(sqlite3.connect(self.path)) as db, db:
            db.execute("DELETE FROM drafts WHERE id=?", (draft,))

    def panel(self, chat):
        with closing(sqlite3.connect(self.path)) as db:
            row = db.execute("SELECT message FROM panel WHERE chat=?", (chat,)).fetchone()
        return row[0] if row else None

    def save_panel(self, chat, message):
        with closing(sqlite3.connect(self.path)) as db, db:
            db.execute("INSERT OR REPLACE INTO panel VALUES (?,?)", (chat, message))


def make_bot():
    owner = int(os.environ["REZKO_OWNER_ID"])
    bot = TeleBot(os.environ["REZKO_BOT_TOKEN"].strip(), threaded=False)
    token = os.environ["REZKO_SELLER_TOKEN"]
    drafts = Drafts(DATA / "rezko_seller_menu.sqlite3")
    awaiting = None

    def allowed(message, user):
        return message.chat.type == "private" and user.id == owner

    def api(route, **body):
        return call(route, body, token)

    def panel(chat, text, rows, cover=None):
        keyboard = types.InlineKeyboardMarkup()
        for row in rows:
            keyboard.row(*(types.InlineKeyboardButton(label, callback_data=action) for label, action in row))
        message_id = drafts.panel(chat)
        if message_id and not cover:
            try:
                bot.edit_message_text(text, chat, message_id, reply_markup=keyboard)
                return
            except ApiTelegramException as error:
                if "message is not modified" in str(error).lower():
                    return
                if error.error_code != 400:
                    raise
        message = None
        if cover:
            photo = io.BytesIO(base64.b64decode(cover))
            photo.name = "cover.jpg"
            try:
                message = bot.send_photo(chat, photo, caption=text, reply_markup=keyboard)
            except ApiTelegramException as error:
                if error.error_code != 400:
                    raise
        if message is None:
            message = bot.send_message(chat, text, reply_markup=keyboard)
        drafts.save_panel(chat, message.message_id)
        if message_id and message_id != message.message_id:
            try:
                bot.delete_message(chat, message_id)
            except ApiTelegramException:
                pass

    def delete_input(message):
        try:
            bot.delete_message(message.chat.id, message.message_id)
        except ApiTelegramException:
            pass

    def home(chat, note=""):
        rows = [[("📎 Загрузить плагин", "upload")],
                [("🧩 Плагины", "catalog"), ("📦 Заказы", "licenses")],
                [("🔑 Ключ подписи", "public-key")]]
        count = len(drafts.list())
        lines = ["Rezko · Панель продавца", f"Черновики: {count}"]
        try:
            issues = api("sales")["issues"]
            lines.append(f"Заказы, ожидающие повтора: {issues}")
            if issues:
                rows.append([("Проверить выдачу", "licenses")])
        except APIError as error:
            lines.append(str(error))
        if count:
            rows.insert(1, [("📝 Черновики", "drafts")])
        if note:
            lines += ["", note]
        panel(chat, "\n".join(lines), rows)

    def preview_tag(fields):
        return hashlib.sha256(canonical(fields).encode("ascii")).hexdigest()[:16]

    def draft_view(chat, draft, note=""):
        name, fields, _ = drafts.get(draft)
        errors = field_errors(fields)
        status = "⚪ Проверьте поля" if errors else "🟡 Черновик готов к публикации"
        lines = [f"{fields.get('name') or 'Новый плагин'} · {fields.get('version') or 'версия не указана'}", status,
                 "", f"Файл: {name}"]
        if not errors:
            try:
                previous = next((p for p in api("catalog")["plugins"] if p["slug"] == fields["slug"]), None)
                if previous:
                    lines.append(f"Текущая версия: {previous.get('stable') or previous['latest']}")
            except APIError:
                pass
        for key in (("slug", "offer_id") if fields.get("offer_id") or not fields.get("node") else ("slug", "node", "title")):
            lines.append(f"{LABELS[key]}: {fields.get(key) or '—'}")
        if fields.get("release"):
            lines += [f"{LABELS[k]}: {fields.get(k) or '—'}" for k in RELEASE_FIELDS[1:]]
        if errors:
            lines += ["", "Заполните: " + ", ".join(LABELS[key].lower() for key in errors)]
        if note:
            lines += ["", note]
        rows = [] if errors else [[("✅ Опубликовать", f"publish:{draft}:{preview_tag(fields)}")]]
        cover = None if fields.get("release") else drafts.cover(draft)
        if not fields.get("release"):
            rows.append([("🖼 Заменить фото" if cover else "🖼 Добавить фото", f"draftphoto:{draft}")])
        rows.append([("✏️ Изменить", f"edit:{draft}"), ("↩ Назад", "drafts")])
        panel(chat, "\n".join(lines), rows, cover if not fields.get("release") else None)

    def plugin_view(chat, item, note=''):
        slug = item["slug"]
        cover = api("seller-cover", slug=slug)["cover"]
        offer_id = item.get("offer_id")
        binding = f"Лот FunPay #{offer_id}" if offer_id else f"Привязка по названию\n{item['node']} · {item['title']}"
        panel(chat, f"{item['name']} · {item.get('stable') or item['latest']}\n{binding}{note}",
              [[("🔑 Получить ключ", f"manual:{slug}")],
               [("🔗 Изменить ID лота" if offer_id else "🔗 Привязать ID лота", f"offer:{slug}")],
               [("🖼 Заменить фото" if cover else "🖼 Добавить фото", f"pluginphoto:{slug}")],
               [("📎 Загрузить обновление", f"update:{slug}")],
               [("Удалить плагин", f"delete:{slug}"), ("Назад", "catalog")]], cover)

    def catalog(chat, offset=0):
        items = api("catalog")["plugins"]
        rows = [[(f"{item['name'][:34]} · {item.get('stable') or item['latest']}", f"p:{item['slug']}")]
                for item in items[offset:offset+8]]
        page = []
        if offset:
            page.append(("‹ Назад", f"catalog:{max(0, offset-8)}"))
        if offset+8 < len(items):
            page.append(("Далее ›", f"catalog:{offset+8}"))
        if page:
            rows.append(page)
        panel(chat, "🧩 Плагины" if items else "🧩 Плагины\nКаталог пока пуст.",
              rows + [[("На главную", "home")]])

    @bot.message_handler(commands=["start", "rezko"])
    def start(message):
        nonlocal awaiting
        if allowed(message, message.from_user):
            print("Rezko Telegram: menu requested by owner", flush=True)
            awaiting = None
            home(message.chat.id)
        elif message.chat.type == "private":
            print("Rezko Telegram: menu request ignored; sender does not match REZKO_OWNER_ID", flush=True)

    @bot.callback_query_handler(func=lambda q: q.message is not None and allowed(q.message, q.from_user))
    def callbacks(query):
        nonlocal awaiting
        chat = query.message.chat.id
        try:
            bot.answer_callback_query(query.id)
        except ApiTelegramException as error:
            description = str(error).lower()
            if error.error_code == 400 and ("query is too old" in description or "query id is invalid" in description):
                return
            raise
        if query.message.message_id != drafts.panel(chat):
            return
        previous_action = awaiting
        awaiting = None
        action, _, value = query.data.partition(":")
        try:
            if action == "home":
                awaiting = None
                home(chat)
            elif action == "upload":
                awaiting = None
                panel(chat, "📎 Отправьте .py или ZIP до 12 МБ как документ.\nПоля можно заполнить после загрузки.",
                      [[("Назад", "home")]])
            elif action == "catalog":
                catalog(chat, int(value or 0))
            elif action == "deleteok":
                if not previous_action or previous_action[0] != "delete" or previous_action[1]["slug"] != value:
                    raise APIError("Снова откройте карточку плагина и подтвердите удаление.")
                item = previous_action[1]
                api("delete-plugin", slug=value, version=item["latest"], revision=item["revision"])
                home(chat, "Плагин удалён с сервера.")
            elif action in {"p", "manual", "update", "adopt", "pluginphoto", "delete", "offer"}:
                item = next((p for p in api("catalog")["plugins"] if p["slug"] == value), None)
                if not item:
                    raise APIError("Плагин не найден.")
                if action == "offer":
                    awaiting = ("offer", value)
                    panel(chat, "Пришлите ID лота или ссылку https://funpay.com/lots/offer?id=123.",
                          [[("Отмена", f"p:{value}")]])
                elif action == "delete":
                    awaiting = ("delete", item)
                    panel(chat, f"Удалить {item['name']} с сервера?\n\n"
                          "Файлы всех версий и обложка будут удалены. Новые установки и выдача ключей остановятся. "
                          "Заказы, лицензии и уже установленные копии сохранятся.",
                          [[("Удалить с сервера", f"deleteok:{value}")], [("Отмена", f"p:{value}")]])
                elif action == "manual":
                    key = api("manual-key", slug=value)["key"]
                    panel(chat, f"🔑 {item['name']} · одноразовый ключ\n\n{key}\n\n"
                          "После активации здесь появится следующий ключ.",
                          [[("↻ Обновить", f"manual:{value}"), ("Назад", f"p:{value}")]])
                elif action == "adopt":
                    original = api("legacy-package",slug=value)
                    fields = dict(item,version=original["version"],release=True,channel="stable",rollback="unknown")
                    draft = drafts.add(value+".zip",fields,base64.b64decode(original["package"],validate=True))
                    draft_view(chat,draft)
                elif action == "update":
                    awaiting = ("upload", item)
                    current = item.get("stable") or item["latest"]
                    panel(chat, f"Отправьте новый файл для {item['name']}. Текущая версия {current}.",
                          [[(f"Использовать файл версии {item['latest']}", f"adopt:{value}")],
                           [("Отмена", f"p:{value}")]])
                elif action == "pluginphoto":
                    awaiting = ("pluginphoto", item)
                    panel(chat, "Отправьте JPG или PNG как фото в Telegram. До 2 МБ.",
                          [[("Отмена", f"p:{value}")]])
                else:
                    plugin_view(chat, item)
            elif action == "draftphoto":
                draft = int(value)
                drafts.get(draft)
                awaiting = ("draftphoto", draft)
                panel(chat, "Отправьте JPG или PNG как фото в Telegram. До 2 МБ.",
                      [[("Отмена", f"d:{draft}")]])
            elif action == "drafts":
                awaiting = None
                items = drafts.list()
                rows = [[((fields.get("name") or name)[:42], f"d:{i}")] for i, name, fields in items]
                panel(chat, "📝 Черновики" if items else "Черновиков пока нет.", rows + [[("На главную", "home")]])
            elif action == "d":
                draft_view(chat, int(value))
            elif action == "edit":
                draft = int(value)
                _, fields, _ = drafts.get(draft)
                rows = [[(("✓ " if key not in field_errors(fields) else "○ ") + LABELS[key],
                          f"field:{draft}:{key}")] for key in (RELEASE_FIELDS if fields.get("release") else (*FIELDS[:3], "offer_id"))]
                panel(chat, "✏️ Какое поле изменить?", rows +
                      [[("Удалить черновик", f"drop:{draft}"), ("Назад", f"d:{draft}")]])
            elif action == "field":
                draft, key = value.split(":")
                awaiting = ("field", int(draft), key)
                panel(chat, f"{LABELS[key]} · {HINTS[key]}\nПришлите новое значение одним сообщением.",
                      [[("Отмена", f"d:{draft}")]])
            elif action == "drop":
                panel(chat, "Удалить этот черновик?", [[("Удалить", f"dropok:{value}"), ("Назад", f"d:{value}")]])
            elif action == "dropok":
                drafts.remove(int(value))
                awaiting = None
                home(chat, "Черновик удалён.")
            elif action == "publish":
                draft_text, _, shown = value.partition(":")
                draft = int(draft_text)
                _, fields, package = drafts.get(draft, True)
                if shown != preview_tag(fields) or field_errors(fields):
                    draft_view(chat, draft, "Исправьте поля перед публикацией.")
                    return
                try:
                    cover = drafts.cover(draft)
                    body = {**fields, "package": base64.b64encode(package).decode()}
                    if not fields.get("release"):
                        body["new_product"] = True
                    if cover:
                        body["cover"] = cover
                    api("publish-release" if fields.get("release") else "publish", **body)
                except APIError as error:
                    draft_view(chat, draft, str(error))
                    return
                drafts.remove(draft)
                home(chat, "✅ Опубликовано: " + fields["name"] + " · " + fields["version"])
            elif action == "public-key":
                key = api("public-key")["public_key"]
                panel(chat, "🔑 Публичный ключ подписи\n" + key, [[("На главную", "home")]])
            elif action == "licenses":
                items = api("sales")["orders"]
                panel(chat, "📦 Последние заказы" if items else "Заказов пока нет.",
                      [[(f"{item['id']} · {item['slug']}", f"order:{item['id']}")] for item in items]
                      + [[("На главную", "home")]])
            elif action in {"order", "retry"}:
                note = ""
                if action == "retry":
                    api("retry-order", id=value)
                    note = "\nЗапрошен повтор выдачи того же ключа."
                item = next((item for item in api("sales")["orders"] if item["id"] == value), None)
                if not item:
                    raise APIError("Заказ не найден.")
                states = ("Ждёт отправки", "Ключ отправлен", "Активирован", "Отозван")
                status = states[item["state"]]
                if not item["state"] and item["attempted"]:
                    status = "Ожидает повторной отправки"
                if item["manual"] and item["state"] == 1:
                    status = "Ключ выпущен вручную"
                rows = [[("Повторить выдачу", f"retry:{value}")]] if not item["state"] else []
                label = "Ручной ключ" if item["manual"] else "Заказ"
                panel(chat, f"{label} #{value} · {item['slug']}\n{status}{note}",
                      rows + [[("Назад", "licenses")]])
        except (APIError, ValueError) as error:
            home(chat, str(error))

    @bot.message_handler(content_types=["photo"])
    def receive_cover(message):
        nonlocal awaiting
        if not allowed(message, message.from_user) or not awaiting or awaiting[0] not in {"draftphoto", "pluginphoto"}:
            return
        chat = message.chat.id
        action, item = awaiting
        try:
            photo = message.photo[-1]
            if photo.file_size and photo.file_size > MAX_COVER:
                raise APIError("Выберите фото до 2 МБ.")
            info = bot.get_file(photo.file_id)
            photo = base64.b64encode(bot.download_file(info.file_path)).decode("ascii")
            read_cover(photo)
            if action == "draftphoto":
                drafts.cover(item, photo)
            else:
                api("set-cover", slug=item["slug"], cover=photo)
        except (Problem, APIError, ApiTelegramException, OSError, sqlite3.Error) as error:
            back = f"d:{item}" if action == "draftphoto" else f"p:{item['slug']}"
            notice = str(error) if isinstance(error, (Problem, APIError)) else "Попробуйте ещё раз."
            panel(chat, "Фото не сохранено. " + notice, [[("Отмена", back)]])
            return
        awaiting = None
        delete_input(message)
        if action == "draftphoto":
            draft_view(chat, item)
        else:
            plugin_view(chat, item)

    @bot.message_handler(content_types=["document"])
    def receive(message):
        nonlocal awaiting
        if not allowed(message, message.from_user):
            return
        filename = message.document.file_name or ""
        chat = message.chat.id
        try:
            if not message.document.file_size or message.document.file_size > MAX_PACKAGE:
                raise APIError("Отправьте .py или ZIP до 12 МБ.")
            info = bot.get_file(message.document.file_id)
            data, metadata = package_file(filename, bot.download_file(info.file_path))
            slug = re.sub(r"[^a-z0-9_-]+", "", PurePosixPath(filename).stem.lower().split("_")[0])
            fields = {"slug": slug, "name": metadata.get("NAME", ""), "version": metadata.get("VERSION", "")}
            if awaiting and awaiting[0] == "upload":
                source = awaiting[1]
                api("publish-release",slug=source["slug"],version=fields["version"],channel="stable",
                    changes=(message.caption or "Доступно обновление.").strip() or "Доступно обновление.",
                    cardinal=">=0",loader=">=2,<3",rollback="unknown",newer_only=True,
                    package=base64.b64encode(data).decode())
                awaiting = None
                delete_input(message)
                plugin_view(chat,dict(source,stable=fields["version"]),"\nОбновление опубликовано.")
                return
            parts = (message.caption or "").splitlines()
            if len(parts) == 4:
                fields.update(zip((*FIELDS[:3], "offer_id"), map(str.strip, parts)))
            elif len(parts) == len(FIELDS):
                fields.update(zip(FIELDS, map(str.strip, parts)))
            fields["node"] = normalize_node(fields.get("node", ""))
            draft = drafts.add(filename, fields, data)
        except (APIError, OSError, sqlite3.Error, ApiTelegramException) as error:
            reason = str(error) if isinstance(error,APIError) else "Попробуйте ещё раз."
            if awaiting and awaiting[0] == "upload":
                panel(chat, "Обновление не опубликовано. " + reason + "\nОтправьте исправленный файл.",
                      [[("Отмена",f"p:{awaiting[1]['slug']}")]])
            else:
                home(chat,"Файл не сохранён. " + reason)
            return
        awaiting = None
        delete_input(message)
        draft_view(chat, draft)

    @bot.message_handler(commands=["revoke", "reset"])
    def license_action(message):
        if not allowed(message, message.from_user):
            return
        pieces = message.text.split()
        action = pieces[0].split("@")[0][1:]
        if len(pieces) != 2 or not re.fullmatch(r"(?:[a-zA-Z0-9]{1,40}|manual_[a-f0-9]{24})", pieces[1].lstrip("#")):
            home(message.chat.id, f"Используйте /{action} НОМЕР_ЗАКАЗА")
            return
        try:
            response = api(action, id=pieces[1].lstrip("#"))
            reply = "Ключ перевыпущен." if action == "reset" else "Лицензия отозвана."
        except APIError as error:
            reply = str(error)
        home(message.chat.id, reply)

    @bot.message_handler(content_types=["text"], func=lambda m: m.from_user and allowed(m, m.from_user))
    def text_input(message):
        nonlocal awaiting
        if not awaiting or message.text.startswith("/"):
            return
        if awaiting[0] == "offer":
            slug = awaiting[1]
            try:
                api("set-offer", slug=slug, offer_id=message.text.strip())
                item = next(p for p in api("catalog")["plugins"] if p["slug"] == slug)
            except APIError as error:
                panel(message.chat.id, str(error), [[("Отмена", f"p:{slug}")]])
                return
            awaiting = None
            delete_input(message)
            plugin_view(message.chat.id, item)
            return
        if awaiting[0] != "field":
            return
        _, draft, key = awaiting
        _, fields, _ = drafts.get(draft)
        value = message.text.strip()
        fields[key] = normalize_node(value) if key == "node" else value
        error = field_errors(fields).get(key)
        if error:
            panel(message.chat.id, f"{LABELS[key]} · {error}\nВведите значение ещё раз.",
                  [[("Отмена", f"d:{draft}")]])
            return
        drafts.edit(draft, fields)
        awaiting = None
        delete_input(message)
        draft_view(message.chat.id, draft)

    return bot

def start_telegram():
    from telebot.apihelper import ApiTelegramException


    try:
        bot = make_bot()
        account = bot.get_me()
        webhook = bot.get_webhook_info()
    except ApiTelegramException as error:
        print(f"Rezko Telegram: startup failed, Telegram API {error.error_code}", flush=True)
        return
    except Exception as error:
        print(f"Rezko Telegram: startup failed ({type(error).__name__})", flush=True)
        return

    if webhook.url:
        print(f"Rezko Telegram: @{account.username} has an active webhook; polling skipped", flush=True)
        return
    print(f"Rezko Telegram: polling started for @{account.username}", flush=True)
    bot.infinity_polling(allowed_updates=["message", "callback_query"])


def main():
    token = os.environ.get("REZKO_SELLER_TOKEN", "")
    if not TOKEN.fullmatch(token):
        raise SystemExit("Задайте случайный REZKO_SELLER_TOKEN длиной не менее 20 символов.")
    port = int(os.environ.get("PORT", "8080"))
    os.environ["REZKO_URL"] = f"http://127.0.0.1:{port}"
    setup()
    with ThreadingHTTPServer(("0.0.0.0", port), API) as server:
        server.seller_token = token
        print(f"Rezko API 2.1.2 listening on port {port}", flush=True)
        missing = [key for key in ("REZKO_BOT_TOKEN", "REZKO_OWNER_ID") if not os.environ.get(key, "").strip()]
        owner = os.environ.get("REZKO_OWNER_ID", "").strip()
        if missing:
            print("Rezko Telegram: missing " + ", ".join(missing), flush=True)
        elif not owner.isascii() or not owner.isdecimal() or int(owner) < 1:
            print("Rezko Telegram: REZKO_OWNER_ID must be a positive numeric Telegram ID", flush=True)
        else:
            threading.Thread(target=start_telegram, name="rezko-telegram", daemon=True).start()
        server.serve_forever()

if __name__ == "__main__":
    main()
