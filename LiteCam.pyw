# /// script
# requires-python = ">=3.12"
# dependencies = ["av", "opencv-python", "numpy", "sounddevice", "pillow"]
# ///
"""LiteCam - лёгкий просмотр IP-камер (RTSP + ONVIF) для Windows: несколько камер в одном окне, зум, поворот,
звук, датчик движения с маской. Подходит любая камера с RTSP; ONVIF нужен для поиска в сети и поворота.

Запуск: двойной клик по LiteCam.pyw (или LiteCam.bat, если uv ещё не установлен). Камеры добавляются кнопкой «Камеры…» (поиск в сети, логин/пароль),
всё хранится в cameras.json рядом с программой.

Мышь:   выделить рамкой - увеличить участок, колесо - зум, правая кнопка - сброс зума
        (правой с перетаскиванием - двигать увеличенный участок), двойной клик - один поток.
Клавиши: стрелки - поворот камеры, +/- - зум камеры, 1/2... - один поток, 0 - все, 3 - рядом/друг под другом,
        F / F11 - полный экран, Esc - выход из полного экрана, M - звук, S - снимок, R - запись, H - HD,
        P - панель, Q - выход.

Камеры Jooan по локальной сети не умеют: сохранять позиции, включать свет, принимать звук (говорить в камеру),
а их собственный сигнал движения всегда «есть движение». Поэтому движение программа считает сама по кадрам.
"""
import base64
import copy
import ctypes
import datetime
from fractions import Fraction
import hashlib
import html
import json
import math
import os
import queue
import re
import socket
import struct
import subprocess
import threading
import time
import tkinter as tk
import tkinter.font as tkfont
import urllib.error
import urllib.request
import uuid
import winsound
from pathlib import Path
from tkinter import messagebox, simpledialog, ttk
from urllib.parse import quote, urlsplit, urlunsplit
from xml.sax.saxutils import escape

import av
import cv2
import numpy as np
from PIL import Image, ImageDraw, ImageTk

try:
    import sounddevice
except Exception:  # нет звуковой карты/драйвера - работаем без звука
    sounddevice = None

APP_DIR = Path(__file__).resolve().parent
CONFIG = APP_DIR / "cameras.json"
UI_STATE = APP_DIR / "ui.json"
SNAP_DIR = APP_DIR / "Снимки"
REC_DIR = APP_DIR / "Записи"
TICK_MS = 33
MIN_ROI = 0.04
MOTION_COOLDOWN = 20   # с: не чаще одного сигнала на поток
MOTION_BADGE = 4       # с: сколько горит значок «движение»
MASK_W, MASK_H = 32, 18  # сетка маски движения (клетка = 5x5 точек кадра 160x90, по которому ищем движение)
MOTION_CLOCK_ROWS = 10   # верхние строки кадра 160x90 с часами камеры - там движение не ищем никогда

DVRIP_PORT = 34567              # архив на карте камеры (Xiongmai/NETSurveillance)
TUTK_BRIDGE = APP_DIR / "tutk_bridge.exe"
TUTK_DLL_DIRS = (
    APP_DIR / "tutk_dlls",
    Path(r"C:\Program Files (x86)\CAM720VmsTools"),
    Path(r"C:\Program Files\CAM720VmsTools"),
)
DVRIP_HEADER = struct.Struct("<BBxxIIBBHI")
DVRIP_CODES = {203: "неверный пароль", 204: "неверное имя пользователя",
               205: "вход временно заблокирован", 206: "вход временно запрещён"}
TAG_COLORS = {"R": "#2f7d32", "M": "#ffb020", "P": "#c62828", "H": "#c62828"}
TAG_NAMES = {"R": "обычная запись", "M": "движение", "P": "человек", "H": "человек"}

BG, PANEL, FG, MUTED, ACCENT, ORANGE = "#1b1c1f", "#26282c", "#e6e6e6", "#9aa0a6", "#3d8bfd", "#ffb020"

# Виртуальные коды клавиш Windows: не зависят от раскладки (русская/английская)
VK_LEFT, VK_UP, VK_RIGHT, VK_DOWN = 37, 38, 39, 40
VK_PLUS, VK_MINUS = (107, 187), (109, 189)
VK_ESC, VK_F11 = 27, 122


# ---------------------------------------------------------------- ONVIF

NS_DEV = "http://www.onvif.org/ver10/device/wsdl"
NS_MEDIA = "http://www.onvif.org/ver10/media/wsdl"
NS_PTZ = "http://www.onvif.org/ver20/ptz/wsdl"
NS_IMG = "http://www.onvif.org/ver20/imaging/wsdl"
NS_TT = "http://www.onvif.org/ver10/schema"
WSSE = "http://docs.oasis-open.org/wss/2004/01/oasis-200401-wss-wssecurity-secext-1.0.xsd"
WSU = "http://docs.oasis-open.org/wss/2004/01/oasis-200401-wss-wssecurity-utility-1.0.xsd"
DIGEST = "http://docs.oasis-open.org/wss/2004/01/oasis-200401-wss-username-token-profile-1.0#PasswordDigest"
B64 = "http://docs.oasis-open.org/wss/2004/01/oasis-200401-wss-soap-message-security-1.0#Base64Binary"


class OnvifError(Exception):
    def __init__(self, message, kind="other"):
        super().__init__(message)
        self.kind = kind  # auth | unsupported | network | other


def fault(text, code):
    if "NotSupported" in text:
        return OnvifError("камера не поддерживает эту функцию", "unsupported")
    if "NotAuthorized" in text or code == 401:
        return OnvifError("неверный логин/пароль", "auth")
    texts = re.findall(r"<(?:\w+:)?Text[^>]*>([^<]+)<", text)
    return OnvifError(texts[-1] if texts else f"ошибка HTTP {code}")


class Onvif:
    """Минимальный ONVIF-клиент: поворот, изображение, информация, поиск потоков."""

    def __init__(self, host, port, user, password):
        self.host, self.base = host, f"http://{host}:{port}"
        self.user, self.password = user, password
        self.profile, self.source = "profile_0", "VideoSource"
        self._paths = None

    def _security(self):
        nonce = os.urandom(16)
        created = datetime.datetime.now(datetime.UTC).strftime("%Y-%m-%dT%H:%M:%SZ")
        digest = base64.b64encode(hashlib.sha1(nonce + created.encode() + self.password.encode()).digest())
        return (
            f'<Security s:mustUnderstand="1" xmlns="{WSSE}"><UsernameToken>'
            f"<Username>{escape(self.user)}</Username>"
            f'<Password Type="{DIGEST}">{digest.decode()}</Password>'
            f'<Nonce EncodingType="{B64}">{base64.b64encode(nonce).decode()}</Nonce>'
            f'<Created xmlns="{WSU}">{created}</Created></UsernameToken></Security>'
        )

    def call(self, path, body, timeout=6):
        envelope = (
            '<?xml version="1.0" encoding="UTF-8"?>'
            '<s:Envelope xmlns:s="http://www.w3.org/2003/05/soap-envelope">'
            f"<s:Header>{self._security()}</s:Header><s:Body>{body}</s:Body></s:Envelope>"
        )
        req = urllib.request.Request(self.base + path, data=envelope.encode("utf-8"),
                                     headers={"Content-Type": "application/soap+xml; charset=utf-8"})
        try:
            with urllib.request.urlopen(req, timeout=timeout) as r:
                text = r.read().decode("utf-8", "replace")
        except urllib.error.HTTPError as e:
            raise fault(e.read().decode("utf-8", "replace"), e.code) from None
        except OSError as e:
            raise OnvifError(f"нет связи с камерой ({e.__class__.__name__})", "network") from None
        if "Fault>" in text:
            raise fault(text, 200)
        return re.sub(r"<(/?)\w+:", r"<\1", text)

    def path(self, service):
        """Адреса служб у разных производителей разные - спрашиваем у камеры (и запоминаем)."""
        if self._paths is None:
            paths = {"Media": "/onvif/Media", "PTZ": "/onvif/PTZ", "Imaging": "/onvif/Imaging"}
            try:
                t = self.call("/onvif/device_service", f'<GetCapabilities xmlns="{NS_DEV}"><Category>All</Category></GetCapabilities>')
                for name in paths:
                    m = re.search(rf"<{name}>\s*<XAddr>([^<]+)<", t)
                    if m:
                        paths[name] = urlsplit(m[1].strip()).path or paths[name]
            except OnvifError as e:
                if e.kind == "auth":
                    raise
            self._paths = paths
        return self._paths[service]

    def info(self):
        t = self.call("/onvif/device_service", f'<GetDeviceInformation xmlns="{NS_DEV}"/>')
        return {k: (re.search(rf"<{k}>([^<]*)<", t) or [None, ""])[1]
                for k in ("Manufacturer", "Model", "FirmwareVersion")}

    def reboot(self):
        self.call("/onvif/device_service", f'<SystemReboot xmlns="{NS_DEV}"/>')

    def profiles(self):
        """[(токен, источник видео, пикселей)] - по источнику понятно, какие профили относятся к одному объективу."""
        t = self.call(self.path("Media"), f'<GetProfiles xmlns="{NS_MEDIA}"/>')
        result = []
        for token, inner in re.findall(r'<Profiles\b[^>]*\btoken="([^"]+)"[^>]*>(.*?)</Profiles>', t, re.S):
            if "<VideoEncoderConfiguration" not in inner:
                continue
            src = re.search(r"<SourceToken>([^<]+)<", inner)
            res = re.search(r"<Resolution>\s*<Width>(\d+)</Width>\s*<Height>(\d+)</Height>", inner)
            result.append((token, src[1] if src else "", int(res[1]) * int(res[2]) if res else 0))
        if result:
            self.profile = result[0][0]
            self.source = result[0][1] or self.source
        return result

    def nodes(self):
        """Есть ли у камеры настоящий поворот: некоторые отвечают «да», а мотора нет."""
        t = self.call(self.path("PTZ"), f'<GetNodes xmlns="{NS_PTZ}"/>')
        return bool(re.search(r"<PTZNode\b", t))

    def stream_uri(self, profile):
        t = self.call(self.path("Media"), f'<GetStreamUri xmlns="{NS_MEDIA}"><StreamSetup>'
                                          f'<Stream xmlns="{NS_TT}">RTP-Unicast</Stream>'
                                          f'<Transport xmlns="{NS_TT}"><Protocol>RTSP</Protocol></Transport>'
                                          f"</StreamSetup><ProfileToken>{escape(profile)}</ProfileToken></GetStreamUri>")
        m = re.search(r"<Uri>([^<]+)<", t)
        if not m:
            raise OnvifError("камера не дала адрес потока")
        return html.unescape(m[1]).strip()

    def move(self, x, y, zoom):
        vel = ""
        if x or y:
            vel += f'<PanTilt xmlns="{NS_TT}" x="{x:.2f}" y="{y:.2f}"/>'
        if zoom:
            vel += f'<Zoom xmlns="{NS_TT}" x="{zoom:.2f}"/>'
        self.call(self.path("PTZ"), f'<ContinuousMove xmlns="{NS_PTZ}"><ProfileToken>{self.profile}</ProfileToken>'
                                    f"<Velocity>{vel}</Velocity></ContinuousMove>")

    def stop(self):
        self.call(self.path("PTZ"), f'<Stop xmlns="{NS_PTZ}"><ProfileToken>{self.profile}</ProfileToken>'
                                    "<PanTilt>true</PanTilt><Zoom>true</Zoom></Stop>")

    def set_imaging(self, name, value):
        self.call(self.path("Imaging"), f'<SetImagingSettings xmlns="{NS_IMG}"><VideoSourceToken>{self.source}</VideoSourceToken>'
                                        f'<ImagingSettings><{name} xmlns="{NS_TT}">{value}</{name}></ImagingSettings>'
                                        "<ForcePersistence>true</ForcePersistence></SetImagingSettings>")


def local_ipv4():
    """Свой адрес в сети (по маршруту наружу), не зависит от имени компьютера."""
    try:
        with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as s:
            s.connect(("8.8.8.8", 53))
            return s.getsockname()[0]
    except OSError:
        return None


def _discover_parse(data, found):
    m = re.search(rb"XAddrs>([^<]+)<", data)
    for addr in (m[1].decode(errors="replace").split() if m else []):
        u = urlsplit(addr)
        if u.hostname and re.fullmatch(r"\d+\.\d+\.\d+\.\d+", u.hostname):
            found.setdefault(u.hostname, u.port or 80)


def discover(wait=4.0, subnet=None):
    """Ищет ONVIF-камеры: вещание в своей сети + опрос по адресам подсети.

    Камеры за роутером (другая подсеть) на вещание не отвечают - для них
    опрашиваем адреса подсети по одному, они отвечают и на такие запросы.
    """
    probe = (
        '<?xml version="1.0" encoding="UTF-8"?><e:Envelope xmlns:e="http://www.w3.org/2003/05/soap-envelope" '
        'xmlns:w="http://schemas.xmlsoap.org/ws/2004/08/addressing" xmlns:d="http://schemas.xmlsoap.org/ws/2005/04/discovery" '
        'xmlns:dn="http://www.onvif.org/ver10/network/wsdl"><e:Header>'
        f"<w:MessageID>uuid:{uuid.uuid4()}</w:MessageID>"
        '<w:To e:mustUnderstand="true">urn:schemas-xmlsoap-org:ws:2005:04:discovery</w:To>'
        '<w:Action e:mustUnderstand="true">http://schemas.xmlsoap.org/ws/2005/04/discovery/Probe</w:Action>'
        "</e:Header><e:Body><d:Probe><d:Types>dn:NetworkVideoTransmitter</d:Types></d:Probe></e:Body></e:Envelope>"
    ).encode()
    try:
        addresses = {a[4][0] for a in socket.getaddrinfo(socket.gethostname(), None, socket.AF_INET)} - {"127.0.0.1"}
    except OSError:
        addresses = set()
    local = local_ipv4()
    if local:
        addresses.add(local)
    sockets = []
    for address in addresses:  # шлём с каждой сетевой карты: иначе Windows выберет не ту (например, VirtualBox)
        try:
            s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
            s.bind((address, 0))
            s.setsockopt(socket.IPPROTO_IP, socket.IP_MULTICAST_IF, socket.inet_aton(address))
            s.settimeout(0.2)
            s.sendto(probe, ("239.255.255.250", 3702))
            sockets.append(s)
        except OSError:
            pass

    prefixes = set()
    user_prefix = None
    if subnet:
        parts = subnet.replace(",", ".").replace(" ", "").strip(".").split(".")
        if len(parts) >= 3 and all(p.isdigit() for p in parts[:3]):
            user_prefix = ".".join(parts[:3])
            prefixes.add(user_prefix)
    local_prefixes = {address.rsplit(".", 1)[0] for address in addresses}
    prefixes |= local_prefixes
    if not user_prefix or user_prefix in local_prefixes:
        prefixes |= {"192.168.0", "192.168.1", "192.168.2", "192.168.31", "10.0.0"}

    found = {}
    unicast = None

    def sweep():
        for prefix in prefixes:
            for host in range(1, 255):
                try:
                    unicast.sendto(probe, (f"{prefix}.{host}", 3702))
                except OSError:
                    continue
                if host % 20 == 0:
                    time.sleep(0.001)

    try:
        unicast = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        try:
            unicast.setsockopt(socket.SOL_SOCKET, socket.SO_SNDBUF, 1 << 20)
        except OSError:
            pass
        unicast.settimeout(0.05)
        sweep()
        unicast.settimeout(0.2)
        end = time.time() + wait
        resent = False
        while time.time() < end:
            if not resent and time.time() > end - wait / 2:
                resent = True
                sweep()
            for s in sockets:
                try:
                    data, _ = s.recvfrom(65535)
                except OSError:
                    continue
                _discover_parse(data, found)
            try:
                data, _ = unicast.recvfrom(65535)
                _discover_parse(data, found)
            except OSError:
                pass
    finally:
        for s in sockets:
            s.close()
        if unicast is not None:
            unicast.close()
    return found


def rtsp_probe(url, user, password):
    try:
        c = av.open(with_credentials(url, user, password), options={"rtsp_transport": "tcp", "timeout": "4000000"},
                    timeout=6)
        ok = bool(c.streams.video)
        c.close()
        return "ok" if ok else "none"
    except av.error.HTTPUnauthorizedError:
        return "auth"
    except Exception:
        return "none"


def find_streams(host, port, user, password):
    """Находит потоки камеры: через ONVIF, плюс дополнительные объективы Jooan (ch01, ch02...),
    которые ONVIF не показывает. Возвращает (потоки, порт ONVIF)."""
    streams, used = [], port
    for p in [port] + [x for x in (8899, 80, 8000, 2020) if x != port]:
        o = Onvif(host, p, user, password)
        try:
            profiles = o.profiles()
        except OnvifError as e:
            if e.kind == "auth":
                raise
            continue
        used = p
        groups = {}
        for token, source, pixels in profiles:
            try:
                groups.setdefault(source, []).append((pixels, o.stream_uri(token)))
            except OnvifError:
                pass
        for items in groups.values():
            items.sort()
            streams.append({"name": f"канал {len(streams)}", "sd": items[0][1],
                            "hd": items[-1][1] if len(items) > 1 else None})
        break

    base, start = None, 0
    for s in streams:
        m = re.match(r"(rtsp://[^/]+/live/ch)(\d\d)_\d$", s["sd"])
        if m:
            base, start = m[1], max(start, int(m[2]) + 1)
    if not streams:
        base = f"rtsp://{host}:554/live/ch"
    if base:
        for n in range(start, 8):
            result = rtsp_probe(f"{base}{n:02d}_1", user, password)
            if result == "auth":
                raise OnvifError("неверный логин/пароль", "auth")
            if result != "ok":
                break
            streams.append({"name": f"канал {len(streams)}", "sd": f"{base}{n:02d}_1", "hd": f"{base}{n:02d}_0"})
    return streams, used


class Worker(threading.Thread):
    """Выполняет команды камерам по очереди (чтобы «стоп» не обогнал «поехали») и не тормозит окно."""

    def __init__(self, inbox, on_error):
        super().__init__(daemon=True)
        self.jobs, self.inbox, self.on_error = queue.Queue(), inbox, on_error
        self.start()

    def submit(self, fn, *args, done=None, what=""):
        self.jobs.put((fn, args, done, what))

    def run(self):
        while True:
            fn, args, done, what = self.jobs.get()
            try:
                result = fn(*args)
            except Exception as e:
                msg = f"{what}: {e}" if what else str(e)
                self.inbox.put(lambda m=msg: self.on_error(m))
                continue
            if done:
                self.inbox.put(lambda r=result, cb=done: cb(r))


# ---------------------------------------------------------------- настройки камер (cameras.json)

def hd_variant(url):
    return url[:-2] + "_0" if url.endswith("_1") else None


def load_config():
    try:
        cfg = json.loads(CONFIG.read_text(encoding="utf-8"))
    except FileNotFoundError:
        return {"cameras": []}
    if "cameras" in cfg:
        return cfg
    # старый формат: одна камера, общий логин и список потоков
    old = [s for s in cfg.get("streams", []) if s.get("url")]
    if not old:
        return {"cameras": []}
    first = old[0].get("name", "")
    cam_name = first.split(" - ")[0] if " - " in first else "Камера"
    return {"cameras": [{
        "name": cam_name,
        "host": urlsplit(old[0]["url"]).hostname or "",
        "onvif_port": cfg.get("onvif_port", 8899),
        "user": cfg.get("user", ""),
        "password": cfg.get("password", ""),
        "streams": [{"name": s.get("name", "").split(" - ", 1)[-1] or f"канал {i}", "sd": s["url"],
                     "hd": hd_variant(s["url"])} for i, s in enumerate(old)],
    }]}


def save_config(cfg):
    CONFIG.write_text(json.dumps(cfg, ensure_ascii=False, indent=4), encoding="utf-8")


# ---------------------------------------------------------------- звук

class AudioOut:
    """Проигрывает звук на колонки. Буфер маленький, чтобы звук не отставал от картинки."""

    def __init__(self):
        self.buf = bytearray()
        self.lock = threading.Lock()
        self.stream = None
        self.rate = None
        self.volume = 1.0

    def feed(self, samples, rate):
        if self.stream is None or rate != self.rate:
            self.close()
            self.rate = rate
            self.stream = sounddevice.RawOutputStream(samplerate=rate, channels=1, dtype="int16",
                                                      callback=self._callback, latency="low")
            self.stream.start()
        if self.volume != 1.0:
            samples = np.clip(samples.astype(np.float32) * self.volume, -32768, 32767).astype(np.int16)
        with self.lock:
            self.buf += samples.tobytes()
            limit = rate  # 0.5 с (2 байта на отсчёт)
            if len(self.buf) > limit:
                del self.buf[:len(self.buf) - limit // 2 // 2 * 2]

    def _callback(self, outdata, frames, time_info, status):
        n = len(outdata)
        with self.lock:
            chunk = bytes(self.buf[:n])
            del self.buf[:n]
        outdata[:len(chunk)] = chunk
        if len(chunk) < n:
            outdata[len(chunk):] = b"\x00" * (n - len(chunk))

    def clear(self):
        with self.lock:
            self.buf.clear()

    def close(self):
        if self.stream is not None:
            try:
                self.stream.stop()
                self.stream.close()
            except Exception:
                pass
        self.stream = None
        self.clear()


class AudioMux:
    """Звук одной камеры с несколькими каналами: играет тот канал, где реально что-то слышно
    (у двухобъективных камер микрофон один, а звук отдают оба потока)."""

    def __init__(self, out):
        self.out = out
        self.reset()

    def reset(self):
        self.level, self.current = {}, None

    def feed(self, index, samples, rate):
        rms = float(np.sqrt(np.mean(samples.astype(np.float32) ** 2))) if len(samples) else 0.0
        self.level[index] = self.level.get(index, rms) * 0.95 + rms * 0.05
        cur = self.current
        if cur is None or (index != cur and self.level[index] > self.level.get(cur, 0.0) * 2 + 20):
            self.current = cur = index
            self.out.clear()
        if index == cur:
            self.out.feed(samples, rate)


# ---------------------------------------------------------------- видео

def with_credentials(url, user, password):
    if not user or user.startswith("ВПИШИ"):
        return url
    parts = urlsplit(url)
    netloc = f"{quote(user, safe='')}:{quote(password, safe='')}@{parts.hostname}"
    if parts.port:
        netloc += f":{parts.port}"
    return urlunsplit(parts._replace(netloc=netloc))


def safe_filename(name):
    return re.sub(r'[<>:"/\\|?*\s·]+', "_", name).strip("_") or "camera"


def stamp():
    return datetime.datetime.now().strftime("%Y-%m-%d_%H-%M-%S")


class Stream(threading.Thread):
    """Читает RTSP в фоне: держит последний кадр, отдаёт звук, ищет движение и пишет видео в файл."""

    def __init__(self, camera, index, name, url_sd, url_hd, user, password, cfg=None):
        super().__init__(daemon=True)
        self.camera, self.index, self.name = camera, index, name
        self.cfg = cfg if cfg is not None else {}  # запись потока из cameras.json (там хранится «split»)
        self.url_sd, self.url_hd = url_sd, url_hd or None
        self.user, self.password = user, password
        self.hd = False
        self.frame, self.seq = None, 0
        self.status = "подключение..."
        self.lock = threading.Lock()
        self.running = True
        self.restart = False
        self.audio_out = None   # AudioMux камеры, если её звук включён
        self.has_audio = False
        self.rec_path = None    # куда писать (ставит окно); None - не писать
        self.recording = False
        self._rec = None
        # движение: сравниваем уменьшенные кадры - почти бесплатно, кадры всё равно уже декодированы
        self.motion_on = False
        self.motion_level = 0.012
        self.motion_at = 0.0
        self.quiet_until = 0.0
        self.seen_motion = 0.0
        self.last_alert = 0.0
        self._bg = None
        self._frames = 0
        self._hits = 0
        self.mask_version = 0
        self._keep = None       # где следить за движением (None - везде), в размере кадра для сравнения
        self.set_mask(self.cfg.get("mask"))

    # --- маска: сетка MASK_W x MASK_H на весь кадр, "1" - здесь движение не считаем
    def mask_cells(self):
        rows = self.cfg.get("mask") or []
        grid = np.zeros((MASK_H, MASK_W), bool)
        for r, line in enumerate(rows[:MASK_H]):
            grid[r, :len(line[:MASK_W])] = [ch == "1" for ch in line[:MASK_W]]
        return grid

    def set_mask(self, rows):
        if rows:
            self.cfg["mask"] = rows
        else:
            self.cfg.pop("mask", None)
        grid = self.mask_cells()
        if grid.any():
            full = np.repeat(np.repeat(grid, 90 // MASK_H, 0), 160 // MASK_W, 1)
            self._keep = ~full[MOTION_CLOCK_ROWS:]
        else:
            self._keep = None
        self.mask_version += 1

    def set_hd(self, on):
        self.hd = on and self.url_hd is not None
        self.status = "переключение..."
        self.restart = True

    def get(self):
        with self.lock:
            return self.frame, self.seq

    def run(self):
        while self.running:
            self.restart = False
            url = with_credentials(self.url_hd if self.hd else self.url_sd, self.user, self.password)
            try:
                self._play(url)
            except av.error.HTTPUnauthorizedError:
                self.status = "неверный логин/пароль"
            except Exception as e:
                self.status = f"нет связи: {type(e).__name__}"
            for _ in range(30):
                if not self.running or self.restart:
                    break
                time.sleep(0.1)

    def _play(self, url):
        container = av.open(url, options={"rtsp_transport": "tcp", "timeout": "5000000", "fflags": "nobuffer"},
                            timeout=8)
        try:
            video = container.streams.video[0]
            video.thread_type = "AUTO"
            audio = container.streams.audio[0] if container.streams.audio else None
            self.has_audio = audio is not None
            resampler = av.AudioResampler(format="s16", layout="mono") if audio else None
            self.status = ""
            self._bg = None
            self.quiet_until = time.time() + 3
            for packet in container.demux(*(s for s in (video, audio) if s)):
                if not self.running or self.restart:
                    break
                if packet.stream is audio:
                    out = self.audio_out
                    if out is not None:
                        for frame in packet.decode():
                            for f in resampler.resample(frame):
                                out.feed(self.index, f.to_ndarray().reshape(-1), f.sample_rate)
                    continue
                frames = packet.decode()
                if frames:
                    img = frames[-1].to_ndarray(format="bgr24")
                    with self.lock:
                        self.frame, self.seq = img, self.seq + 1
                    if self.motion_on:
                        self._check_motion(img)
                self._record(packet, video)
            else:
                self.status = "поток прервался"
        finally:
            self._stop_rec()
            self.rec_path = None
            container.close()

    def _check_motion(self, img):
        self._frames += 1
        if not self.motion_on or self._frames % 5:
            return
        small = cv2.resize(img, (160, 90), interpolation=cv2.INTER_AREA)
        gray = cv2.GaussianBlur(cv2.cvtColor(small, cv2.COLOR_BGR2GRAY), (5, 5), 0)[MOTION_CLOCK_ROWS:]  # без часов
        if self._bg is None or self._bg.shape != gray.shape:
            self._bg = gray.astype(np.float32)
            return
        diff = cv2.absdiff(gray, cv2.convertScaleAbs(self._bg)) > 25
        keep = self._keep
        if keep is None:
            changed = np.count_nonzero(diff) / diff.size
        else:
            area = np.count_nonzero(keep)
            changed = np.count_nonzero(diff & keep) / area if area else 0.0
        cv2.accumulateWeighted(gray, self._bg, 0.1)
        now = time.time()
        if now < self.quiet_until or now < self.camera.ptz_quiet_until:
            self._hits = 0
            return
        self._hits = self._hits + 1 if changed > self.motion_level else 0
        if self._hits >= 2:
            self.motion_at = now

    def _record(self, packet, video):
        if self._rec is None:
            if self.rec_path is None or not packet.is_keyframe or packet.dts is None:
                return
            out = av.open(str(self.rec_path), "w", format="mp4",
                          options={"movflags": "frag_keyframe+empty_moov"})
            self._rec = (out, out.add_stream_from_template(video), packet.dts)
            self.recording = True
        if self.rec_path is None:
            self._stop_rec()
            return
        out, ostream, base = self._rec
        if packet.dts is None or packet.pts is None:
            return
        packet.dts -= base
        packet.pts -= base
        packet.stream = ostream
        out.mux(packet)

    def _stop_rec(self):
        if self._rec:
            try:
                self._rec[0].close()
            except Exception:
                pass
        self._rec = None
        self.recording = False


class Camera:
    def __init__(self, cfg, audio):
        self.cfg = cfg
        self.name = cfg.get("name") or cfg.get("host") or "Камера"
        user, password = cfg.get("user", ""), cfg.get("password", "")
        self.onvif = Onvif(cfg.get("host", ""), int(cfg.get("onvif_port") or 8899), user, password)
        items = [s for s in cfg.get("streams", []) if s.get("sd")]
        self.streams = [Stream(self, i, self.name if len(items) == 1 else f"{self.name} · {s.get('name') or f'канал {i}'}",
                               s["sd"], s.get("hd"), user, password, cfg=s) for i, s in enumerate(items)]
        self.mux = AudioMux(audio) if audio else None
        self.sound_on = False
        self.info = None
        self.ptz = None   # есть ли поворот (узнаём в фоне: Onvif.nodes)
        self.ptz_quiet_until = 0.0


# ---------------------------------------------------------------- архив на карте камеры (DVRIP)

def _parse_time(text):
    try:
        return datetime.datetime.strptime(str(text), "%Y-%m-%d %H:%M:%S")
    except (TypeError, ValueError):
        return None


def _parse_when(date_text, time_text=""):
    """Дата/время из полей ввода: 21.11.2026 13:00, 2026-11-21 13:00 и т.п."""
    text = f"{str(date_text).strip()} {str(time_text).strip()}".strip()
    for fmt in ("%d.%m.%Y %H:%M:%S", "%d.%m.%Y %H:%M", "%Y-%m-%d %H:%M:%S", "%Y-%m-%d %H:%M",
                "%d.%m.%Y", "%Y-%m-%d"):
        try:
            return datetime.datetime.strptime(text, fmt)
        except ValueError:
            continue
    return None


def _file_tags(file):
    return re.findall(r"\[([A-Za-z])\]", str(file.get("FileName", "")))


def _xmmd5(password):
    alphabet = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz"
    digest = hashlib.md5(password.encode("utf-8")).digest()
    return "".join(alphabet[(a + b) % len(alphabet)] for a, b in zip(digest[0::2], digest[1::2]))[:8]


def _read_all(file, size):
    data = file.read(size)
    while len(data) < size:
        chunk = file.read(size - len(data))
        if not chunk:
            raise OSError("соединение закрыто")
        data += chunk
    return data


def _dvr_json(text):
    return json.JSONDecoder().raw_decode(text.replace("\x00", "").lstrip())[0]


class DvripError(Exception):
    pass


class Dvrip:
    """Мини-клиент архива Xiongmai (DVRIP, порт 34567): вход, список файлов, воспроизведение."""

    def __init__(self, host, user, password):
        self.host, self.user, self.password = host, user, password
        self.sock = socket.create_connection((host, DVRIP_PORT), timeout=8)
        self.sock.settimeout(10)
        self.io = self.sock.makefile("rwb", buffering=0)
        self.session, self.number = 0, 0
        self.lock = threading.Lock()
        self.login()

    def _send(self, kind, body):
        payload = body if isinstance(body, bytes) else json.dumps(body).encode("utf-8")
        with self.lock:
            self.number += 2
            self.io.write(DVRIP_HEADER.pack(0xFF, 0x01, self.session, self.number, 0, 0, kind, len(payload)) + payload)

    def _recv(self, kind):
        while True:
            magic, version, session, number, channel, fragment, ptype, length = DVRIP_HEADER.unpack(
                _read_all(self.io, DVRIP_HEADER.size))
            payload = _read_all(self.io, length) if length else b""
            if ptype == kind:
                return _dvr_json(payload.decode("utf-8", "replace"))

    def login(self):
        last = None
        for digest in (_xmmd5(self.password), hashlib.md5(self.password.encode("utf-8")).hexdigest()):
            self.session, self.number = 0, 0
            self._send(1000, {"EncryptType": "MD5", "LoginType": "DVRIP-Web",
                              "PassWord": digest, "UserName": self.user})
            reply = self._recv(1001)
            if reply.get("Ret") == 100:
                self.session = int(str(reply["SessionID"]), 16)
                return
            last = reply.get("Ret")
            if last in (205, 206):
                break
        self.close()
        raise DvripError(f"камера не пустила в архив (Ret {last}: {DVRIP_CODES.get(last, 'ошибка')})")

    def files(self, start, end):
        """Список файлов за период; камера отдаёт максимум 64 за раз - дочитываем страницами."""
        result, begin = [], start
        while True:
            self._send(1440, {"Name": "OPFileQuery", "SessionID": f"0x{self.session:08X}",
                              "OPFileQuery": {"BeginTime": begin.strftime("%Y-%m-%d %H:%M:%S"),
                                              "EndTime": end.strftime("%Y-%m-%d %H:%M:%S"),
                                              "Channel": 0, "StreamType": 0, "Type": "h264", "Event": "*"}})
            reply = self._recv(1441)
            chunk = reply.get("OPFileQuery") or []
            if not chunk:
                break
            seen = {f.get("FileName") for f in result}
            fresh = [f for f in chunk if f.get("FileName") not in seen]
            result.extend(fresh)
            ends = [_parse_time(f.get("EndTime")) for f in chunk]
            last_end = max((e for e in ends if e is not None), default=None)
            if not fresh or last_end is None or last_end + datetime.timedelta(seconds=1) >= end:
                break
            begin = last_end + datetime.timedelta(seconds=1)
        return result

    def start_stream(self, data_sock, begin, end, name=None, action="Start"):
        """Старт воспроизведения: команда в контрольное соединение, claim в отдельное."""
        playback = {"Action": action, "Parameter": {"TransMode": "TCP"},
                    "StartTime": begin.strftime("%Y-%m-%d %H:%M:%S"),
                    "EndTime": end.strftime("%Y-%m-%d %H:%M:%S")}
        if name:
            playback["Parameter"]["FileName"] = name
        body = {"Name": "OPPlayBack", "SessionID": f"0x{self.session:08X}", "OPPlayBack": playback}
        self._send(1420, body)
        payload = json.dumps(body).encode("utf-8")
        data_sock.sendall(DVRIP_HEADER.pack(0xFF, 0x01, self.session, 0, 0, 0, 1424, len(payload)) + payload)
        return data_sock.makefile("rb", buffering=0)

    def stop_playback(self):
        try:
            self._send(1420, {"Name": "OPPlayBack", "SessionID": f"0x{self.session:08X}",
                              "OPPlayBack": {"Action": "Stop"}})
        except (OSError, DvripError):
            pass

    def close(self):
        try:
            self.io.close()
        except OSError:
            pass
        try:
            self.sock.close()
        except OSError:
            pass


class ArchivePlayback(threading.Thread):
    """Смотрит запись прямо с камеры: поток H.264/H.265 -> кадры для окна архива."""

    def __init__(self, host, user, password, begin, end, on_status, dv=None):
        super().__init__(daemon=True)
        self.host, self.user, self.password = host, user, password
        self.begin, self.end = begin, end
        self.on_status = on_status
        self.frame, self.seq = None, 0
        self.when = begin
        self.lock = threading.Lock()
        self.running = True
        self.codec_name = None
        self.sock = self.stream_io = None
        self.dv = dv
        self.own = dv is None

    def get(self):
        with self.lock:
            return self.frame, self.seq, self.when

    def stop(self):
        self.running = False
        if self.own and self.dv is not None:
            try:
                self.dv.stop_playback()
            except (OSError, DvripError):
                pass
        for handle in (self.stream_io, self.sock):
            if handle is not None:
                try:
                    handle.close()
                except OSError:
                    pass

    @staticmethod
    def _codec(first):
        index = first.find(b"\x00\x00\x00\x01")
        if index >= 0 and index + 4 < len(first) and first[index + 4] in (0x40, 0x42, 0x44, 0x26, 0x28):
            return "hevc"
        return "h264"

    def run(self):
        codec = None
        try:
            if self.dv is None:
                self.dv = Dvrip(self.host, self.user, self.password)
                try:   # вдруг на камере висит прошлая сессия воспроизведения
                    self.dv.stop_playback()
                except (OSError, DvripError):
                    pass
                time.sleep(0.3)
            self.sock = socket.create_connection((self.host, DVRIP_PORT), timeout=10)
            self.sock.settimeout(8)
            self.stream_io = self.dv.start_stream(self.sock, self.begin, self.end)
            pending = b""
            while self.running:
                head = _read_all(self.stream_io, DVRIP_HEADER.size)
                _, _, _, _, _, _, ptype, length = DVRIP_HEADER.unpack(head)
                payload = _read_all(self.stream_io, length) if length else b""
                if ptype not in (1422, 1426) or not payload:
                    continue
                if codec is None:
                    # в начале потока служебный заголовок (16 байт), но при старте
                    # с середины файла его может не быть - ищем первый start code
                    pending += payload
                    index = pending.find(b"\x00\x00\x00\x01")
                    if index < 0:
                        if len(pending) > 1_000_000:
                            pending = b""
                        continue
                    data = pending[index:]
                    pending = b""
                    self.codec_name = self._codec(data)
                    codec = av.CodecContext.create(self.codec_name, "r")
                else:
                    data = payload
                try:
                    for packet in codec.parse(data):
                        for frame in codec.decode(packet):
                            image = frame.to_ndarray(format="bgr24")
                            with self.lock:
                                self.frame = image
                                self.seq += 1
                                self.when = self.begin + datetime.timedelta(seconds=float(frame.time or 0))
                except av.error.InvalidDataError:
                    continue   # первый неполный кадр после перемотки - не повод падать
        except socket.timeout:
            if self.running:
                self.on_status("конец записи")
        except Exception as error:
            if self.running:
                self.on_status(f"архив: {error}")
        finally:
            self.running = False
            for handle in (self.stream_io, self.sock):
                if handle is not None:
                    try:
                        handle.close()
                    except OSError:
                        pass
            if self.own and self.dv is not None:
                try:
                    self.dv.stop_playback()
                except (OSError, DvripError):
                    pass
                self.dv.close()


# ---------------------------------------------------------------- архив CAM720 / TUTK

def _cam720_dir():
    for d in TUTK_DLL_DIRS:
        if (d / "IOTCAPIs.dll").exists() and (d / "AVAPIs.dll").exists():
            return d
    return None


def _cam720_decrypt(b64_text):
    if not b64_text:
        return ""
    try:
        ct = base64.b64decode(b64_text)
        bcrypt = ctypes.windll.bcrypt
        alg = ctypes.c_void_p()
        if bcrypt.BCryptOpenAlgorithmProvider(ctypes.byref(alg), "AES", None, 0) != 0:
            return ""
        try:
            mode = "ChainingModeECB".encode("utf-16-le") + b"\x00\x00"
            bcrypt.BCryptSetProperty(alg, "ChainingMode", mode, len(mode), 0)
            hkey = ctypes.c_void_p()
            key = b"12312zczxczxcxzx"
            if bcrypt.BCryptGenerateSymmetricKey(alg, ctypes.byref(hkey), None, 0, key, len(key), 0) != 0:
                return ""
            try:
                out = ctypes.create_string_buffer(len(ct))
                cb = ctypes.c_ulong()
                if bcrypt.BCryptDecrypt(hkey, ct, len(ct), None, None, 0, out, len(ct), ctypes.byref(cb), 0) != 0:
                    return ""
                return out.raw[:cb.value].rstrip(b"\x00").decode("utf-8", "replace")
            finally:
                bcrypt.BCryptDestroyKey(hkey)
        finally:
            bcrypt.BCryptCloseAlgorithmProvider(alg, 0)
    except Exception:
        return ""


def _cam720_device_info(host):
    """Читает UID и пароль TUTK из кэша CAM720VmsTools для указанного IP (если есть)."""
    for d in TUTK_DLL_DIRS:
        cache = d / "appConfigure" / "DeviceMessage" / "LanDeviceListCache.json"
        if cache.exists():
            break
    else:
        return None
    try:
        items = json.loads(cache.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return None
    for item in items:
        if item.get("ip") == host and item.get("uid"):
            return {
                "uid": item["uid"],
                "user": _cam720_decrypt(item.get("account", "")) or "admin",
                "password": _cam720_decrypt(item.get("pwd", "")),
            }
    return None


def _tutk_run(args, timeout=15):
    dll_dir = _cam720_dir()
    if dll_dir is None or not TUTK_BRIDGE.exists():
        raise DvripError("нет tutk_bridge.exe или CAM720VmsTools")
    flags = getattr(subprocess, "CREATE_NO_WINDOW", 0)
    proc = subprocess.run(
        [str(TUTK_BRIDGE), str(dll_dir), *args],
        capture_output=True, text=True, timeout=timeout, creationflags=flags
    )
    if proc.returncode != 0:
        err = (proc.stderr or "").strip() or f"код {proc.returncode}"
        raise DvripError(f"TUTK: {err}")
    return proc.stdout


def tutk_discover_uid(host):
    for line in _tutk_run(["discover"], timeout=8).splitlines():
        parts = line.strip().split("\t")
        if len(parts) >= 2 and parts[1] == host:
            return parts[0]
    return None


def tutk_files(uid, user, password, start, end):
    """Список записей с камеры CAM720/JA-A1K за период [start, end] через TUTK."""
    day = start.replace(hour=0, minute=0, second=0, microsecond=0)
    end_day = end.replace(hour=0, minute=0, second=0, microsecond=0)
    result = []
    seen = set()
    while day <= end_day:
        ts = int(day.timestamp())
        out = _tutk_run(["list", uid, user, password, str(ts)], timeout=20)
        for line in out.splitlines():
            parts = line.strip().split("\t")
            if len(parts) < 2:
                continue
            try:
                rts = int(parts[0])
                dur = int(parts[1])
            except ValueError:
                continue
            if rts in seen or dur <= 0:
                continue
            seen.add(rts)
            b = datetime.datetime.fromtimestamp(rts)
            e = b + datetime.timedelta(seconds=dur)
            if e < start or b > end:
                continue
            result.append({
                "BeginTime": b.strftime("%Y-%m-%d %H:%M:%S"),
                "EndTime": e.strftime("%Y-%m-%d %H:%M:%S"),
                "FileName": f"[R]tutk_{rts}",
                "tutk_ts": rts,
                "tutk_dur": dur,
            })
        day += datetime.timedelta(days=1)
    result.sort(key=lambda f: f["BeginTime"])
    return result


class TutkPlayback(threading.Thread):
    """Воспроизведение архива с камеры CAM720/JA-A1K через tutk_bridge.exe (1 или 2 потока + скорость)."""

    def __init__(self, uid, user, password, begin, end, on_status, channel=2, speed=1):
        super().__init__(daemon=True)
        self.uid, self.user, self.password = uid, user, password
        self.begin, self.end = begin, end
        self.on_status = on_status
        self.channel = channel
        self.speed = speed
        self.frames = {}
        self.seq = 0
        self.when = begin
        self.lock = threading.Lock()
        self.running = True
        self.proc = None

    def get(self):
        with self.lock:
            if not self.frames:
                return None, self.seq, self.when
            if len(self.frames) == 1:
                return next(iter(self.frames.values())), self.seq, self.when
            f0 = self.frames.get(0)
            f1 = self.frames.get(1)
            if f0 is None or f1 is None:
                return f0 if f0 is not None else f1, self.seq, self.when
            # Склеиваем 2 потока рядом (одинаковой высоты) для одновременного просмотра
            if f0.shape[0] != f1.shape[0]:
                h = min(f0.shape[0], f1.shape[0])
                f0 = cv2.resize(f0, (max(1, int(f0.shape[1] * h / f0.shape[0])), h), interpolation=cv2.INTER_AREA)
                f1 = cv2.resize(f1, (max(1, int(f1.shape[1] * h / f1.shape[0])), h), interpolation=cv2.INTER_AREA)
            return np.hstack((f0, f1)), self.seq, self.when

    def stop(self):
        self.running = False
        proc, self.proc = self.proc, None
        if proc is not None:
            try:
                proc.terminate()
            except OSError:
                pass

    def run(self):
        dll_dir = _cam720_dir()
        if dll_dir is None or not TUTK_BRIDGE.exists():
            if self.running:
                self.on_status("архив: нет tutk_bridge.exe или CAM720VmsTools")
            return
        try:
            ts = int(self.begin.timestamp())
            flags = getattr(subprocess, "CREATE_NO_WINDOW", 0)
            self.proc = subprocess.Popen(
                [str(TUTK_BRIDGE), str(dll_dir), "play", self.uid, self.user, self.password,
                 str(ts), str(self.channel), str(self.speed)],
                stdout=subprocess.PIPE, stderr=subprocess.PIPE, creationflags=flags
            )
            codecs = {}
            stdout = self.proc.stdout
            hdr_struct = struct.Struct("<III")
            pts0 = None
            while self.running:
                hdr = stdout.read(12)
                if len(hdr) < 12:
                    break
                size, pts, flags_val = hdr_struct.unpack(hdr)
                ch_id = (flags_val >> 8) & 0xFF
                if size <= 0 or size > 4_000_000:
                    break
                data = _read_all(stdout, size)
                if pts0 is None and pts > 0:
                    pts0 = pts
                codec = codecs.get(ch_id)
                if codec is None:
                    codec = codecs[ch_id] = av.CodecContext.create("h264", "r")
                try:
                    for packet in codec.parse(data):
                        for frame in codec.decode(packet):
                            image = frame.to_ndarray(format="bgr24")
                            if pts > 1_000_000_000:
                                cur_when = datetime.datetime.fromtimestamp(pts)
                            elif pts0 and pts >= pts0:
                                cur_when = self.begin + datetime.timedelta(seconds=pts - pts0)
                            else:
                                cur_when = self.begin
                            with self.lock:
                                self.frames[ch_id] = image
                                self.seq += 1
                                self.when = cur_when
                except av.error.InvalidDataError:
                    continue
        except Exception as error:
            if self.running:
                self.on_status(f"архив: {error}")
        finally:
            self.running = False
            self.stop()


# ---------------------------------------------------------------- окно

class FLASHWINFO(ctypes.Structure):
    _fields_ = [("cbSize", ctypes.c_uint), ("hwnd", ctypes.c_void_p), ("dwFlags", ctypes.c_uint),
                ("uCount", ctypes.c_uint), ("dwTimeout", ctypes.c_uint)]


def flash_taskbar(root):
    """Мигает кнопкой окна на панели задач, пока окно не откроют."""
    try:
        hwnd = int(root.wm_frame(), 16)
        info = FLASHWINFO(ctypes.sizeof(FLASHWINFO), hwnd, 3 | 12, 0, 0)  # FLASHW_ALL | FLASHW_TIMERNOFG
        ctypes.windll.user32.FlashWindowEx(ctypes.byref(info))
    except Exception:
        pass


class Tile:
    """Один поток на экране: картинка, цифровой зум мышью, подписи."""

    def __init__(self, app, stream, part=0):
        self.app, self.stream, self.part = app, stream, part
        self.id = f"{stream.url_sd}#{part}"
        # какая часть кадра показывается: поток с двумя камерами в одной картинке делится пополам
        split = stream.cfg.get("split")
        self.base = {"v": ((0, 0, 1, 0.5), (0, 0.5, 1, 1)), "h": ((0, 0, 0.5, 1), (0.5, 0, 1, 1))
                     }.get(split, ((0, 0, 1, 1),))[part]
        suffix = {"v": (" (верх)", " (низ)"), "h": (" (слева)", " (справа)")}.get(split)
        self.title = stream.name + (suffix[part] if suffix else "")
        self.moving_from = None
        c = self.canvas = tk.Canvas(app.video, bg="black", width=320, height=180, cursor="crosshair",
                                    takefocus=True, highlightthickness=2, highlightbackground="black")
        self.image_item = c.create_image(0, 0, anchor="nw")
        self.photo = None
        self.roi = [0.0, 0.0, 1.0, 1.0]
        self.view = None
        self.last_seq = -1
        self.dirty = True
        self.drag_from = self.rect = self.pan_from = None
        self.pan_moved = False
        self.label_state = {}
        self.mask_state = None   # что сейчас нарисовано поверх картинки в режиме маски
        self.mask_paint = None   # True - закрашиваем, False - стираем, None - не рисуем
        self.mask_last = None

        def label(color, anchor):
            return (c.create_text(0, 0, fill="black", anchor=anchor, font=("Segoe UI", 10, "bold")),
                    c.create_text(0, 0, fill=color, anchor=anchor, font=("Segoe UI", 10, "bold")))
        self.name_lbl = label("white", "sw")
        self.badge_lbls = [label(color, "ne") for color in ("#ff4d4d", ORANGE, "#7fd47f", "white")]

        c.bind("<ButtonPress-1>", self.on_press)
        c.bind("<B1-Motion>", self.on_drag)
        c.bind("<ButtonRelease-1>", self.on_release)
        c.bind("<Double-Button-1>", lambda e: app.toggle_solo(self))
        c.bind("<ButtonPress-3>", self.on_pan_start)
        c.bind("<B3-Motion>", self.on_pan)
        c.bind("<ButtonRelease-3>", self.on_pan_end)
        c.bind("<MouseWheel>", self.on_wheel)
        c.bind("<Configure>", lambda e: self.invalidate())

    @property
    def camera(self):
        return self.stream.camera

    def invalidate(self):
        self.dirty = True

    def _set_label(self, pair, canvas, x, y, text):
        # подписи меняются редко - не дёргаем Tk, пока ничего не изменилось
        state = (x, y, text)
        if self.label_state.get(pair[0]) == state:
            return
        self.label_state[pair[0]] = state
        shadow, main = pair
        canvas.coords(shadow, x + 1, y + 1)
        canvas.coords(main, x, y)
        canvas.itemconfigure(shadow, text=text)
        canvas.itemconfigure(main, text=text)

    def crop(self, frame):
        h, w = frame.shape[:2]
        bx0, by0, bx1, by1 = self.base
        rx0, ry0, rx1, ry1 = self.roi
        x0, x1 = bx0 + rx0 * (bx1 - bx0), bx0 + rx1 * (bx1 - bx0)
        y0, y1 = by0 + ry0 * (by1 - by0), by0 + ry1 * (by1 - by0)
        ya, xa = int(y0 * h), int(x0 * w)
        return frame[ya:max(int(y1 * h), ya + 1), xa:max(int(x1 * w), xa + 1)]

    def update(self):
        c = self.canvas
        cw, ch = c.winfo_width(), c.winfo_height()
        if cw < 10 or ch < 10:
            return
        frame, seq = self.stream.get()
        if seq != self.last_seq or self.dirty:
            self.last_seq, self.dirty = seq, False
            if frame is None:
                c.itemconfigure(self.image_item, image="")
                self.photo, self.view = None, None
            else:
                part = self.crop(frame)
                ph, pw = part.shape[:2]
                s = min(cw / pw, ch / ph)
                dw, dh = max(1, round(pw * s)), max(1, round(ph * s))
                img = cv2.resize(part, (dw, dh), interpolation=cv2.INTER_AREA if s < 1 else cv2.INTER_LINEAR)
                pil = Image.fromarray(cv2.cvtColor(img, cv2.COLOR_BGR2RGB))
                if self.photo is None or self.photo.width() != dw or self.photo.height() != dh:
                    self.photo = ImageTk.PhotoImage(pil)
                    c.itemconfigure(self.image_item, image=self.photo)
                else:
                    self.photo.paste(pil)  # тот же холст, меняем только пиксели - без разбора формата в Tk
                ox, oy = (cw - dw) // 2, (ch - dh) // 2
                c.coords(self.image_item, ox, oy)
                self.view = (ox, oy, dw, dh)

        # Подписи: имя внизу слева, значки справа сверху - часы камеры (слева сверху) не закрываем
        ox, oy, dw, dh = self.view or (0, 0, cw, ch)
        s = self.stream
        mark = "  ·  управление" if self.app.selected is self else ""
        self._set_label(self.name_lbl, c, ox + 8, oy + dh - 6,
                        self.title + mark + (f"  [{s.status}]" if s.status else ""))
        zoom = 1 / (self.roi[2] - self.roi[0])
        moving = s.motion_on and time.time() - s.motion_at < MOTION_BADGE
        badges = ["● ЗАПИСЬ" if s.rec_path else "",
                  "● ДВИЖЕНИЕ" if moving else "",
                  "♪ ЗВУК" if s.camera.sound_on else "",
                  "  ".join(t for t in ("PTZ" if s.camera.ptz else "",
                                        "HD" if s.hd else "",
                                        f"×{zoom:.1f}" if zoom > 1.01 else "") if t)]
        y = oy + 6
        for pair, text in zip(self.badge_lbls, badges):
            self._set_label(pair, c, ox + dw - 8, y, text)
            if text:
                y += 20
        border = ACCENT if self.app.selected is self else ORANGE if moving else "black"
        if self.label_state.get("border") != border:
            self.label_state["border"] = border
            c.configure(highlightbackground=border)
        self.draw_mask()

    # --- маска движения: рисуется только пока её редактируют, в остальное время ничего не стоит
    def frame_to_screen(self, fx, fy):
        """Доля всего кадра -> точка на экране (с учётом половинки и зума)."""
        ox, oy, dw, dh = self.view
        bx0, by0, bx1, by1 = self.base
        rx0, ry0, rx1, ry1 = self.roi
        u = ((fx - bx0) / (bx1 - bx0) - rx0) / (rx1 - rx0)
        v = ((fy - by0) / (by1 - by0) - ry0) / (ry1 - ry0)
        return ox + min(max(u, 0.0), 1.0) * dw, oy + min(max(v, 0.0), 1.0) * dh

    def draw_mask(self):
        c = self.canvas
        editing = self.app.mask_tile is self and self.view is not None
        state = (self.view, tuple(self.roi), self.stream.mask_version) if editing else None
        if state == self.mask_state:
            return
        self.mask_state = state
        c.delete("mask")
        if not editing:
            return
        grid = self.stream.mask_cells()
        for r in range(MASK_H):
            # подряд идущие закрашенные клетки - одним прямоугольником, чтобы не плодить тысячи объектов
            col = 0
            while col < MASK_W:
                if not grid[r, col]:
                    col += 1
                    continue
                end = col
                while end < MASK_W and grid[r, end]:
                    end += 1
                x0, y0 = self.frame_to_screen(col / MASK_W, r / MASK_H)
                x1, y1 = self.frame_to_screen(end / MASK_W, (r + 1) / MASK_H)
                if x1 > x0 and y1 > y0:
                    c.create_rectangle(x0, y0, x1, y1, fill="#e0403a", stipple="gray50", outline="", tags="mask")
                col = end
        # полоса с часами камеры - там движение не ищется никогда
        clock = MOTION_CLOCK_ROWS / 90
        x0, y0 = self.frame_to_screen(0, 0)
        x1, y1 = self.frame_to_screen(1, clock)
        if y1 > y0:
            c.create_rectangle(x0, y0, x1, y1, fill="#808080", stipple="gray25", outline="", tags="mask")
        ox, oy, dw, dh = self.view
        for col in range(1, MASK_W):
            x, _ = self.frame_to_screen(col / MASK_W, 0)
            if ox < x < ox + dw:
                c.create_line(x, oy, x, oy + dh, fill="#5a5f66", tags="mask")
        for r in range(1, MASK_H):
            _, y = self.frame_to_screen(0, r / MASK_H)
            if oy < y < oy + dh:
                c.create_line(ox, y, ox + dw, y, fill="#5a5f66", tags="mask")
        c.tag_raise("mask", self.image_item)

    def mask_cell_at(self, x, y):
        p = self.to_frame(x, y)
        if not p:
            return None
        bx0, by0, bx1, by1 = self.base
        fx, fy = bx0 + p[0] * (bx1 - bx0), by0 + p[1] * (by1 - by0)
        return min(int(fy * MASK_H), MASK_H - 1), min(int(fx * MASK_W), MASK_W - 1)

    def mask_stroke(self, x, y):
        """Закрашивает (или стирает) клетки под мышью; между двумя событиями мыши - по линии, без пропусков."""
        grid = self.stream.mask_cells()
        last = self.mask_last or (x, y)
        steps = max(1, int(max(abs(x - last[0]), abs(y - last[1])) / 3))
        changed = False
        for i in range(steps + 1):
            cell = self.mask_cell_at(last[0] + (x - last[0]) * i / steps, last[1] + (y - last[1]) * i / steps)
            if cell and grid[cell] != self.mask_paint:
                grid[cell] = self.mask_paint
                changed = True
        self.mask_last = (x, y)
        if changed:
            rows = ["".join("1" if v else "0" for v in row) for row in grid]
            self.stream.set_mask(rows if grid.any() else None)

    def mask_begin(self, e, paint):
        self.mask_paint, self.mask_last = paint, None
        self.mask_stroke(e.x, e.y)

    def mask_end(self):
        if self.mask_paint is not None:
            self.mask_paint = self.mask_last = None
            self.app.save_config_quiet()

    # --- координаты: точка на экране -> доля кадра
    def to_frame(self, x, y):
        if not self.view:
            return None
        ox, oy, dw, dh = self.view
        u = min(max((x - ox) / dw, 0.0), 1.0)
        v = min(max((y - oy) / dh, 0.0), 1.0)
        x0, y0, x1, y1 = self.roi
        return x0 + u * (x1 - x0), y0 + v * (y1 - y0)

    def set_roi(self, x0, y0, x1, y1):
        w, h = max(x1 - x0, MIN_ROI), max(y1 - y0, MIN_ROI)
        if w >= 1 and h >= 1:
            self.roi = [0.0, 0.0, 1.0, 1.0]
        else:
            w, h = min(w, 1.0), min(h, 1.0)
            cx, cy = (x0 + x1) / 2, (y0 + y1) / 2
            x0 = min(max(cx - w / 2, 0.0), 1.0 - w)
            y0 = min(max(cy - h / 2, 0.0), 1.0 - h)
            self.roi = [x0, y0, x0 + w, y0 + h]
        self.invalidate()

    def reset_zoom(self):
        self.set_roi(0, 0, 1, 1)

    # --- мышь
    def on_press(self, e):
        self.app.select(self)
        if e.state & 0x4:  # Ctrl: тащим квадрат на другое место
            self.moving_from = True
            self.canvas.configure(cursor="fleur")
            return
        if self.app.mask_tile is not None:  # режим маски: левая кнопка закрашивает
            if self.app.mask_tile is not self:
                self.app.edit_mask(self)
            self.mask_begin(e, True)
            return
        self.drag_from = (e.x, e.y)

    def on_drag(self, e):
        if self.moving_from:
            return
        if self.mask_paint is not None:
            self.mask_stroke(e.x, e.y)
            return
        if not self.drag_from:
            return
        if self.rect is None:
            self.rect = self.canvas.create_rectangle(*self.drag_from, e.x, e.y, outline=ACCENT, width=2, dash=(4, 2))
        self.canvas.coords(self.rect, *self.drag_from, e.x, e.y)

    def on_release(self, e):
        if self.moving_from:
            self.moving_from = None
            self.canvas.configure(cursor="crosshair")
            target = self.canvas.winfo_containing(e.x_root, e.y_root)
            other = next((t for t in self.app.tiles if t.canvas is target), None)
            if other is not None and other is not self:
                self.app.swap_tiles(self, other)
            return
        if self.mask_paint is not None:
            self.mask_end()
            return
        start, self.drag_from = self.drag_from, None
        if self.rect is not None:
            self.canvas.delete(self.rect)
            self.rect = None
        if start and abs(e.x - start[0]) > 8 and abs(e.y - start[1]) > 8:
            a, b = self.to_frame(*start), self.to_frame(e.x, e.y)
            if a and b:
                self.set_roi(min(a[0], b[0]), min(a[1], b[1]), max(a[0], b[0]), max(a[1], b[1]))

    def on_wheel(self, e):
        p = self.to_frame(e.x, e.y)
        if not p:
            return
        k = 0.8 if e.delta > 0 else 1.25
        x0, y0, x1, y1 = self.roi
        px, py = p
        self.set_roi(px - (px - x0) * k, py - (py - y0) * k, px + (x1 - px) * k, py + (y1 - py) * k)

    def on_pan_start(self, e):
        if self.app.mask_tile is not None:  # режим маски: правая кнопка стирает
            self.app.select(self)
            if self.app.mask_tile is not self:
                self.app.edit_mask(self)
            self.mask_begin(e, False)
            return
        self.pan_from, self.pan_moved = (e.x, e.y), False

    def on_pan(self, e):
        if self.mask_paint is not None:
            self.mask_stroke(e.x, e.y)
            return
        if not self.pan_from or not self.view:
            return
        dx, dy = e.x - self.pan_from[0], e.y - self.pan_from[1]
        if abs(dx) + abs(dy) < 3:
            return
        self.pan_from, self.pan_moved = (e.x, e.y), True
        _, _, dw, dh = self.view
        x0, y0, x1, y1 = self.roi
        sx, sy = -dx / dw * (x1 - x0), -dy / dh * (y1 - y0)
        self.set_roi(x0 + sx, y0 + sy, x1 + sx, y1 + sy)

    def on_pan_end(self, e):
        if self.mask_paint is not None:
            self.mask_end()
            return
        if not self.pan_moved:
            self.reset_zoom()
        self.pan_from = None


class SettingsDialog(tk.Toplevel):
    """Окно «Камеры»: поиск в сети, логин/пароль для каждой камеры, поиск её потоков."""

    FIELDS = (("Название", "name"), ("IP-адрес", "host"), ("Порт ONVIF", "onvif_port"),
              ("Логин", "user"), ("Пароль", "password"))

    def __init__(self, app):
        super().__init__(app.root)
        self.app = app
        self.title("LiteCam - камеры")
        self.configure(bg=BG)
        self.transient(app.root)
        self.cams = copy.deepcopy(app.config.get("cameras", []))
        self.current = None
        self.loading = False
        self.busy = False
        self.jobs = queue.Queue()

        body = ttk.Frame(self, padding=12)
        body.pack(fill="both", expand=True)
        left = ttk.Frame(body)
        left.grid(row=0, column=0, sticky="ns")
        ttk.Label(left, text="Камеры").pack(anchor="w")
        self.cam_list = self.listbox(left, height=12, width=30)
        self.cam_list.pack(fill="y", expand=True)
        self.cam_list.bind("<<ListboxSelect>>", lambda e: self.on_select())
        ttk.Button(left, text="Найти камеры в сети", command=self.discover).pack(fill="x", pady=(8, 0))
        ttk.Button(left, text="Добавить по IP-адресу", command=self.add_by_ip).pack(fill="x", pady=2)
        ttk.Button(left, text="Удалить камеру", command=self.remove_camera).pack(fill="x")

        right = ttk.Frame(body, padding=(16, 0, 0, 0))
        right.grid(row=0, column=1, sticky="nsew")
        right.columnconfigure(1, weight=1)
        self.vars = {}
        for r, (title, key) in enumerate(self.FIELDS):
            ttk.Label(right, text=title).grid(row=r, column=0, sticky="w", pady=2, padx=(0, 8))
            var = self.vars[key] = tk.StringVar()
            entry = ttk.Entry(right, textvariable=var, width=34, show="•" if key == "password" else "")
            entry.grid(row=r, column=1, sticky="ew", pady=2)
            if key == "password":
                self.pw_entry = entry
            var.trace_add("write", lambda *a: self.commit())
        self.show_pw = tk.BooleanVar()
        ttk.Checkbutton(right, text="показать пароль", variable=self.show_pw,
                        command=lambda: self.pw_entry.configure(show="" if self.show_pw.get() else "•")
                        ).grid(row=5, column=1, sticky="w")
        ttk.Button(right, text="Найти потоки этой камеры", style="Accent.TButton",
                   command=self.find_streams).grid(row=6, column=0, columnspan=2, sticky="ew", pady=(10, 6))
        ttk.Label(right, text="Потоки (то, что будет на экране)").grid(row=7, column=0, columnspan=2, sticky="w")
        self.stream_list = self.listbox(right, height=6)
        self.stream_list.grid(row=8, column=0, columnspan=2, sticky="nsew")
        row = ttk.Frame(right)
        row.grid(row=9, column=0, columnspan=2, sticky="ew", pady=(4, 0))
        ttk.Button(row, text="Добавить адрес вручную", command=self.add_stream_url).pack(side="left")
        ttk.Button(row, text="Удалить поток", command=self.remove_stream).pack(side="left", padx=4)
        ttk.Button(row, text="Две камеры в потоке: делить", command=self.cycle_split).pack(side="left")

        self.status = ttk.Label(body, style="Muted.TLabel", wraplength=640, justify="left", padding=(0, 10, 0, 0),
                                text="«Найти камеры в сети» → выбери камеру → впиши логин и пароль (как в приложении камеры, "
                                     "раздел RTSP/ONVIF) → «Найти потоки» → «Сохранить».")
        self.status.grid(row=1, column=0, columnspan=2, sticky="ew")
        bottom = ttk.Frame(body, padding=(0, 10, 0, 0))
        bottom.grid(row=2, column=0, columnspan=2, sticky="e")
        ttk.Button(bottom, text="Сохранить", style="Accent.TButton", command=self.save).pack(side="left")
        ttk.Button(bottom, text="Отмена", command=self.destroy).pack(side="left", padx=(6, 0))

        self.refresh_cams(select=0 if self.cams else None)
        self.after(100, self.poll)
        # без grab: окно настроек не блокирует главное окно, даже если окажется позади
        self.lift()
        self.attributes("-topmost", True)
        self.after(400, lambda: self.winfo_exists() and self.attributes("-topmost", False))
        self.focus_force()
        self.bind("<Escape>", lambda e: self.destroy())
        self.protocol("WM_DELETE_WINDOW", self.destroy)

    @staticmethod
    def listbox(parent, **kw):
        return tk.Listbox(parent, bg=PANEL, fg=FG, selectbackground=ACCENT, borderwidth=0, highlightthickness=0,
                          activestyle="none", exportselection=False, font=("Segoe UI", 9), **kw)

    def say(self, text, error=False):
        self.status.configure(text=text, foreground="#ff8080" if error else MUTED)

    def poll(self):
        while True:
            try:
                self.jobs.get_nowait()()
            except queue.Empty:
                break
        if self.winfo_exists():
            self.after(100, self.poll)

    def run_bg(self, what, fn, done):
        if self.busy:
            self.say("Подожди, предыдущий поиск ещё идёт...")
            return
        self.busy = True
        self.say(what)

        def job():
            try:
                result = fn()
                self.jobs.put(lambda: done(result))
            except OnvifError as e:
                self.jobs.put(lambda m=str(e): self.say(f"Не получилось: {m}", error=True))
            except Exception as e:
                self.jobs.put(lambda m=f"{type(e).__name__}: {e}": self.say(f"Ошибка: {m}", error=True))
            finally:
                self.jobs.put(lambda: setattr(self, "busy", False))
        threading.Thread(target=job, daemon=True).start()

    # --- список камер
    def refresh_cams(self, select=None):
        self.cam_list.delete(0, "end")
        for c in self.cams:
            n = len(c.get("streams", []))
            self.cam_list.insert("end", f"{c.get('name') or c.get('host')}   ({n} пот.)" if n else
                                 f"{c.get('name') or c.get('host')}   (потоков нет)")
        if select is not None and self.cams:
            self.cam_list.selection_clear(0, "end")
            self.cam_list.selection_set(select)
            self.cam_list.see(select)
            self.on_select()
        elif not self.cams:
            self.current = None
            self.load_fields(None)

    def on_select(self):
        sel = self.cam_list.curselection()
        if sel:
            self.current = sel[0]
            self.load_fields(self.cams[self.current])

    def load_fields(self, cam):
        self.loading = True
        for _, key in self.FIELDS:
            self.vars[key].set(str(cam.get(key, "")) if cam else "")
        self.loading = False
        self.refresh_streams()

    def commit(self):
        if self.loading or self.current is None:
            return
        cam = self.cams[self.current]
        for _, key in self.FIELDS:
            value = self.vars[key].get().strip()
            if key == "onvif_port":
                value = int(value) if value.isdigit() else 8899
            cam[key] = value
        label = f"{cam.get('name') or cam.get('host')}   ({len(cam.get('streams', []))} пот.)"
        self.cam_list.delete(self.current)
        self.cam_list.insert(self.current, label)
        self.cam_list.selection_set(self.current)

    def refresh_streams(self):
        self.stream_list.delete(0, "end")
        if self.current is None:
            return
        for s in self.cams[self.current].get("streams", []):
            path = urlsplit(s["sd"]).path or s["sd"]
            split = {"v": "   [делится: верх/низ]", "h": "   [делится: лево/право]"}.get(s.get("split"), "")
            self.stream_list.insert("end", f"{s.get('name')}:  {path}" + ("   (+ HD)" if s.get("hd") else "") + split)

    def default_user(self):
        users = [c.get("user") for c in self.cams if c.get("user")]
        return users[-1] if users else "admin"

    def discover(self):
        self.commit()
        self.run_bg("Ищу камеры в сети (несколько секунд)...", discover, self.discovered)

    def discovered(self, found):
        known = {c.get("host") for c in self.cams}
        new = [h for h in sorted(found, key=lambda h: tuple(int(x) for x in h.split("."))) if h not in known]
        for host in new:
            self.cams.append({"name": f"Камера {host}", "host": host, "onvif_port": found[host],
                              "user": self.default_user(), "password": "", "streams": []})
        if not found:
            self.say("Камеры не ответили. Проверил свою сеть и типовые подсети "
                     "(192.168.0, 192.168.1, 192.168.2, 192.168.31, 10.0.0). "
                     "Можно добавить камеру вручную - кнопка «Добавить по IP-адресу».",
                     error=True)
            return
        self.refresh_cams(select=len(self.cams) - len(new) if new else None)
        self.say(f"Найдено камер: {len(found)}, новых: {len(new)}."
                 + (" Для каждой новой впиши пароль и нажми «Найти потоки этой камеры»." if new else ""))

    def add_by_ip(self):
        ip = simpledialog.askstring("Добавить камеру", "IP-адрес камеры (например 192.168.1.105):", parent=self)
        if not ip:
            return
        ip = ip.strip()
        if not re.fullmatch(r"\d+\.\d+\.\d+\.\d+", ip):
            self.say("Это не похоже на IP-адрес.", error=True)
            return
        self.commit()
        self.cams.append({"name": f"Камера {ip}", "host": ip, "onvif_port": 8899,
                          "user": self.default_user(), "password": "", "streams": []})
        self.refresh_cams(select=len(self.cams) - 1)
        self.say("Впиши пароль и нажми «Найти потоки этой камеры».")

    def remove_camera(self):
        if self.current is None:
            return
        cam = self.cams[self.current]
        if messagebox.askyesno("Удалить камеру", f"Удалить «{cam.get('name')}» из списка?", parent=self):
            del self.cams[self.current]
            self.current = None
            self.refresh_cams(select=0 if self.cams else None)

    def find_streams(self):
        self.commit()
        if self.current is None:
            self.say("Сначала выбери камеру слева.", error=True)
            return
        index, cam = self.current, self.cams[self.current]
        if not cam.get("host"):
            self.say("Впиши IP-адрес камеры.", error=True)
            return
        args = (cam["host"], int(cam.get("onvif_port") or 8899), cam.get("user", ""), cam.get("password", ""))
        self.run_bg(f"Ищу потоки на {cam['host']} (до полуминуты)...", lambda: find_streams(*args),
                    lambda result: self.streams_found(index, *result))

    def streams_found(self, index, streams, port):
        if index >= len(self.cams):
            return
        cam = self.cams[index]
        cam["streams"], cam["onvif_port"] = streams, port
        if index == self.current:
            self.load_fields(cam)
        self.refresh_cams(select=self.current)
        if streams:
            self.say(f"Найдено потоков: {len(streams)}. Можно сохранять.")
        else:
            self.say("Потоки не найдены. Проверь логин и пароль, или добавь адрес потока вручную (rtsp://...).",
                     error=True)

    def add_stream_url(self):
        if self.current is None:
            return
        url = simpledialog.askstring("Добавить поток", "Адрес потока (rtsp://...):", parent=self)
        if url and url.strip().lower().startswith("rtsp://"):
            streams = self.cams[self.current].setdefault("streams", [])
            streams.append({"name": f"канал {len(streams)}", "sd": url.strip(), "hd": hd_variant(url.strip())})
            self.refresh_streams()
            self.refresh_cams(select=self.current)
        elif url:
            self.say("Адрес должен начинаться с rtsp://", error=True)

    def cycle_split(self):
        sel = self.stream_list.curselection()
        if self.current is None or not sel:
            self.say("Выбери поток в списке, потом нажимай эту кнопку: верх/низ → лево/право → не делить.")
            return
        s = self.cams[self.current]["streams"][sel[0]]
        s["split"] = {None: "v", "v": "h"}.get(s.get("split"))
        self.refresh_streams()
        self.stream_list.selection_set(sel[0])

    def remove_stream(self):
        sel = self.stream_list.curselection()
        if self.current is None or not sel:
            return
        del self.cams[self.current]["streams"][sel[0]]
        self.refresh_streams()
        self.refresh_cams(select=self.current)

    def save(self):
        self.commit()
        empty = [c.get("name") or c.get("host") for c in self.cams if not c.get("streams")]
        if empty and not messagebox.askyesno(
                "Сохранить", "У этих камер нет потоков, они не будут показываться:\n" + "\n".join(empty) +
                "\n\nВсё равно сохранить?", parent=self):
            return
        cfg = {"cameras": self.cams}
        try:
            save_config(cfg)
        except OSError as e:
            self.say(f"Не удалось сохранить {CONFIG.name}: {e}", error=True)
            return
        self.app.config = cfg
        self.destroy()
        self.app.reload()


class App:
    def __init__(self, root):
        self.root = root
        self.ui = self.load_ui_state()
        self.config = load_config()
        self.inbox = queue.Queue()
        self.worker = Worker(self.inbox, lambda m: self.set_status(m, error=True))
        self.audio = AudioOut() if sounddevice else None
        self.vertical = bool(self.ui.get("vertical", False))
        self.solo = None
        self.fullscreen = False
        self.panel_visible = bool(self.ui.get("panel", True))
        self.ptz_dir = None
        self.ptz_cam = None
        self.ptz_stop_job = None
        self.button_state = {}
        self.hd_urls = set(self.ui.get("hd_urls", []))
        self.order = list(self.ui.get("order", []))
        m = self.ui.get("motion", {})
        self.motion_enabled = tk.BooleanVar(value=m.get("enabled", True))
        self.motion_sens = tk.DoubleVar(value=float(m.get("sensitivity", 4)))
        self.motion_sound = tk.BooleanVar(value=m.get("sound", True))
        self.motion_flash = tk.BooleanVar(value=m.get("flash", True))
        self.motion_always = tk.BooleanVar(value=m.get("always", False))
        self.motion_off = set(m.get("off", []))
        self.cameras, self.streams, self.tiles = [], [], []
        self.selected = None
        self.settings = None
        self.mask_tile = None   # квадрат, на котором сейчас рисуют маску движения
        # архив на карте камеры
        self.archive_visible = False
        self.archive_cam = None
        self.archive_files = []
        self.archive_t0 = self.archive_t1 = None
        self.archive_play = None
        self.archive_playing = False
        self.archive_seq = -1
        self.archive_time = None
        self.archive_job = None
        self.archive_start_job = None
        self.archive_photo = None
        self.archive_restarts = 0
        self.archive_loading = False
        self.archive_loading_at = 0.0
        self.archive_loading_item = None
        self.archive_seek_job = None
        self.archive_retry_job = None
        self.arch_dvrip = None
        self.archive_retry = 0
        self.archive_speed = 1
        self.archive_channel = 2   # 0=канал 0, 1=канал 1, 2=оба потока
        self.archive_dl_stop = None

        self.build_ui()
        self.load_cameras()
        if "geometry" in self.ui:
            root.geometry(self.ui["geometry"])
        else:
            self.fit_window()

        root.bind_all("<KeyPress>", self.on_key)
        root.bind_all("<KeyRelease>", self.on_key_release)
        root.bind("<FocusOut>", self.on_focus_out)
        root.bind("<FocusIn>", lambda e: root.title("LiteCam"))
        root.protocol("WM_DELETE_WINDOW", self.close)
        root.after(TICK_MS, self.tick)
        if not self.cameras:
            self.set_status("Камер пока нет - нажми «Камеры…» вверху слева, чтобы добавить")

    # ------------------------------------------------ камеры
    def load_cameras(self):
        self.cameras = [Camera(cfg, self.audio) for cfg in self.config.get("cameras", [])]
        self.streams = [s for c in self.cameras for s in c.streams]
        for s in self.streams:
            s.hd = s.url_hd is not None and s.url_sd in self.hd_urls
        self.build_tiles()
        if self.tiles:
            self.empty_lbl.place_forget()
        else:
            self.empty_lbl.place(relx=0.5, rely=0.5, anchor="center")
        self.build_motion_list()
        self.fill_archive_list()
        self.apply_motion()
        for s in self.streams:
            s.start()
        for c in self.cameras:
            self.worker.submit(c.onvif.info, done=lambda info, c=c: self.set_info(c, info))
            self.worker.submit(self.check_ptz, c, done=lambda ok, c=c: self.set_ptz(c, ok))
        self.solo = None
        self.apply_layout()
        self.update_info()

    def build_tiles(self):
        """Квадраты на экране: по одному на поток (или два, если поток разделён), в сохранённом порядке."""
        selected_id = self.selected.id if self.selected else None
        self.stop_mask()
        for t in self.tiles:
            t.canvas.destroy()
        tiles = [Tile(self, s, part) for s in self.streams
                 for part in range(2 if s.cfg.get("split") in ("v", "h") else 1)]
        rank = {tile_id: i for i, tile_id in enumerate(self.order)}
        tiles.sort(key=lambda t: rank.get(t.id, len(rank)))
        self.tiles = tiles
        self.selected = next((t for t in tiles if t.id == selected_id), tiles[0] if tiles else None)
        self.solo = None

    def swap_tiles(self, a, b):
        i, j = self.tiles.index(a), self.tiles.index(b)
        self.tiles[i], self.tiles[j] = b, a
        self.order = [t.id for t in self.tiles]
        self.apply_layout()

    def move_selected(self, dx, dy):
        """Сдвигает выбранный квадрат влево/вправо/вверх/вниз (меняется местами с соседом)."""
        if not self.selected or self.solo is not None:
            return
        cols, rows = self.grid_shape()
        i = self.tiles.index(self.selected)
        j = i + dx + dy * cols
        if dx and j // cols != i // cols:
            return
        if 0 <= j < len(self.tiles):
            self.swap_tiles(self.selected, self.tiles[j])

    def set_split(self, mode):
        if not self.selected:
            return
        s = self.selected.stream
        s.cfg["split"] = mode
        self.save_config_quiet()
        self.build_tiles()
        self.apply_layout()
        self.set_status({"v": "Поток разделён: верх и низ", "h": "Поток разделён: слева и справа"}.get(mode, "Поток не делится"))

    def save_config_quiet(self):
        try:
            save_config(self.config)
        except OSError as e:
            self.set_status(f"Не удалось сохранить {CONFIG.name}: {e}", error=True)

    def auto_split(self):
        """Поток, где две камеры склеены друг над другом (кадр выше, чем шире), делим сам - один раз."""
        for s in self.streams:
            if "split" in s.cfg:
                continue
            frame = s.get()[0]
            if frame is None:
                continue
            h, w = frame.shape[:2]
            s.cfg["split"] = "v" if h > w * 1.1 else None
            self.save_config_quiet()
            if s.cfg["split"]:
                self.build_tiles()
                self.apply_layout()
                self.set_status(f"В «{s.name}» две камеры в одном кадре - разделил на два квадрата. "
                                "Менять: панель «Управление» → «Расположение».")

    def unload_cameras(self):
        if self.archive_visible:
            self.close_archive()
        self.remember_hd()
        for s in self.streams:
            s.audio_out = None
            s.running = False
        if self.audio:
            self.audio.close()
        self.stop_mask()
        for t in self.tiles:
            t.canvas.destroy()
        self.cameras, self.streams, self.tiles, self.selected = [], [], [], None

    def reload(self):
        self.unload_cameras()
        self.load_cameras()
        self.fit_window()

    def remember_hd(self):
        for s in self.streams:
            (self.hd_urls.add if s.hd else self.hd_urls.discard)(s.url_sd)

    def open_settings(self):
        if self.settings is not None and self.settings.winfo_exists():
            self.settings.lift()
            self.settings.focus_force()
            return
        self.settings = SettingsDialog(self)

    # ------------------------------------------------ интерфейс
    def build_ui(self):
        root = self.root
        root.title("LiteCam")
        root.configure(bg=BG)
        style = ttk.Style()
        style.theme_use("clam")
        style.configure(".", background=BG, foreground=FG, fieldbackground=PANEL, bordercolor="#3a3c41",
                        lightcolor=BG, darkcolor=BG, troughcolor=PANEL, font=("Segoe UI", 9))
        style.configure("TButton", background=PANEL, padding=(8, 4))
        style.map("TButton", background=[("pressed", "#4a4e57"), ("active", "#34373d")])
        style.configure("Accent.TButton", background="#2f6fd6", foreground="white")
        style.map("Accent.TButton", background=[("pressed", "#2a5fb8"), ("active", "#3a7be0")])
        style.configure("Rec.TButton", foreground="#ff6b6b")
        style.configure("On.TButton", foreground="#7fd47f")
        style.configure("TLabelframe", background=BG)
        style.configure("TLabelframe.Label", background=BG, foreground=MUTED)
        style.configure("Muted.TLabel", foreground=MUTED)
        style.configure("TEntry", fieldbackground=PANEL, foreground=FG, insertcolor=FG)
        style.configure("TCheckbutton", background=BG, foreground=FG)
        style.map("TCheckbutton", background=[("active", BG)],
                  indicatorbackground=[("selected", ACCENT), ("!selected", PANEL)])
        style.configure("TNotebook", background=BG, borderwidth=0)
        style.configure("TNotebook.Tab", background=PANEL, foreground=MUTED, padding=(10, 4))
        style.map("TNotebook.Tab", background=[("selected", BG)], foreground=[("selected", FG)])
        style.configure("Horizontal.TScale", background=PANEL)
        style.configure("Eye.TButton", font=("Segoe UI Emoji", 10), padding=(2, 0))

        root.rowconfigure(1, weight=1)
        root.columnconfigure(0, weight=1)

        bar = self.bar = ttk.Frame(root, padding=(6, 4))
        bar.grid(row=0, column=0, columnspan=2, sticky="ew")
        ttk.Button(bar, text="Камеры…", command=self.open_settings).pack(side="left", padx=2)
        ttk.Button(bar, text="Архив", command=self.open_archive_button).pack(side="left", padx=2)
        ttk.Separator(bar, orient="vertical").pack(side="left", fill="y", padx=8)
        self.sound_btn = ttk.Button(bar, text="♪ Звук (M)", command=self.toggle_sound)
        self.sound_btn.pack(side="left", padx=2)
        self.volume = tk.DoubleVar(value=float(self.ui.get("volume", 1.0)))
        ttk.Scale(bar, from_=0.0, to=3.0, variable=self.volume, length=110, takefocus=0,
                  command=lambda v: self.audio and setattr(self.audio, "volume", float(v))).pack(side="left", padx=(2, 6))
        if self.audio:
            self.audio.volume = self.volume.get()
        else:
            self.sound_btn.state(["disabled"])
        self.hd_btn = ttk.Button(bar, text="HD (H)", command=self.toggle_hd)
        self.hd_btn.pack(side="left", padx=2)
        ttk.Separator(bar, orient="vertical").pack(side="left", fill="y", padx=8)
        self.layout_btn = ttk.Button(bar, command=self.toggle_layout)
        self.layout_btn.pack(side="left", padx=2)
        ttk.Button(bar, text="Полный экран (F)", command=self.toggle_fullscreen).pack(side="left", padx=2)
        ttk.Button(bar, text="Панель (P)", command=self.toggle_panel).pack(side="left", padx=2)
        ttk.Separator(bar, orient="vertical").pack(side="left", fill="y", padx=8)
        ttk.Button(bar, text="Снимок (S)", command=self.snapshot).pack(side="left", padx=2)
        self.rec_btn = ttk.Button(bar, text="● Запись (R)", command=self.toggle_record)
        self.rec_btn.pack(side="left", padx=2)

        self.video = tk.Frame(root, bg="black")
        self.video.grid(row=1, column=0, sticky="nsew")
        self.empty_lbl = ttk.Label(self.video, justify="center", background="black", foreground=MUTED,
                                   font=("Segoe UI", 12),
                                   text="Камер пока нет.\nНажми «Камеры…» вверху слева, затем «Найти камеры в сети».")
        self.build_archive_view()

        self.panel = ttk.Notebook(root)
        self.build_control_tab()
        self.build_motion_tab()
        self.build_image_tab()
        self.build_camera_tab()
        self.build_archive_tab()
        self.panel.select(min(int(self.ui.get("tab", 0)), 4))
        # Notebook не учитывает ширину ярлыков вкладок - иначе последняя обрезается
        font = tkfont.Font(family="Segoe UI", size=9)
        tabs = sum(font.measure(self.panel.tab(t, "text")) + 26 for t in self.panel.tabs())
        self.panel.configure(width=max(tabs, 250))
        # ttk.Notebook сам перехватывает стрелки, когда у него фокус (переключает вкладки).
        # У нас стрелки - поворот камеры, поэтому обрабатываем их на панели и гасим событие.
        for seq in ("Left", "Right", "Up", "Down"):
            self.panel.bind(f"<{seq}>", lambda e: self.panel_key(e, True))
            self.panel.bind(f"<KeyRelease-{seq}>", lambda e: self.panel_key(e, False))

        self.status = ttk.Label(root, style="Muted.TLabel", padding=(8, 3),
                                text="Мышь: рамка - увеличить, колесо - зум, правая кнопка - сброс, двойной клик - один поток. "
                                     "Звук, HD, снимок, запись и поворот - для камеры в синей рамке (щёлкни по ней).")
        self.status.grid(row=2, column=0, columnspan=2, sticky="ew")
        self.show_panel(self.panel_visible)

    def build_control_tab(self):
        tab = ttk.Frame(self.panel, padding=8)
        self.panel.add(tab, text="Управление")

        ptz = ttk.Labelframe(tab, text="Поворот камеры (стрелки)", padding=6)
        ptz.pack(fill="x")
        pad = ttk.Frame(ptz)
        pad.pack()
        arrows = [("↖", -1, 1), ("↑", 0, 1), ("↗", 1, 1), ("←", -1, 0), (None, 0, 0), ("→", 1, 0),
                  ("↙", -1, -1), ("↓", 0, -1), ("↘", 1, -1)]
        for i, (sym, dx, dy) in enumerate(arrows):
            if sym is None:
                b = ttk.Button(pad, text="■", width=4, command=lambda: self.ptz_release(now=True))
            else:
                b = self.hold_button(pad, sym, dx, dy, 0)
            b.grid(row=i // 3, column=i % 3, padx=1, pady=1)
        zoom = ttk.Frame(ptz)
        zoom.pack(pady=(6, 0))
        self.hold_button(zoom, "Зум −", 0, 0, -1, width=8).pack(side="left", padx=2)
        self.hold_button(zoom, "Зум +", 0, 0, 1, width=8).pack(side="left", padx=2)
        speed = ttk.Frame(ptz)
        speed.pack(fill="x", pady=(6, 0))
        ttk.Label(speed, text="Скорость", style="Muted.TLabel").pack(side="left")
        self.speed = tk.DoubleVar(value=float(self.ui.get("speed", 0.5)))
        ttk.Scale(speed, from_=0.1, to=1.0, variable=self.speed, takefocus=0).pack(side="left", fill="x", expand=True, padx=(6, 0))

        place = ttk.Labelframe(tab, text="Расположение (квадрат в синей рамке)", padding=6)
        place.pack(fill="x", pady=(8, 0))
        pad = ttk.Frame(place)
        pad.pack()
        for sym, dx, dy, r, c in (("▲", 0, -1, 0, 1), ("◀", -1, 0, 1, 0), ("▶", 1, 0, 1, 2), ("▼", 0, 1, 2, 1)):
            ttk.Button(pad, text=sym, width=4, command=lambda dx=dx, dy=dy: self.move_selected(dx, dy)
                       ).grid(row=r, column=c, padx=1, pady=1)
        ttk.Label(place, style="Muted.TLabel", wraplength=230, justify="left",
                  text="Или Ctrl + стрелки, или перетащить квадрат мышью с зажатым Ctrl.").pack(anchor="w", pady=(4, 6))
        ttk.Label(place, text="Две камеры в одном потоке:", style="Muted.TLabel").pack(anchor="w")
        split = ttk.Frame(place)
        split.pack(fill="x")
        for text, mode in (("Верх/низ", "v"), ("Лево/право", "h"), ("Не делить", None)):
            ttk.Button(split, text=text, command=lambda m=mode: self.set_split(m)).pack(side="left", expand=True, fill="x", padx=1)

    def build_motion_tab(self):
        tab = ttk.Frame(self.panel, padding=8)
        self.panel.add(tab, text="Движение")
        ttk.Checkbutton(tab, text="Следить за движением", variable=self.motion_enabled,
                        command=self.apply_motion).pack(anchor="w")
        ttk.Label(tab, text="Чувствительность", style="Muted.TLabel").pack(anchor="w", pady=(8, 0))
        ttk.Scale(tab, from_=1, to=10, variable=self.motion_sens, takefocus=0,
                  command=lambda v: self.apply_motion()).pack(fill="x")
        ttk.Checkbutton(tab, text="Звуковой сигнал", variable=self.motion_sound).pack(anchor="w", pady=(8, 0))
        ttk.Checkbutton(tab, text="Мигать на панели задач", variable=self.motion_flash).pack(anchor="w")
        ttk.Checkbutton(tab, text="Сигнал и при открытом окне", variable=self.motion_always).pack(anchor="w")
        ttk.Label(tab, text="Следить за потоками:", style="Muted.TLabel").pack(anchor="w", pady=(10, 0))
        self.motion_list = ttk.Frame(tab)
        self.motion_list.pack(fill="x")

        mask = ttk.Labelframe(tab, text="Маска: где не следить", padding=6)
        mask.pack(fill="x", pady=(10, 0))
        row = ttk.Frame(mask)
        row.pack(fill="x")
        self.mask_btn = ttk.Button(row, text="Рисовать маску", command=self.toggle_mask)
        self.mask_btn.pack(side="left", expand=True, fill="x", padx=(0, 2))
        ttk.Button(row, text="Очистить", command=self.clear_mask).pack(side="left", expand=True, fill="x")
        ttk.Label(mask, style="Muted.TLabel", wraplength=230, justify="left",
                  text="Для квадрата в синей рамке. Левая кнопка мыши закрашивает клетки, правая стирает. "
                       "В закрашенном движение не считается. У каждой камеры своя маска, запоминается сама. "
                       "Серая полоса сверху - часы камеры, там не следит и так.").pack(anchor="w", pady=(4, 0))
        ttk.Label(tab, style="Muted.TLabel", wraplength=230, justify="left",
                  text="Программа сравнивает уменьшенные кадры, которые и так получает. Процессор почти не тратится, "
                       "видеокарта не нужна. Пока камера поворачивается, движение не считается.").pack(anchor="w", pady=(10, 0))

    def build_motion_list(self):
        for w in self.motion_list.winfo_children():
            w.destroy()
        for s in self.streams:
            var = tk.BooleanVar(value=s.url_sd not in self.motion_off)

            def toggle(s=s, var=var):
                (self.motion_off.discard if var.get() else self.motion_off.add)(s.url_sd)
                self.apply_motion()
            ttk.Checkbutton(self.motion_list, text=s.name, variable=var, command=toggle).pack(anchor="w")

    def toggle_mask(self):
        if self.mask_tile is not None:
            self.stop_mask()
        elif self.selected:
            self.edit_mask(self.selected)

    def edit_mask(self, tile):
        self.stop_mask()
        self.mask_tile = tile
        tile.reset_zoom()
        tile.canvas.configure(cursor="pencil")
        self.mask_btn.configure(text="Готово", style="Accent.TButton")
        self.set_status(f"Маска «{tile.title}»: левая кнопка - закрасить, правая - стереть. "
                        "Готово или Esc - закончить.")

    def stop_mask(self):
        tile, self.mask_tile = self.mask_tile, None
        if tile is None:
            return
        tile.mask_end()
        try:
            tile.canvas.configure(cursor="crosshair")
            self.mask_btn.configure(text="Рисовать маску", style="TButton")
        except tk.TclError:
            pass
        self.save_config_quiet()
        self.set_status("Маска сохранена.")

    def clear_mask(self):
        tile = self.mask_tile or self.selected
        if tile:
            tile.stream.set_mask(None)
            self.save_config_quiet()
            self.set_status(f"Маска «{tile.stream.name}» очищена - движение ищется по всему кадру.")

    def apply_motion(self):
        level = 0.05 * 0.6 ** (self.motion_sens.get() - 1)  # 1 → 5% кадра, 10 → 0,05%
        for s in self.streams:
            s.motion_on = self.motion_enabled.get() and s.url_sd not in self.motion_off
            s.motion_level = level

    def build_image_tab(self):
        tab = ttk.Frame(self.panel, padding=8)
        self.panel.add(tab, text="Изображение")
        self.image_vars = {}
        for name, title in (("Brightness", "Яркость"), ("Contrast", "Контраст"),
                            ("ColorSaturation", "Насыщенность"), ("Sharpness", "Резкость")):
            ttk.Label(tab, text=title).pack(anchor="w", pady=(6, 0))
            row = ttk.Frame(tab)
            row.pack(fill="x")
            var = tk.IntVar(value=128)
            value = ttk.Label(row, text="128", width=4, style="Muted.TLabel")
            value.pack(side="right")
            scale = ttk.Scale(row, from_=1, to=255, variable=var, takefocus=0,
                              command=lambda v, lbl=value, var=var: (var.set(round(float(v))), lbl.configure(text=str(var.get()))))
            scale.pack(side="left", fill="x", expand=True)
            scale.bind("<ButtonRelease-1>", lambda e, n=name, var=var: self.send_imaging(n, var.get()))
            self.image_vars[name] = (var, value)
        ttk.Button(tab, text="Сбросить всё (128)", command=self.reset_imaging).pack(fill="x", pady=(12, 0))
        ttk.Label(tab, style="Muted.TLabel", wraplength=230, justify="left",
                  text="Для камеры в синей рамке. Камера не сообщает текущие значения, поэтому ползунки начинают "
                       "с середины. Значение уходит в камеру, когда отпускаешь ползунок.").pack(anchor="w", pady=(10, 0))

    def build_camera_tab(self):
        tab = ttk.Frame(self.panel, padding=8)
        self.panel.add(tab, text="Камера")
        self.info_lbl = ttk.Label(tab, text="", justify="left")
        self.info_lbl.pack(anchor="w")
        ttk.Button(tab, text="Камеры… (добавить, пароли)", command=self.open_settings).pack(fill="x", pady=(10, 0))
        ttk.Button(tab, text="Открыть папку со снимками", command=lambda: self.open_dir(SNAP_DIR)).pack(fill="x", pady=(10, 0))
        ttk.Button(tab, text="Открыть папку с записями", command=lambda: self.open_dir(REC_DIR)).pack(fill="x", pady=(2, 0))
        ttk.Button(tab, text="Перезагрузить камеру", command=self.reboot).pack(fill="x", pady=(10, 0))
        ttk.Label(tab, style="Muted.TLabel", justify="left", text=(
            "Клавиши:\n"
            "стрелки - поворот, +/− - зум камеры\n"
            "1, 2... - один поток, 0 - все\n"
            "3 - рядом / друг под другом\n"
            "F, F11 - полный экран, Esc - выйти\n"
            "M - звук, H - HD, S - снимок, R - запись\n"
            "P - панель, Q - выход\n\n"
            "Мышь:\n"
            "рамка левой кнопкой - увеличить\n"
            "колесо - приблизить/отдалить\n"
            "правой с перетаскиванием - двигать\n"
            "правый клик - сбросить зум\n"
            "двойной клик - один поток")).pack(anchor="w", pady=(14, 0))

    def hold_button(self, parent, text, dx, dy, dz, width=4):
        b = ttk.Button(parent, text=text, width=width)
        b.bind("<ButtonPress-1>", lambda e: self.ptz_press(dx, dy, dz))
        b.bind("<ButtonRelease-1>", lambda e: self.ptz_release(now=True))
        return b

    # ------------------------------------------------ раскладка
    def grid_shape(self):
        n = 1 if self.solo is not None else len(self.tiles)
        if n == 0:
            return 1, 1
        if self.solo is None and self.vertical:
            return 1, n
        cols = math.ceil(math.sqrt(n))
        return cols, math.ceil(n / cols)

    def apply_layout(self, fit=False):
        for t in self.tiles:
            t.canvas.grid_forget()
        for i in range(max(len(self.tiles), 8)):
            self.video.rowconfigure(i, weight=0)
            self.video.columnconfigure(i, weight=0)
        if self.solo is not None and self.solo not in self.tiles:
            self.solo = None
        shown = [self.solo] if self.solo is not None else self.tiles
        cols, rows = self.grid_shape()
        for i, t in enumerate(shown):
            r, c = divmod(i, cols)
            t.canvas.grid(row=r, column=c, sticky="nsew", padx=1, pady=1)
            self.video.rowconfigure(r, weight=1)
            self.video.columnconfigure(c, weight=1)
            t.invalidate()
        if not shown:
            self.video.rowconfigure(0, weight=1)
            self.video.columnconfigure(0, weight=1)
        self.layout_btn.configure(text="Рядом (3)" if self.vertical else "Друг под другом (3)")
        if fit:
            self.fit_window()

    def fit_window(self):
        root = self.root
        if self.fullscreen or root.state() == "zoomed":
            return
        root.update_idletasks()
        cols, rows = self.grid_shape()
        panel_w = self.panel.winfo_reqwidth() + 4 if self.panel_visible else 0
        panel_h = self.panel.winfo_reqheight() if self.panel_visible else 0
        bars = self.bar.winfo_reqheight() + self.status.winfo_reqheight() + 8
        avail_w = root.winfo_screenwidth() * 0.95 - panel_w
        avail_h = root.winfo_screenheight() * 0.85 - bars
        # плитки не меньше 640 по ширине и не ниже панели, но в пределах экрана
        tw = min(max(640, panel_h / rows * 16 / 9), avail_w / cols, avail_h / rows * 16 / 9)
        w = int(max(tw * cols + panel_w, self.bar.winfo_reqwidth()))
        h = int(max(tw * 9 / 16 * rows, panel_h) + bars)
        # если окно вылезает за край экрана - сдвигаем его, чтобы целиком помещалось
        sw, sh = root.winfo_screenwidth(), root.winfo_screenheight()
        x = min(max(root.winfo_x(), 0), max(sw - w - 16, 0))
        y = min(max(root.winfo_y(), 0), max(sh - h - 80, 0))
        root.geometry(f"{w}x{h}+{x}+{y}")

    def toggle_layout(self):
        self.vertical = not self.vertical
        self.solo = None
        self.apply_layout(fit=True)

    def toggle_solo(self, tile):
        self.solo = None if self.solo is tile else tile
        if self.solo is not None:
            self.select(tile)   # управляем той камерой, которую развернули, а не прежней
        self.apply_layout()

    def show_panel(self, visible):
        self.panel_visible = visible
        if visible and not self.fullscreen:
            self.panel.grid(row=1, column=1, sticky="ns")
        else:
            self.panel.grid_remove()

    def toggle_panel(self):
        self.show_panel(not self.panel_visible)
        self.fit_window()

    def toggle_fullscreen(self, on=None):
        self.fullscreen = (not self.fullscreen) if on is None else on
        self.root.attributes("-fullscreen", self.fullscreen)
        if self.fullscreen:
            self.bar.grid_remove()
            self.status.grid_remove()
        else:
            self.bar.grid()
            self.status.grid()
        self.show_panel(self.panel_visible)

    def select(self, tile):
        if self.selected is not tile:
            self.selected = tile
            self.update_info()
            self.set_status(f"Управление: {tile.title}" +
                            ("" if tile.camera.ptz is not False else " (поворот недоступен)"))
        # фокус на видео: иначе стрелки достаются панели, а не камере
        try:
            tile.canvas.focus_set()
        except tk.TclError:
            pass

    # ------------------------------------------------ главный цикл
    def tick(self):
        while True:
            try:
                self.inbox.get_nowait()()
            except queue.Empty:
                break
            except Exception as e:
                self.set_status(f"Ошибка: {e}", error=True)
        if not self.archive_visible:
            for t in self.tiles:
                if t.canvas.winfo_ismapped():
                    t.update()
        self.check_motion()
        self.auto_split()
        if self.selected:
            s = self.selected.stream
            self.set_button(self.rec_btn, "■ Стоп запись (R)" if s.rec_path else "● Запись (R)",
                            "Rec.TButton" if s.rec_path else "TButton")
            self.set_button(self.hd_btn, "HD (H)", "On.TButton" if s.hd else "TButton")
            self.set_button(self.sound_btn, "♪ Звук (M)", "On.TButton" if s.camera.sound_on else "TButton")
        self.root.after(TICK_MS, self.tick)

    def set_button(self, button, text, style):
        # ttk перерисовывает кнопку при любом configure, поэтому меняем только при изменении
        if self.button_state.get(button) != (text, style):
            self.button_state[button] = (text, style)
            button.configure(text=text, style=style)

    def set_status(self, text, error=False):
        self.status.configure(text=text, foreground="#ff8080" if error else MUTED)

    # ------------------------------------------------ движение
    def window_active(self):
        try:
            return self.root.state() != "iconic" and self.root.focus_displayof() is not None
        except (KeyError, tk.TclError):
            return False

    def check_motion(self):
        now = time.time()
        for s in self.streams:
            if s.motion_at <= s.seen_motion:
                continue
            s.seen_motion = s.motion_at
            if now - s.last_alert < MOTION_COOLDOWN:
                continue
            s.last_alert = now
            self.set_status(f"Движение: {s.name}, {datetime.datetime.now():%H:%M:%S}")
            active = self.window_active()
            if self.motion_sound.get() and (not active or self.motion_always.get()):
                winsound.PlaySound("SystemExclamation", winsound.SND_ALIAS | winsound.SND_ASYNC)
            if not active:
                self.root.title(f"● Движение: {s.name}")
                if self.motion_flash.get():
                    flash_taskbar(self.root)

    # ------------------------------------------------ клавиатура
    def on_key(self, e):
        if isinstance(e.widget, (tk.Entry, ttk.Entry)) or (
                isinstance(e.widget, tk.Misc) and e.widget.winfo_toplevel() is not self.root):
            return
        if self.archive_visible:
            if e.keycode == VK_ESC:
                self.close_archive()
            elif e.keycode == VK_LEFT:
                self.archive_jump(-1)
            elif e.keycode == VK_RIGHT:
                self.archive_jump(1)
            elif e.keycode == 33:      # PageUp
                self.archive_jump(-5)
            elif e.keycode == 34:      # PageDown
                self.archive_jump(5)
            elif e.keycode == 32:      # пробел
                self.archive_toggle()
            return
        k = e.keycode
        arrows = {VK_LEFT: (-1, 0), VK_RIGHT: (1, 0), VK_UP: (0, -1), VK_DOWN: (0, 1)}
        if e.state & 0x4 and k in arrows:  # Ctrl+стрелка - передвинуть квадрат
            self.move_selected(*arrows[k])
        elif k == VK_LEFT:
            self.ptz_press(-1, 0, 0)
        elif k == VK_RIGHT:
            self.ptz_press(1, 0, 0)
        elif k == VK_UP:
            self.ptz_press(0, 1, 0)
        elif k == VK_DOWN:
            self.ptz_press(0, -1, 0)
        elif k in VK_PLUS:
            self.ptz_press(0, 0, 1)
        elif k in VK_MINUS:
            self.ptz_press(0, 0, -1)
        elif k == ord("3"):
            self.toggle_layout()
        elif k == ord("0"):
            self.solo = None
            self.apply_layout()
        elif ord("1") <= k <= ord("9") and k - ord("1") < len(self.tiles):
            self.toggle_solo(self.tiles[k - ord("1")])
        elif k in (ord("F"), VK_F11):
            self.toggle_fullscreen()
        elif k == VK_ESC:
            if self.mask_tile is not None:
                self.stop_mask()
            elif self.fullscreen:
                self.toggle_fullscreen(False)
            elif self.selected:
                self.selected.reset_zoom()
        elif k == ord("M"):
            self.toggle_sound()
        elif k == ord("S"):
            self.snapshot()
        elif k == ord("R"):
            self.toggle_record()
        elif k == ord("H"):
            self.toggle_hd()
        elif k == ord("P"):
            self.toggle_panel()
        elif k == ord("Q"):
            self.close()

    def on_key_release(self, e):
        if e.state & 0x4:
            return
        if e.keycode in (VK_LEFT, VK_RIGHT, VK_UP, VK_DOWN, *VK_PLUS, *VK_MINUS):
            self.ptz_release()

    def on_focus_out(self, e):
        """Фокус ушёл из окна - останавливаем камеру. Переход фокуса внутри окна не трогаем."""
        try:
            inside = self.root.focus_get() is not None
        except (KeyError, tk.TclError):
            inside = False
        if not inside:
            self.ptz_release(now=True)

    # ------------------------------------------------ поворот камеры
    def panel_key(self, e, press):
        """Стрелка, когда фокус на панели: для нас это поворот, а не переключение вкладок."""
        arrows = {VK_LEFT: (-1, 0), VK_RIGHT: (1, 0), VK_UP: (0, 1), VK_DOWN: (0, -1)}
        d = arrows.get(e.keycode)
        if d:
            if press:
                self.ptz_press(d[0], d[1], 0)
            else:
                self.ptz_release()
        return "break"

    def ptz_press(self, dx, dy, dz):
        if not self.selected:
            return
        cam = self.selected.camera
        if cam.ptz is False:
            self.set_status(f"{cam.name}: поворот недоступен (нет PTZ или неверный логин/пароль)", error=True)
            return
        try:
            self.selected.canvas.focus_set()
        except tk.TclError:
            pass
        if self.ptz_stop_job:
            self.root.after_cancel(self.ptz_stop_job)
            self.ptz_stop_job = None
        direction = (dx, dy, dz)
        if direction == self.ptz_dir and cam is self.ptz_cam:
            return
        self.ptz_dir, self.ptz_cam = direction, cam
        cam.ptz_quiet_until = time.time() + 600  # пока едет, «движение» не считаем
        v = self.speed.get()
        self.worker.submit(cam.onvif.move, dx * v, dy * v, dz * v, what="Поворот")

    def ptz_release(self, now=False):
        if self.ptz_dir is None:
            return
        if self.ptz_stop_job:
            self.root.after_cancel(self.ptz_stop_job)
        # при удержании клавиши Windows шлёт повторы; короткая пауза не даёт камере дёргаться
        self.ptz_stop_job = self.root.after(0 if now else 120, self._ptz_stop)

    def _ptz_stop(self):
        cam = self.ptz_cam
        self.ptz_stop_job = self.ptz_dir = self.ptz_cam = None
        if cam:
            cam.ptz_quiet_until = time.time() + 3
            self.worker.submit(cam.onvif.stop, what="Стоп")

    # ------------------------------------------------ звук
    def toggle_sound(self):
        if not self.audio:
            self.set_status("Звук недоступен: не найдено устройство вывода", error=True)
            return
        if not self.selected:
            return
        cam = self.selected.camera
        on = not cam.sound_on
        for c in self.cameras:
            c.sound_on = False
            for s in c.streams:
                s.audio_out = None
        self.audio.clear()
        if on:
            cam.sound_on = True
            cam.mux.reset()
            for s in cam.streams:
                s.audio_out = cam.mux
            has = any(s.has_audio for s in cam.streams)
            self.set_status(f"Звук: {cam.name}" if has else f"Звук включён, но камера «{cam.name}» пока не прислала звук")
        else:
            self.audio.close()
            self.set_status("Звук выключен")

    # ------------------------------------------------ изображение / камера
    def send_imaging(self, name, value):
        if self.selected:
            self.worker.submit(self.selected.camera.onvif.set_imaging, name, value, what="Изображение",
                               done=lambda _: self.set_status(f"Изображение: {name} = {value}"))

    def reset_imaging(self):
        for name, (var, lbl) in self.image_vars.items():
            var.set(128)
            lbl.configure(text="128")
            self.send_imaging(name, 128)

    def set_info(self, camera, info):
        camera.info = info
        self.update_info()

    @staticmethod
    def check_ptz(camera):
        """Спрашиваем камеру про поворот - в фоновом потоке и без Tk."""
        try:
            return bool(camera.onvif.nodes())
        except OnvifError:
            return False

    def set_ptz(self, camera, ok):
        camera.ptz = bool(ok)
        self.update_info()

    def update_info(self):
        if not self.selected:
            self.info_lbl.configure(text="Камер нет")
            return
        cam = self.selected.camera
        text = f"{cam.name}\nАдрес: {cam.onvif.host}"
        if cam.ptz is not None:
            text += "  ·  поворот: " + ("есть" if cam.ptz else "нет")
        if cam.info:
            text += f"\nМодель: {cam.info['Model']}\nПрошивка: {cam.info['FirmwareVersion']}"
        self.info_lbl.configure(text=text)

    def reboot(self):
        if not self.selected:
            return
        cam = self.selected.camera
        if messagebox.askyesno("Перезагрузка", f"Перезагрузить «{cam.name}»? Видео пропадёт примерно на минуту.",
                               parent=self.root):
            self.worker.submit(cam.onvif.reboot, what="Перезагрузка",
                               done=lambda _: self.set_status(f"{cam.name} перезагружается..."))

    # ------------------------------------------------ снимки и запись
    def snapshot(self):
        tile = self.selected
        frame = tile.stream.get()[0] if tile else None
        if frame is None:
            self.set_status("Нет кадра для снимка", error=True)
            return
        SNAP_DIR.mkdir(exist_ok=True)
        path = SNAP_DIR / f"{safe_filename(tile.stream.name)}_{stamp()}.jpg"
        ok, buf = cv2.imencode(".jpg", tile.crop(frame), [cv2.IMWRITE_JPEG_QUALITY, 95])
        path.write_bytes(buf.tobytes())
        self.set_status(f"Снимок сохранён: {SNAP_DIR.name}\\{path.name}")

    def toggle_record(self):
        if not self.selected:
            return
        s = self.selected.stream
        if s.rec_path:
            s.rec_path = None
            self.set_status("Запись остановлена")
            return
        REC_DIR.mkdir(exist_ok=True)
        s.rec_path = REC_DIR / f"{safe_filename(s.name)}_{stamp()}{'_HD' if s.hd else ''}.mp4"
        self.set_status(f"Идёт запись (без звука): {REC_DIR.name}\\{s.rec_path.name}")

    def toggle_hd(self):
        if not self.selected:
            return
        s = self.selected.stream
        if not s.url_hd:
            self.set_status("Для этого потока нет HD-адреса", error=True)
            return
        if s.rec_path:
            s.rec_path = None
            self.set_status("Запись остановлена (смена качества)")
        if self.audio and s.audio_out:
            self.audio.clear()
        s.set_hd(not s.hd)

    @staticmethod
    def open_dir(path):
        path.mkdir(exist_ok=True)
        os.startfile(path)

    # ------------------------------------------------ архив на карте камеры
    def build_archive_view(self):
        """Наложение поверх живого видео: шкала и просмотр записи прямо с камеры."""
        frame = self.archive_frame = tk.Frame(self.video, bg=BG)
        top = ttk.Frame(frame)
        top.pack(fill="x", padx=6, pady=(6, 2))
        ttk.Button(top, text="← Назад к выбору", command=self.close_archive).pack(side="left")
        self.arch_title = ttk.Label(top, text="Архив", font=("Segoe UI", 11, "bold"))
        self.arch_title.pack(side="left", padx=10)
        self.arch_pause_btn = ttk.Button(top, text="▶ Смотреть", width=12, command=self.archive_toggle)
        self.arch_pause_btn.pack(side="right")
        self.arch_dl_btn = ttk.Button(top, text="Скачать кусок", command=self.archive_download)
        self.arch_dl_btn.pack(side="right", padx=6)
        ttk.Button(top, text="Обновить", command=self.archive_reload).pack(side="right", padx=6)
        self.arch_range_lbl = ttk.Label(top, text="", style="Muted.TLabel")
        self.arch_range_lbl.pack(side="right", padx=10)

        self.arch_canvas = tk.Canvas(frame, bg="black", highlightthickness=0)
        self.arch_canvas.pack(fill="both", expand=True, padx=6, pady=2)
        self.arch_image = self.arch_canvas.create_image(0, 0, anchor="nw")
        nav = ttk.Frame(frame)
        nav.pack(fill="x", padx=6, pady=(0, 2))
        ttk.Label(nav, text="Перемотка:", style="Muted.TLabel").pack(side="left", padx=(0, 6))
        for text, minutes in (("−5 мин", -5), ("−1 мин", -1), ("+1 мин", 1), ("+5 мин", 5)):
            ttk.Button(nav, text=text, width=7,
                       command=lambda m=minutes: self.archive_jump(m)).pack(side="left", padx=2)
        ttk.Button(nav, text="→ движение", width=12,
                   command=self.archive_next_motion).pack(side="left", padx=(10, 0))
        ttk.Separator(nav, orient="vertical").pack(side="left", fill="y", padx=8)
        ttk.Label(nav, text="Скорость:", style="Muted.TLabel").pack(side="left", padx=(0, 4))
        self.arch_speed_btns = {}
        for spd in (1, 4, 16):
            b = ttk.Button(nav, text=f"{spd}×", width=4, command=lambda s=spd: self.archive_set_speed(s))
            b.pack(side="left", padx=1)
            self.arch_speed_btns[spd] = b
        ttk.Separator(nav, orient="vertical").pack(side="left", fill="y", padx=8)
        ttk.Label(nav, text="Поток:", style="Muted.TLabel").pack(side="left", padx=(0, 4))
        self.arch_ch_btns = {}
        for ch_id, label in ((2, "Оба"), (0, "1"), (1, "2")):
            b = ttk.Button(nav, text=label, width=4, command=lambda c=ch_id: self.archive_set_channel(c))
            b.pack(side="left", padx=1)
            self.arch_ch_btns[ch_id] = b
        self._update_archive_toggles()
        self.arch_timeline = tk.Canvas(frame, height=78, bg="#101113", highlightthickness=0, cursor="hand2")
        self.arch_timeline.pack(fill="x", padx=6, pady=(2, 0))
        self.arch_timeline.bind("<Button-1>", self.archive_seek)
        self.arch_timeline.bind("<B1-Motion>", self.archive_seek)
        self.arch_timeline.bind("<ButtonRelease-1>", self.archive_seek_done)
        self.arch_timeline.bind("<Configure>", lambda e: self.archive_visible and self.archive_draw_timeline())
        self.arch_canvas.bind("<Configure>", lambda e: self.archive_place_loading())
        bottom = ttk.Frame(frame)
        bottom.pack(fill="x", padx=6, pady=(2, 6))
        self.arch_status_lbl = ttk.Label(bottom, style="Muted.TLabel", text="")
        self.arch_status_lbl.pack(side="left")
        self.arch_legend = ttk.Frame(bottom)
        self.arch_legend.pack(side="right")
        self.archive_loading_item = None
        self.arch_playhead = None

    def build_archive_tab(self):
        tab = ttk.Frame(self.panel, padding=8)
        self.panel.add(tab, text="Архив")
        ttk.Label(tab, text="Камера:").pack(anchor="w")
        self.arch_list = tk.Listbox(tab, height=6, exportselection=False, activestyle="none",
                                    bg=PANEL, fg=FG, selectbackground=ACCENT, selectforeground="white",
                                    highlightthickness=0, borderwidth=0)
        self.arch_list.pack(fill="x")
        self.arch_list.bind("<<ListboxSelect>>", self.archive_pick)

        credentials = ttk.Frame(tab)
        credentials.pack(fill="x", pady=(8, 0))
        ttk.Label(credentials, text="Логин", style="Muted.TLabel", width=7).grid(row=0, column=0, sticky="w")
        self.arch_user = tk.StringVar(value="admin")
        ttk.Entry(credentials, textvariable=self.arch_user, width=12).grid(row=0, column=1, columnspan=2, sticky="ew")
        ttk.Label(credentials, text="Пароль", style="Muted.TLabel", width=7).grid(row=1, column=0, sticky="w", pady=(2, 0))
        self.arch_pass = tk.StringVar()
        self.arch_pass_entry = ttk.Entry(credentials, textvariable=self.arch_pass, width=12, show="•")
        self.arch_pass_entry.grid(row=1, column=1, sticky="ew", pady=(2, 0))
        self.arch_show_pass = False
        ttk.Button(credentials, text="👁", width=3, style="Eye.TButton",
                   command=self.archive_toggle_password).grid(row=1, column=2, padx=(4, 0), pady=(2, 0))
        credentials.columnconfigure(1, weight=1)

        saved = self.ui.get("archive_range")
        now = datetime.datetime.now()
        if isinstance(saved, list) and len(saved) == 4:
            from_date, from_time, to_date, to_time = saved
        else:
            edge = now - datetime.timedelta(hours=6)
            from_date, from_time = edge.strftime("%d.%m.%Y"), edge.strftime("%H:%M")
            to_date, to_time = now.strftime("%d.%m.%Y"), now.strftime("%H:%M")
        self.arch_from_date = tk.StringVar(value=from_date)
        self.arch_from_time = tk.StringVar(value=from_time)
        self.arch_to_date = tk.StringVar(value=to_date)
        self.arch_to_time = tk.StringVar(value=to_time)

        period = ttk.Labelframe(tab, text="Период записи", padding=6)
        period.pack(fill="x", pady=(8, 0))
        ttk.Label(period, text="С", style="Muted.TLabel").grid(row=0, column=0, sticky="w")
        ttk.Entry(period, textvariable=self.arch_from_date, width=10).grid(row=0, column=1, padx=(4, 2))
        ttk.Entry(period, textvariable=self.arch_from_time, width=6).grid(row=0, column=2)
        ttk.Label(period, text="До", style="Muted.TLabel").grid(row=1, column=0, sticky="w", pady=(2, 0))
        ttk.Entry(period, textvariable=self.arch_to_date, width=10).grid(row=1, column=1, padx=(4, 2), pady=(2, 0))
        ttk.Entry(period, textvariable=self.arch_to_time, width=6).grid(row=1, column=2, pady=(2, 0))
        quick = ttk.Frame(period)
        quick.grid(row=2, column=0, columnspan=3, sticky="ew", pady=(6, 0))
        for text, hours in (("6 ч", 6), ("12 ч", 12), ("сутки", 24)):
            ttk.Button(quick, text=text, width=6,
                       command=lambda h=hours: self.archive_preset(h)).pack(side="left", padx=1)
        ttk.Button(quick, text="весь день", width=9,
                   command=self.archive_preset_day).pack(side="left", padx=1)

        ttk.Button(tab, text="Показать архив", style="Accent.TButton",
                   command=self.open_archive).pack(fill="x", pady=(10, 0))
        ttk.Label(tab, style="Muted.TLabel", wraplength=230, justify="left", text=(
            "Запись смотрится прямо с камеры, на диск ничего не качается.\n"
            "Зелёное на шкале - обычная запись, оранжевое - движение.\n"
            "Клик по шкале - воспроизведение с этого места.\n"
            "Логин и пароль - учётной записи камеры (как для веб-интерфейса), "
            "они сохраняются в cameras.json.")).pack(anchor="w", pady=(12, 0))

    def archive_toggle_password(self):
        self.arch_show_pass = not self.arch_show_pass
        self.arch_pass_entry.configure(show="" if self.arch_show_pass else "•")

    def archive_preset(self, hours):
        now = datetime.datetime.now()
        start = now - datetime.timedelta(hours=hours)
        self.arch_from_date.set(start.strftime("%d.%m.%Y"))
        self.arch_from_time.set(start.strftime("%H:%M"))
        self.arch_to_date.set(now.strftime("%d.%m.%Y"))
        self.arch_to_time.set(now.strftime("%H:%M"))

    def archive_preset_day(self):
        now = datetime.datetime.now()
        midnight = now.replace(hour=0, minute=0, second=0, microsecond=0)
        self.arch_from_date.set(midnight.strftime("%d.%m.%Y"))
        self.arch_from_time.set("00:00")
        self.arch_to_date.set(now.strftime("%d.%m.%Y"))
        self.arch_to_time.set(now.strftime("%H:%M"))

    def archive_range(self):
        start = _parse_when(self.arch_from_date.get(), self.arch_from_time.get())
        end = _parse_when(self.arch_to_date.get(), self.arch_to_time.get())
        if start is None or end is None:
            raise ValueError("Не понял дату/время: пиши так - 21.11.2026 и 13:00")
        if end <= start:
            raise ValueError("«До» должно быть позже «С»")
        return start, end

    def fill_archive_list(self, index=None):
        self.arch_list.delete(0, "end")
        for cam in self.cameras:
            self.arch_list.insert("end", cam.name)
        if not self.cameras:
            self.archive_cam = None
            return
        if index is None:
            index = self.cameras.index(self.archive_cam) if self.archive_cam in self.cameras else 0
        index = min(max(index, 0), len(self.cameras) - 1)
        self.arch_list.selection_clear(0, "end")
        self.arch_list.selection_set(index)
        self.archive_pick()

    def archive_pick(self, event=None):
        selection = self.arch_list.curselection()
        if not selection:
            return
        cam = self.cameras[selection[0]]
        self.archive_cam = cam
        info = _cam720_device_info(cam.onvif.host or cam.cfg.get("host", ""))
        user = cam.cfg.get("archive_user") or (info and info["user"]) or cam.cfg.get("user") or "admin"
        saved_pass = cam.cfg.get("archive_password", "")
        # Если в archive_password по ошибке сохранился RTSP-пароль, а в кэше CAM720 есть отдельный TUTK-пароль — берём его
        if info and info["password"] and saved_pass in ("", cam.cfg.get("password", "")):
            password = info["password"]
        elif saved_pass:
            password = saved_pass
        else:
            password = cam.cfg.get("password", "")
        if info and not cam.cfg.get("tutk_uid"):
            cam.cfg["tutk_uid"] = info["uid"]
        self.arch_user.set(user)
        self.arch_pass.set(password)

    def archive_save(self):
        cam = self.archive_cam
        if cam is None:
            return
        cam.cfg["archive_user"] = self.arch_user.get().strip() or "admin"
        cam.cfg["archive_password"] = self.arch_pass.get()
        self.save_config_quiet()

    def open_archive_button(self):
        """Кнопка «Архив» в верхней панели: сразу открывает шкалу выбранной камеры."""
        if not self.cameras:
            self.set_status("Сначала добавь камеры кнопкой «Камеры…»", error=True)
            return
        if not self.panel_visible:
            self.show_panel(True)
        self.panel.select(4)
        if self.selected and self.selected.camera in self.cameras:
            self.fill_archive_list(self.cameras.index(self.selected.camera))
        elif self.archive_cam is None:
            self.fill_archive_list(0)
        self.open_archive()

    def open_archive(self):
        if self.archive_cam is None:
            self.set_status("Выбери камеру в списке", error=True)
            return
        self.archive_save()
        self.archive_stop()
        self.archive_seq = -1
        self.archive_photo = None
        self.archive_visible = True
        self.archive_frame.place(x=0, y=0, relwidth=1, relheight=1)
        self.archive_frame.lift()
        for tile in self.tiles:
            tile.canvas.grid_remove()
        self.arch_title.configure(text=self.archive_cam.name)
        self.archive_load()
        if self.archive_job is None:
            self.archive_tick()

    def _cancel_archive_jobs(self):
        for attr in ("archive_start_job", "archive_seek_job", "archive_retry_job", "archive_job"):
            job = getattr(self, attr, None)
            if job is not None:
                try:
                    self.root.after_cancel(job)
                except tk.TclError:
                    pass
                setattr(self, attr, None)

    def close_archive(self):
        self.archive_stop()
        self.archive_close_connection()
        self._cancel_archive_jobs()
        self.archive_visible = False
        self.archive_frame.place_forget()
        self.apply_layout()
        self.set_status("Архив закрыт")

    def archive_reload(self):
        if not self.archive_visible:
            return
        self.archive_load()

    def archive_load(self):
        cam = self.archive_cam
        if cam is None:
            return
        self.archive_stop()
        self.archive_close_connection()
        self.archive_files = []
        self.archive_seq = -1
        self.archive_time = None
        self.archive_retry = 0
        self.archive_feedback("Загрузка списка записей...")
        self.archive_draw_timeline()
        try:
            t0, t1 = self.archive_range()
        except ValueError as error:
            self.archive_feedback(str(error), True)
            return
        self.arch_range_lbl.configure(text=f"{t0:%d.%m %H:%M} — {t1:%d.%m %H:%M}")
        host = cam.onvif.host or cam.cfg.get("host", "")
        user = self.arch_user.get().strip() or "admin"
        password = self.arch_pass.get()
        self.archive_t0, self.archive_t1 = t0, t1

        def work():
            dv = None
            proto = cam.cfg.get("archive_proto")
            if proto != "tutk":
                try:
                    dv = Dvrip(host, user, password)
                    files = dv.files(t0, t1)
                    cam.cfg["archive_proto"] = "dvrip"
                    self.inbox.put(lambda: self.archive_loaded(files, dv))
                    return
                except Exception as dv_err:
                    if dv is not None:
                        dv.close()
                        dv = None
                    if proto == "dvrip":
                        message = f"Нет доступа к архиву: {dv_err}"
                        self.inbox.put(lambda: self.archive_feedback(message, True))
                        return
            # Fallback / прямой режим для камер CAM720 / JA-A1K (TUTK P2P)
            try:
                info = _cam720_device_info(host)
                uid = cam.cfg.get("tutk_uid") or (info and info["uid"]) or tutk_discover_uid(host)
                if not uid:
                    raise DvripError("камера не отвечает ни по DVRIP (34567), ни по TUTK P2P")
                cam.cfg["tutk_uid"] = uid
                user_eff, password_eff = user, password
                try:
                    files = tutk_files(uid, user_eff, password_eff, t0, t1)
                except DvripError as err:
                    if "-20040" in str(err) and info and info["password"] and info["password"] != password_eff:
                        user_eff, password_eff = info["user"], info["password"]
                        files = tutk_files(uid, user_eff, password_eff, t0, t1)
                        cam.cfg["archive_user"] = user_eff
                        cam.cfg["archive_password"] = password_eff
                        self.inbox.put(lambda u=user_eff, p=password_eff: (self.arch_user.set(u), self.arch_pass.set(p)))
                    else:
                        raise
                cam.cfg["archive_proto"] = "tutk"
                self.inbox.put(lambda: self.archive_loaded(files, None))
            except Exception as error:
                message = f"Нет доступа к архиву: {error}"
                self.inbox.put(lambda: self.archive_feedback(message, True))

        threading.Thread(target=work, daemon=True).start()

    def archive_loaded(self, files, dv=None):
        if not self.archive_visible:
            if dv is not None:
                dv.close()
            return
        if self.arch_dvrip is not None and self.arch_dvrip is not dv:
            self.arch_dvrip.close()
        self.arch_dvrip = dv
        self.archive_files = files
        self.archive_draw_timeline()
        self.archive_update_legend()
        if not files:
            self.archive_feedback("За выбранный период записей нет")
            return
        counts = {}
        for file in files:
            tag = next((t for t in _file_tags(file) if t in TAG_COLORS), "R")
            counts[tag] = counts.get(tag, 0) + 1
        parts = ", ".join(f"{TAG_NAMES[tag]}: {counts[tag]}" for tag in ("M", "P", "R") if tag in counts)
        target = files[-2] if len(files) > 1 else files[-1]
        when = _parse_time(target.get("BeginTime"))
        if when:
            self.archive_time = when
            self.archive_move_playhead()
        self.archive_feedback(f"Записей: {len(files)} ({parts}) · нажми на шкалу, "
                              f"чтобы смотреть с нужного времени")

    def archive_update_legend(self):
        for child in self.arch_legend.winfo_children():
            child.destroy()
        present = {tag for file in self.archive_files for tag in _file_tags(file) if tag in TAG_COLORS}
        for tag in ("M", "P", "R"):
            if tag in present:
                ttk.Label(self.arch_legend, text=f"■ {TAG_NAMES[tag]}",
                          foreground=TAG_COLORS[tag]).pack(side="left", padx=5)

    @staticmethod
    def archive_tick_step(span):
        """Шаг подписей на шкале: от 5 минут до 2 суток, чтобы влезло ~8 штук."""
        for seconds in (300, 900, 1800, 3600, 7200, 10800, 21600, 43200, 86400, 172800):
            if span / seconds <= 10:
                return datetime.timedelta(seconds=seconds)
        return datetime.timedelta(seconds=172800)

    def archive_play_at(self, when, auto=False):
        if not self.archive_visible or self.archive_cam is None or not self.archive_files or self.archive_t0 is None:
            return
        file = next((f for f in self.archive_files
                     if (_parse_time(f.get("BeginTime")) or when) <= when <=
                     (_parse_time(f.get("EndTime")) or when)), None)
        if file is None:
            # попали в промежуток без записи - показываем ближайший кусок, а не «ничего»
            known = [f for f in self.archive_files if _parse_time(f.get("BeginTime"))]
            if not known:
                self.archive_feedback("За выбранный период записей нет", True)
                return
            file = min(known, key=lambda f: abs((_parse_time(f["BeginTime"]) - when).total_seconds()))
            when = _parse_time(file["BeginTime"])
        # у DVRIP последний файл камера ещё пишет - его воспроизведение часто не начинается
        if self.archive_cam.cfg.get("archive_proto") != "tutk":
            if len(self.archive_files) > 1 and file is self.archive_files[-1]:
                end = _parse_time(file.get("EndTime"))
                if end is None or (datetime.datetime.now() - end).total_seconds() < 120:
                    file = self.archive_files[-2]
                    when = _parse_time(file["BeginTime"])
        if auto:
            # на повторной попытке начинаем с начала куска - так камера отвечает надёжнее
            begin = _parse_time(file.get("BeginTime"))
            if begin:
                when = begin
        had_play = self.archive_play is not None
        self.archive_stop()
        if not auto:
            self.archive_restarts = 0
            self.archive_retry = 0
        self.archive_time = when
        self.archive_playing = True
        self.archive_show_loading(f"Загрузка {when:%H:%M:%S}…")
        self.archive_feedback(f"Загрузка записи с {when:%H:%M:%S}…")
        self.archive_move_playhead()
        for attr in ("archive_start_job", "archive_retry_job"):
            job = getattr(self, attr, None)
            if job is not None:
                self.root.after_cancel(job)
                setattr(self, attr, None)
        # камере нужно время, чтобы отпустить прошлую сессию воспроизведения
        if had_play:
            self.archive_start_job = self.root.after(800, lambda: self.archive_begin(when))
        else:
            self.archive_begin(when)

    def _update_archive_toggles(self):
        for spd, b in getattr(self, "arch_speed_btns", {}).items():
            b.configure(style="On.TButton" if spd == self.archive_speed else "TButton")
        for ch_id, b in getattr(self, "arch_ch_btns", {}).items():
            b.configure(style="On.TButton" if ch_id == self.archive_channel else "TButton")

    def archive_set_speed(self, speed):
        if self.archive_speed == speed:
            return
        self.archive_speed = speed
        self._update_archive_toggles()
        if self.archive_playing and self.archive_time is not None:
            self.archive_play_at(self.archive_time)

    def archive_set_channel(self, ch_id):
        if self.archive_channel == ch_id:
            return
        self.archive_channel = ch_id
        self._update_archive_toggles()
        if self.archive_playing and self.archive_time is not None:
            self.archive_play_at(self.archive_time)

    def archive_begin(self, when):
        self.archive_start_job = None
        if not self.archive_visible or not self.archive_playing or self.archive_cam is None:
            return
        cam = self.archive_cam
        host = cam.onvif.host or cam.cfg.get("host", "")
        user = self.arch_user.get().strip() or "admin"
        password = self.arch_pass.get()
        end = min(self.archive_t1, when + datetime.timedelta(hours=2))
        if cam.cfg.get("archive_proto") == "tutk" and cam.cfg.get("tutk_uid"):
            self.archive_play = TutkPlayback(
                cam.cfg["tutk_uid"], user, password, when, end,
                on_status=lambda text: self.inbox.put(lambda: self.archive_feedback(text)),
                channel=self.archive_channel, speed=self.archive_speed)
        else:
            self.archive_play = ArchivePlayback(
                host, user, password, when, end,
                on_status=lambda text: self.inbox.put(lambda: self.archive_feedback(text)),
                dv=None)
        self.archive_play.start()

    def archive_stop(self):
        self.archive_playing = False
        self.archive_hide_loading()
        play, self.archive_play = self.archive_play, None
        if play is not None:
            if self.arch_dvrip is not None:
                self.arch_dvrip.stop_playback()
            play.stop()

    def archive_close_connection(self):
        if self.arch_dvrip is not None:
            self.arch_dvrip.close()
            self.arch_dvrip = None

    def archive_toggle(self):
        if self.archive_playing:
            play = self.archive_play
            if play is not None:
                self.archive_time = play.get()[2]
            self.archive_stop()
            self.archive_feedback("Пауза")
            self.archive_move_playhead()
        elif self.archive_time:
            self.archive_play_at(self.archive_time)

    def archive_jump(self, minutes):
        """Перемотка по записи на N минут (камера не умеет ускоренное воспроизведение)."""
        if not self.archive_visible or self.archive_time is None or self.archive_t0 is None:
            return
        when = self.archive_time + datetime.timedelta(minutes=minutes)
        when = min(max(when, self.archive_t0), self.archive_t1)
        self.archive_play_at(when)

    def archive_next_motion(self):
        """Прыжок к следующему куску с движением."""
        if not self.archive_visible or not self.archive_files or self.archive_time is None:
            return
        for file in self.archive_files:
            begin = _parse_time(file.get("BeginTime"))
            if begin and begin > self.archive_time + datetime.timedelta(seconds=2) and \
                    any(tag in ("M", "P", "H") for tag in _file_tags(file)):
                self.archive_play_at(begin)
                return
        self.archive_feedback("Дальше движений в этом периоде нет")

    def archive_tick(self):
        self.archive_job = None
        if not self.archive_visible:
            return
        play = self.archive_play
        if play is not None:
            frame, seq, when = play.get()
            if frame is not None and seq != self.archive_seq:
                self.archive_seq = seq
                self.archive_draw_frame(frame)
                if self.archive_loading and self.archive_seek_job is None:
                    self.archive_hide_loading()
                    self.archive_feedback(f"Смотрю с {self.archive_time:%H:%M:%S}")
            if when is not None and self.archive_seek_job is None:
                self.archive_time = when
            if not play.is_alive() and self.archive_playing:
                self.archive_restarts += 1
                if self.archive_time and self.archive_restarts <= 5 and \
                        self.archive_time + datetime.timedelta(seconds=2) < self.archive_t1:
                    nxt = self.archive_time + datetime.timedelta(seconds=1)
                    self.archive_retry_job = self.root.after(1500, lambda: self.archive_play_at(nxt, auto=True))
                else:
                    self.archive_playing = False
                    self.archive_feedback("Запись закончилась")
        if self.archive_loading and self.archive_playing and time.time() - self.archive_loading_at > 8:
            self.archive_hide_loading()
            if self.archive_retry < 3:
                self.archive_retry += 1
                when = self.archive_time
                self.archive_feedback(f"Камера не ответила, пробую ещё раз ({self.archive_retry}/3)…")
                self.archive_stop()
                self.archive_close_connection()
                self.archive_retry_job = self.root.after(1200, lambda: self.archive_play_at(when, auto=True))
            else:
                self.archive_feedback("Камера не отдала видео. Нажми «Смотреть» ещё раз "
                                      "или выбери другое время.", True)
                self.archive_stop()
                self.archive_close_connection()
        if self.archive_loading:
            self.arch_pause_btn.configure(text="… загрузка")
        else:
            self.arch_pause_btn.configure(text="⏸ Пауза" if self.archive_playing else "▶ Смотреть")
        self.archive_move_playhead()
        self.archive_job = self.root.after(100, self.archive_tick)

    def _archive_time_at_x(self, x):
        width = max(self.arch_timeline.winfo_width(), 1)
        ratio = min(max(x / width, 0.0), 1.0)
        span = (self.archive_t1 - self.archive_t0).total_seconds()
        return self.archive_t0 + datetime.timedelta(seconds=ratio * span)

    def archive_seek(self, event):
        """Клик/протяжка по шкале: сразу видно, куда попали, а грузим после отпускания."""
        if not self.archive_visible or not self.archive_files or self.archive_t0 is None:
            return
        self.archive_time = self._archive_time_at_x(event.x)
        self.archive_move_playhead()
        self.archive_show_loading(f"Загрузка {self.archive_time:%H:%M:%S}…")
        self.archive_feedback(f"Загрузка записи с {self.archive_time:%H:%M:%S}…")
        if self.archive_seek_job is not None:
            self.root.after_cancel(self.archive_seek_job)
        self.archive_seek_job = self.root.after(1500, self.archive_seek_fire)

    def archive_seek_fire(self):
        if self.archive_seek_job is not None:
            try:
                self.root.after_cancel(self.archive_seek_job)
            except tk.TclError:
                pass
            self.archive_seek_job = None
        if self.archive_visible and self.archive_time:
            self.archive_play_at(self.archive_time)

    def archive_seek_done(self, event):
        if not self.archive_visible or not self.archive_files or self.archive_t0 is None:
            return
        self.archive_time = self._archive_time_at_x(event.x)
        self.archive_seek_fire()

    def archive_place_loading(self):
        if self.archive_loading_item is None:
            return
        canvas = self.arch_canvas
        canvas.coords(self.archive_loading_item, max(canvas.winfo_width(), 1) // 2,
                      max(canvas.winfo_height(), 1) // 2)

    def archive_show_loading(self, text="Загрузка записи…"):
        self.archive_loading = True
        self.archive_loading_at = time.time()
        canvas = self.arch_canvas
        if self.archive_loading_item is None:
            self.archive_loading_item = canvas.create_text(0, 0, text=text, fill="#ffd27f",
                                                           font=("Segoe UI", 14, "bold"), tags="loading")
        else:
            canvas.itemconfigure(self.archive_loading_item, text=text, state="normal")
        self.archive_place_loading()
        canvas.tag_raise("loading")

    def archive_hide_loading(self):
        self.archive_loading = False
        if self.archive_loading_item is not None:
            self.arch_canvas.itemconfigure(self.archive_loading_item, state="hidden")

    def archive_draw_timeline(self):
        canvas = self.arch_timeline
        canvas.delete("all")
        self.arch_playhead = None
        width = canvas.winfo_width()
        if width < 20:
            width = 600
        height = canvas.winfo_height() or 78
        if self.archive_t0 is None:
            return
        t0, t1 = self.archive_t0, self.archive_t1
        span = max((t1 - t0).total_seconds(), 1.0)
        top, bottom = height - 36, height - 8
        canvas.create_rectangle(0, 0, width, height, fill="#101113", outline="")
        step = self.archive_tick_step(span)
        same_day = t0.date() == t1.date()
        mark = t0.replace(minute=0, second=0, microsecond=0)
        while mark <= t1:
            x = int((mark - t0).total_seconds() / span * width)
            if 0 <= x <= width:
                canvas.create_line(x, 4, x, bottom, fill="#2a2d33")
                label = mark.strftime("%H:%M" if same_day else "%d.%m %H:%M")
                canvas.create_text(x + 3, 4, text=label, fill=MUTED, anchor="nw", font=("Segoe UI", 8))
            mark += step
        for file in self.archive_files:
            start, end = _parse_time(file.get("BeginTime")), _parse_time(file.get("EndTime"))
            if start is None or end is None:
                continue
            x0 = int((start - t0).total_seconds() / span * width)
            x1 = max(x0 + 1, int((end - t0).total_seconds() / span * width))
            tag = next((t for t in _file_tags(file) if t in TAG_COLORS), "R")
            canvas.create_rectangle(x0, top, min(x1, width), bottom, fill=TAG_COLORS[tag], outline="")
        self.arch_playhead = canvas.create_line(-10, 2, -10, height - 4, fill="#ff4d4d", width=2)
        self.archive_move_playhead()

    def archive_move_playhead(self):
        canvas = getattr(self, "arch_timeline", None)
        if canvas is None or self.arch_playhead is None or self.archive_t0 is None or self.archive_time is None:
            return
        width = canvas.winfo_width() or 600
        span = max((self.archive_t1 - self.archive_t0).total_seconds(), 1.0)
        x = int((self.archive_time - self.archive_t0).total_seconds() / span * width)
        height = canvas.winfo_height() or 78
        canvas.coords(self.arch_playhead, x, 2, x, height - 4)

    def archive_draw_frame(self, frame):
        canvas = self.arch_canvas
        width, height = canvas.winfo_width(), canvas.winfo_height()
        if width < 20 or height < 20:
            return
        ih, iw = frame.shape[:2]
        scale = min(width / iw, height / ih)
        dw, dh = max(1, int(iw * scale)), max(1, int(ih * scale))
        resized = cv2.resize(frame, (dw, dh), interpolation=cv2.INTER_AREA)
        photo = Image.fromarray(cv2.cvtColor(resized, cv2.COLOR_BGR2RGB))
        if self.archive_photo is None or self.archive_photo.width() != dw or self.archive_photo.height() != dh:
            self.archive_photo = ImageTk.PhotoImage(photo)
            canvas.itemconfigure(self.arch_image, image=self.archive_photo)
        else:
            self.archive_photo.paste(photo)
        canvas.coords(self.arch_image, (width - dw) // 2, (height - dh) // 2)

    def archive_feedback(self, text, error=False):
        self.arch_status_lbl.configure(text=text, foreground="#ff8080" if error else MUTED)
        if error:
            self.set_status(text, error=True)

    def archive_download(self):
        if not self.archive_visible or self.archive_cam is None or not self.archive_files:
            self.set_status("Сначала открой архив и выбери место на шкале", error=True)
            return
        if self.archive_dl_stop is not None:
            self.archive_dl_stop.set()
            return
        when = self.archive_time or self.archive_t0
        file = next((f for f in self.archive_files
                     if (_parse_time(f.get("BeginTime")) or when) <= when <=
                     (_parse_time(f.get("EndTime")) or when)), None)
        if file is None:
            self.set_status("Под курсором нет записи", error=True)
            return
        cam = self.archive_cam
        host = cam.onvif.host or cam.cfg.get("host", "")
        user = self.arch_user.get().strip() or "admin"
        password = self.arch_pass.get()

        if cam.cfg.get("archive_proto") == "tutk" and cam.cfg.get("tutk_uid"):
            mins = simpledialog.askinteger(
                "Скачать кусок",
                f"Сколько минут скачать начиная с {when:%H:%M:%S}?\n"
                f"Поток: {('оба канала' if self.archive_channel == 2 else f'канал {self.archive_channel + 1}')}",
                initialvalue=2, minvalue=1, maxvalue=60, parent=self.root
            )
            if not mins:
                return
            self._archive_download_tutk(cam, user, password, when, mins)
            return

        begin, end = _parse_time(file["BeginTime"]), _parse_time(file["EndTime"])
        REC_DIR.mkdir(exist_ok=True)
        path = REC_DIR / f"{safe_filename(self.archive_cam.name)}_{begin:%Y-%m-%d_%H-%M-%S}.h264"
        name = file.get("FileName")
        self.archive_feedback(f"Скачиваю {path.name}...")

        def work():
            written = 0
            dv = data = None
            try:
                dv = Dvrip(host, user, password)
                data = socket.create_connection((host, DVRIP_PORT), timeout=10)
                data.settimeout(10)
                stream = dv.start_stream(data, begin, end, name=name, action="DownloadStart")
                with open(path, "wb") as out:
                    while True:
                        head = _read_all(stream, DVRIP_HEADER.size)
                        _, _, _, _, _, _, ptype, length = DVRIP_HEADER.unpack(head)
                        payload = _read_all(stream, length) if length else b""
                        if ptype not in (1422, 1426) or not payload:
                            continue
                        out.write(payload[16:] if written == 0 else payload)
                        written += len(payload)
            except (socket.timeout, OSError):
                pass
            except Exception as error:
                self.inbox.put(lambda: self.archive_feedback(f"Скачать не вышло: {error}", True))
                return
            finally:
                if data is not None:
                    try:
                        data.close()
                    except OSError:
                        pass
                if dv is not None:
                    dv.stop_playback()
                    dv.close()
            message = f"Скачано {written/1024/1024:.1f} МБ: {REC_DIR.name}\\{path.name} (поток H.264/H.265)"
            self.inbox.put(lambda: self.archive_feedback(message))

        threading.Thread(target=work, daemon=True).start()

    def _archive_download_tutk(self, cam, user, password, when, minutes):
        dll_dir = _cam720_dir()
        if dll_dir is None or not TUTK_BRIDGE.exists():
            self.archive_feedback("Нет tutk_bridge.exe или tutk_dlls", True)
            return
        REC_DIR.mkdir(exist_ok=True)
        uid = cam.cfg["tutk_uid"]
        ch = self.archive_channel
        stop_ev = threading.Event()
        self.archive_dl_stop = stop_ev
        self.arch_dl_btn.configure(text="■ Стоп скач.")
        self.archive_feedback(f"Скачиваю {minutes} мин с {when:%H:%M:%S}...")

        def work():
            proc = None
            outs = {}
            paths = {}
            codecs = {}
            pts0 = None
            target_sec = minutes * 60
            try:
                flags = getattr(subprocess, "CREATE_NO_WINDOW", 0)
                proc = subprocess.Popen(
                    [str(TUTK_BRIDGE), str(dll_dir), "play", uid, user, password,
                     str(int(when.timestamp())), str(ch), "1"],
                    stdout=subprocess.PIPE, stderr=subprocess.PIPE, creationflags=flags
                )
                stdout = proc.stdout
                hdr_struct = struct.Struct("<III")
                while not stop_ev.is_set():
                    hdr = stdout.read(12)
                    if len(hdr) < 12:
                        break
                    size, pts, flags_val = hdr_struct.unpack(hdr)
                    ch_id = (flags_val >> 8) & 0xFF
                    if size <= 0 or size > 4_000_000:
                        break
                    data = _read_all(stdout, size)
                    if pts0 is None and pts > 0:
                        pts0 = pts
                    if pts0 and pts - pts0 > target_sec:
                        break
                    if ch_id not in outs:
                        p = REC_DIR / f"{safe_filename(cam.name)}_ch{ch_id + 1}_{when:%Y-%m-%d_%H-%M-%S}.mp4"
                        paths[ch_id] = p
                        out = av.open(str(p), "w", format="mp4", options={"movflags": "+faststart"})
                        stream = out.add_stream("h264", rate=15)
                        stream.time_base = Fraction(1, 90000)
                        outs[ch_id] = (out, stream, 0)
                        codecs[ch_id] = av.CodecContext.create("h264", "r")
                    out, stream, idx = outs[ch_id]
                    for pkt in codecs[ch_id].parse(data):
                        if idx == 0:
                            # Ждём первый keyframe с SPS/PPS, чтобы плеер Windows мог открыть файл
                            if not pkt.is_keyframe:
                                continue
                            sps_pps = data[:data.find(b"\x00\x00\x00\x01\x65")] if b"\x00\x00\x00\x01\x65" in data else b""
                            if sps_pps and not stream.codec_context.extradata:
                                stream.codec_context.extradata = sps_pps
                        pkt.stream = stream
                        pkt.time_base = Fraction(1, 90000)
                        ts_val = idx * 6000   # 15 fps -> 90000 / 15 = 6000 тиков на кадр
                        pkt.pts = ts_val
                        pkt.dts = ts_val
                        pkt.duration = 6000
                        out.mux(pkt)
                        idx += 1
                    outs[ch_id] = (out, stream, idx)
            except Exception as err:
                self.inbox.put(lambda e=err: self.archive_feedback(f"Скачать не вышло: {e}", True))
                return
            finally:
                if proc is not None:
                    try:
                        proc.terminate()
                    except OSError:
                        pass
                for out, stream, _ in outs.values():
                    try:
                        out.close()
                    except Exception:
                        pass
                self.inbox.put(lambda: (
                    setattr(self, "archive_dl_stop", None),
                    self.arch_dl_btn.configure(text="Скачать кусок")
                ))
            names = ", ".join(p.name for p in paths.values())
            msg = f"Сохранено в {REC_DIR.name}: {names}" if names else "Не удалось получить кадры за этот интервал"
            self.inbox.put(lambda m=msg: self.archive_feedback(m, not bool(names)))

        threading.Thread(target=work, daemon=True).start()

    # ------------------------------------------------ состояние окна
    @staticmethod
    def load_ui_state():
        try:
            return json.loads(UI_STATE.read_text(encoding="utf-8"))
        except (OSError, ValueError):
            return {}

    def close(self):
        if self.ptz_cam is not None:
            try:
                self.ptz_cam.onvif.stop()
            except OnvifError:
                pass
        self.remember_hd()
        self.archive_stop()
        self.archive_close_connection()
        self._cancel_archive_jobs()
        state = {"vertical": self.vertical, "panel": self.panel_visible, "speed": round(self.speed.get(), 2),
                 "volume": round(self.volume.get(), 2), "hd_urls": sorted(self.hd_urls),
                 "order": [t.id for t in self.tiles] or self.order,
                 "tab": self.panel.index("current"),
                 "archive_range": [self.arch_from_date.get(), self.arch_from_time.get(),
                                   self.arch_to_date.get(), self.arch_to_time.get()],
                 "motion": {"enabled": self.motion_enabled.get(), "sensitivity": round(self.motion_sens.get(), 1),
                            "sound": self.motion_sound.get(), "flash": self.motion_flash.get(),
                            "always": self.motion_always.get(), "off": sorted(self.motion_off)}}
        if not self.fullscreen:
            state["geometry"] = self.root.geometry()
        try:
            UI_STATE.write_text(json.dumps(state, ensure_ascii=False, indent=2), encoding="utf-8")
        except OSError:
            pass
        recording = [s for s in self.streams if s.recording]
        self.unload_cameras()
        for s in recording:
            s.join(timeout=2)
        self.root.destroy()


APP_ID = "bagbirs.LiteCam"  # своя кнопка на панели задач, не общая с другими программами на Python


def make_icon():
    """Иконка окна рисуется прямо здесь - отдельный файл картинки не нужен."""
    n = 256
    img = Image.new("RGBA", (n, n), (0, 0, 0, 0))
    d = ImageDraw.Draw(img)
    d.rounded_rectangle((8, 8, n - 8, n - 8), radius=56, fill=(47, 111, 214))
    d.rounded_rectangle((34, 78, 170, 182), radius=22, fill=(245, 247, 250))   # корпус
    d.polygon([(168, 112), (226, 80), (226, 180), (168, 148)], fill=(245, 247, 250))  # объектив-раструб
    d.ellipse((66, 96, 134, 164), fill=(27, 28, 31))                            # объектив
    d.ellipse((82, 112, 118, 148), fill=(61, 139, 253))
    d.ellipse((92, 120, 104, 132), fill=(220, 235, 255))                         # блик
    d.ellipse((140, 90, 158, 108), fill=(235, 64, 58))                           # огонёк записи
    return [img.resize((k, k), Image.LANCZOS) for k in (16, 24, 32, 48, 64, 256)]


def main():
    try:
        ctypes.windll.shcore.SetProcessDpiAwareness(1)
    except Exception:
        pass
    try:
        ctypes.windll.shell32.SetCurrentProcessExplicitAppUserModelID(APP_ID)
    except Exception:
        pass
    root = tk.Tk()
    try:
        root.iconphoto(True, *[ImageTk.PhotoImage(i) for i in make_icon()])  # True - и для окна настроек
    except Exception:
        pass
    try:
        App(root)
    except (OSError, ValueError, KeyError) as e:
        root.withdraw()
        messagebox.showerror("LiteCam", f"Не удалось прочитать {CONFIG.name}:\n{e}")
        return
    root.mainloop()


if __name__ == "__main__":
    main()
