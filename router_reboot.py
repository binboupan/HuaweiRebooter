#!/usr/bin/env python3
"""Reboot a Huawei router at scheduled times every night.

Verified against a Huawei H158-381 (5G CPE Pro 5, HiLink firmware) and written to
also cover the two other common Huawei web interfaces:

  * HiLink CPE / 5G CPE (H158, H122, B525, B535, ...):
        GET /                      -> SessionID cookie (required first)
        GET /api/webserver/token   -> CSRF token (last 32 chars, single use)
        POST /api/user/challenge_login   (SCRAM-SHA256 nonce exchange)
        POST /api/user/authentication_login  (client proof)
        POST /api/device/control   <Control>1</Control>  = reboot
    Older HiLink firmware without SCRAM falls back to POST /api/user/login
    with the password_type 0/3/4 hashes.
  * HG / EchoLife ONT (HG8245H, HG8546M, HG8010H, ...):
        /asp/GetRandCount.asp + /login.cgi + /html/ssmp/deviceinfo/device_reboot.asp

Usage:
    pip install requests

    python3 router_reboot.py --check          # log in, print model/uptime, no reboot
    python3 router_reboot.py --now            # reboot once now
    python3 router_reboot.py --at 03:00       # reboot nightly at 03:00 (stays running)
    python3 router_reboot.py --at 03:00,05:30 --log reboot.log

Credentials come from --username/--password or ROUTER_USER/ROUTER_PASS.
Run it in the background with systemd or:
    nohup python3 router_reboot.py --at 03:00 >/dev/null 2>&1 &
"""

from __future__ import annotations

import argparse
import base64
import collections
import datetime as dt
import hashlib
import hmac
import html
import logging
import os
import re
import secrets
import sys
import time
from typing import Iterable, Sequence
from xml.sax.saxutils import escape

import requests
from requests.adapters import HTTPAdapter

try:  # the router uses a self-signed certificate; only LAN traffic is affected
    import urllib3

    urllib3.disable_warnings(urllib3.exceptions.InsecureRequestWarning)
except Exception:  # pragma: no cover
    pass

LOG = logging.getLogger("router-reboot")

DEFAULT_HOST = "192.168.1.1"
DEFAULT_USER = "admin"
DEFAULT_PASSWORD = "admin"

XML_HEADER = "<?xml version='1.0' encoding='UTF-8'?>"

# HiLink / CPE API
PATH_WEB_PAGE = "/"
PATH_TOKEN = "/api/webserver/token"
PATH_STATE_LOGIN = "/api/user/state-login"
PATH_CHALLENGE = "/api/user/challenge_login"
PATH_AUTH = "/api/user/authentication_login"
PATH_LOGIN = "/api/user/login"
PATH_DEVICE_CONTROL = "/api/device/control"
PATH_DEVICE_REBOOT = "/api/device/reboot"
PATH_BASIC_INFO = "/api/device/basic_information"
PATH_BOOT_TIME = "/api/device/boot_time"

# HG / EchoLife ONT
ONT_RAND = "/asp/GetRandCount.asp"
ONT_LOGIN = "/login.cgi"
ONT_REBOOT_CANDIDATES = (
    "/html/ssmp/deviceinfo/device_reboot.asp",
    "/html/management/reboot.asp",
    "/goform/reboot",
)
ONT_INFO = "/html/ssmp/deviceinfo/deviceinfo.asp"

ERROR_MEANINGS = {
    100002: "not supported by this firmware",
    100003: "no rights (not logged in / session lost)",
    100004: "device busy",
    100005: "malformed request",
    100006: "bad request parameters",
    108006: "wrong username or password",
    108007: "wrong username or password",
    125001: "account locked by the router",
    125002: "session invalid or account locked",
    125003: "refused (token or credentials)",
}

TOKEN_HEADERS = (
    "__RequestVerificationTokenone",
    "__RequestVerificationTokenOne",
    "__RequestVerificationTokentwo",
    "__RequestVerificationTokenTwo",
    "__RequestVerificationToken",
)

TOKEN_RE = re.compile(r"x\.X_HW_Token=([0-9A-Za-z]+)")


class RouterError(RuntimeError):
    """The router refused the request, or the endpoint is not what we expect."""


# --------------------------------------------------------------------------- #
# HTTP helpers
# --------------------------------------------------------------------------- #
def new_session() -> requests.Session:
    s = requests.Session()
    s.mount("http://", HTTPAdapter(max_retries=0))
    s.trust_env = False  # never send router traffic through a proxy
    s.headers.update(
        {
            "User-Agent": (
                "Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 "
                "(KHTML, like Gecko) Chrome/120.0 Safari/537.36"
            ),
            "Accept": "application/xml, text/xml, application/json, */*; q=0.01",
            "X-Requested-With": "XMLHttpRequest",
            "_ResponseSource": "Broswer",  # the router's own (sic) header
        }
    )
    return s


def xml_tag(text: str, tag: str) -> str | None:
    name = re.escape(tag)
    m = re.search(rf"<{name}>(.*?)</{name}>", text or "", re.S)
    return m.group(1).strip() if m else None


def api_code(text: str) -> int | None:
    m = re.search(r"<code>(\d+)</code>", text or "")
    return int(m.group(1)) if m else None


def error_text(code: int | None, body: str | None = None) -> str:
    if code is None:
        return "unexpected response"
    meaning = ERROR_MEANINGS.get(code, "router error")
    return f"{code} ({meaning})"


def snippet(body: str | None, limit: int = 200) -> str:
    return re.sub(r"\s+", " ", (body or "").strip())[:limit]


def wrap(inner: str) -> str:
    return f"{XML_HEADER}<request>{inner}</request>"


# --------------------------------------------------------------------------- #
# Driver base
# --------------------------------------------------------------------------- #
class Driver:
    name = "base"

    def __init__(self, base: str, username: str, password: str, timeout: float):
        self.base = base.rstrip("/")
        self.username = username
        self.password = password
        self.timeout = timeout
        self.s = new_session()

    def url(self, path: str) -> str:
        return self.base + path

    def get(self, path: str, **kw) -> requests.Response:
        return self.s.get(self.url(path), timeout=self.timeout, verify=False, **kw)

    def post(self, path: str, **kw) -> requests.Response:
        return self.s.post(self.url(path), timeout=self.timeout, verify=False, **kw)

    def login(self) -> None:  # pragma: no cover - overridden
        raise NotImplementedError

    def reboot(self) -> None:  # pragma: no cover - overridden
        raise NotImplementedError

    def describe(self) -> str:  # pragma: no cover - overridden
        return "(no device info available)"

    # --- SCRAM-SHA256, as implemented by the router's own SCRAMJS script --- #
    @staticmethod
    def _scram_salted(password: str, salt_hex: str, iterations: int) -> bytes:
        return hashlib.pbkdf2_hmac(
            "sha256", password.encode("utf-8"), bytes.fromhex(salt_hex), iterations, dklen=32
        )

    @staticmethod
    def _hmac(key: bytes, msg: bytes) -> bytes:
        return hmac.new(key, msg, hashlib.sha256).digest()

    @classmethod
    def scram_proof(cls, password: str, salt_hex: str, iterations: int,
                    client_nonce: str, server_nonce: str) -> tuple[str, str]:
        """Return (client proof hex, expected server signature hex).

        Message/key order matches the firmware: HMAC(key="Client Key", msg=salted),
        HMAC(key=auth_message, msg=stored_key), auth_message = nonce,snonce,snonce.
        """
        auth_message = f"{client_nonce},{server_nonce},{server_nonce}".encode()
        salted = cls._scram_salted(password, salt_hex, iterations)
        client_key = cls._hmac(b"Client Key", salted)
        stored_key = hashlib.sha256(client_key).digest()
        client_signature = cls._hmac(auth_message, stored_key)
        proof = bytes(a ^ b for a, b in zip(client_key, client_signature)).hex()
        server_key = cls._hmac(b"Server Key", salted)
        server_signature = cls._hmac(auth_message, server_key).hex()
        return proof, server_signature


# --------------------------------------------------------------------------- #
# HiLink / CPE driver (H158-381, H122-373, B525, B535, ...)
# --------------------------------------------------------------------------- #
class HiLinkDriver(Driver):
    name = "hilink"

    def __init__(self, *a, **kw):
        super().__init__(*a, **kw)
        self.tokens: collections.deque[str] = collections.deque()
        self.logged_in = False
        self.password_type: str | None = None

    # -- session / CSRF ---------------------------------------------------- #
    def open_web_session(self) -> None:
        """Load the web page: the router only hands out a usable SessionID here."""
        try:
            self.get(PATH_WEB_PAGE)
        except requests.RequestException as exc:
            raise RouterError(f"cannot reach router at {self.base}: {exc}") from exc

    def fetch_token(self) -> str:
        resp = self.get(PATH_TOKEN)
        token = xml_tag(resp.text, "token")
        if not token:
            raise RouterError(f"no CSRF token available: {snippet(resp.text)}")
        # The router escapes "/" as &#x2F; inside <token>; the header must be literal.
        token = html.unescape(token).strip()
        return token[-32:]  # the last 32 characters are the usable token

    def take_token(self) -> str:
        return self.tokens.popleft() if self.tokens else self.fetch_token()

    def harvest_tokens(self, resp: requests.Response) -> None:
        for name in TOKEN_HEADERS:
            value = resp.headers.get(name)
            if not value:
                continue
            for part in value.split("#"):
                part = html.unescape(part).strip()
                if part:
                    self.tokens.append(part)
            break

    # -- requests ---------------------------------------------------------- #
    def post_xml(self, path: str, inner: str, retry_token: bool = True) -> requests.Response:
        token = self.take_token()
        headers = {"__RequestVerificationToken": token, "Content-Type": "text/xml; charset=UTF-8"}
        try:
            resp = self.post(path, data=wrap(inner), headers=headers)
        except (requests.ConnectionError, requests.Timeout):
            raise
        self.harvest_tokens(resp)
        code = api_code(resp.text)
        # 100003/125003 here mean our token went stale; one retry with a fresh one.
        if retry_token and code in (100003, 125003, 125002):
            self.tokens.clear()
            return self.post_xml(path, inner, retry_token=False)
        return resp

    def get_xml(self, path: str) -> str:
        resp = self.get(path)
        if api_code(resp.text) is not None:
            raise RouterError(f"GET {path} refused: {error_text(api_code(resp.text))}")
        return resp.text

    # -- login ------------------------------------------------------------- #
    def login(self) -> None:
        self.open_web_session()
        state = self.get_xml(PATH_STATE_LOGIN)
        self.password_type = xml_tag(state, "password_type") or "4"

        if xml_tag(state, "State") == "0":
            LOG.info("already logged in (session accepted)")
            self.logged_in = True
            return

        if xml_tag(state, "lockstatus") == "1":
            wait = xml_tag(state, "remainwaittime") or "?"
            raise RouterError(f"login locked by the router, retry after {wait}s")

        self.tokens.clear()  # tokens from before the login are stale

        try:
            self._scram_login()
        except _ChallengeUnsupported:
            LOG.info("SCRAM login unsupported by this firmware, using legacy login")
            self._legacy_login()

    def _challenge(self, nonce: str) -> requests.Response:
        inner = (
            f"<username>{escape(self.username)}</username>"
            f"<firstnonce>{nonce}</firstnonce><mode>1</mode>"
        )
        resp = self.post_xml(PATH_CHALLENGE, inner, retry_token=False)
        return resp

    def _scram_login(self) -> None:
        nonce = secrets.token_hex(32)  # 64 lowercase hex chars, as the UI sends

        # The router refuses the first challenge of a fresh process (125003) before it
        # checks any credential, so a refusal here is retried with a new web session and
        # token. Only "not supported" means the firmware has no SCRAM login at all.
        resp = None
        last_code = None
        for attempt in range(3):
            resp = self._challenge(nonce)
            code = api_code(resp.text)
            if code is None:
                break
            if code == 100002:
                raise _ChallengeUnsupported()
            last_code = code
            LOG.debug("challenge refused (%s), refreshing session (attempt %d/3)",
                      error_text(code), attempt + 1)
            self.open_web_session()
            self.tokens.clear()
        else:
            raise RouterError(
                f"login challenge refused: {error_text(last_code)} - the router is not "
                "accepting sessions right now; nothing was sent as a password, retry later"
            )

        salt_hex = xml_tag(resp.text, "salt")
        server_nonce = xml_tag(resp.text, "servernonce")
        iterations_raw = xml_tag(resp.text, "iterations")
        if not (salt_hex and server_nonce and iterations_raw):
            raise RouterError(f"unexpected challenge response: {snippet(resp.text)}")
        if not server_nonce.startswith(nonce):
            raise RouterError("router returned a server nonce that does not match ours")
        iterations = int(iterations_raw)
        if not 1000 <= iterations <= 1_000_000:
            raise RouterError(f"router asked for {iterations} PBKDF2 iterations, refusing")

        proof, expected_signature = self.scram_proof(
            self.password, salt_hex, iterations, nonce, server_nonce
        )
        inner = (
            f"<clientproof>{proof}</clientproof>"
            f"<finalnonce>{escape(server_nonce)}</finalnonce>"
        )
        auth = self.post_xml(PATH_AUTH, inner, retry_token=False)

        code = api_code(auth.text)
        if code in (108006, 108007, 125003):
            raise RouterError(
                f"wrong username or password: {error_text(code)} "
                "(the router counts failed attempts; not retrying)"
            )
        if code is not None:
            raise RouterError(f"login failed: {error_text(code)}")

        signature = xml_tag(auth.text, "serversignature")
        if signature and signature.lower() != expected_signature:
            raise RouterError("router failed the SCRAM server-signature check")

        self.harvest_tokens(auth)
        self.logged_in = True
        LOG.info("logged in (SCRAM, password_type %s)", self.password_type)

    def _legacy_login(self) -> None:
        """Older HiLink firmware: POST /api/user/login with a hashed password."""
        token = self.fetch_token()
        ptype = self.password_type or "4"
        if ptype == "4":
            inner_hash = base64.b64encode(
                hashlib.sha256(self.password.encode()).hexdigest().encode()
            ).decode()
            blob = self.username + inner_hash + token
            password = base64.b64encode(
                hashlib.sha256(blob.encode()).hexdigest().encode()
            ).decode()
        elif ptype == "3":
            password = base64.b64encode(
                hashlib.sha256(self.password.encode()).hexdigest().encode()
            ).decode()
        else:
            password = base64.b64encode(self.password.encode()).decode()

        inner = (
            f"<Username>{escape(self.username)}</Username>"
            f"<Password>{password}</Password><password_type>{ptype}</password_type>"
        )
        resp = self.post_xml(PATH_LOGIN, inner, retry_token=False)
        code = api_code(resp.text)
        if code is not None:
            raise RouterError(f"login failed: {error_text(code)}")
        self.harvest_tokens(resp)
        self.logged_in = True
        LOG.info("logged in (legacy hash, password_type %s)", ptype)

    # -- actions ----------------------------------------------------------- #
    def _ensure_login(self) -> None:
        if not self.logged_in:
            self.login()

    def reboot(self) -> None:
        self._ensure_login()
        try:
            resp = self.post_xml(PATH_DEVICE_CONTROL, "<Control>1</Control>")
        except (requests.ConnectionError, requests.Timeout):
            LOG.info("connection dropped while sending reboot (router is restarting)")
            return

        code = api_code(resp.text)
        if code == 100003:  # session lost between login and reboot
            LOG.info("session expired, logging in again")
            self.logged_in = False
            self.login()
            resp = self.post_xml(PATH_DEVICE_CONTROL, "<Control>1</Control>")
            code = api_code(resp.text)

        if code in (100002, 100003):
            LOG.info("%s not accepted on this firmware, trying %s", PATH_DEVICE_CONTROL, PATH_DEVICE_REBOOT)
            resp = self.post_xml(PATH_DEVICE_REBOOT, "")
            code = api_code(resp.text)

        if code is not None:
            raise RouterError(f"reboot refused: {error_text(code)}")
        LOG.info("reboot command accepted (%s)", snippet(resp.text, 60) or "no body")

    def describe(self) -> str:
        try:
            self._ensure_login()
            info = self.get_xml(PATH_BASIC_INFO)
            boot = self.get_xml(PATH_BOOT_TIME)
        except (RouterError, requests.RequestException) as exc:
            return f"(device info unavailable: {exc})"
        fields = []
        for tag, label in (
            ("spreadname_en", "model"),
            ("devicename", "device"),
            ("classify", "type"),
        ):
            value = xml_tag(info, tag)
            if value:
                fields.append(f"{label}={value}")
        uptime = xml_tag(boot, "boot_time")
        if uptime:
            fields.append(f"uptime={uptime}")
        return ", ".join(fields) or "(no details)"


class _ChallengeUnsupported(Exception):
    """The firmware has no SCRAM login; fall back to the legacy hash."""


# --------------------------------------------------------------------------- #
# HG / EchoLife ONT driver
# --------------------------------------------------------------------------- #
class OntDriver(Driver):
    name = "ont"

    def _token_from(self, *responses: requests.Response) -> str | None:
        for resp in responses:
            for value in resp.cookies.values():
                if value:
                    return value
            for match in TOKEN_RE.finditer(resp.text or ""):
                return match.group(1)
        return None

    def login(self) -> None:
        try:
            rand = self.post(ONT_RAND, data="")
        except requests.RequestException as exc:
            raise RouterError(f"cannot reach {ONT_RAND}: {exc}") from exc
        token = (rand.text or "").strip()
        if not token or "<" in token:
            m = TOKEN_RE.search(rand.text or "")
            token = m.group(1) if m else ""

        form = {
            "UserName": self.username,
            "PassWord": base64.b64encode(self.password.encode()).decode(),
            "Language": "english",
        }
        if token:
            form["x.X_HW_Token"] = token
        resp = self.post(ONT_LOGIN, data=form)

        body = (resp.text or "").lower()
        self.token = self._token_from(resp) or (token or None)
        ok = (
            resp.status_code == 200
            and (self.token is not None or "success" in body or "err=0" in body)
            and "error" not in body
            and "wrong" not in body
        )
        if not ok:
            raise RouterError(f"login failed: HTTP {resp.status_code} {snippet(resp.text)}")
        LOG.info("logged in to ONT router")

    def _headers(self) -> dict[str, str]:
        headers = {"Content-Type": "application/x-www-form-urlencoded"}
        if getattr(self, "token", None):
            headers["Cookie"] = f"x.X_HW_Token={self.token}"
        return headers

    def reboot(self) -> None:
        if not getattr(self, "token", None):
            self.login()
        last_error = "no endpoint answered"
        for path in ONT_REBOOT_CANDIDATES:
            data = {"x.X_HW_Token": self.token} if self.token else {}
            try:
                resp = self.post(path, data=data, headers=self._headers())
            except (requests.ConnectionError, requests.Timeout):
                LOG.info("connection dropped while sending reboot to %s (restarting)", path)
                return
            if resp.status_code == 404:
                last_error = f"{path}: HTTP 404"
                continue
            if resp.status_code != 200:
                last_error = f"{path}: HTTP {resp.status_code}"
                continue
            body = (resp.text or "").lower()
            if "error" in body and "success" not in body:
                last_error = f"{path}: {snippet(resp.text)}"
                continue
            LOG.info("reboot command accepted via %s", path)
            return
        raise RouterError(f"reboot failed: {last_error}")

    def describe(self) -> str:
        try:
            resp = self.get(ONT_INFO, headers=self._headers())
        except requests.RequestException:
            return "(device info unavailable)"
        if resp.status_code != 200:
            return "(device info unavailable)"
        fields = []
        for tag, label in (
            ("DeviceName", "model"),
            ("SoftwareVersion", "firmware"),
            ("SerialNumber", "serial"),
        ):
            value = xml_tag(resp.text, tag)
            if value:
                fields.append(f"{label}={value}")
        return ", ".join(fields) or "(no details)"


# --------------------------------------------------------------------------- #
# Detection / factory
# --------------------------------------------------------------------------- #
def base_url(host: str) -> str:
    if host.startswith(("http://", "https://")):
        return host.rstrip("/")
    return "http://" + host.strip("/")


def make_driver(host: str, username: str, password: str, timeout: float,
                driver: str = "auto") -> Driver:
    base = base_url(host)
    if driver == "hilink":
        return HiLinkDriver(base, username, password, timeout)
    if driver == "ont":
        return OntDriver(base, username, password, timeout)

    probe = new_session()
    try:  # the HiLink API answers this with <password_type> and <State>
        resp = probe.get(base + PATH_STATE_LOGIN, timeout=min(timeout, 6), verify=False)
        if resp.status_code == 200 and "<State>" in (resp.text or ""):
            LOG.info("detected Huawei HiLink/CPE API router")
            return HiLinkDriver(base, username, password, timeout)
    except requests.RequestException:
        pass

    try:
        resp = probe.get(base + "/", timeout=min(timeout, 6), verify=False)
        html = (resp.text or "").lower()
        if "hilink" in html:
            LOG.info("detected HiLink landing page")
            return HiLinkDriver(base, username, password, timeout)
        if "echolife" in html or "asp/" in html:
            LOG.info("detected Huawei HG/EchoLife ONT")
            return OntDriver(base, username, password, timeout)
    except requests.RequestException:
        pass

    LOG.info("router type not identified, trying the HiLink API")
    return HiLinkDriver(base, username, password, timeout)


def connect(args: argparse.Namespace) -> Driver:
    driver = make_driver(args.host, args.username, args.password, args.timeout, args.driver)
    driver.login()
    return driver


# --------------------------------------------------------------------------- #
# Reboot + confirmation
# --------------------------------------------------------------------------- #
def wait_for_reboot(base: str, timeout: float) -> float | None:
    """Wait for the router to go down and come back; return the outage in seconds."""
    check = new_session()

    def reachable() -> bool:
        try:
            return check.get(base + "/", timeout=5, verify=False).status_code < 500
        except requests.RequestException:
            return False

    LOG.info("waiting for the router to restart...")
    deadline = time.monotonic() + min(timeout, 120)
    while time.monotonic() < deadline:
        if not reachable():
            break
        time.sleep(3)
    else:
        LOG.warning("router never stopped responding; reboot may not have happened")
        return None

    down_at = time.monotonic()
    deadline = down_at + timeout
    while time.monotonic() < deadline:
        if reachable():
            outage = time.monotonic() - down_at
            LOG.info("router is back after %.0f s", outage)
            return outage
        time.sleep(3)
    LOG.warning("router did not come back within %.0f s", timeout)
    return None


def reboot_once(args: argparse.Namespace) -> bool:
    try:
        driver = connect(args)
    except RouterError as exc:
        LOG.error("%s", exc)
        return False
    except requests.RequestException as exc:
        LOG.error("cannot reach router at %s: %s", args.host, exc)
        return False

    try:
        driver.reboot()
    except RouterError as exc:
        LOG.error("%s", exc)
        return False
    except requests.RequestException as exc:
        LOG.error("reboot request failed: %s", exc)
        return False

    if not args.no_wait:
        wait_for_reboot(base_url(args.host), args.wait_timeout)
    return True


# --------------------------------------------------------------------------- #
# Scheduling
# --------------------------------------------------------------------------- #
def parse_times(spec: str) -> list[dt.time]:
    times: list[dt.time] = []
    for chunk in spec.split(","):
        chunk = chunk.strip()
        if not chunk:
            continue
        m = re.fullmatch(r"(\d{1,2}):(\d{2})", chunk)
        if not m:
            raise argparse.ArgumentTypeError(f"invalid time {chunk!r}, expected HH:MM (e.g. 03:00)")
        hour, minute = int(m.group(1)), int(m.group(2))
        if not (0 <= hour < 24 and 0 <= minute < 60):
            raise argparse.ArgumentTypeError(f"time out of range: {chunk!r}")
        times.append(dt.time(hour, minute))
    if not times:
        raise argparse.ArgumentTypeError("no reboot time given")
    return sorted(set(times))


def next_run(times: Sequence[dt.time], now: dt.datetime | None = None) -> dt.datetime:
    now = now or dt.datetime.now()
    for t in times:
        candidate = dt.datetime.combine(now.date(), t)
        if candidate > now:
            return candidate
    return dt.datetime.combine(now.date() + dt.timedelta(days=1), times[0])


def format_duration(seconds: float) -> str:
    seconds = int(max(seconds, 0))
    hours, rem = divmod(seconds, 3600)
    minutes, secs = divmod(rem, 60)
    parts = []
    if hours:
        parts.append(f"{hours}h")
    if minutes or hours:
        parts.append(f"{minutes}m")
    parts.append(f"{secs}s")
    return " ".join(parts)


def run_scheduler(times: Sequence[dt.time], job) -> None:
    while True:
        target = next_run(times)
        LOG.info("next reboot at %s (in %s)", target,
                 format_duration((target - dt.datetime.now()).total_seconds()))

        while True:  # short sleeps keep the clock and Ctrl-C responsive
            remaining = (target - dt.datetime.now()).total_seconds()
            if remaining <= 0:
                break
            time.sleep(min(remaining, 30))

        LOG.info("=== nightly reboot starting ===")
        try:
            ok = job()
            LOG.info("=== nightly reboot %s ===", "succeeded" if ok else "FAILED")
        except Exception:  # never let the daemon die
            LOG.exception("unexpected error during reboot")
        time.sleep(61)  # do not re-fire inside the same minute


# --------------------------------------------------------------------------- #
# CLI
# --------------------------------------------------------------------------- #
def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(
        description="Reboot a Huawei router nightly at one or more fixed times.",
        epilog=(
            "examples:\n"
            "  %(prog)s --check\n"
            "  %(prog)s --now\n"
            "  %(prog)s --at 03:00\n"
            "  %(prog)s --at 03:00,05:30 --log reboot.log\n"
        ),
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    p.add_argument("--host", default=DEFAULT_HOST, help="router IP or URL (default: %(default)s)")
    p.add_argument("--username", default=os.environ.get("ROUTER_USER", DEFAULT_USER),
                   help="web login user (env ROUTER_USER)")
    p.add_argument("--password", default=os.environ.get("ROUTER_PASS", DEFAULT_PASSWORD),
                   help="web login password (env ROUTER_PASS)")
    p.add_argument("--driver", choices=("auto", "hilink", "ont"), default="auto",
                   help="router web-UI flavour (default: auto-detect)")
    p.add_argument("--at", type=parse_times, default=parse_times("03:00"),
                   metavar="HH:MM[,HH:MM...]",
                   help="local times to reboot every night (default: 03:00)")
    p.add_argument("--now", action="store_true", help="reboot once immediately, then exit")
    p.add_argument("--check", action="store_true",
                   help="log in and show device info only, do not reboot")
    p.add_argument("--timeout", type=float, default=15.0,
                   help="HTTP timeout in seconds (default: %(default)s)")
    p.add_argument("--wait-timeout", type=float, default=240.0,
                   help="seconds to wait for the router to come back (default: %(default)s)")
    p.add_argument("--no-wait", action="store_true", help="do not wait for the router to come back")
    p.add_argument("--log", metavar="FILE", help="also append log output to FILE")
    p.add_argument("-v", "--verbose", action="store_true", help="debug logging")
    return p


def setup_logging(args: argparse.Namespace) -> None:
    handlers: list[logging.Handler] = [logging.StreamHandler(sys.stdout)]
    if args.log:
        handlers.append(logging.FileHandler(args.log, encoding="utf-8"))
    logging.basicConfig(
        level=logging.DEBUG if args.verbose else logging.INFO,
        format="%(asctime)s %(levelname)-7s %(message)s",
        datefmt="%Y-%m-%d %H:%M:%S",
        handlers=handlers,
        force=True,
    )


def main(argv: Iterable[str] | None = None) -> int:
    args = build_parser().parse_args(list(argv) if argv is not None else None)
    setup_logging(args)

    if args.check:
        try:
            driver = connect(args)
        except RouterError as exc:
            LOG.error("%s", exc)
            return 1
        except requests.RequestException as exc:
            LOG.error("cannot reach router at %s: %s", args.host, exc)
            return 1
        LOG.info("connected as %r (driver=%s)", args.username, driver.name)
        LOG.info("device: %s", driver.describe())
        LOG.info("login OK; no reboot performed")
        return 0

    if args.now:
        return 0 if reboot_once(args) else 1

    LOG.info("scheduler started: reboots at %s (host=%s)",
             ", ".join(t.strftime("%H:%M") for t in args.at), args.host)
    try:
        run_scheduler(args.at, lambda: reboot_once(args))
    except KeyboardInterrupt:
        LOG.info("stopped by user")
        return 0
    return 0


if __name__ == "__main__":
    sys.exit(main())
