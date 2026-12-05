"""
Production Mutual-TLS (mTLS) ETSI GS QKD 014 v1.1.1 Hardware-in-the-Loop (HIL) Client & Server
and ETSI GS QKD 004 QoS Session Wrapper (`OPEN_CONNECT`, `GET_KEY`, `CLOSE`).

HARDWARE-IN-THE-LOOP (HIL) ARCHITECTURE:
    - Real X.509 mutual TLS (`ssl.SSLContext` with `CERT_REQUIRED` on BOTH client and server).
    - **External Physical KME Hardware Mode**:
      Pass `--kme-url https://<kme-host>:<port> --ca-cert <ca.pem> --client-cert <sae.pem>
      --client-key <sae.key>` (or instantiate `MTLSETSIKMEClient` directly) to connect to
      commercial or academic ETSI GS QKD 014 KMEs (ID Quantique, Toshiba, LuxQuanta, lab KMEs).
    - **Localhost mTLS Emulation Mode**:
      Use `generate_ephemeral_mtls_pki()` + `MTLSETSIKMEServer` driven by physics-calibrated
      `optical_trace.py` Lim et al. (PRA 2014) finite-size key reservoirs for full-stack testing.

Strict ETSI GS QKD 014 v1.1.1 Compliance:
    - GET  /api/v1/keys/{slave_sae_id}/status
    - POST /api/v1/keys/{slave_sae_id}/enc_keys
    - POST /api/v1/keys/{master_sae_id}/dec_keys
    - Status codes: 200 OK, 400 Bad Request, 401 Unauthorized, 403 Forbidden, 503 Key Pool Exhausted
    - Strict single-use OTP key zeroization (in-place bytearray zero-overwrite on consumption)
    - Automatic Elastic-Chaff graceful backpressure on HTTP 503!
"""

from __future__ import annotations

import argparse
import base64
import datetime
import ipaddress
import json
import os
import ssl
import threading
import time
import urllib.error
import urllib.request
import uuid
from dataclasses import dataclass, field
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from typing import Optional

from cryptography import x509
from cryptography.hazmat.primitives import hashes, serialization
from cryptography.hazmat.primitives.asymmetric import ec
from cryptography.x509.oid import ExtendedKeyUsageOID, NameOID


# =============================================================================
# 1. Explicit ETSI GS QKD 014 / 004 Error Hierarchy
# =============================================================================


class ETSIHILError(RuntimeError):
    """Base error for ETSI GS QKD 014 / 004 operations."""

    def __init__(self, status_code: int, message: str) -> None:
        super().__init__(f"ETSI QKD HTTP {status_code}: {message}")
        self.status_code = status_code
        self.message = message


class ETSIBadRequestError(ETSIHILError):
    """HTTP 400 Bad Request (malformed payload, invalid key size/number, unknown/zeroized key_ID)."""


class ETSIUnauthorizedError(ETSIHILError):
    """HTTP 401 Unauthorized (missing or invalid SAE authentication)."""


class ETSIForbiddenError(ETSIHILError):
    """HTTP 403 Forbidden (authenticated SAE certificate CN not permitted for target SAE ID)."""


class ETSIKeyExhaustedError(ETSIHILError):
    """HTTP 503 Service Unavailable (KME QKD key buffer exhausted — trigger elastic-chaff backpressure)."""


def _zeroize_bytearray(buf: bytearray) -> None:
    """Best-effort in-place zeroization of sensitive QKD key material."""
    for i in range(len(buf)):
        buf[i] = 0
    buf.clear()


# =============================================================================
# 2. Ephemeral X.509 mTLS PKI Generator (Localhost HIL Testbed)
# =============================================================================


@dataclass(frozen=True)
class EphemeralPKI:
    """File paths for an ephemeral ECDSA P-256 mTLS PKI (CA + KME server + SAE clients + rogue)."""

    root_dir: Path
    ca_cert: Path
    ca_key: Path
    server_cert: Path
    server_key: Path
    client_certs: dict[str, tuple[Path, Path]]  # sae_id -> (cert_path, key_path)
    rogue_cert: Path
    rogue_key: Path


def _write_pem(path: Path, data: bytes) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data)
    if path.suffix == ".key":
        os.chmod(path, 0o600)


def generate_ephemeral_mtls_pki(
    root_dir: Path | str,
    sae_ids: Optional[list[str]] = None,
    server_cn: str = "kme.localhost",
) -> EphemeralPKI:
    """
    Generate an ephemeral ECDSA P-256 X.509 v3 PKI on disk for real localhost mTLS ETSI-014 tests:
      - Root CA (self-signed, CA:TRUE)
      - KME Server cert (SAN: IP:127.0.0.1, DNS:localhost, EKU: serverAuth)
      - One SAE Client cert per `sae_id` (CN = sae_id, EKU: clientAuth)
      - One untrusted Rogue Client cert signed by a DIFFERENT CA (for testing mTLS rejection!)
    """
    if sae_ids is None:
        sae_ids = ["SAE-ALICE", "SAE-BOB", "SAE-INTRUDER"]
    root = Path(root_dir)
    root.mkdir(parents=True, exist_ok=True)

    now = datetime.datetime.now(datetime.timezone.utc)
    valid_from = now - datetime.timedelta(minutes=5)
    valid_to = now + datetime.timedelta(days=2)

    # 1. Root CA
    ca_priv = ec.generate_private_key(ec.SECP256R1())
    ca_subject = x509.Name([x509.NameAttribute(NameOID.COMMON_NAME, "VerifiedQKD-v3-HIL-CA")])
    ca_cert = (
        x509.CertificateBuilder()
        .subject_name(ca_subject)
        .issuer_name(ca_subject)
        .public_key(ca_priv.public_key())
        .serial_number(x509.random_serial_number())
        .not_valid_before(valid_from)
        .not_valid_after(valid_to)
        .add_extension(x509.BasicConstraints(ca=True, path_length=0), critical=True)
        .add_extension(
            x509.KeyUsage(
                digital_signature=True,
                key_encipherment=False,
                content_commitment=False,
                data_encipherment=False,
                key_agreement=False,
                key_cert_sign=True,
                crl_sign=True,
                encipher_only=False,
                decipher_only=False,
            ),
            critical=True,
        )
        .sign(ca_priv, hashes.SHA256())
    )

    ca_cert_path = root / "ca.crt"
    ca_key_path = root / "ca.key"
    _write_pem(ca_cert_path, ca_cert.public_bytes(serialization.Encoding.PEM))
    _write_pem(
        ca_key_path,
        ca_priv.private_bytes(
            serialization.Encoding.PEM,
            serialization.PrivateFormat.PKCS8,
            serialization.NoEncryption(),
        ),
    )

    # 2. KME Server certificate (bound to 127.0.0.1 and localhost)
    srv_priv = ec.generate_private_key(ec.SECP256R1())
    srv_subject = x509.Name([x509.NameAttribute(NameOID.COMMON_NAME, server_cn)])
    srv_cert = (
        x509.CertificateBuilder()
        .subject_name(srv_subject)
        .issuer_name(ca_subject)
        .public_key(srv_priv.public_key())
        .serial_number(x509.random_serial_number())
        .not_valid_before(valid_from)
        .not_valid_after(valid_to)
        .add_extension(x509.BasicConstraints(ca=False, path_length=None), critical=True)
        .add_extension(
            x509.SubjectAlternativeName(
                [
                    x509.IPAddress(ipaddress.IPv4Address("127.0.0.1")),
                    x509.DNSName("localhost"),
                    x509.DNSName(server_cn),
                ]
            ),
            critical=False,
        )
        .add_extension(x509.ExtendedKeyUsage([ExtendedKeyUsageOID.SERVER_AUTH]), critical=False)
        .sign(ca_priv, hashes.SHA256())
    )

    srv_cert_path = root / "kme_server.crt"
    srv_key_path = root / "kme_server.key"
    _write_pem(srv_cert_path, srv_cert.public_bytes(serialization.Encoding.PEM))
    _write_pem(
        srv_key_path,
        srv_priv.private_bytes(
            serialization.Encoding.PEM,
            serialization.PrivateFormat.PKCS8,
            serialization.NoEncryption(),
        ),
    )

    # 3. Authorized SAE client certificates (CN = sae_id)
    client_certs: dict[str, tuple[Path, Path]] = {}
    for sae_id in sae_ids:
        cli_priv = ec.generate_private_key(ec.SECP256R1())
        cli_subject = x509.Name([x509.NameAttribute(NameOID.COMMON_NAME, sae_id)])
        cli_cert = (
            x509.CertificateBuilder()
            .subject_name(cli_subject)
            .issuer_name(ca_subject)
            .public_key(cli_priv.public_key())
            .serial_number(x509.random_serial_number())
            .not_valid_before(valid_from)
            .not_valid_after(valid_to)
            .add_extension(x509.BasicConstraints(ca=False, path_length=None), critical=True)
            .add_extension(x509.ExtendedKeyUsage([ExtendedKeyUsageOID.CLIENT_AUTH]), critical=False)
            .sign(ca_priv, hashes.SHA256())
        )
        c_path = root / f"client_{sae_id}.crt"
        k_path = root / f"client_{sae_id}.key"
        _write_pem(c_path, cli_cert.public_bytes(serialization.Encoding.PEM))
        _write_pem(
            k_path,
            cli_priv.private_bytes(
                serialization.Encoding.PEM,
                serialization.PrivateFormat.PKCS8,
                serialization.NoEncryption(),
            ),
        )
        client_certs[sae_id] = (c_path, k_path)

    # 4. Untrusted Rogue Client certificate signed by a separate untrusted CA
    rogue_ca_priv = ec.generate_private_key(ec.SECP256R1())
    rogue_ca_subj = x509.Name([x509.NameAttribute(NameOID.COMMON_NAME, "Rogue-Untrusted-CA")])
    rogue_cli_priv = ec.generate_private_key(ec.SECP256R1())
    rogue_cli_subj = x509.Name([x509.NameAttribute(NameOID.COMMON_NAME, "SAE-ALICE")])
    rogue_cli_cert = (
        x509.CertificateBuilder()
        .subject_name(rogue_cli_subj)
        .issuer_name(rogue_ca_subj)
        .public_key(rogue_cli_priv.public_key())
        .serial_number(x509.random_serial_number())
        .not_valid_before(valid_from)
        .not_valid_after(valid_to)
        .add_extension(x509.BasicConstraints(ca=False, path_length=None), critical=True)
        .add_extension(x509.ExtendedKeyUsage([ExtendedKeyUsageOID.CLIENT_AUTH]), critical=False)
        .sign(rogue_ca_priv, hashes.SHA256())
    )
    rogue_cert_path = root / "rogue_client.crt"
    rogue_key_path = root / "rogue_client.key"
    _write_pem(rogue_cert_path, rogue_cli_cert.public_bytes(serialization.Encoding.PEM))
    _write_pem(
        rogue_key_path,
        rogue_cli_priv.private_bytes(
            serialization.Encoding.PEM,
            serialization.PrivateFormat.PKCS8,
            serialization.NoEncryption(),
        ),
    )

    return EphemeralPKI(
        root_dir=root,
        ca_cert=ca_cert_path,
        ca_key=ca_key_path,
        server_cert=srv_cert_path,
        server_key=srv_key_path,
        client_certs=client_certs,
        rogue_cert=rogue_cert_path,
        rogue_key=rogue_key_path,
    )


# =============================================================================
# 3. Strict Single-Use Zeroizing Key Store (ETSI GS QKD 014 v1.1.1)
# =============================================================================


@dataclass
class HILKeyStore:
    """
    Thread-safe ETSI GS QKD 014 v1.1.1 key pool with:
      - Strict single-use OTP key zeroization (bytearray overwritten with 0x00 on pop)
      - Explicit HTTP 503 exhaustion signaling
      - SAE authorization bindings (local_sae_id / peer_sae_id)
      - Telemetry counters (minted, issued, zeroized, 503 rejections)
    """

    kme_id: str
    peer_kme_id: str
    local_sae_id: str
    peer_sae_id: str
    key_size_bits: int = 256
    max_key_count: int = 100_000
    max_key_per_request: int = 128
    max_key_size: int = 16_384 * 8
    min_key_size: int = 64
    _available: bytearray = field(default_factory=bytearray)
    _issued_for_dec: dict[str, bytearray] = field(default_factory=dict)
    _lock: threading.Lock = field(default_factory=threading.Lock)
    total_ingested_bits: int = 0
    total_issued_enc_bits: int = 0
    total_zeroized_dec_keys: int = 0
    exhaustion_503_count: int = 0

    def ingest_bytes(self, raw_bytes: bytes) -> int:
        with self._lock:
            max_bytes = (self.max_key_count * self.key_size_bits) // 8
            self._available.extend(raw_bytes)
            if len(self._available) > max_bytes:
                overflow = len(self._available) - max_bytes
                # Zeroize oldest overflow bytes cleanly (constant-rate reservoir ring semantics)
                for i in range(overflow):
                    self._available[i] = 0
                del self._available[:overflow]
            self.total_ingested_bits += len(raw_bytes) * 8
            return len(self._available) * 8

    def available_bits(self) -> int:
        with self._lock:
            return len(self._available) * 8

    def available_bytes(self) -> int:
        with self._lock:
            return len(self._available)

    def stored_key_count(self) -> int:
        with self._lock:
            return (len(self._available) * 8) // self.key_size_bits

    def status_dict(self) -> dict:
        return {
            "source_KME_ID": self.kme_id,
            "target_KME_ID": self.peer_kme_id,
            "master_SAE_ID": self.local_sae_id,
            "slave_SAE_ID": self.peer_sae_id,
            "key_size": self.key_size_bits,
            "stored_key_count": self.stored_key_count(),
            "max_key_count": self.max_key_count,
            "max_key_per_request": self.max_key_per_request,
            "max_key_size": self.max_key_size,
            "min_key_size": self.min_key_size,
        }

    def pop_enc_keys(
        self,
        number: int,
        size_bits: int,
        peer_store: Optional["HILKeyStore"] = None,
    ) -> list[dict]:
        if isinstance(number, bool) or not isinstance(number, int) or number < 1 or number > self.max_key_per_request:
            raise ETSIBadRequestError(
                400, f"Invalid number={number}; expected 1..{self.max_key_per_request}"
            )
        if (
            isinstance(size_bits, bool)
            or not isinstance(size_bits, int)
            or size_bits % 8 != 0
            or size_bits < self.min_key_size
            or size_bits > self.max_key_size
        ):
            raise ETSIBadRequestError(
                400,
                f"Invalid size={size_bits}; must be multiple of 8 in [{self.min_key_size}, {self.max_key_size}]",
            )
        n_bytes = size_bits // 8
        total_bytes = number * n_bytes
        to_register: list[tuple[str, bytes]] = []
        with self._lock:
            if len(self._available) < total_bytes:
                self.exhaustion_503_count += 1
                raise ETSIKeyExhaustedError(
                    503,
                    f"QKD key pool exhausted on {self.kme_id}: requested {total_bytes * 8} bits, "
                    f"available {len(self._available) * 8} bits",
                )
            keys_out: list[dict] = []
            for _ in range(number):
                raw = bytes(self._available[:n_bytes])
                # In-place zeroize consumed prefix before deleting
                for i in range(n_bytes):
                    self._available[i] = 0
                del self._available[:n_bytes]
                kid = str(uuid.uuid4())
                if peer_store is not None:
                    to_register.append((kid, raw))
                keys_out.append({"key_ID": kid, "key": base64.b64encode(raw).decode("ascii")})
            self.total_issued_enc_bits += total_bytes * 8
        # Register on peer outside self._lock to prevent AB-BA lock-order deadlock
        if peer_store is not None:
            for kid, raw in to_register:
                peer_store.register_dec_key(kid, raw)
        return keys_out

    def register_dec_key(self, key_id: str, raw_key: bytes) -> None:
        with self._lock:
            self._issued_for_dec[key_id] = bytearray(raw_key)

    def pop_dec_keys(self, key_ids: list[str]) -> list[dict]:
        if not key_ids or len(key_ids) > self.max_key_per_request:
            raise ETSIBadRequestError(400, f"key_IDs must contain 1..{self.max_key_per_request} items")
        if len(set(key_ids)) != len(key_ids):
            raise ETSIBadRequestError(400, "Duplicate key_ID in request; atomic zeroization aborted")
        with self._lock:
            # Atomic check: all requested unique key_IDs must exist before popping any!
            for kid in key_ids:
                if kid not in self._issued_for_dec:
                    raise ETSIBadRequestError(400, f"Key ID not found or already zeroized: {kid}")
            out: list[dict] = []
            for kid in key_ids:
                buf = self._issued_for_dec.pop(kid)
                raw = bytes(buf)
                _zeroize_bytearray(buf)  # Strict single-use zeroization!
                self.total_zeroized_dec_keys += 1
                out.append({"key_ID": kid, "key": base64.b64encode(raw).decode("ascii")})
            return out

    def zeroize_all(self) -> None:
        with self._lock:
            _zeroize_bytearray(self._available)
            for buf in self._issued_for_dec.values():
                _zeroize_bytearray(buf)
            self._issued_for_dec.clear()


# =============================================================================
# 4. Production Mutual-TLS ETSI GS QKD 014 Server & Client
# =============================================================================


def _extract_peer_cn(ssl_sock: ssl.SSLSocket) -> Optional[str]:
    cert = ssl_sock.getpeercert()
    if not cert:
        return None
    for rdn in cert.get("subject", ()):
        for key, value in rdn:
            if key == "commonName":
                return str(value)
    return None


class _MTLSThreadingHTTPServer(ThreadingHTTPServer):
    """ThreadingHTTPServer that completes mTLS handshakes inside worker threads with a timeout."""

    allow_reuse_address = True
    daemon_threads = True
    MAX_BODY_BYTES = 4 * 1024 * 1024  # 4 MiB JSON body cap
    HANDSHAKE_TIMEOUT_S = 5.0

    def __init__(self, server_address, handler_cls, ssl_ctx: ssl.SSLContext):
        self.ssl_ctx = ssl_ctx
        self.tls_handshake_rejections: int = 0
        self._tls_lock = threading.Lock()
        super().__init__(server_address, handler_cls)

    def process_request_thread(self, request, client_address) -> None:
        try:
            request.settimeout(self.HANDSHAKE_TIMEOUT_S)
            tls_sock = self.ssl_ctx.wrap_socket(request, server_side=True)
        except (ssl.SSLError, OSError):
            with self._tls_lock:
                self.tls_handshake_rejections += 1
            try:
                request.close()
            except OSError:
                pass
            return
        super().process_request_thread(tls_sock, client_address)

    def handle_error(self, request, client_address) -> None:
        # Silently swallow expected TLS handshake rejections from untrusted clients
        pass


class MTLSETSIKMEServer:
    """
    Production-grade mutual-TLS ETSI GS QKD 014 v1.1.1 KME Server.
    Enforces:
      - TLS >= 1.2 with `ssl.CERT_REQUIRED` client certificate verification against `ca_cert`
      - Optional strict SAE CN ACL (`enforce_sae_acl=True`):
        * `GET /status` and `POST /enc_keys` require client CN == `store.local_sae_id` and path SAE == `store.peer_sae_id`
        * `POST /dec_keys` requires client CN == `store.local_sae_id` and path SAE == `store.peer_sae_id`
      - Returns ETSI 014 status codes: 200, 400, 401, 403, 503.
    """

    def __init__(
        self,
        store: HILKeyStore,
        ca_cert: Path | str,
        server_cert: Path | str,
        server_key: Path | str,
        peer_store: Optional[HILKeyStore] = None,
        host: str = "127.0.0.1",
        port: int = 0,
        enforce_sae_acl: bool = True,
    ) -> None:
        self.store = store
        self.peer_store = peer_store
        self.enforce_sae_acl = enforce_sae_acl

        ssl_ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
        ssl_ctx.minimum_version = ssl.TLSVersion.TLSv1_2
        ssl_ctx.load_cert_chain(certfile=str(server_cert), keyfile=str(server_key))
        ssl_ctx.load_verify_locations(cafile=str(ca_cert))
        ssl_ctx.verify_mode = ssl.CERT_REQUIRED

        store_ref = store
        peer_ref = peer_store
        acl_enabled = enforce_sae_acl

        class Handler(BaseHTTPRequestHandler):
            protocol_version = "HTTP/1.1"

            def log_message(self, format: str, *args) -> None:
                pass

            def _send_json(self, code: int, payload: dict) -> None:
                body = json.dumps(payload).encode("utf-8")
                self.send_response(code)
                self.send_header("Content-Type", "application/json")
                self.send_header("Content-Length", str(len(body)))
                self.send_header("Connection", "close")
                self.end_headers()
                self.wfile.write(body)

            def _check_auth(self, path_sae_id: str) -> bool:
                if not isinstance(self.connection, ssl.SSLSocket):
                    self._send_json(401, {"message": "mTLS client certificate required"})
                    return False
                cn = _extract_peer_cn(self.connection)
                if not cn:
                    self._send_json(401, {"message": "Client certificate missing Common Name (SAE ID)"})
                    return False
                if acl_enabled:
                    if cn != store_ref.local_sae_id:
                        self._send_json(
                            403,
                            {"message": f"SAE CN '{cn}' forbidden on KME {store_ref.kme_id} (expected '{store_ref.local_sae_id}')"},
                        )
                        return False
                    if path_sae_id != store_ref.peer_sae_id:
                        self._send_json(
                            403,
                            {"message": f"Target SAE '{path_sae_id}' not paired with KME {store_ref.kme_id}"},
                        )
                        return False
                return True

            def do_GET(self) -> None:
                parts = self.path.split("?")[0].strip("/").split("/")
                if len(parts) == 5 and parts[:3] == ["api", "v1", "keys"] and parts[4] == "status":
                    if not self._check_auth(parts[3]):
                        return
                    self._send_json(200, store_ref.status_dict())
                else:
                    self._send_json(400, {"message": f"Unknown ETSI QKD 014 GET endpoint: {self.path}"})

            def do_POST(self) -> None:
                parts = self.path.split("?")[0].strip("/").split("/")
                if not (len(parts) == 5 and parts[:3] == ["api", "v1", "keys"]):
                    self._send_json(400, {"message": f"Unknown ETSI QKD 014 POST endpoint: {self.path}"})
                    return
                if not self._check_auth(parts[3]):
                    return

                try:
                    length = int(self.headers.get("Content-Length", "0"))
                    if length < 0 or length > _MTLSThreadingHTTPServer.MAX_BODY_BYTES:
                        raise ETSIBadRequestError(
                            400,
                            f"Invalid Content-Length={length} (must be in [0, {_MTLSThreadingHTTPServer.MAX_BODY_BYTES}])",
                        )
                    raw_body = self.rfile.read(length) if length > 0 else b"{}"
                    data = json.loads(raw_body.decode("utf-8"))
                    if not isinstance(data, dict):
                        raise ETSIBadRequestError(400, "JSON body must be an object")
                except ETSIHILError as e:
                    self._send_json(e.status_code, {"message": e.message})
                    return
                except Exception as e:
                    self._send_json(400, {"message": f"Malformed JSON body: {e}"})
                    return

                action = parts[4]
                try:
                    if action == "enc_keys":
                        number = data.get("number", 1)
                        size = data.get("size", store_ref.key_size_bits)
                        keys = store_ref.pop_enc_keys(number, size, peer_store=peer_ref)
                        self._send_json(200, {"keys": keys})
                    elif action == "dec_keys":
                        raw_ids = data.get("key_IDs")
                        if not isinstance(raw_ids, list):
                            raise ETSIBadRequestError(400, "Missing 'key_IDs' list")
                        req_ids = [str(item["key_ID"]) for item in raw_ids if isinstance(item, dict) and "key_ID" in item]
                        if len(req_ids) != len(raw_ids):
                            raise ETSIBadRequestError(400, "Each key_IDs element must contain 'key_ID'")
                        keys = store_ref.pop_dec_keys(req_ids)
                        self._send_json(200, {"keys": keys})
                    else:
                        self._send_json(400, {"message": f"Unknown ETSI QKD 014 action: {action}"})
                except ETSIHILError as e:
                    self._send_json(e.status_code, {"message": e.message})
                except Exception as e:
                    self._send_json(400, {"message": str(e)})

        self._httpd = _MTLSThreadingHTTPServer((host, port), Handler, ssl_ctx=ssl_ctx)
        self.host, self.port = self._httpd.server_address
        self._thread = threading.Thread(target=self._httpd.serve_forever, kwargs={"poll_interval": 0.05}, daemon=True)

    @property
    def base_url(self) -> str:
        return f"https://{self.host}:{self.port}"

    @property
    def tls_handshake_rejections(self) -> int:
        return self._httpd.tls_handshake_rejections

    def start(self) -> None:
        self._thread.start()

    def stop(self) -> None:
        self._httpd.shutdown()
        self._httpd.server_close()
        self._thread.join(timeout=2.0)


class MTLSETSIKMEClient:
    """
    Production-ready Mutual-TLS ETSI GS QKD 014 v1.1.1 Client.

    Works seamlessly with:
      1. External physical hardware KMEs (`https://kme.lab.example:8443`, real X.509 certs)
      2. Localhost `MTLSETSIKMEServer` in the physics-calibrated HIL testbed.

    Raises typed exceptions (`ETSIBadRequestError` 400, `ETSIUnauthorizedError` 401,
    `ETSIForbiddenError` 403, `ETSIKeyExhaustedError` 503) and provides built-in
    elastic-chaff graceful backpressure helpers on HTTP 503!
    """

    def __init__(
        self,
        base_url: str,
        ca_cert: Path | str,
        client_cert: Path | str,
        client_key: Path | str,
        timeout: float = 5.0,
        check_hostname: bool = True,
    ) -> None:
        self.base_url = base_url.rstrip("/")
        if not self.base_url.startswith("https://"):
            raise ValueError("MTLSETSIKMEClient requires an https:// KME URL for mutual TLS")
        self.timeout = timeout
        ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_CLIENT)
        ctx.minimum_version = ssl.TLSVersion.TLSv1_2
        ctx.check_hostname = check_hostname
        ctx.verify_mode = ssl.CERT_REQUIRED
        ctx.load_verify_locations(cafile=str(ca_cert))
        ctx.load_cert_chain(certfile=str(client_cert), keyfile=str(client_key))
        self._ssl_ctx = ctx
        self._opener = urllib.request.build_opener(urllib.request.HTTPSHandler(context=ctx))
        self.backpressure_503_events: int = 0
        self._bp_lock = threading.Lock()

    def _request_json(self, method: str, path: str, body: Optional[dict] = None) -> dict:
        url = f"{self.base_url}{path}"
        data = json.dumps(body).encode("utf-8") if body is not None else None
        headers = {"Content-Type": "application/json"} if data is not None else {}
        req = urllib.request.Request(url, data=data, headers=headers, method=method)
        try:
            with self._opener.open(req, timeout=self.timeout) as resp:
                return json.loads(resp.read().decode("utf-8"))
        except urllib.error.HTTPError as e:
            raw = e.read().decode("utf-8", errors="replace")
            try:
                msg = json.loads(raw).get("message", raw)
            except Exception:
                msg = raw
            if e.code == 400:
                raise ETSIBadRequestError(400, msg) from e
            if e.code == 401:
                raise ETSIUnauthorizedError(401, msg) from e
            if e.code == 403:
                raise ETSIForbiddenError(403, msg) from e
            if e.code == 503:
                with self._bp_lock:
                    self.backpressure_503_events += 1
                raise ETSIKeyExhaustedError(503, msg) from e
            raise ETSIHILError(e.code, msg) from e

    def get_status(self, slave_sae_id: str) -> dict:
        return self._request_json("GET", f"/api/v1/keys/{slave_sae_id}/status")

    def get_enc_keys(self, slave_sae_id: str, number: int = 1, size: int = 256) -> list[tuple[str, bytes]]:
        resp = self._request_json(
            "POST",
            f"/api/v1/keys/{slave_sae_id}/enc_keys",
            {"number": number, "size": size},
        )
        return [(item["key_ID"], base64.b64decode(item["key"])) for item in resp["keys"]]

    def get_dec_keys(self, master_sae_id: str, key_ids: list[str]) -> list[tuple[str, bytes]]:
        resp = self._request_json(
            "POST",
            f"/api/v1/keys/{master_sae_id}/dec_keys",
            {"key_IDs": [{"key_ID": kid} for kid in key_ids]},
        )
        return [(item["key_ID"], base64.b64decode(item["key"])) for item in resp["keys"]]

    def try_get_enc_keys_with_backpressure(
        self,
        slave_sae_id: str,
        number: int = 1,
        size: int = 256,
    ) -> tuple[bool, Optional[list[tuple[str, bytes]]]]:
        """
        Elastic-Chaff Graceful Backpressure helper:
        Returns `(True, keys)` on success, or `(False, None)` cleanly on HTTP 503 key exhaustion
        so the mesh epoch scheduler automatically falls back to 128-bit elastic chaff instead of
        crashing or breaking constant-rate wire traffic hiding!
        """
        try:
            keys = self.get_enc_keys(slave_sae_id, number=number, size=size)
            return True, keys
        except ETSIKeyExhaustedError:
            return False, None


# =============================================================================
# 5. ETSI GS QKD 004 QoS Session Wrapper (`OPEN_CONNECT`, `GET_KEY`, `CLOSE`)
# =============================================================================


@dataclass(frozen=True)
class ETSI004QoS:
    """ETSI GS QKD 004 Quality-of-Service session parameters."""

    key_chunk_size_bytes: int = 32  # 256-bit default chunk
    max_bps: int = 1_000_000
    min_bps: int = 1_000
    jitter: int = 10
    priority: int = 1
    timeout_ms: int = 5_000
    ttl_seconds: int = 3_600


@dataclass(frozen=True)
class ETSI004KeyChunk:
    """Result of ETSI GS QKD 004 `GET_KEY`."""

    ksid: str
    index: int
    key_id: str
    key_bytes: bytes
    status: str  # "OK" or "BACKPRESSURE_503"


@dataclass
class _ETSI004StreamRecord:
    ksid: str
    source_sae: str
    destination_sae: str
    qos: ETSI004QoS
    role: str  # "master" or "slave"
    next_index: int = 0
    opened_at: float = field(default_factory=time.monotonic)
    closed: bool = False
    key_id_by_index: dict[int, str] = field(default_factory=dict)


class ETSI004SessionManager:
    """
    ETSI GS QKD 004 Application Interface (`OPEN_CONNECT`, `GET_KEY`, `CLOSE`) backed by
    a production mTLS ETSI GS QKD 014 client (`MTLSETSIKMEClient`).
    """

    def __init__(self, kme_client: MTLSETSIKMEClient) -> None:
        self._client = kme_client
        self._streams: dict[str, _ETSI004StreamRecord] = {}
        self._lock = threading.Lock()

    def open_connect(
        self,
        source_sae: str,
        destination_sae: str,
        qos: Optional[ETSI004QoS] = None,
        ksid: Optional[str] = None,
        role: str = "master",
    ) -> str:
        """ETSI GS QKD 004 `OPEN_CONNECT`: validate link status over mTLS and allocate a KSID."""
        qos_eff = qos or ETSI004QoS()
        if qos_eff.key_chunk_size_bytes < 8:
            raise ValueError("ETSI 004 key_chunk_size_bytes must be >= 8 bytes (64 bits)")
        if role not in ("master", "slave"):
            raise ValueError("role must be 'master' or 'slave'")
        # Probe KME status over live mTLS to verify connectivity & SAE authorization
        peer_sae = destination_sae if role == "master" else source_sae
        status = self._client.get_status(peer_sae)
        chunk_bits = qos_eff.key_chunk_size_bytes * 8
        if chunk_bits < status["min_key_size"] or chunk_bits > status["max_key_size"]:
            raise ValueError(
                f"Requested chunk size {chunk_bits}b outside KME bounds "
                f"[{status['min_key_size']}, {status['max_key_size']}]"
            )
        stream_id = ksid or str(uuid.uuid4())
        with self._lock:
            if stream_id in self._streams and not self._streams[stream_id].closed:
                raise ValueError(f"KSID already active: {stream_id}")
            self._streams[stream_id] = _ETSI004StreamRecord(
                ksid=stream_id,
                source_sae=source_sae,
                destination_sae=destination_sae,
                qos=qos_eff,
                role=role,
            )
        return stream_id

    def get_key(
        self,
        ksid: str,
        index: Optional[int] = None,
        key_id: Optional[str] = None,
        allow_backpressure: bool = True,
    ) -> ETSI004KeyChunk:
        """
        ETSI GS QKD 004 `GET_KEY`:
          - Master role calls `POST /enc_keys` for `qos.key_chunk_size_bytes * 8` bits.
          - Slave role calls `POST /dec_keys` for the synchronized `key_id`.
          - If `allow_backpressure=True` and KME returns HTTP 503, returns `status="BACKPRESSURE_503"`
            with empty `key_bytes` so caller can emit elastic chaff cleanly.
        """
        with self._lock:
            rec = self._streams.get(ksid)
            if rec is None or rec.closed:
                raise KeyError(f"ETSI 004 KSID not open: {ksid}")
            idx = rec.next_index if index is None else index
            rec.next_index = max(rec.next_index, idx + 1)

        size_bits = rec.qos.key_chunk_size_bytes * 8
        if rec.role == "master":
            try:
                kid, raw = self._client.get_enc_keys(rec.destination_sae, number=1, size=size_bits)[0]
            except ETSIKeyExhaustedError:
                if allow_backpressure:
                    return ETSI004KeyChunk(ksid=ksid, index=idx, key_id="", key_bytes=b"", status="BACKPRESSURE_503")
                raise
            with self._lock:
                rec.key_id_by_index[idx] = kid
            return ETSI004KeyChunk(ksid=ksid, index=idx, key_id=kid, key_bytes=raw, status="OK")
        else:
            if not key_id:
                raise ValueError("Slave ETSI 004 get_key requires synchronized key_id from master")
            kid, raw = self._client.get_dec_keys(rec.source_sae, [key_id])[0]
            return ETSI004KeyChunk(ksid=ksid, index=idx, key_id=kid, key_bytes=raw, status="OK")

    def close(self, ksid: str) -> None:
        """ETSI GS QKD 004 `CLOSE`: terminate session and clear stream metadata."""
        with self._lock:
            rec = self._streams.get(ksid)
            if rec is None:
                raise KeyError(f"Unknown ETSI 004 KSID: {ksid}")
            rec.closed = True
            rec.key_id_by_index.clear()


# =============================================================================
# 6. CLI Entrypoint for Direct External Physical Hardware HIL Connection
# =============================================================================


def build_hil_argparser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(
        description="VerifiedQKD v3 Production mTLS ETSI GS QKD 014/004 Hardware-in-the-Loop Probe"
    )
    p.add_argument("--kme-url", required=True, help="External KME HTTPS URL (e.g., https://kme.lab.edu:8443)")
    p.add_argument("--ca-cert", required=True, help="Path to KME Root CA PEM certificate")
    p.add_argument("--client-cert", required=True, help="Path to SAE client X.509 PEM certificate")
    p.add_argument("--client-key", required=True, help="Path to SAE client X.509 PEM private key")
    p.add_argument("--slave-sae-id", required=True, help="Target slave SAE ID for status/enc_keys")
    p.add_argument("--fetch-bits", type=int, default=0, help="Optional: fetch 1 key of this bit size via ETSI 014")
    p.add_argument("--no-hostname-check", action="store_true", help="Disable TLS hostname verification (lab IPs)")
    return p


def main(argv: Optional[list[str]] = None) -> int:
    args = build_hil_argparser().parse_args(argv)
    client = MTLSETSIKMEClient(
        base_url=args.kme_url,
        ca_cert=args.ca_cert,
        client_cert=args.client_cert,
        client_key=args.client_key,
        check_hostname=not args.no_hostname_check,
    )
    status = client.get_status(args.slave_sae_id)
    out = {"mode": "external_mtls_hil", "kme_url": args.kme_url, "status": status}
    if args.fetch_bits > 0:
        ok, keys = client.try_get_enc_keys_with_backpressure(args.slave_sae_id, number=1, size=args.fetch_bits)
        out["fetch_ok"] = ok
        out["key_id"] = keys[0][0] if ok and keys else None
        out["key_bytes_len"] = len(keys[0][1]) if ok and keys else 0
    print(json.dumps(out, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
