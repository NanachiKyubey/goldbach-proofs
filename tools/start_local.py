import argparse
import hashlib
import ipaddress
import json
import os
from pathlib import Path
import secrets
import shutil
import socket
import ssl
import subprocess
import sys
import time
import urllib.error
import urllib.request
import venv
import webbrowser
from datetime import datetime, timedelta, timezone


REPO = Path(__file__).resolve().parents[1]
PORT = 18443
URL = f"https://localhost:{PORT}"
MODULES = (
    "server.py", "desk.py", "reductions.py", "landau.py", "presence.py",
    "zhihu_oauth.py", "github_identity.py", "sponsors.py",
)


def runtime_root():
    base = Path(os.environ.get("LOCALAPPDATA", Path.home() / ".local" / "share"))
    checkout = hashlib.sha256(str(REPO).lower().encode()).hexdigest()[:12]
    return base / "Goldbach" / "local-web" / checkout


def environment(root):
    target = root / "venv"
    python = target / ("Scripts/python.exe" if os.name == "nt" else "bin/python")
    if not python.is_file():
        print("Creating isolated Python environment...", flush=True)
        venv.EnvBuilder(with_pip=True).create(target)
    check = subprocess.run(
        [str(python), "-c", "import PIL, cryptography; assert 12 <= int(PIL.__version__.split('.')[0]) < 13"],
        stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
    )
    if check.returncode:
        print("Installing local dependencies (Pillow and cryptography)...", flush=True)
        log = root / "logs" / "install.log"
        with log.open("w", encoding="utf-8") as output:
            result = subprocess.run(
                [str(python), "-m", "pip", "install", "Pillow>=12,<13", "cryptography>=43,<47"],
                stdout=output, stderr=subprocess.STDOUT,
            )
        if result.returncode:
            raise RuntimeError(f"Dependency installation failed. Full log: {log}")
    return python


def sync_app(root):
    source = REPO / "deploy"
    files = {name: source / name for name in MODULES}
    for path in source.iterdir():
        if path.is_file() and path.suffix in {".html", ".js", ".css", ".svg", ".png", ".jpg", ".webp"}:
            files[path.name] = path
    for name in ("china-apnic.txt", "model-aliases.json"):
        files[name] = source / name
    for path in source.glob("join*.txt"):
        files[path.name] = path
    for name in ("gaps.json", "problems.json"):
        files[name] = REPO / "research" / name
    missing = [str(path) for path in files.values() if not path.is_file()]
    if missing:
        raise RuntimeError("Required application files missing: " + ", ".join(missing))
    app = root / "app"
    app.mkdir(exist_ok=True)
    manifest = root / "managed-files.json"
    previous = json.loads(manifest.read_text(encoding="utf-8")) if manifest.exists() else []
    for name in previous:
        if name not in files and Path(name).name == name:
            (app / name).unlink(missing_ok=True)
    for name, path in files.items():
        shutil.copy2(path, app / name)
    manifest.write_text(json.dumps(sorted(files)), encoding="utf-8")


def credentials(root):
    from cryptography import x509
    from cryptography.hazmat.primitives import hashes, serialization
    from cryptography.hazmat.primitives.asymmetric import rsa
    from cryptography.x509.oid import NameOID

    directory = root / "credentials"
    directory.mkdir(exist_ok=True)
    secret = directory / "webhook"
    if not secret.exists():
        secret.write_text(secrets.token_hex(32), encoding="ascii")
    certfile, keyfile = directory / "fullchain.pem", directory / "privkey.pem"
    now = datetime.now(timezone.utc)
    try:
        cert = x509.load_pem_x509_certificate(certfile.read_bytes())
        names = cert.extensions.get_extension_for_class(x509.SubjectAlternativeName).value
        context = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
        context.load_cert_chain(certfile, keyfile)
        valid = (
            cert.not_valid_after_utc > now + timedelta(days=7)
            and "localhost" in names.get_values_for_type(x509.DNSName)
            and ipaddress.ip_address("127.0.0.1") in names.get_values_for_type(x509.IPAddress)
        )
    except (OSError, ValueError, ssl.SSLError, x509.ExtensionNotFound):
        valid = False
    if valid:
        return
    key = rsa.generate_private_key(public_exponent=65537, key_size=2048)
    name = x509.Name([x509.NameAttribute(NameOID.COMMON_NAME, "Goldbach localhost")])
    cert = (
        x509.CertificateBuilder().subject_name(name).issuer_name(name)
        .public_key(key.public_key()).serial_number(x509.random_serial_number())
        .not_valid_before(now - timedelta(minutes=5)).not_valid_after(now + timedelta(days=365))
        .add_extension(x509.SubjectAlternativeName([
            x509.DNSName("localhost"), x509.IPAddress(ipaddress.ip_address("127.0.0.1")),
        ]), critical=False)
        .add_extension(x509.BasicConstraints(ca=True, path_length=0), critical=True)
        .sign(key, hashes.SHA256())
    )
    keyfile.write_bytes(key.private_bytes(
        serialization.Encoding.PEM, serialization.PrivateFormat.PKCS8,
        serialization.NoEncryption(),
    ))
    certfile.write_bytes(cert.public_bytes(serialization.Encoding.PEM))
    print("Created localhost HTTPS certificate (browser trust is not changed).", flush=True)


def ensure_port_free():
    with socket.socket() as probe:
        try:
            probe.bind(("127.0.0.1", PORT))
        except OSError as exc:
            raise RuntimeError(f"Port {PORT} is occupied or reserved by Windows: {exc}") from exc


def serve(root, python, no_browser):
    env = os.environ.copy()
    secret = (root / "credentials" / "webhook").read_text(encoding="ascii").strip()
    env.update(
        CREDENTIALS_DIRECTORY=str(root / "credentials"),
        STATE_DIRECTORY=str(root / "state"),
        GOLDBACH_WEBHOOK_SECRET=secret,
    )
    logfile = root / "logs" / (datetime.now().strftime("server-%Y%m%d-%H%M%S") + ".log")
    context = ssl.create_default_context(cafile=str(root / "credentials" / "fullchain.pem"))
    opener = urllib.request.build_opener(urllib.request.ProxyHandler({}), urllib.request.HTTPSHandler(context=context))
    print(f"Service log: {logfile}", flush=True)
    with logfile.open("a", encoding="utf-8") as output:
        process = subprocess.Popen(
            [str(python), "-B", "-u", "-c",
             f"import server; server.Server(('127.0.0.1', {PORT}), server.Handler).serve_forever()"],
            cwd=root / "app", env=env, stdout=output, stderr=subprocess.STDOUT,
        )
        try:
            deadline = time.monotonic() + 30
            while True:
                if process.poll() is not None:
                    raise RuntimeError(f"Server exited with code {process.returncode}. See {logfile}")
                try:
                    with opener.open(URL + "/health", timeout=2) as response:
                        health = json.load(response)
                    if health.get("status") == "ok":
                        break
                except (OSError, urllib.error.URLError, ValueError):
                    pass
                if time.monotonic() > deadline:
                    raise RuntimeError(f"Server did not become ready. See {logfile}")
                time.sleep(0.25)
            print(f"Ready: {URL}/?lang=zh\nKeep this window open. Press Ctrl+C to stop.\n"
                  "First browser visit: accept the local self-signed certificate warning.\n"
                  "Zhihu login and production judging are not configured locally.", flush=True)
            if not no_browser:
                webbrowser.open(URL + "/?lang=zh")
            result = process.wait()
            if result:
                raise RuntimeError(f"Server exited with code {result}. See {logfile}")
        except KeyboardInterrupt:
            print("\nStopping local service...", flush=True)
        finally:
            if process.poll() is None:
                process.terminate()
                try:
                    process.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    process.kill()
                    process.wait()


def main():
    parser = argparse.ArgumentParser(description="Prepare and start the isolated Goldbach local website.")
    parser.add_argument("--prepare-only", action="store_true")
    parser.add_argument("--no-browser", action="store_true")
    parser.add_argument("--in-venv", action="store_true", help=argparse.SUPPRESS)
    args = parser.parse_args()
    if sys.version_info < (3, 10):
        raise RuntimeError("Python 3.10 or newer is required.")
    root = runtime_root()
    root.mkdir(parents=True, exist_ok=True)
    for name in ("logs", "state"):
        (root / name).mkdir(exist_ok=True)
    if not args.in_venv:
        ensure_port_free()
        sync_app(root)
        credentials(root)
        python = environment(root)
        return subprocess.call([str(python), "-B", str(Path(__file__).resolve()), "--in-venv", *sys.argv[1:]])
    import msvcrt
    with (root / "launcher.lock").open("a+b") as lock:
        lock.seek(0)
        lock.write(b"0")
        lock.flush()
        lock.seek(0)
        try:
            msvcrt.locking(lock.fileno(), msvcrt.LK_NBLCK, 1)
        except OSError:
            raise RuntimeError("This checkout already has a running local launcher. Close it first.")
        ensure_port_free()
        sync_app(root)
        credentials(root)
        print(f"Local environment: {root}", flush=True)
        if args.prepare_only:
            print("Preparation complete.", flush=True)
            return 0
        serve(root, Path(sys.executable), args.no_browser)
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except KeyboardInterrupt:
        sys.exit(0)
    except Exception as exc:
        print(f"ERROR: {exc}", file=sys.stderr, flush=True)
        sys.exit(1)
