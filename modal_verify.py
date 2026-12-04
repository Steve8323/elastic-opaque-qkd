"""
Fast Modal runner for verifying the Lean 4.36.0 QKD proofs and running the
compiled verified Lean binary.

Usage:
  modal run modal_verify.py --cmd "lake build && lake exe qkd_verify"
"""

import io
import os
import subprocess
import sys
import tarfile
import modal

APP_NAME = "verified-qkd-lean"
PROJECT_ROOT = os.path.dirname(os.path.abspath(__file__))
LEAN_DIR = os.path.join(PROJECT_ROOT, "lean")
LEAN_VERSION = "leanprover/lean4:v4.36.0"

app = modal.App(APP_NAME)
vol = modal.Volume.from_name("verified-qkd-lean-cache", create_if_missing=True)

# Match cached Lean 4.36.0 image definition for fast startup
image = (
    modal.Image.debian_slim(python_version="3.12")
    .apt_install(
        "curl",
        "git",
        "ca-certificates",
        "build-essential",
        "zstd",
        "xz-utils",
        "pkg-config",
        "time",
    )
    .run_commands(
        f'curl -sSf https://elan.lean-lang.org/elan-init.sh | sh -s -- -y --default-toolchain "{LEAN_VERSION}"',
        "curl -sSf https://sh.rustup.rs | sh -s -- -y --profile minimal",
        'export PATH="/root/.elan/bin:/root/.cargo/bin:$PATH" && lean --version && lake --version && rustc --version',
    )
    .env({"PATH": "/root/.elan/bin:/root/.cargo/bin:/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin"})
)


def pack_dir(local_dir: str) -> bytes:
    buf = io.BytesIO()
    skip_dirs = {".lake", ".git", "__pycache__", ".elan"}
    with tarfile.open(fileobj=buf, mode="w:gz") as tf:
        for root, dirs, files in os.walk(local_dir):
            dirs[:] = [d for d in dirs if d not in skip_dirs]
            for fn in files:
                full = os.path.join(root, fn)
                rel = os.path.relpath(full, local_dir)
                tf.add(full, arcname=rel)
    return buf.getvalue()


@app.function(
    image=image,
    cpu=8.0,
    memory=16384,
    timeout=600,
    volumes={"/cache": vol},
)
def run_lean(tar_bytes: bytes, cmd: str, clean: bool = False) -> tuple[int, str]:
    workdir = "/cache/verified_qkd_lean"
    if clean and os.path.exists(workdir):
        subprocess.run(["rm", "-rf", workdir], check=True)
    os.makedirs(workdir, exist_ok=True)

    for entry in os.listdir(workdir):
        if entry != ".lake":
            subprocess.run(["rm", "-rf", os.path.join(workdir, entry)], check=True)

    with tarfile.open(fileobj=io.BytesIO(tar_bytes), mode="r:gz") as tf:
        tf.extractall(workdir, filter="data")

    proc = subprocess.run(
        ["bash", "-lc", cmd],
        cwd=workdir,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
    )
    vol.commit()
    return proc.returncode, proc.stdout


@app.local_entrypoint()
def main(cmd: str = "lean --version && lake --version", clean: bool = False):
    tar_bytes = pack_dir(LEAN_DIR)
    rc, out = run_lean.remote(tar_bytes=tar_bytes, cmd=cmd, clean=clean)
    print(out, end="" if out.endswith("\n") else "\n")
    if rc != 0:
        sys.exit(rc)
