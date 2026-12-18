"""Fetch public, pinned benchmark inputs only on explicit request.

Keep external sources, licenses, weights and archives under .local/.
Normal builds and tests use none of these inputs.
"""

import argparse
import hashlib
from pathlib import Path
import subprocess
import tarfile
import tempfile

ROOT = Path(".local/refs")
LLAMA = "9f7ebbcb92adac5dda02cd4ed6d92e3d796f4567"
SMOL = "bd2155e8c614fea6765fb5fc014d8ca99e4c746e"


def sha256(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def fetch(name, url, expected):
    path = ROOT / name
    if not path.exists():
        ROOT.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile(dir=ROOT) as tmp:
            subprocess.run(["curl", "-fsSL", "--proto", "=https", "--max-time", "600",
                            "-o", tmp.name, url], check=True)
            if sha256(Path(tmp.name)) != expected:
                raise ValueError(f"{url}: unexpected SHA-256")
            path.hardlink_to(tmp.name)
    if sha256(path) != expected:
        raise ValueError(f"{path}: unexpected SHA-256")
    print(path, expected)
    return path


def llama():
    archive = fetch("llama.tar.gz", f"https://codeload.github.com/ggml-org/llama.cpp/tar.gz/{LLAMA}",
                    "f3b12de7745eba590efba5f025769c93b289393d8d79f1cd6de1ca216eb4b787")
    dst = Path(f".local/llama.cpp-{LLAMA}")
    if not dst.exists():
        with tarfile.open(archive) as src, tempfile.TemporaryDirectory(dir=".local") as tmp:
            src.extractall(tmp, filter="data")
            (Path(tmp) / dst.name).rename(dst)
    # Also compare the selected source files with their Git blob identities.
    for name, oid in (
        ("LICENSE", "e7dca554bcb802f98408383a864404e3aa4eacca"),
        ("ggml/src/ggml.c", "741da34e4c7b6158f0c9411dde9fc5e2a96428da"),
        ("ggml/src/ggml-impl.h", "9a04f64b16ce656c4dee288e4f278636e59328da"),
        ("ggml/CMakeLists.txt", "653a7b0dcc4c0984d1f4a96f3344b45aed09d03d"),
    ):
        data = (dst / name).read_bytes()
        if hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest() != oid:
            raise ValueError(name)


def smol():
    fetch("smol-bf16.gguf",
          f"https://huggingface.co/Alcoft/SmolLM2-135M-Instruct-GGUF/resolve/{SMOL}/"
          "SmolLM2-135M-Instruct_bf16.gguf",
          "bef8c9b880a1e40adba98323a4faba8da69b7798df0af3c94a4ccddb528795ca")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("inputs", nargs="+", choices=["llama", "smol"])
    for item in p.parse_args().inputs:
        {"llama": llama, "smol": smol}[item]()
