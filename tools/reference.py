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
FFMPEG = "bd505dec27ddadfdee2ee870c7eec1660a6806ae"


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


def extract(archive, dst, files):
    if not dst.exists():
        with tarfile.open(archive) as src, tempfile.TemporaryDirectory(dir=".local") as tmp:
            src.extractall(tmp, filter="data")
            (Path(tmp) / dst.name).rename(dst)
    # Also compare the selected source files with their Git blob identities.
    for name, oid in files:
        data = (dst / name).read_bytes()
        if hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest() != oid:
            raise ValueError(name)


def llama():
    archive = fetch("llama.tar.gz", f"https://codeload.github.com/ggml-org/llama.cpp/tar.gz/{LLAMA}",
                    "f3b12de7745eba590efba5f025769c93b289393d8d79f1cd6de1ca216eb4b787")
    extract(archive, Path(f".local/llama.cpp-{LLAMA}"), (
        ("LICENSE", "e7dca554bcb802f98408383a864404e3aa4eacca"),
        ("ggml/src/ggml.c", "741da34e4c7b6158f0c9411dde9fc5e2a96428da"),
        ("ggml/src/ggml-impl.h", "9a04f64b16ce656c4dee288e4f278636e59328da"),
        ("ggml/CMakeLists.txt", "653a7b0dcc4c0984d1f4a96f3344b45aed09d03d"),
        ("ggml/src/ggml-cpu/ggml-cpu.c", "dc1a34978b38ceee49a57c7c2ee291bcc975d06f"),
        ("ggml/src/ggml-cpu/ggml-cpu-impl.h", "35aa0c3cff49b82c6d127317ac65bf6bd20df011"),
        ("ggml/src/ggml-cpu/llamafile/sgemm.cpp", "256ffa4519ab19c7fcadb84c3615a967700d5c3b"),
        ("ggml/src/ggml-cpu/llamafile/sgemm.h", "867b0c04aee846915938802be8fb5fcfea1ff2cb"),
        ("ggml/src/ggml-cpu/vec.cpp", "8bd70673b1f32e14e1e7e876e7fe7484a858af66"),
        ("ggml/src/ggml-cpu/ops.cpp", "eccb836ab466395f05379ec967ce27f80d0e2790"),
        ("ggml/src/ggml-cpu/common.h", "2c62e6976fe4851a318c183be01ba051de9955c1"),
    ))


def ffmpeg():
    archive = fetch("ffmpeg.tar.gz", f"https://codeload.github.com/FFmpeg/FFmpeg/tar.gz/{FFMPEG}",
                    "d7839e9eb0b31512835372bf4a70da5417e009fceedf1e790a9e55c31235e4e1")
    extract(archive, Path(f".local/FFmpeg-{FFMPEG}"), (
        ("LICENSE.md", "0e75dd3030844784ae339fb51300bd1a3b1e6207"),
        ("configure", "37eaf8d60c4138bd31465309419bb917c8cec1e1"),
        ("libavfilter/af_silenceremove.c", "fe12fd598f283201654abe21fafe078b07f8bd64"),
        ("libavfilter/silenceremove_template.c", "2f34fb5958b21f7b6c657b8c9cee23e1188d8ee1"),
    ))


# LibriSpeech SLR12 excerpts. See docs/rms.md for credits and registry pin.
SPEECH = {
    "5703-47212-0000": ("f09254a0daf4b14b292868d46dc2e3c8e158d19fafff739ad4c3931e2ce7b1b0",
                       "0d3f9a04b764d9474a93959633b560ae3ab65163123773f58c98a21908b67901"),
    "3436-172162-0000": ("8e034529f2f171c7e5e772df6eccc2d169183c39605b45b351c2bfabddf14162",
                         "f9b76b7a994db493f76fe2aacd5615d6b35f49b5674b87066ccb10daaadba08f"),
    "198-209-0000": ("6a8d2c16e56dcb27b7f5fe5aa99bfd26b4722a6dabca1968eff951b456936514",
                     "b41a90dbe8d7ca36dc7498fef5524b95dd8dc9e8c8bef6110f207afed8b57b46"),
}


def speech():
    for name, (ogg, credit) in SPEECH.items():
        for ext, expected in [(".toml", credit), (".hq.ogg", ogg)]:
            fetch(name + ext, f"https://librosa.org/data/audio/{name}{ext}", expected)
        subprocess.run(["oggdec", "-Q", "-o", ROOT / (name + ".wav"),
                        ROOT / (name + ".hq.ogg")], check=True)


def smol():
    fetch("smol-bf16.gguf",
          f"https://huggingface.co/Alcoft/SmolLM2-135M-Instruct-GGUF/resolve/{SMOL}/"
          "SmolLM2-135M-Instruct_bf16.gguf",
          "bef8c9b880a1e40adba98323a4faba8da69b7798df0af3c94a4ccddb528795ca")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    sources = {"llama": llama, "smol": smol, "ffmpeg": ffmpeg, "speech": speech}
    p.add_argument("inputs", nargs="+", choices=sources)
    for item in p.parse_args().inputs:
        sources[item]()
