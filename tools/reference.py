"""Fetch public, pinned benchmark inputs only on explicit request.

Keep external sources, licenses, weights and archives under .local/.
Normal builds and tests use none of these inputs.
"""

import argparse
import hashlib
import subprocess
import sys
import tarfile
import tempfile
import zipfile
from pathlib import Path

ROOT = Path(".local/refs")
LLAMA = "9f7ebbcb92adac5dda02cd4ed6d92e3d796f4567"
SMOL = "bd2155e8c614fea6765fb5fc014d8ca99e4c746e"
FFMPEG = "bd505dec27ddadfdee2ee870c7eec1660a6806ae"
VISION = "4174d08e42fb04453a373a1208bb086913347adf"


def sha256(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def fetch(name, url, expected):
    path = ROOT / name
    if not path.exists():
        ROOT.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile(dir=ROOT) as tmp:
            subprocess.run(
                [
                    "curl",
                    "-fsSL",
                    "--proto",
                    "=https",
                    "--max-time",
                    "600",
                    "-o",
                    tmp.name,
                    url,
                ],
                check=True,
            )
            if sha256(Path(tmp.name)) != expected:
                raise ValueError(f"{url}: unexpected SHA-256")
            path.hardlink_to(tmp.name)
    if sha256(path) != expected:
        raise ValueError(f"{path}: unexpected SHA-256")
    print(path, expected)
    return path


def extract(archive, dst, files):
    if not dst.exists():
        with (
            tarfile.open(archive) as src,
            tempfile.TemporaryDirectory(dir=".local") as tmp,
        ):
            src.extractall(tmp, filter="data")
            (Path(tmp) / dst.name).rename(dst)
    # Also compare the selected source files with their Git blob identities.
    for name, oid in files:
        data = (dst / name).read_bytes()
        if hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest() != oid:
            raise ValueError(name)


def llama():
    archive = fetch(
        "llama.tar.gz",
        f"https://codeload.github.com/ggml-org/llama.cpp/tar.gz/{LLAMA}",
        "f3b12de7745eba590efba5f025769c93b289393d8d79f1cd6de1ca216eb4b787",
    )
    extract(
        archive,
        Path(f".local/llama.cpp-{LLAMA}"),
        (
            ("LICENSE", "e7dca554bcb802f98408383a864404e3aa4eacca"),
            ("include/llama.h", "a827f525c6a818ee542dc3e657956eb55c0cad74"),
            ("src/llama-kv-cache.cpp", "129bb6da526b737538b258d92fd9b5dca11036e2"),
            ("src/llama-context.cpp", "fbbf6f591595087e408e2cdc3fcf288e33e52937"),
            ("src/llama-batch.cpp", "06e63b47820444674e111b2e1e31f1b2b0916949"),
            ("common/common.h", "9f20aae95a398975ed19e1f79681a8f0de5e66c9"),
            ("common/log.h", "93ea58e76158add30c7050032d641261317af800"),
            ("common/ngram-map.cpp", "d1cb4519f2248d20772f917cea7c8578ddf89975"),
            ("common/ngram-map.h", "97608ef170f25783ba78347ebb63b50c4d2e638f"),
            ("ggml/src/ggml.c", "741da34e4c7b6158f0c9411dde9fc5e2a96428da"),
            ("ggml/src/ggml-impl.h", "9a04f64b16ce656c4dee288e4f278636e59328da"),
            ("ggml/CMakeLists.txt", "653a7b0dcc4c0984d1f4a96f3344b45aed09d03d"),
            (
                "ggml/src/ggml-cpu/ggml-cpu.c",
                "dc1a34978b38ceee49a57c7c2ee291bcc975d06f",
            ),
            (
                "ggml/src/ggml-cpu/ggml-cpu-impl.h",
                "35aa0c3cff49b82c6d127317ac65bf6bd20df011",
            ),
            (
                "ggml/src/ggml-cpu/llamafile/sgemm.cpp",
                "256ffa4519ab19c7fcadb84c3615a967700d5c3b",
            ),
            (
                "ggml/src/ggml-cpu/llamafile/sgemm.h",
                "867b0c04aee846915938802be8fb5fcfea1ff2cb",
            ),
            ("ggml/src/ggml-cpu/vec.cpp", "8bd70673b1f32e14e1e7e876e7fe7484a858af66"),
            ("ggml/src/ggml-cpu/ops.cpp", "eccb836ab466395f05379ec967ce27f80d0e2790"),
            ("ggml/src/ggml-cpu/common.h", "2c62e6976fe4851a318c183be01ba051de9955c1"),
        ),
    )


def ffmpeg():
    archive = fetch(
        "ffmpeg.tar.gz",
        f"https://codeload.github.com/FFmpeg/FFmpeg/tar.gz/{FFMPEG}",
        "d7839e9eb0b31512835372bf4a70da5417e009fceedf1e790a9e55c31235e4e1",
    )
    extract(
        archive,
        Path(f".local/FFmpeg-{FFMPEG}"),
        (
            ("LICENSE.md", "0e75dd3030844784ae339fb51300bd1a3b1e6207"),
            ("configure", "37eaf8d60c4138bd31465309419bb917c8cec1e1"),
            (
                "libavfilter/af_silenceremove.c",
                "fe12fd598f283201654abe21fafe078b07f8bd64",
            ),
            (
                "libavfilter/silenceremove_template.c",
                "2f34fb5958b21f7b6c657b8c9cee23e1188d8ee1",
            ),
        ),
    )


def unpack_wheel(wheel, dst, selected):
    with zipfile.ZipFile(wheel) as z:
        if not dst.exists():
            with tempfile.TemporaryDirectory(dir=".local") as tmp:
                z.extractall(tmp)
                Path(tmp).rename(dst)
        for name in selected:
            h = hashlib.sha256()
            with z.open(name) as entry:
                for chunk in iter(lambda: entry.read(1 << 20), b""):
                    h.update(chunk)
            expected = h.hexdigest()
            if sha256(dst / name) != expected:
                raise ValueError(name)
            print(name, expected)


def nms():
    archive = fetch(
        "vision.tar.gz",
        f"https://codeload.github.com/pytorch/vision/tar.gz/{VISION}",
        "d68ecc0b6978e635e48a95765b55396d61e38810210b46d33e2597278f84d660",
    )
    extract(
        archive,
        Path(f".local/vision-{VISION}"),
        (
            ("LICENSE", "1edcf92c3317b90fedd187e2eaad101bd1c1efc5"),
            ("torchvision/csrc/macros.h", "f907280e24ed2076e7bdb59072d7ccdfa2909452"),
            ("torchvision/csrc/ops/nms.h", "580478dc470b08a7478d848edf1516d2c03d0f48"),
            (
                "torchvision/csrc/ops/nms.cpp",
                "3564b1db3e30758a502892908c95ca877dbed4e4",
            ),
            (
                "torchvision/csrc/ops/cpu/nms_kernel.cpp",
                "7be32c5e7040f3b02b2ff9d9fd58a0033f57796d",
            ),
            (
                "torchvision/csrc/ops/StableABICompat.h",
                "84e231aa000d20a12f6af807213e529ff2a55f79",
            ),
        ),
    )
    # Official CPU wheel: includes LibTorch, headers and all license files.
    # Unpack privately. Nothing gets installed in the Python environment.
    wheel = fetch(
        "torch-2.16.0+cpu.whl",
        "https://download-r2.pytorch.org/whl/cpu/"
        "torch-2.16.0%2Bcpu-cp314-cp314-manylinux_2_28_x86_64.whl",
        "829879eec072385f61e5bd371a2e55fd8e6e23068e58eb6562ea5c933a3fd47e",
    )
    unpack_wheel(
        wheel,
        Path(".local/torch-2.16.0+cpu"),
        (
            "torch/version.py",
            "torch/include/torch/csrc/stable/ops.h",
            "torch-2.16.0+cpu.dist-info/licenses/LICENSE",
            "torch/lib/libtorch_cpu.so",
            "torch/lib/libtorch.so",
            "torch/lib/libc10.so",
        ),
    )


def detector():
    nms()
    if sys.version_info[:2] != (3, 14):
        raise ValueError(
            "the detector uses the pinned CPython 3.14 shell on Linux x86-64"
        )
    # The Python package is used for the detector and as a separate NMS
    # reference. Compile the C++ experiments from the source pin above.
    archive = fetch(
        "torchvision-0.29.2+cpu.whl",
        "https://download-r2.pytorch.org/whl/cpu/"
        "torchvision-0.29.2%2Bcpu-py3-none-manylinux_2_28_x86_64.whl",
        "87631236a47be98ab21301e8cb4fc1cbb9325fe0aa7a022e18d2f894087b68c3",
    )
    unpack_wheel(
        archive,
        Path(".local/torchvision-0.29.2+cpu"),
        (
            "torchvision/version.py",
            "torchvision-0.29.2+cpu.dist-info/LICENSE",
            "torchvision/_C_stable.so",
            "torchvision/ops/boxes.py",
            "torchvision/models/detection/faster_rcnn.py",
        ),
    )
    fetch(
        "skimage-samples-0.26.whl",
        "https://files.pythonhosted.org/packages/73/c3/"
        "cec6a3cbaadfdcc02bd6ff02f3abfe09eaa7f4d4e0a525a1e3a3f4bce49c/"
        "scikit_image-0.26.0-cp314-cp314-manylinux_2_24_x86_64.manylinux_2_28_x86_64.whl",
        "c6624a76c6085218248154cc7e1500e6b488edcd9499004dd0d35040607d7505",
    )
    weights = "fasterrcnn_resnet50_fpn_v2_coco-dd69338a.pth"
    fetch(
        weights,
        "https://download.pytorch.org/models/" + weights,
        "dd69338a24b8d7381807e247652bdc356325bcbaf1cd3e092e00e0a1a58706bf",
    )
    env = Path(".local/detector-venv")
    if not env.exists():
        subprocess.run([sys.executable, "-m", "venv", env], check=True)
    subprocess.run(
        [
            env / "bin/python",
            "-I",
            "-m",
            "pip",
            "--isolated",
            "--disable-pip-version-check",
            "--no-cache-dir",
            "install",
            "--index-url",
            "https://pypi.org/simple",
            "--only-binary=:all:",
            "--no-deps",
            "--no-compile",
            "--require-hashes",
            "-r",
            "tools/detector-requirements.txt",
        ],
        check=True,
    )


# LibriSpeech SLR12 excerpts. See docs/rms.md for credits and registry pin.
SPEECH = {
    "5703-47212-0000": (
        "f09254a0daf4b14b292868d46dc2e3c8e158d19fafff739ad4c3931e2ce7b1b0",
        "0d3f9a04b764d9474a93959633b560ae3ab65163123773f58c98a21908b67901",
    ),
    "3436-172162-0000": (
        "8e034529f2f171c7e5e772df6eccc2d169183c39605b45b351c2bfabddf14162",
        "f9b76b7a994db493f76fe2aacd5615d6b35f49b5674b87066ccb10daaadba08f",
    ),
    "198-209-0000": (
        "6a8d2c16e56dcb27b7f5fe5aa99bfd26b4722a6dabca1968eff951b456936514",
        "b41a90dbe8d7ca36dc7498fef5524b95dd8dc9e8c8bef6110f207afed8b57b46",
    ),
}


def speech():
    for name, (ogg, credit) in SPEECH.items():
        for ext, expected in [(".toml", credit), (".hq.ogg", ogg)]:
            fetch(name + ext, f"https://librosa.org/data/audio/{name}{ext}", expected)
        subprocess.run(
            ["oggdec", "-Q", "-o", ROOT / (name + ".wav"), ROOT / (name + ".hq.ogg")],
            check=True,
        )


def smol():
    fetch(
        "smol-bf16.gguf",
        f"https://huggingface.co/Alcoft/SmolLM2-135M-Instruct-GGUF/resolve/{SMOL}/"
        "SmolLM2-135M-Instruct_bf16.gguf",
        "bef8c9b880a1e40adba98323a4faba8da69b7798df0af3c94a4ccddb528795ca",
    )


def rdna():
    archive = fetch(
        "isa20260806.zip",
        "https://gpuopen.com/download/AMD_GPU_MR_ISA_XML_2026_08_06.zip",
        "82404f1126761b7877595b622afa7e1f311f2f41e89a3abe9aaf8ad045c082e2",
    )
    path = ROOT / "rdna2.xml"
    with zipfile.ZipFile(archive) as z:
        data = z.read("amdgpu_isa_rdna2.xml")
    if (
        hashlib.sha256(data).hexdigest()
        != "d671ecbc36543674ab59e9b2feffd56718fd2137e7ad913c314f2e2508b9f4f7"
    ):
        raise ValueError("RDNA 2 XML")
    if not path.exists():
        with path.open("xb") as out:
            out.write(data)
    if path.read_bytes() != data:
        raise ValueError(path)
    print(path, sha256(path))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    sources = {
        "llama": llama,
        "smol": smol,
        "ffmpeg": ffmpeg,
        "speech": speech,
        "nms": nms,
        "detector": detector,
        "rdna": rdna,
    }
    p.add_argument("inputs", nargs="+", choices=sources)
    for item in p.parse_args().inputs:
        sources[item]()
