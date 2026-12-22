"""Sweep the math core on a Colab GPU. Runs on the VM, from the files beside it.

`qualify` adds device qualifiers to the scalar core and changes nothing else, so
the digest of the original header still identifies the code that ran. The output
holds the digests of all functions, then runs with a planted error.
"""

import re
import subprocess
import sys
import time
from pathlib import Path

FLAGS = [
    "-std=c++17",
    "-O3",
    "--fmad=false",
    "--ftz=false",
    "--prec-div=true",
    "--prec-sqrt=true",
]
# A coefficient of atanhf, as in tests/mutations.py. It alters four results.
DEFECT = ("atanhf", "0x3d690c3du", "0x3d6d0c3du")
PLANTED = [("softsignf", "3f800000"), ("softsignf", "80000000"),
           ("lgammaf", "00000001"), ("eluf", "7f800000")]  # fmt: skip


def qualify(text):
    """Device versions of the file-scope tables and functions."""
    text, tables = re.subn(
        r"^static const ", "static __device__ const ", text, flags=re.MULTILINE
    )
    text, functions = re.subn(
        r"^static inline ", "static __device__ inline ", text, flags=re.MULTILINE
    )
    text, literals = re.subn(r"\(AsIfDF\)\s*\{", "AsIfDF{", text)
    if min(tables, functions, literals) < 100:
        raise ValueError((tables, functions, literals))
    return text


def sh(*args):
    print("+", *args, flush=True)
    return subprocess.run(args, check=True, text=True, stdout=subprocess.PIPE).stdout


def main():
    source = Path("math_core_cr.h").read_text()
    info = Path("/proc/cpuinfo").read_text().split("\n\n")[0]
    print("host", re.search(r"model name\s*: (.*)", info)[1])
    print("host avx512f", " avx512f " in info + " ")
    gpu = sh(
        "nvidia-smi",
        "--query-gpu=name,compute_cap,driver_version",
        "--format=csv,noheader",
    )
    print("device", gpu.strip())
    print("compiler", sh("nvcc", "--version").strip().splitlines()[-1])
    arch = "-arch=sm_" + gpu.split(",")[1].strip().replace(".", "")
    Path("math_core_device.h").write_text(qualify(source))
    start = time.time()
    jobs = [
        subprocess.Popen(["nvcc", *FLAGS, arch, "math_core.cu", "-o", "math_core"]),
    ]
    name, old, new = DEFECT
    if source.count(old) != 1:
        raise ValueError("the planted coefficient is not unique")
    Path("planted").mkdir()
    for file in ("math_core.cu", "functions.inc"):
        (Path("planted") / file).write_bytes(Path(file).read_bytes())
    Path("planted/math_core_device.h").write_text(qualify(source.replace(old, new)))
    jobs.append(
        subprocess.Popen(
            ["nvcc", *FLAGS, arch, f"-DONLY={name}", "math_core.cu", "-o", "math_core"],
            cwd="planted",
        )
    )
    print("compile", *jobs[0].args, flush=True)
    codes = [job.wait() for job in jobs]
    if any(codes):
        raise SystemExit("compile failed")
    print("compiled in", round(time.time() - start), "s", flush=True)
    start = time.time()
    if subprocess.run(["./math_core"], stdout=sys.stdout, check=False).returncode:
        raise SystemExit("sweep failed")
    print("swept in", round(time.time() - start), "s", flush=True)
    print("controls", flush=True)
    for case in PLANTED:
        print(sh("./math_core", *case), end="")
    print(sh("planted/math_core", name), end="")


if __name__ == "__main__":
    main()
