"""Prepare an allowlisted, single-file experiment. Never allocate a runtime here."""

import base64
import hashlib
import sys
import zlib
from pathlib import Path

CUDA = [
    "kernels/cuda/asif_smol_cuda.cu",
    "kernels/cuda/asif_h100.cu",
    "kernels/cuda/asif_cuda_math.h",
    "kernels/cuda/root_check.h",
    "tests/cross/rms_cuda.cu",
    "tests/cross/rms_rows.py",
    "tests/cross/binary32.py",
    "tests/cross/cuda_pilot.py",
]
JAX = [
    "kernels/tpu/binary32_jax.py",
    "kernels/tpu/asif_tpu_v6e.py",
    "tests/cross/binary32.py",
    "tests/cross/float_cases.py",
    "tests/cross/q4_jax.py",
    "tests/cross/jax_pilot.py",
]
QWEN = [
    "tests/inference/qwen/models.json",
    "tests/inference/qwen/prompts.json",
    "tests/inference/qwen/checkpoint.py",
    "tests/inference/qwen/sequence.py",
    "tests/inference/qwen/reports.py",
    "tests/inference/qwen/dot16.py",
    "tests/inference/qwen/study.py",
]
BATCHES = {"pilot": CUDA, "jax": JAX, "qwen": QWEN}
PREAMBLE = """import base64, hashlib, json, os, subprocess, sys, tempfile, zlib
with tempfile.TemporaryDirectory() as folder:
    for path, spec in payload.items():
        blob = zlib.decompress(base64.b64decode(spec[1], validate=True))
        if hashlib.sha256(blob).hexdigest() != spec[0]:
            raise ValueError(path)
        with open(os.path.join(folder, os.path.basename(path)), "xb") as f:
            f.write(blob)
    print("ASIF", json.dumps({k:v[0] for k,v in payload.items()}), flush=True)
    # Jupyter may discard a subprocess's inherited stdout and stderr.
    args = [sys.executable, "-u", script, *sys.argv[1:]]
    with subprocess.Popen(args, cwd=folder, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, text=True) as job:
        for line in job.stdout:
            print(line, end="", flush=True)
        if job.wait():
            raise RuntimeError((script, job.returncode))
    print("ASIF END", script, flush=True)
"""


def bundle(job: str) -> str:
    paths = BATCHES[job]
    payload = {}
    for path in paths:
        data = Path(path).read_bytes()
        data_hash = hashlib.sha256(data).hexdigest()
        packed = base64.b64encode(zlib.compress(data, 9)).decode("ascii")
        payload[path] = data_hash, packed
    return f"payload = {payload!r}\nscript = {Path(paths[-1]).name!r}\n{PREAMBLE}"


if __name__ == "__main__":
    print(bundle(sys.argv[1]), end="")
