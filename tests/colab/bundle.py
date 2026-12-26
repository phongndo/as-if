"""Prepare an allowlisted, single-file experiment. Never allocate a runtime here."""

import base64
import hashlib
import inspect
import json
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
    "tests/inference/qwen/exchange.py",
    "tests/inference/qwen/study.py",
]
PROJECTION = [
    "kernels/cuda/asif_smol_cuda.cu",
    "kernels/cuda/head.cuh",
    "kernels/head.h",
    "tests/colab/head.cu",
    "tests/inference/qwen/models.json",
    "tests/inference/qwen/checkpoint.py",
    "tests/inference/qwen/evidence/head-cases.txt",
    "tests/inference/qwen/evidence/head-records.txt",
    "tests/inference/qwen/head_cases.py",
    "tests/inference/qwen/t4.py",
    "tests/inference/qwen/projection.py",
]
CUBIC = [
    "kernels/cuda/cubic.cuh",
    "tests/colab/pilot.cuh",
    "tests/colab/cubic.cu",
    "tests/colab/sparse.cu",
    "tests/inference/qwen/t4.py",
    "tests/colab/pilot.py",
]
BATCHES = {
    "force": [
        "kernels/cuda/direct_root.cuh",
        "kernels/cuda/direct_nearest.cuh",
        "tests/colab/pilot.cuh",
        "tests/colab/root_oracle.h",
        "tests/oracle/linear_witness.h",
        "tests/colab/force_inputs.h",
        "tests/colab/force.cu",
        "tests/inference/qwen/t4.py",
        "tests/colab/force.py",
    ],
    "direct": [
        "kernels/cuda/direct_root.cuh",
        "tests/colab/pilot.cuh",
        "tests/colab/root_oracle.h",
        "tests/colab/direct.cu",
        "tests/inference/qwen/t4.py",
        "tests/colab/direct.py",
    ],
    "cubic": CUBIC,
    "nan-words": [
        "kernels/x86_64/math_core_cr.h",
        "tests/oracle/functions.inc",
        "tests/oracle/candidate.c",
        "tests/colab/math_core.py",
        "tests/oracle/nan_packet.h",
        "tests/colab/nan_words.cu",
        "tests/colab/nan_words.py",
    ],
    "math-core": [
        "kernels/x86_64/math_core_cr.h",
        "tests/oracle/functions.inc",
        "tests/colab/math_core.cu",
        "tests/colab/math_core.py",
    ],
    "pilot": CUDA,
    "jax": JAX,
    "qwen": QWEN,
    "projection": PROJECTION,
}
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


# On Colab the notebook cwd and the CLI's file-transfer directory can
# differ. Locate the latter with an uploaded, source-bound request and
# check it before starting the compiler. Resolve aliases only once.
def transfer_dir(locations, expected, job):
    if job not in ("direct", "force"):
        raise ValueError("unknown requested transfer")
    roots = {d.resolve() for d in locations if (d / f"asif-{job}.request").is_file()}
    if len(roots) != 1:
        raise ValueError("missing or ambiguous transfer directory")
    root = roots.pop()
    if (root / f"asif-{job}.request").read_bytes() != expected:
        raise ValueError("request does not match the bundled sources")
    if list(root.glob(f"asif-{job}-*")):
        raise FileExistsError("stale output")
    return root


def request(job):
    files = {
        name: hashlib.sha256(Path(name).read_bytes()).hexdigest()
        for name in BATCHES[job]
    }
    return json.dumps(files, sort_keys=True) + "\n"


def requested(job):
    resolve = (
        'dest = transfer_dir((Path.cwd(), Path("/content"), Path("/")), '
        f"{request(job).encode()!r}, {job!r})\n"
    )
    return (
        "from pathlib import Path\n"
        + inspect.getsource(transfer_dir)
        + "\n"
        + resolve
        + bundle(job).replace("*sys.argv[1:]", "str(dest)")
    )


EXCHANGE = """from pathlib import Path
import hashlib
locations = (Path.cwd(), Path("/content"), Path("/"))
prefix = next((d/"asif-origin.bin" for d in locations if (d/"asif-origin.bin").is_file()),None)
if prefix is None or hashlib.sha256(prefix.read_bytes()).hexdigest()!=EXPECTED:
    raise ValueError("missing prefix or transfer mismatch")
target = prefix.with_name("asif-report.bin")
if target.exists():
    raise FileExistsError("report already present")
arguments = ["8B","cuda","bf16","--fetch","--tile","32","--aligned",
             "--foreign",str(prefix),"--export",str(target),
             "--prompts","sequence","code","repeat","held"]
"""


def exchange(prefix: Path):
    digest = hashlib.sha256(prefix.read_bytes()).hexdigest()
    driver = bundle("qwen").replace("*sys.argv[1:]", "*arguments")
    return f"EXPECTED = {digest!r}\n" + EXCHANGE + driver


STAGED = """from pathlib import Path
locations = (Path.cwd(), Path("/content"), Path("/"))
root = next(d for d in locations if (d/"asif-query.bin").is_file())
arguments = [str(root), "--part", PART]
if PART != "head":
    with (root/"asif-model.gguf").open("xb") as f:
        for i in range(13):
            f.write((root/f"asif-w{i:02d}").read_bytes())
"""


def staged(part="all"):
    if part not in ("all", "head", "smol"):
        raise ValueError("unknown batch")
    driver = bundle("projection").replace("*sys.argv[1:]", "*arguments")
    return f"PART = {part!r}\n" + STAGED + driver


if __name__ == "__main__":
    if sys.argv[1] == "exchange":
        print(exchange(Path(sys.argv[2])), end="")
    elif sys.argv[1] == "staged":
        print(staged(*sys.argv[2:]), end="")
    elif sys.argv[1] in ("direct-request", "force-request"):
        print(request(sys.argv[1].removesuffix("-request")), end="")
    elif sys.argv[1] in ("direct", "force"):
        print(requested(sys.argv[1]), end="")
    elif sys.argv[1] == "cubic":
        print("""from pathlib import Path
locations = (Path.cwd(), Path("/content"), Path("/"))
arguments=[str(next(d for d in locations if (d/"asif-cubic-probes.bin").is_file()))]""")
        print(bundle("cubic").replace("*sys.argv[1:]", "*arguments"), end="")
    else:
        print(bundle(sys.argv[1]), end="")
