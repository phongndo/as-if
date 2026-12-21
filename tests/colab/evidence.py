"""Validate a CUDA pilot stdout against the separate host integer census."""

import argparse
import ast
import hashlib
import json
import re
import subprocess
from pathlib import Path

RECORD = Path(__file__).with_name("evidence") / "t4-pilot.txt"
DIGEST = "4c2ae5801e994e3b226773cce518b03d79be0634b8a068a79a5d45334639db90"
ROW = re.compile(
    r"(cbrt|rsqrt) base=([a-f0-9]{8}) checked=(\d+) wrong=(\d+) native=(\d+) divsqrt=(\d+)"
)
RMS = [
    "d=32 errors=0/131072 sha256=bf7d8a1773725c7b0376cf184beb12f8fbac0f7b0e3a8704d6422877f93f36e9",
    "d=96 errors=0/393216 sha256=d9f582b553fda70240a70998d1c5e7a7f70b6b48f592435202dec84afd5c308c",
    "d=576 errors=0/2359296 sha256=5e8546c90a8ea492b87fe777741c8fe6c2912902ee231ada88abd1ddf9408ebf",
    "d=64 320 mismatches 0 [] 59a2ae26a5fc66ad464d00fa05a4a96123567b52dba24e8925bd220ebbd3eb41",
    "selected ['40b4f7e2', '40b50333', '0000013c', '8000013c', '80000000', '049e1d27']",
    "FTZ control ['40b4f7e2', '40b50333', '00000000', '80000000', '80000000', '00000000']",
]


def census():
    output = subprocess.check_output(["build/split-root"], text=True)
    print(output, end="")
    records = re.findall(
        r"^base=([a-f0-9]{8}) finite .* diff=(\d+)$", output, re.MULTILINE
    )
    if [int(k, 16) for k, _ in records] != [i << 28 for i in range(8)]:
        raise ValueError("incomplete host census")
    return [int(v) for _, v in records] + [0] * 8


def verify(output, counts):
    lines = output.splitlines()
    if lines[-2:] != ["STATUS 0 0", "ASIF END cuda_pilot.py"]:
        raise ValueError("bad runner status")
    manifests = [s[5:] for s in lines if s.startswith("ASIF {")]
    (manifest,) = manifests
    inputs = json.loads(manifest)
    for name in (
        "kernels/cuda/asif_h100.cu",
        "kernels/cuda/root_check.h",
        "kernels/cuda/asif_cuda_math.h",
        "kernels/cuda/asif_smol_cuda.cu",
    ):
        if not re.fullmatch("[0-9a-f]{64}", inputs.get(name, "")):
            raise ValueError("missing source identity")
    if [s for s in lines if s.startswith(("d=", "selected ", "FTZ control "))] != RMS:
        raise ValueError("bad RMSNorm record")
    if [s.split()[1] for s in lines if s.startswith("EXIT ")] != ["0"] * 6:
        raise ValueError("child exit status")
    (summary,) = [ast.literal_eval(s[7:]) for s in lines if s.startswith("RESULT ")]
    if summary["root_reference"] != "integer-midpoints-v1" or summary["failures"]:
        raise ValueError("wrong contract or failed suite")
    rows = [s for s in lines if s.startswith(("rsqrt base=", "cbrt base="))]
    if len(rows) != 32:
        raise ValueError("missing or extra ranges")
    for j, op in enumerate(("cbrt", "rsqrt")):
        native = 0
        for i, row in enumerate(rows[16 * j : 16 * j + 16]):
            m = ROW.fullmatch(row)
            if m is None:
                raise ValueError("malformed range")
            name, base, size, wrong, alt, divsqrt = m.groups()
            if (name, int(base, 16), int(size), int(wrong), int(divsqrt)) != (
                op,
                i << 28,
                1 << 28,
                0,
                counts[i] if j else 0,
            ):
                raise ValueError(f"range {op} {i}")
            if int(alt) > int(size):
                raise ValueError("impossible native count")
            native += int(alt)
        if (
            summary[op + "_tested"],
            summary[op + "_err_asif"],
            summary[op + "_err_cuda"],
        ) != (1 << 32, 0, native):
            raise ValueError("inconsistent summary")
    if summary["rsqrt_err_divsqrt"] != sum(counts):
        raise ValueError("inconsistent staged total")


def check_record():
    parser = argparse.ArgumentParser()
    parser.add_argument("log", nargs="?", type=Path, default=RECORD)
    path = parser.parse_args().log
    data = path.read_bytes()
    if path == RECORD and hashlib.sha256(data).hexdigest() != DIGEST:
        raise ValueError("archived record changed")
    text = data.decode()
    counts = census()
    verify(text, counts)
    for a, b in (
        ("rsqrt base=f0000000", "rsqrt base=e0000000"),
        ("wrong=0", "wrong=1"),
        ("checked=268435456", "checked=268435455"),
        ("ASIF END", "INCOMPLETE"),
        ("RESULT ", "REMOVED "),
        ("0000013c", "00000000"),
        ("native=", "native=777777777"),
        ("divsqrt=" + str(counts[0]), "divsqrt=1"),
        ("'rsqrt_err_divsqrt': ", "'rsqrt_err_divsqrt': 1"),
    ):
        if a not in text:
            raise ValueError("negative control absent")
        try:
            verify(text.replace(a, b, 1), counts)
        except ValueError:
            continue
        raise ValueError(f"accepted mutation {a}")
    print("range accounting, staged counts, RMSNorm and mutation checks passed")


if __name__ == "__main__":
    check_record()
