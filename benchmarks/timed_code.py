"""Check identities from two x86 timing studies. No performance measurement."""

import argparse
import ctypes as ct
import hashlib
import json
import subprocess
import sys
from dataclasses import dataclass
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import bf16
from record import load, require

ROOT = Path(__file__).resolve().parents[1]


@dataclass(frozen=True)
class Image:
    label: str
    symbol: str
    size: int
    library_hash: str
    code_hash: str

    @property
    def path(self):
        return Path(f"build/{self.label}.so")


# Whole-library digests from manifest.json. Function digests from the
# executable segments of the exact libraries, checked again with --linked.
ROW = "dbdde472aec78b02ead9645ca3e6275cdf6537b0c99730cce258f2eb8483fea9"
BODY = "d62f30d51852620a76ea4b4f7748f78775bef166a5f717fccd423f5aa6676b2a"
BF16 = (
    Image(
        "bench-bf16",
        "as_if_bf16_row",
        316,
        "6e039aa14fa4bbbde14017eeda60a71e547f8651a02c7865c01eb8695cf41d93",
        ROW,
    ),
    Image(
        "bench-bf16-alt",
        "as_if_bf16_row",
        316,
        "a909f8d657588608c8b6af623c43108936322c6fe401e562ac1e63982d955769",
        ROW,
    ),
)
ORDERED = (
    Image(
        "ordered",
        "loop_optimized",
        1760,
        "844a6d31fd67d2841931d38cff0213705c1f6b7da305489650d752da6b2c0fbe",
        "a25610be3ea4f799f356e5405b4b9a3289468f8d5b59ac41262705e16a10b906",
    ),
    Image(
        "ordered-alt",
        "loop_optimized",
        1760,
        "a1785f7dcb6fb6c28095a330f3ddc996984e9d8503ed8d290ca242c2ad3b8bc0",
        "31aea2007e9a48efd0157f886a29929028d271a29d2e84fd3d3faf0006b7b8b3",
    ),
)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def manifest(name):
    path = ROOT / "benchmarks/evidence" / f"{name}.tar.gz"
    return json.loads(load(path)["manifest.json"])


def check_record(image, record):
    lib = record["libraries"][str(image.path)]
    require(lib["sha256"] == image.library_hash, f"{image.path}: wrong library")
    entries = [
        line.split()
        for line in lib["text"].splitlines()
        if line.endswith(" " + image.symbol)
    ]
    require(len(entries) == 1, f"{image.path}: missing or ambiguous symbol")
    _, size, kind, _ = entries[0]
    require(kind in ("t", "T") and int(size, 16) == image.size, "wrong symbol extent")
    if image in ORDERED:
        require(
            record["artifacts"]["build/loop-optimized.o.body"] == BODY,
            "wrong object section",
        )
    else:
        require(
            bf16.CANDIDATE == image.symbol and bf16.CODE == image.code_hash,
            "wrong BF16 selection",
        )


def check_archives():
    for suite in ("primary", "controls", "stream"):
        record = manifest(f"bf16-{suite}")
        for image in BF16:
            check_record(image, record)
    for image in ORDERED:
        check_record(image, manifest(image.label))


def check_bytes(image, data):
    require(
        len(data) == image.size and sha(data) == image.code_hash,
        f"{image.label}: wrong linked bytes",
    )


def check_selection(selected, expected):
    require(
        selected is not None and selected == expected,
        "different BF16 function selected",
    )


def replay_row(image, data):
    # Capture the driver's selected pointer before the timer. Call it once
    # directly. This observes today's selection, not an archived call trace.
    lib = ct.CDLL(str(image.path.resolve()))
    lib.inputs.argtypes = [ct.c_void_p, ct.c_void_p, ct.c_size_t, ct.c_uint, ct.c_uint]
    lib.inputs.restype = None
    expected = ct.cast(lib.as_if_bf16_row, ct.c_void_p).value
    require(ct.string_at(lib.as_if_bf16_row, image.size) == data, "wrong mapped bytes")
    calls = []

    def invoke(fn, src, dst, n, reps):
        check_selection(ct.cast(fn, ct.c_void_p).value, expected)
        require(reps == 1, "unexpected repeat count")
        fn.argtypes = [ct.c_void_p, ct.c_void_p, ct.c_size_t]
        fn.restype = None
        fn(src, dst, n)
        calls.append(n)

    class Probe:
        def pair(
            self,
            label,
            seed,
            workload,
            src_hash,
            oracle,
            dst,
            baseline,
            name,
            measure,
            **kwargs,
        ):
            measure(name, 1)
            require(bytes(dst.view) == bytes(oracle), "BF16 output differs")

    def run(external):
        with patch.object(lib, "measure", invoke):
            bf16.run(
                lib,
                Probe(),
                image.label,
                4096,
                0,
                0,
                11,
                [("as_if_row", bf16.CANDIDATE)],
                external,
            )

    run({})
    # Send the same candidate name through the driver's alternate lookup.
    # A different exact converter could pass the output check.
    try:
        run({bf16.CANDIDATE: lib.packed_integer})
    except ValueError as error:
        if str(error) != "different BF16 function selected":
            raise
    else:
        raise ValueError("wrong BF16 path passed the control")
    require(calls == [4096], "BF16 probe did not run exactly once")


def linked():
    sys.path.insert(0, str(ROOT / "tools"))
    try:
        from check_text import text
    finally:
        sys.path.pop(0)

    flags = set(Path("/proc/cpuinfo").read_text().split())
    require(
        {"avx512f", "avx512dq", "avx512bw", "avx512vl", "avx512_bf16", "bmi2"} <= flags,
        "requires native AVX-512 BF16",
    )
    body = Path("build/loop-optimized.o.body").read_bytes()
    require(sha(body) == BODY, "wrong pre-link function")
    rows = []
    for image in (*ORDERED, *BF16):
        require(
            sha(image.path.read_bytes()) == image.library_hash,
            f"{image.path}: different build",
        )
        code = text(image.path, image.symbol, linked=True)
        check_bytes(image, code)
        try:
            check_bytes(image, bytes([code[0] ^ 1]) + code[1:])
        except ValueError:
            pass
        else:
            raise ValueError("one-bit error passed the control")
        if image in ORDERED:
            # PC-relative constant at offset 0x27 in .text.normalize_rows.
            require(
                code != body and code[:39] == body[:39] and code[43:] == body[43:],
                "unexpected relocation",
            )
        else:
            replay_row(image, code)
            rows.append(code)
        print(image.path, image.symbol, len(code), sha(code))
    require(rows[0] == rows[1], "BF16 layouts differ")
    with TemporaryDirectory(dir="build") as tmp:
        path = Path(tmp) / "TimedRow.lean"
        path.write_text(
            "import AsIf.X86.BF16Row\n#check AsIf.X86.BF16Row.correct\n"
            f"example : AsIf.X86.BF16Row.bytes = {list(rows[0])} := by decide +kernel\n"
        )
        subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", path], check=True
        )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--linked",
        action="store_true",
        help="require original libraries, Lean and a native BF16 CPU",
    )
    args = parser.parse_args()
    check_archives()
    print(
        "BF16 and ordered reductions: archived library identities and symbol sizes checked"
    )
    if args.linked:
        linked()
