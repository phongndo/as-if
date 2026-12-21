"""Extended AVX-512 controls. A compile failure or crash never kills a mutant."""

import subprocess
import sys
import tempfile
from pathlib import Path
from typing import TYPE_CHECKING

from nv_reference import cases
from test_nv_matrix import packet

TEST = Path(__file__).resolve().parent
if TYPE_CHECKING:
    from tests.inference.inkling.q8_ref import reference
    from tests.inference.inkling.state import require
    from tests.inference.inkling.test_q8 import packet as q8_packet
    from tests.inference.inkling.test_q8 import synthetic
else:
    sys.path.insert(0, str(TEST / "inkling"))
    try:
        from q8_ref import reference
        from state import require
        from test_q8 import packet as q8_packet
        from test_q8 import synthetic
    finally:
        del sys.path[0]

Q8 = "x86_64/nv_q8.h"
NV = "x86_64/nvfp4.h"
DRIVER = "nv_matrix.c"
CHANGES = {
    "q8-payload": (
        Q8,
        (
            "    if (!out || !w->packed",
            "    if (out && w->rows != n) { uint32_t bad = 0x7fc00001; memcpy(out, &bad, 4); }\n    if (!out || !w->packed",
        ),
    ),
    "auto-only": (DRIVER, ("path <= ASIF_NV_WIDE + 1", "path <= ASIF_NV_AUTO")),
    "no-counts": (DRIVER, ("raw <= 1", "raw <= 0")),
    "rejected-write": (
        NV,
        (
            "    if (!out || !w->packed",
            "    if (out && w->rows != n && path == ASIF_NV_AUTO) out[0] = 23.0f;\n    if (!out || !w->packed",
        ),
    ),
    "scale": ("nv_q8.h", ("40, 48", "41, 48")),
    "bias": (Q8, ("24, 12, 11", "24, 13, 11")),
    "arm-tree": (
        Q8,
        ("sum[0], sum[1]", "sum[0], sum[2]"),
        ("sum[2], sum[3]", "sum[1], sum[3]"),
    ),
    "x86-tree": (
        Q8,
        ("sum[0], sum[2]", "sum[0], sum[1]"),
        ("sum[1], sum[3]", "sum[2], sum[3]"),
    ),
    "arm-unfuse": (
        Q8,
        (
            "_mm512_fmadd_ps(_mm512_cvtepi32_ps(a), factor, sum[j])",
            "_mm512_add_ps(_mm512_mul_ps(_mm512_cvtepi32_ps(a), factor), sum[j])",
        ),
    ),
    "x86-unfuse": (
        Q8,
        (
            "_mm512_fmadd_ps(_mm512_cvtepi32_ps(a), factor, sum[lane])",
            "_mm512_add_ps(_mm512_mul_ps(_mm512_cvtepi32_ps(a), factor), sum[lane])",
        ),
    ),
    "ternary": (NV, ("0x6a);", "0x6b);")),
    "low-sign": (NV, ("_mm512_cvtepu32_epi64(low)", "_mm512_cvtepi32_epi64(low)")),
    "restore": (NV, ("127 - 20 + drop", "127 - 20")),
    "guard": ("nvfp4.h", ("w->l1 * x->peak <= INT32_MAX", "1")),
}


def run(exe, data):
    return subprocess.run([exe], input=data, capture_output=True, check=False)


def test(exe, q8, name_of_change):
    if q8:
        for name, w, x in synthetic():
            result = run(exe, q8_packet(w, x))
            if name_of_change == "q8-payload":
                require(
                    result.returncode == 2
                    and not result.stdout
                    and b"!memcmp(out + i, &poison" in result.stderr,
                    "wrong Q8 rejection",
                )
                return name
            expected = reference(w, x)
            require(
                result.returncode == 0
                and not result.stderr
                and len(result.stdout) == len(expected),
                (name, result.stderr[:256]),
            )
            if result.stdout != expected:
                return name
    else:
        for name, w, x in cases():
            data, _, _ = packet(w, x)
            r = run(exe, data)
            if r.returncode != 0:
                require(
                    r.returncode == 1
                    and b"nv_matrix line " in r.stderr
                    and not r.stdout,
                    (name, r.returncode, r.stderr[:256]),
                )
                if name_of_change in ("auto-only", "no-counts"):
                    require(b"paths == 0x3ff" in r.stderr, "wrong path rejection")
                if name_of_change == "rejected-write":
                    require(
                        b"!memcmp(out + i, &poison" in r.stderr, "wrong write rejection"
                    )
                return name
            require(not r.stderr, name)
    return None


def build(folder, name, filename, changes):
    q8 = "nv_q8" in filename
    for path in ("nvfp4_cert.h", "nvfp4.h", NV, Q8, "nv_q8.h", DRIVER):
        source = TEST if path == DRIVER else Path("kernels")
        contents = (source / path).read_text()
        if path == filename:
            for a, b in changes:
                require(contents.count(a) == 1, (name, a))
                contents = contents.replace(a, b)
        (folder / path).write_text(contents)
    exe = folder / name
    src = TEST / "nv_q8.c" if q8 else folder / DRIVER
    subprocess.run(
        [
            "clang",
            "-std=c11",
            "-O3",
            "-fno-fast-math",
            "-ffp-contract=off",
            "-fno-lto",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-march=x86-64-v4",
            "-mavx512vnni",
            "-DNV_NATIVE",
            "-I",
            folder,
            src,
            "-lm",
            "-o",
            exe,
        ],
        check=True,
    )
    return test(exe, q8, name)


def main():
    with tempfile.TemporaryDirectory(dir="build") as td:
        folder = Path(td)
        (folder / "x86_64").mkdir()
        for source in (Q8, NV):
            require(build(folder, "original", source, []) is None, source)
        misses = []
        for name, (filename, *changes) in CHANGES.items():
            witness = build(folder, name, filename, changes)
            print(name, witness, flush=True)
            if not witness:
                misses.append(name)
        require(not misses, ("survived", misses))


if __name__ == "__main__":
    main()
