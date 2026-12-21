"""Reproduce skipped work in the first NVFP4 preflight using the actual C ABI.

Build only disposable libraries and use an unmeasured synthetic fixture.
Use --expect-gap at the revision containing the reproducer. No timing data.
"""

import argparse
import os
import struct
import subprocess
import tempfile
from pathlib import Path
from unittest.mock import patch

import nv_q8 as q
from nv_q8 import require

OPTIONS = [
    "-std=c11",
    "-Wall",
    "-Wextra",
    "-Werror",
    "-O3",
    "-fno-fast-math",
    "-ffp-contract=off",
    "-fno-lto",
    "-Ikernels",
    "-Ibenchmarks",
    "-march=znver5",
    "-fPIC",
]
REMOVE = {
    "pack": "pack_matrix(w, tile, blocks);",
    "raw": "w += length;",
    "tile": "tile += length;",
}


def library(root, problem):
    source = Path("benchmarks/nv_q8.c").read_text()
    if problem:
        text = REMOVE[problem]
        require(source.count(text) == 1, "mutation target")
        source = source.replace(text, "(void)length;")
    (root / "test.c").write_text(source)
    objects = []
    for arm in q.ARMS:
        obj = root / (arm + ".o")
        objects.append(obj)
        subprocess.run(
            [
                "clang",
                *OPTIONS,
                "-DARM=" + arm,
                "-D" + arm.upper(),
                "-c",
                root / "test.c",
                "-o",
                obj,
            ],
            check=True,
        )
    path = root / ((problem or "ok") + ".so")
    subprocess.run(
        [
            "clang",
            "-shared",
            "-Wl,-z,defs",
            "build/nvq-timer.o",
            *objects,
            "-lm",
            "-o",
            path,
        ],
        check=True,
    )
    return q.load(path)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--expect-gap", action="store_true")
    a = p.parse_args()
    require(os.getenv("OMP_NUM_THREADS") == "1", "one thread")
    backend = q.runtime()
    # Exactly one row returns 127. Shifting the rows can identify
    # every copy, whereas identical matrices cannot.
    w = bytes([56, 0, 0, 0, 2]) + bytes(q.ROWS * 36 - 5)
    x = bytes([0, 60, 127]) + bytes(65)
    out = struct.pack("<f", 127.0) + bytes((q.ROWS - 1) * 4)
    tests = list(q.schedule())[:5]
    with (
        tempfile.TemporaryDirectory(dir="build") as td,
        patch.object(q, "schedule", lambda: iter(tests)),
    ):
        for problem in (None, *REMOVE):
            lib = library(Path(td), problem)
            try:
                q.invoke(lib, "probe", backend, {(11, "up"): (w, x, [out, out])})
            except ValueError as e:
                require(
                    problem and not a.expect_gap and e.args[0][0] == "omitted work",
                    (problem, "unexpected rejection", e.args),
                )
                print("rejected", problem, e)
            else:
                require(not problem or a.expect_gap, ("survived", problem))
                print("passed", problem or "control")


if __name__ == "__main__":
    main()
