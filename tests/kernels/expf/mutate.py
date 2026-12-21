"""Fault-inject the actual AVX2 translation unit and run the unmodified panel."""

import struct
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

import panel

FAULTS = (
    (
        "expf_fma.h",
        "fms(x, inv, k - offset)",
        "x * inv - (k - offset)",
        "host control input=4202422f method=0",
    ),
    (
        "expf_round.inc",
        "0x1.62e42fefa3ae1p-4",
        "0x1.62e42fefa39efp-4",
        "MPFR input=4039cb53 method=5 4191d5c9 != 4191d5c8",
    ),
    (
        "expf_x86.h",
        "_mm_add_ps(x, x)",
        "x",
        "MPFR input=ff800003 method=0 ff800003 != ffc00003",
    ),
)


def main():
    words, table = panel.cases()
    raw = struct.pack(f"<{len(words)}I", *words)
    here = Path(__file__).parent
    for name, old, new, reason in FAULTS:
        with TemporaryDirectory(dir="build") as tmp:
            root = Path(tmp)
            for path in Path("kernels/x86_64").glob("expf_*"):
                (root / path.name).write_bytes(path.read_bytes())
            p = root / name
            text = p.read_text()
            if text.count(old) != 1:
                raise ValueError("mutation lost")
            p.write_text(text.replace(old, new))
            exe = root / "probe"
            subprocess.run(
                [
                    "clang",
                    "-std=c11",
                    "-O3",
                    "-ffp-contract=off",
                    "-fno-fast-math",
                    "-fno-lto",
                    "-march=x86-64-v3",
                    "-DWIDTH=4",
                    "-I",
                    tmp,
                    here / "methods.c",
                    here / "panel.c",
                    "build/expf-v4-clang.o",
                    "-lm",
                    "-o",
                    exe,
                ],
                check=True,
            )
            candidate = subprocess.check_output([exe], input=raw)
            try:
                panel.validate(words, table, candidate)
            except ValueError as e:
                if not str(e).startswith(reason):
                    raise
                print(name, e)
            else:
                raise ValueError(f"accepted mutant {name}")
    print(
        "Exponential panel rejected split residual, coefficient change and signaling NaN"
    )


if __name__ == "__main__":
    main()
