"""Show that the pinned LLVM turns -fma(a, b, c) into FNMADD on AArch64, which changes a zero's sign.

This is an upstream defect, so the check passes while LLVM has it, and fails when the instructions
change. After an LLVM update, a failure can mean that it is fixed: then review
docs/upstream/llvm-aarch64-fnmadd.md. An AArch64 host also runs the code.
"""

import platform
import re
import subprocess
from pathlib import Path

HERE = Path(__file__).parent
SOURCE = HERE / "aarch64_fnmadd.ll"
OPS = re.compile(
    r"^\s+(v?f\w*m\w*\.?\w*|fneg\S*|vxorps|vxorpd|neg\.\w+|fma\S*)\s", re.MULTILINE
)
FUSED = ["fnmadd"]
# Options, and the instructions of `plain`, `plain32` and `nsz`. The last three targets are right.
CASES = (
    (["-mtriple=aarch64", "-O0"], [FUSED] * 3),
    (["-mtriple=aarch64", "-O2"], [FUSED] * 3),
    (["-mtriple=aarch64", "-O2", "-global-isel=1"], [FUSED] * 3),
    (
        ["-mtriple=riscv64", "-mattr=+d", "-O2"],
        [["fmadd.d", "fneg.d"], ["fmadd.s", "fneg.s"], ["fnmadd.d"]],
    ),
    (
        ["-mtriple=x86_64", "-mattr=+fma", "-O2"],
        [["vfmadd213sd", "vxorpd"], ["vfmadd213ss", "vxorps"], ["vfnmsub213sd"]],
    ),
)


def sh(*args):
    return subprocess.run(args, check=True, capture_output=True, text=True).stdout


def main():
    sh("opt", "-passes=verify", "-disable-output", str(SOURCE))
    for options, wanted in CASES:
        text = sh("llc", *options, str(SOURCE), "-o", "-")
        for name, ops in zip(("plain", "plain32", "nsz"), wanted, strict=True):
            body = text.split(f"\n{name}:")[1].split(".Lfunc_end")[0]
            found = OPS.findall(body)
            if found != ops:
                raise SystemExit(f"{options} {name}: expected {ops}, got {found}")
        print(" ".join(options), wanted)
    if platform.machine() not in ("arm64", "aarch64"):
        print("instructions only, this CPU is not AArch64")
        return
    out = Path("build/aarch64-fnmadd")
    for level in ("-O0", "-O2"):
        sh("clang", level, str(SOURCE), str(HERE / "aarch64_fnmadd.c"), "-Wno-override-module",
           "-o", str(out))  # fmt: skip
        got = sh(str(out.resolve())).split()
        if got != ["0" * 16, "0" * 8]:
            raise SystemExit(f"{level}: expected +0 twice, got {got}")
        print(level, "-(1*1 - 1) =", *got)


if __name__ == "__main__":
    main()
