"""Check the FRem pass: loops it takes or leaves, freezes, and every result.

shapes  reads IR. A taken loop divides vectors, and a kept one equals stock IR.
        Each operand of a taken remainder is used only through freeze, so an
        undefined operand has one value in the whole step.
pairs   compares binary32 and binary64 with libm on drawn pairs, with and
        without errno.
half    compares every pair of binary16 words, for either form of the step.
"""

import argparse
import re
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
PLUGIN = Path("build/FRem.so").resolve()
WARN = ["-Wall", "-Wextra", "-Werror", "-Wno-unused-command-line-argument"]
BUILD = ["clang", "-O3", "-fno-fast-math", "-fno-lto", *WARN]
ERRNO = {"errno": "-fmath-errno", "pure": "-fno-math-errno"}
FLUSH = "-fdenormal-fp-math=preserve-sign"
TIDY = "function(instcombine<no-verify-fixpoint>,simplifycfg)"
VECTOR = "function(loop-vectorize)"


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def run(*args, data=None):
    p = subprocess.run(
        [str(a) for a in args], input=data, capture_output=True, text=True, check=False
    )
    require(
        p.returncode == 0, f"{args[0]} failed\n{p.stdout[-2000:]}{p.stderr[-2000:]}"
    )
    return p.stdout


def functions(ir):
    """Bodies by name, without the numbers of attributes and metadata."""
    found = {}
    for m in re.finditer(
        r"^define [^@]*@(\w[\w.]*)\((.*?)^}", ir, re.MULTILINE | re.DOTALL
    ):
        found[m[1]] = re.sub(r" ?[#!]\d+|, ![\w.]+(?= |$)", "", m[2])
    return found


def loops(target, kind, mode, plugin, *extra):
    extra = [ERRNO[mode], *extra, *([f"-fpass-plugin={PLUGIN}"] if plugin else [])]
    # clang warns that it ignores FENV_ACCESS on some targets.
    ir = run(*BUILD, f"-march={target}", f"-DREAL={kind}", *extra, "-S", "-emit-llvm",
             HERE / "frem_loops.c", "-o", "-")  # fmt: skip
    return functions(ir)


def opt(ir, passes, *extra):
    return run("opt", f"-load-pass-plugin={PLUGIN}", "-S", f"-passes={passes}", *extra,
               data=ir)  # fmt: skip


def frozen(ir):
    """Count the calls in marked vector IR, and check their operands afterwards."""
    calls = []
    for name, body in functions(ir).items():
        for m in re.finditer(r"call [^@]*@asif\.frem\.v\d+f\d+\((.*?)\)", body):
            words = [a.split()[-1] for a in m[1].split(", ")]
            calls.append((name, [w for w in words if w.startswith("%")]))
    after = functions(opt(ir, "as-if-frem-lower"))
    for name, operands in calls:
        for x in operands:
            uses = [
                line.strip()
                for line in after[name].splitlines()
                if re.search(re.escape(x) + r"(?![\w.])", line.split(" = ", 1)[-1])
            ]
            require(uses, f"{name}: {x} has no use")
            bad = [u for u in uses if " = freeze " not in u]
            require(not bad, f"{name}: {x} is used without freeze: {bad[:2]}")
    return len(calls)


def shapes():
    taken = kept = 0
    for kind in ("float", "double"):
        for target in ("x86-64", "x86-64-v3", "x86-64-v4"):
            for mode in ERRNO:
                stock = loops(target, kind, mode, False)
                ours = loops(target, kind, mode, True)
                require(set(stock) < set(ours), "functions")
                for name, body in stock.items():
                    where = f"{target} {kind} {mode} {name}"
                    if name == "errno_read" and mode == "pure":
                        continue  # Either way is right.
                    # LLVM's cost model leaves this one scalar.
                    dear = (target, kind, mode) == ("x86-64", "double", "errno")
                    if (
                        name.startswith("take")
                        and not (name == "take_some" and dear)
                        or (name == "errno_alias" and mode == "pure")
                    ):
                        require("fdiv <" in ours[name], f"{where}: not taken")
                        fused = "@llvm.fma." in ours[name]
                        require(fused == (target != "x86-64"), f"{where}: other step")
                        taken += 1
                    else:
                        require(ours[name] == body, f"{where}: changed")
                        kept += 1
        # The step would flush subnormal remainders that libm keeps.
        stock, ours = (
            loops("x86-64-v3", kind, "pure", p, FLUSH) for p in (False, True)
        )
        require(stock == ours, "changed a loop that flushes subnormals")
    ir = opt((HERE / "frem_half.ll").read_text(), f"as-if-frem-mark-half,{VECTOR}",
             "-force-vector-width=16", "-mcpu=x86-64-v4")  # fmt: skip
    calls = frozen(ir)
    require(calls >= 2, "no vector remainder to check")
    print(f"IR: {taken} loops taken, {kept} kept; {calls} calls freeze their operands")


def pairs(target, out):
    for single in ([], ["-DSINGLE"]):
        for mode, errno in ERRNO.items():
            real = f"-DREAL={'float' if single else 'double'}"
            run(*BUILD, errno, f"-march={target}", real, f"-fpass-plugin={PLUGIN}",
                "-c", HERE / "frem_loops.c", "-o", out / "loops.o")  # fmt: skip
            # The reference must stay a call to libm.
            check = ["-DERRNO"] if mode == "errno" else []
            run("clang", "-O2", "-fno-builtin", *WARN, *single, *check, HERE / "frem_pairs.c",
                out / "loops.o", "-lm", "-o", out / "pairs")  # fmt: skip
            print(f"{target} {mode} {run(out / 'pairs').strip()}")


def half(target, out):
    march = f"-march={target}"
    for lower in ("as-if-frem-lower", "as-if-frem-lower-split"):
        ir = opt((HERE / "frem_half.ll").read_text(),
                 f"as-if-frem-mark-half,{VECTOR},{TIDY},{lower},{TIDY}",
                 "-force-vector-width=16", f"-mcpu={target}")  # fmt: skip
        (out / "half.ll").write_text(ir)
        run("clang", "-O2", *WARN, march, "-c", out / "half.ll", "-o", out / "half.o")
        run("clang", "-O2", *WARN, march, HERE / "frem_half.c", out / "half.o", "-lm",
            "-lpthread", "-o", out / "half")  # fmt: skip
        print(f"{target} {lower} {run(out / 'half').strip()}")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("part", choices=("shapes", "pairs", "half"))
    p.add_argument("target", nargs="?", default="x86-64-v3")
    a = p.parse_args()
    if a.part == "shapes":
        shapes()
        return
    with tempfile.TemporaryDirectory() as out:
        {"pairs": pairs, "half": half}[a.part](a.target, Path(out))


if __name__ == "__main__":
    main()
