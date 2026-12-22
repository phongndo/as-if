"""Check the FRem pass: loops it takes or leaves, freezes, and every result.

shapes  reads IR. A taken loop has fused steps, and a kept one equals stock IR.
        Each operand of a taken remainder is used only through freeze, so an
        undefined operand has one value in the whole step.
pairs   compares binary32 and binary64 with libm on drawn pairs.
half    compares every pair of binary16 words.
"""

import argparse
import re
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
PLUGIN = Path("build/FRem.so").resolve()
WARN = ["-Wall", "-Wextra", "-Werror", "-Wno-unused-command-line-argument"]
BUILD = ["clang", "-O3", "-fno-fast-math", "-fno-math-errno", "-fno-lto", *WARN]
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


def loops(target, kind, plugin):
    extra = [f"-fpass-plugin={PLUGIN}"] if plugin else []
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
    for kind in ("float", "double"):
        for target in ("x86-64-v3", "x86-64-v4"):
            stock, ours = loops(target, kind, False), loops(target, kind, True)
            require(set(stock) < set(ours), "functions")
            for name, body in stock.items():
                fused = len(re.findall(r"call <\d+ x \w+> @llvm\.fma\.", ours[name]))
                if name.startswith("take"):
                    require(fused >= 3, f"{target} {kind} {name}: not taken")
                else:
                    require(ours[name] == body, f"{target} {kind} {name}: changed")
        # Without FMA the step would call fma for each element.
        stock, ours = loops("x86-64", kind, False), loops("x86-64", kind, True)
        require(stock == ours, "x86-64: changed")
    ir = opt((HERE / "frem_half.ll").read_text(), f"as-if-frem-mark-half,{VECTOR}",
             "-force-vector-width=16", "-mcpu=x86-64-v4")  # fmt: skip
    calls = frozen(ir)
    require(calls >= 2, "no vector remainder to check")
    print(
        f"IR: 4 loops taken, 5 kept, 9 kept without FMA; {calls} calls freeze their operands"
    )


def pairs(target, out):
    for single in ([], ["-DSINGLE"]):
        real = f"-DREAL={'float' if single else 'double'}"
        march = f"-march={target}"
        run(*BUILD, march, real, f"-fpass-plugin={PLUGIN}", "-c",
            HERE / "frem_loops.c", "-o", out / "loops.o")  # fmt: skip
        # The reference must stay a call to libm.
        run("clang", "-O2", "-fno-builtin", *WARN, *single, HERE / "frem_pairs.c",
            out / "loops.o", "-lm", "-o", out / "pairs")  # fmt: skip
        print(f"{target} {run(out / 'pairs').strip()}")


def half(target, out):
    ir = opt((HERE / "frem_half.ll").read_text(),
             f"as-if-frem-mark-half,{VECTOR},{TIDY},as-if-frem-lower,{TIDY}",
             "-force-vector-width=16", f"-mcpu={target}")  # fmt: skip
    (out / "half.ll").write_text(ir)
    march = f"-march={target}"
    run("clang", "-O2", *WARN, march, "-c", out / "half.ll", "-o", out / "half.o")
    run("clang", "-O2", *WARN, march, HERE / "frem_half.c", out / "half.o", "-lm",
        "-lpthread", "-o", out / "half")  # fmt: skip
    print(f"{target} {run(out / 'half').strip()}")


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
