"""Check R's dist() with blocks of pairs against R 4.6.2.

kernel   compares every bit of the patched distance.c with R's own on drawn matrices, in several builds.
defects  plants an error in the patched file, one at a time. The kernel test must fail each time, and its build with sanitizers at a signed overflow.
inside   compares checksums of whole results inside R, for the libraries of benchmarks/r_dist/build.sh.
         The library with two columns in the wrong order must fail.

R's sources and build tree come from build.sh. They are licensed under the GPL and stay in build/.
"""

import argparse
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
HARNESS = Path(__file__).with_suffix(".c")
INSIDE = Path(__file__).with_suffix(".R")
SOURCE = "src/library/stats/src/distance.c"
# R's own flags first. Clang is used without OpenMP: then the pragmas are gone, and R has only one loop.
COMMON = ("-fpic", "-g", "-O2", "-ffunction-sections", "-DHAVE_CONFIG_H", "-DNDEBUG")
BUILDS = (
    ("gcc",),
    ("gcc", "-march=x86-64-v3"),
    ("gcc", "-march=x86-64-v4", "-mprefer-vector-width=512"),
    ("gcc", "-fno-openmp", "-fno-tree-vectorize"),
    ("clang",),
    ("clang", "-march=x86-64-v3"),
    # -fno-wrapv, because the compilers of Nix define signed overflow, and then it is not reported
    ("gcc", "-fsanitize=address,undefined", "-fno-wrapv", "-fno-sanitize-recover=undefined"),
)  # fmt: skip
# Name, text and replacement in the patched file
COUNT = "dev >= 0. ? 1. : 0.; dev = dev > 0. ? dev : 0.;\t\\\n\ts[j][i] += dev * dev;"
DEFECTS = (
    ("two columns out of order", "TERM(x0[i], y0) TERM(x1[i], y1)", "TERM(x1[i], y1) TERM(x0[i], y0)"),
    ("the wrong value of row j", "y3 = y[j + 3 * nr]", "y3 = y[j + 2 * nr]"),
    ("the last column lost", "for (; k < nc; k++)", "for (; k + 1 < nc; k++)"),
    ("times nc / n for divided by n / nc", "dist /= (n[j][i] / nc)", "dist *= nc / n[j][i]"),
    ("a NaN in the rows j only", "(na[i0 / BLOCK] || na[j0 / BLOCK])", "na[i0 / BLOCK]"),
    ("a difference of 0 that does not count", COUNT, COUNT.replace(">= 0.", "> 0.", 1)),
    ("a maximum of no column", "(method == MAXIMUM) ? -DBL_MAX : 0.", "0."),
    ("a matrix without columns", "nr < 8 || nc < 1 ||", "nr < 8 ||"),
    ("a lost warning", "return !any;", "return true;"),
    ("the wrong bit", "<< (k % 64)", "<< (k % 63)"),
    ("the diagonal block starts too late", "((j) + 1) / 8 * 8", "((j) + 8) / 8 * 8"),
)  # fmt: skip
OVERFLOW = ("return !any;", "{ static volatile int big = 0x7fffffff; big = big + 1; } return !any;")  # fmt: skip


def build(built, patched, out, compiler, flags, workdir):
    """Link R's file and the patched one, compiled with the same flags, into one test."""
    tree = built / "src"
    flags = [*([] if compiler == "clang" else ["-fopenmp"]), *flags]
    paths = [
        f"-I{tree / Path(SOURCE).parent}",
        f"-I{built / 'R-4.6.2/src/include'}",
        f"-I{tree / 'src/include'}",
    ]
    for name, source, more in (
        ("harness", HARNESS, []),
        ("patched", patched, ["-DR_distance=new_distance", "-DCdist=new_Cdist"]),
    ):
        subprocess.run(
            [
                compiler,
                *COMMON,
                *flags,
                *paths,
                *more,
                "-c",
                source,
                "-o",
                workdir / f"{name}.o",
            ],
            check=True,
        )
    # Cdist needs R itself. It is never called here, so its section is dropped.
    subprocess.run(
        [
            compiler,
            *flags,
            workdir / "harness.o",
            workdir / "patched.o",
            "-Wl,--gc-sections",
            "-lm",
            "-o",
            out,
        ],
        check=True,
    )


def kernel(built, text, cases, builds=BUILDS):
    """Run the harness in each build. Return whether all of them passed."""
    passed = True
    with tempfile.TemporaryDirectory(dir=built) as t:
        t = Path(t)
        (t / "distance.c").write_text(text)
        for compiler, *flags in builds:
            build(built, t / "distance.c", t / "test", compiler, flags, t)
            slow = any("sanitize" in f for f in flags)
            p = subprocess.run(
                [t / "test", str(cases // 10 if slow else cases)],
                capture_output=True,
                text=True,
                check=False,
            )
            print(
                f"  {' '.join([compiler, *flags])}: {(p.stdout + p.stderr).strip()[:600]}"
            )
            passed &= p.returncode == 0
    return passed


def planted(text):
    for name, old, new in DEFECTS:
        if text.count(old) != 1:
            raise ValueError(f"{name}: {text.count(old)} places")
        yield name, text.replace(old, new)


def defects(built, text):
    for name, wrong in planted(text):
        print(name)
        if kernel(built, wrong, 1500, BUILDS[:1]):
            raise ValueError(f"not caught: {name}")
    # A signed overflow changes no result, so only the build with the sanitizers sees it
    if text.count(OVERFLOW[0]) != 1 or kernel(built, text.replace(*OVERFLOW), 1500, BUILDS[-1:]):  # fmt: skip
        raise ValueError("not caught: a signed overflow")
    print(f"{len(DEFECTS)} planted defects and a signed overflow caught")


def results(built, library, workdir):
    """R finds the entry point by the name of the file, so the library is opened as stats.so."""
    workdir.mkdir()
    (workdir / "stats.so").symlink_to(library.resolve())
    home = built / "R-4.6.2"
    return subprocess.run(
        [home / "bin/R", "--no-echo", "--no-restore", "--vanilla", f"--file={INSIDE}", "--args", workdir / "stats.so"],
        capture_output=True, text=True, check=True,
    ).stdout.splitlines()  # fmt: skip


def inside(built):
    with tempfile.TemporaryDirectory(dir=built) as t:
        for target in ("v1", "v3"):
            want = results(
                built, built / f"rdist-{target}-stock.so", Path(t) / f"{target}-stock"
            )
            if "pairs on their own TRUE " not in want:
                raise ValueError("the test of single pairs did not run")
            for alt in ("", "-alt"):
                found = results(
                    built,
                    built / f"rdist-{target}-patch{alt}.so",
                    Path(t) / f"{target}-patch{alt}",
                )
                bad = [a for a, b in zip(want, found, strict=True) if a != b]
                if bad:
                    raise ValueError(
                        f"{target}{alt}: {len(bad)} groups differ, first {bad[0]}"
                    )
            found = results(
                built, built / f"rdist-{target}-defect.so", Path(t) / f"{target}-defect"
            )
            wrong = sum(a != b for a, b in zip(want, found, strict=True))
            if not wrong:
                raise ValueError(f"{target}: the planted error was not caught")
            print(
                f"{target}: {len(want)} groups of results equal, {wrong} differ with a planted error"
            )


def main():
    p = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    p.add_argument("suite", choices=("kernel", "defects", "inside"))
    p.add_argument("--cases", type=int, default=12_000)
    p.add_argument("--built", type=Path, default=Path("build/r-dist"))
    a = p.parse_args()
    built = a.built.resolve()
    text = (built / "patched/distance.c").read_text()
    if a.suite == "kernel":
        if not kernel(built, text, a.cases):
            raise SystemExit("results differ")
    elif a.suite == "defects":
        defects(built, text)
    else:
        inside(built)


if __name__ == "__main__":
    main()
