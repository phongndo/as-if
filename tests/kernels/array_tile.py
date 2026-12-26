"""Check DuckDB's array functions with rows summed side by side against the stock kernels.

kernel   compares array_tile.hpp with DuckDB's scalar kernels on drawn rows, in five builds.
defects  plants an error in the header, one at a time. The kernel test must fail each time.
duck     compares every row of the libraries of benchmarks/duckdb/build-array.sh.
         A library whose results skip the null rows wrongly must fail.

Results are compared as words, so the sign and payload of a NaN count, except in GCC's builds.
"""

import argparse
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import TYPE_CHECKING

ROOT = Path(__file__).resolve().parents[2]
DUCKDB = ROOT / "benchmarks/duckdb"
sys.path[:0] = [str(ROOT / "benchmarks"), str(DUCKDB)]
HARNESS = Path(__file__).with_suffix(".cpp")
HEADER = DUCKDB / "array_tile.hpp"
BUILDS = (
    ("clang++", "-march=x86-64"),
    ("clang++", "-march=x86-64-v3"),
    ("clang++", "-march=znver5"),
    # GCC orders the operands of an addition differently in two copies of one C++ function, so a
    # NaN may have another sign. It also fuses the products of its scalar loops only in part.
    ("g++", "-march=x86-64"),
    ("g++", "-march=x86-64-v3", "-ffp-contract=off"),
)
# Name, text and replacement in the header
DEFECTS = (
    ("columns out of order", "Step(sum, xs[c], ys[c])", "Step(sum, xs[c ^ 1], ys[c ^ 1])"),
    ("a swapped lane", "v[0] = __builtin_shufflevector(a, b, 0, 2)", "v[0] = __builtin_shufflevector(a, b, 2, 0)"),
    ("the other half", "a, b, 0, 1, 2, 3, 8, 9, 10, 11", "a, b, 0, 1, 2, 3, 12, 13, 14, 15"),
    ("one tail element lost", "for (; i < size; i++)", "for (; i + 1 < size; i++)"),
    ("the wrong fixed row", "const TYPE norm = FIXED && TERMS::SUMS == 2 ? InnerProductOp::Operation(y[0], y[0], size)",
     "const TYPE norm = FIXED && TERMS::SUMS == 2 ? InnerProductOp::Operation(x[0], x[0], size)"),
    ("results without their targets", "result[targets[row + r]] = ", "result[row + r] = "),
    ("NaN rows not repeated", "row >= tiled || value != value", "row >= tiled"),
    ("a lost block", "row >= tiled", "row > tiled"),
    ("squares share a total", "memcpy(total[square], sum, sizeof(sum))", "memcpy(total[0], sum, sizeof(sum))"),
)  # fmt: skip
VALUES = """CASE WHEN random() < 0.0005 THEN 'inf' WHEN random() < 0.0005 THEN 'nan'
  WHEN random() < 0.0005 THEN '-nan' WHEN random() < 0.01 THEN 0
  ELSE (random() - 0.4) * exp(10 * random() - 5) END"""
FUNCTIONS = (
    "array_distance",
    "array_inner_product",
    "array_negative_inner_product",
    "array_cosine_similarity",
    "array_cosine_distance",
)
WIDTHS = (1, 2, 3, 4, 5, 8, 15, 16, 17, 31, 33, 64, 100, 576)


def includes(src):
    paths = (
        "src/include",
        "extension/core_functions/include",
        "third_party/fmt/include",
    )
    return [f"-I{Path(src) / p}" for p in paths]


def kernel(src, header, trials, builds=BUILDS):
    """Run the harness in each build. Return whether all of them passed."""
    passed = True
    with tempfile.TemporaryDirectory(dir=ROOT / "build") as t:
        Path(t, "array_tile.hpp").write_text(header)
        for compiler, *flags in builds:
            subprocess.run(
                [compiler, "-std=c++11", "-O3", "-DNDEBUG", *flags, "-Wall", "-Wextra",
                 "-Wno-unused-function", "-Wno-unused-parameter", f"-I{t}", *includes(src), HARNESS, "-o", f"{t}/test"],
                check=True,
            )  # fmt: skip
            p = subprocess.run(
                [f"{t}/test", str(trials), *["any-nan"] * (compiler == "g++")],
                capture_output=True,
                text=True,
                check=False,
            )
            print(f"  {compiler} {' '.join(flags)}: {p.stdout.strip()}")
            passed &= p.returncode == 0
    return passed


def defects(src):
    text = HEADER.read_text()
    for name, old, new in DEFECTS:
        if text.count(old) != 1:
            raise ValueError(f"{name}: {text.count(old)} places")
        print(name)
        # The AVX build has other transposes than the SSE2 build.
        if kernel(src, text.replace(old, new), 2000, BUILDS[:2]):
            raise ValueError(f"not caught: {name}")
    print(f"{len(DEFECTS)} planted defects caught")


def statements(width, kind):
    """A table with null rows at the front, in the middle and behind, and its queries."""
    cast = f"{kind}[{width}]"
    row = f"[{', '.join([VALUES] * width)}]::{cast}"
    rows = 6000 if width < 200 else 2100
    # CASE does not take arrays.
    parts = (
        f"SELECT i, {a} a, {b} b FROM range({rows}) t(i) WHERE i % 19 {where}"
        for a, b, where in (
            (row, row, "NOT IN (0, 3, 8)"),
            (f"NULL::{cast}", row, "IN (0, 3)"),
            (row, f"NULL::{cast}", "= 8"),
        )
    )
    yield f"CREATE OR REPLACE TABLE s AS SELECT * FROM ({' UNION ALL '.join(parts)}) ORDER BY i"
    yield "SET VARIABLE x = (SELECT a FROM s WHERE i = 1)"
    x = f"getvariable('x')::{cast}"
    for f in FUNCTIONS:
        for left, right in (
            ("a", "b"),
            ("a", x),
            (x, "b"),
            (x, x),
            (f"NULL::{cast}", "b"),
        ):
            for where in ("", "WHERE i % 3 = 0", "WHERE i < 21"):
                yield f"SELECT {f}({left}, {right}) FROM s {where}"


def answers(path, widths):
    if TYPE_CHECKING:
        from benchmarks.frem import Duck
    else:
        from frem import Duck

    db = Duck(path)
    db.columns("SELECT setseed(0.25)")
    found = []
    for width in widths:
        for kind in ("FLOAT", "DOUBLE"):
            for sql in statements(width, kind):
                out = db.columns(sql)
                if sql.startswith("SELECT"):
                    found.append((sql, out[0]))
    db.close()
    return found


def duck(src, built, trees):
    import array_arms

    for target in ("v1", "v3"):
        out = built / target
        want = answers(out / f"duck-{target}-stock.so", WIDTHS)
        for alt in ("", "-alt"):
            found = answers(out / f"duck-{target}-tile{alt}.so", WIDTHS)
            bad = [a[0] for a, b in zip(want, found, strict=True) if a != b]
            if bad:
                raise ValueError(
                    f"{target}{alt}: {len(bad)} queries differ, first {bad[0]}"
                )
        print(
            f"{target}: {len(want)} queries, {sum(len(w[1]) for w in want):,} bytes equal"
        )
    # The call site is not part of the header, so plant one defect there.
    src, tree = Path(src), trees / "v1/tree"
    with tempfile.TemporaryDirectory(dir=built) as t:
        files = array_arms.patched(src, Path(t) / "src", "array_tile.patch")
        cpp = files / array_arms.CPP
        old = "targets[rows++] = UnsafeNumericCast<sel_t>(i);"
        text = cpp.read_text()
        if text.count(old) != 1:
            raise ValueError("call site")
        cpp.write_text(
            text.replace(
                old, "targets[rows] = UnsafeNumericCast<sel_t>(rows);\n\t\t\trows++;"
            )
        )
        array_arms.compile_unit(src, tree, files, "clang++", [], Path(t) / "unit.o")
        array_arms.link(tree, Path(t) / "unit.o", Path(t) / "defect.so")
        if answers(Path(t) / "defect.so", (17,)) == answers(
            built / "v1/duck-v1-stock.so", (17,)
        ):
            raise ValueError("not caught: rows shifted by nulls")
    print("defect at the call site caught")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("suite", choices=("kernel", "defects", "duck"))
    p.add_argument("src", help="DuckDB 1.5.5 sources")
    p.add_argument("--trials", type=int, default=100_000)
    p.add_argument("--built", type=Path, default=Path("build/duckdb-array"))
    p.add_argument("--trees", type=Path, default=Path("build/duckdb"))
    a = p.parse_args()
    if a.suite == "kernel":
        if not kernel(a.src, HEADER.read_text(), a.trials):
            raise SystemExit("results differ")
    elif a.suite == "defects":
        defects(a.src)
    else:
        duck(a.src, a.built, a.trees)


if __name__ == "__main__":
    main()
