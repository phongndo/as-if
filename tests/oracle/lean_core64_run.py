"""Compare the Lean model of kernels/math64 with the compiled C functions.

Every operation in AsIf/Math64/C.lean and every public function run on triples of words: ties,
equal operands, neighbors, the edges of both formats and random words. This is a test of the
translation, not of the functions. NaNs agree by class, because Lean returns one NaN word.

  make oracle-lean-core64
"""

import argparse
import random
import re
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
EXE = ROOT / ".lake/build/bin/core64-run"
TABLE = ROOT / "AsIf/Math64/Source/Table.lean"
HEADERS = ROOT / "kernels/math64"
M64 = (1 << 64) - 1

# One C expression in a, b, c (double), i, j (their words) and f (float) for each operation.
OPERATIONS = {
    "dadd": "U(a + b)", "dsub": "U(a - b)", "dmul": "U(a * b)", "ddiv": "U(a / b)",
    "dfma": "U(fma(a, b, c))", "dneg": "U(-a)", "dabs": "U(fabs(a))", "dsqrt": "U(sqrt(a))",
    "dlt": "a < b", "dle": "a <= b", "deq": "a == b", "drint": "U(rint(a))",
    "dfloor": "U(floor(a))", "dtrunc": "U(trunc(a))",
    "d2i32": "a > -2147483649.0 && a < 0x1p31 ? (uint32_t)(int32_t)a : 0",
    "d2i64": "a >= -0x1p63 && a < 0x1p63 ? (uint64_t)(int64_t)a : 0",
    "i32d": "U((double)(int)(uint32_t)i)", "u32d": "U((double)(uint32_t)i)",
    "i64d": "U((double)(int64_t)i)", "u64d": "U((double)i)",
    "f2d": "U((double)f)", "d2f": "asif_m64_f2u((float)a)",
    "clzll": "i ? (uint64_t)__builtin_clzll(i) : 0", "ctzll": "i ? (uint64_t)__builtin_ctzll(i) : 0",
    "udiv": "j ? i / j : 0", "urem": "j ? i % j : 0",
    "mulhi": "(uint64_t)((unsigned __int128)i * j >> 64)",
}  # fmt: skip
FLOATS = {"dadd", "dsub", "dmul", "ddiv", "dfma", "dneg", "dabs", "dsqrt", "drint", "dfloor",
          "dtrunc", "f2d"}  # fmt: skip


def bits(x):
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def bits32(x):
    return struct.unpack("<I", struct.pack("<f", x))[0]


def midpoint(w):
    """Binary64 word exactly halfway between consecutive nonnegative finite floats."""
    if not 0 <= w < 0x7F7FFFFF:
        raise ValueError("expected a finite binary32 word with a finite successor")
    x, y = struct.unpack("<2f", struct.pack("<2I", w, w + 1))
    return bits((x + y) / 2)


def triples(sample):
    one, top = bits(1.0), 1 << 63
    edges = [0, 1, 2, (1 << 52) - 1, 1 << 52, (1 << 52) + 1, 2 << 52, bits(2.0**-1022 * 1.5),
             bits(2.0**-54), bits(2.0**-53), bits(2.0**-53) + 1, bits(2.0**-52), bits(0.5),
             bits(0.5) - 1, one - 1, one, one + 1, bits(1.5), bits(2.0), bits(2.5), bits(3.0),
             bits(2.0**31), bits(2.0**52), bits(2.0**52) + 1, bits(2.0**53) + 1,
             bits(2.0**63) - 1, bits(2.0**1023), 0x7FEFFFFFFFFFFFFF, 0x7FF0000000000000,
             0x7FF8000000000000]  # fmt: skip
    small = [0, 1, 0x7FFFFF, 0x800000, 0x3F7FFFFF, 0x3F800000, 0x3F800001, 0x40490FDB,
             0x7F7FFFFF, 0x7F800000, 0x7FC00000]  # fmt: skip
    signed = [w | s for w in edges for s in (0, top)]
    rng = random.Random(0xF064)
    out = [(a, b, rng.choice(signed)) for a in signed for b in signed]
    floats = [w | s for w in small for s in (0, 1 << 31)]
    out += [(a, b, rng.choice(floats)) for a in floats for b in floats]
    # Include both sides of each signed conversion boundary, including the
    # strip of values below INT32_MIN which still truncate to INT32_MIN.
    for x in (-2147483649.0, -2147483648.5, -(2.0**31), 2.0**31, -(2.0**63), 2.0**63):
        out.extend((bits(x) + delta, one, 0) for delta in (-1, 0, 1))
    # Exact ties, both parities and signs, flanked by the neighboring doubles.
    for w in (0, 1, 0x7FFFFF, 0x800000, 0x3F7FFFFF, 0x3F800000, 0x3F800001, 0x7F7FFFFE):
        for sign in (0, top):
            mid = sign | midpoint(w)
            out.extend((mid + delta, one, 0) for delta in (-1, 0, 1))
    for _ in range(sample):
        a, b = (
            rng.getrandbits(64),
            bits(rng.uniform(-1, 1) * 2.0 ** rng.randrange(-40, 40)),
        )
        near = b + rng.randrange(-3, 4) & M64
        mid = midpoint(rng.randrange(0x7F7FFFFF))
        out += [
            (a, near, a), (b, near, near ^ top), (one + (a & 0xFFFFFFF), b, b ^ top),
            (mid + rng.randrange(-1, 2), b, near),
            (rng.getrandbits(32), rng.getrandbits(32), rng.getrandbits(32)),
            (bits32(rng.uniform(-100, 100)), bits32(rng.uniform(-9, 9)), bits32(rng.uniform(-9, 9))),
            (bits(rng.randrange(1 << 40) + 0.5), near, a),
        ]  # fmt: skip
    return out


def nan(w, kind):
    if kind == "f":
        return w & 0x7FFFFFFF > 0x7F800000
    return kind == "d" and w & M64 >> 1 > 0x7FF << 52


def inventory():
    """Check the generated table against the public C names and signatures."""
    rows = []
    for header in sorted(HEADERS.glob("*.h")):
        for result, name, args in re.findall(
            r"^static inline (double|float) (as_if_\w+_cr)\(([^)]*)\)",
            header.read_text(),
            re.MULTILINE,
        ):
            params = [arg.strip() for arg in args.split(",")]
            if not 1 <= len(params) <= 3 or any(
                not re.fullmatch(r"(double|float)\s+\w+", p) for p in params
            ):
                raise ValueError(f"unsupported arguments of {name}: {args}")
            rows.append((name, "".join(p[0] for p in params) + result[0]))
    if len(rows) != 38 or len({name for name, _ in rows}) != 38:
        raise ValueError("expected 38 distinct public functions in kernels/math64")
    table = re.findall(r'^  \("(\w+)", "([fd]+)",', TABLE.read_text(), re.MULTILINE)
    if table != rows:
        raise ValueError("the Lean table differs from the C function signatures")
    return rows


def check_rows(output, functions):
    """Check the whole stream before using its binary results."""
    expected = [f"= {op}" for op in OPERATIONS] + [
        f"{name} {shape}" for name, shape in functions
    ]
    if output.splitlines() != expected:
        raise ValueError("unexpected operations or function signatures from core64-run")
    operations = [
        (name, "d" if name in FLOATS else "f" if name == "d2f" else "i")
        for name in OPERATIONS
    ]
    return operations + functions


def compiled(rows, data, folder):
    calls = ""
    for name, shape in rows:
        if name in OPERATIONS:
            calls += f"    RUN({OPERATIONS[name]})\n"
        else:
            args = ", ".join(
                f"{'F' if t == 'f' else 'D'}(t[3*k+{i}])"
                for i, t in enumerate(shape[:-1])
            )
            out = "asif_m64_f2u" if shape[-1] == "f" else "U"
            calls += f"    RUN({out}({name}({args})))\n"
    include = "".join(
        f'#include "{p.relative_to(ROOT)}"\n' for p in sorted(HEADERS.glob("*.h"))
    )
    source = folder / "core.c"
    source.write_text(f"""#include <stdio.h>
{include}
#define U asif_m64_d2u
#define D asif_m64_u2d
#define F(w) asif_m64_u2f((uint32_t)(w))
#define RUN(e) for (size_t k = 0; k < n; k++) {{ \\
        uint64_t i = t[3*k], j = t[3*k+1]; double a = D(i), b = D(j), c = D(t[3*k+2]); \\
        float f = F(i); (void)j; (void)a; (void)b; (void)c; (void)f; y[k] = (e); }} \\
    if (fwrite(y, 8, n, stdout) != n) return 1;
int main(void) {{
    size_t n = {len(data) // 24};
    uint64_t *t = malloc(24 * n), *y = malloc(8 * n);
    if (!t || !y || fread(t, 24, n, stdin) != n) return 1;
{calls}    return 0;
}}
""")
    exe = folder / "core"
    # Keep explicit fma calls fused via libm on CPUs without an FMA instruction.
    subprocess.run(
        ["clang", "-std=c11", "-O2", "-ffp-contract=off", "-fno-fast-math", "-I", ROOT,
         source, "-lm", "-o", exe], check=True,
    )  # fmt: skip
    return subprocess.run([exe], input=data, capture_output=True, check=True).stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--sample", type=int, default=60)
    parser.add_argument("names", nargs="*", help="functions to run instead of all")
    args = parser.parse_args()
    functions = inventory()
    want = [row for row in functions if not args.names or row[0] in args.names]
    if args.names and len(want) != len(args.names):
        parser.error("unknown or repeated function name")
    words = triples(args.sample)
    data = b"".join(struct.pack("<3Q", *t) for t in words)
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        (tmp / "words").write_bytes(data)
        lean = subprocess.run(
            [EXE, tmp / "words", tmp / "out", *args.names],
            capture_output=True,
            text=True,
            check=False,
        )
        if lean.returncode:
            sys.exit(lean.stderr)
        rows = check_rows(lean.stdout, want)
        got, ref = (tmp / "out").read_bytes(), compiled(rows, data, tmp)
    size = 8 * len(words)
    if not len(got) == len(ref) == size * len(rows):
        sys.exit("incomplete run")
    bad = 0
    for k, (name, shape) in enumerate(rows):
        a, b = (
            struct.unpack(f"<{len(words)}Q", d[k * size : (k + 1) * size])
            for d in (got, ref)
        )
        kind = shape[-1]
        wrong = [
            (t, p, q) for t, p, q in zip(words, a, b, strict=True)
            if p != q and not (nan(p, kind) and nan(q, kind))
        ]  # fmt: skip
        if wrong:
            t, p, q = wrong[0]
            print(
                f"{name}: {len(wrong)} differ, at {' '.join(f'{w:016x}' for w in t)} Lean={p:x} C={q:x}"
            )
            bad += len(wrong)
    if bad:
        sys.exit(f"{bad} results differ")
    print(
        f"{len(OPERATIONS)} operations and {len(want)} functions agree on {len(words)} triples"
    )


if __name__ == "__main__":
    main()
