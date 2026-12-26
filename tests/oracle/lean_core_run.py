"""Compare the Lean model of the math core with the compiled C functions.

Every operation in AsIf/MathCore/C.lean runs alone on ties, equal operands and the edges
of the format. Each unary function then runs on a sample of the hard inputs and their
neighbors, the tracked regression inputs and random words. This is a test of the
translation, not of the functions. NaNs agree by class, because Lean returns one NaN word.

  make oracle-lean-core
"""

import argparse
import os
import random
import re
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
HEADER = ROOT / "kernels/x86_64/math_core_cr.h"
MANIFEST = ROOT / "tests/oracle/functions.inc"
VECTORS = ROOT / "tests/oracle/regression.vectors"
EXE = ROOT / ".lake/build/bin/core-run"


def inputs(sample):
    text = HEADER.read_text()
    words = set()
    for table in re.findall(r"ASIF_HARD\w*\[\d+\]\[2\] = \{(.*?)\};", text, re.DOTALL):
        rows = re.findall(r"\{\s*0x([0-9a-f]{8})u?,\s*0x[0-9a-f]{8}u?\s*\}", table)
        words |= {int(w, 16) for w in rows}
    if len(words) < 1000:
        raise ValueError("the hard tables were not found")
    for row in VECTORS.read_text().splitlines():
        if not row.startswith(("end", "#")):
            words.add(int(row.split()[1], 16))
    for e in range(256):
        words |= {e << 23, (e << 23) | 1, (e << 23) | 0x7FFFFF, (e << 23) | 0x400000}
    near = {(w + d) & 0xFFFFFFFF for w in words for d in (-1, 0, 1)}
    rng = random.Random(0x5EED)
    picked = rng.sample(sorted(near), min(len(near), sample))
    drawn = [rng.getrandbits(32) for _ in range(sample)]
    # Uniform words are mostly huge or tiny, so draw ordinary magnitudes as well.
    usual = [
        rng.getrandbits(1) << 31 | rng.randrange(0x3B000000, 0x43800000)
        for _ in range(sample)
    ]
    return sorted({*picked, *drawn, *usual, 0, 0x80000000, 0x7F800000, 0xFF800000,
                   0x7F800001, 0x7FC00000, 0xFFC12345})  # fmt: skip


def triples():
    """Operands for single operations: ties, equal pairs, neighbors and the format's edges."""
    one = 0x3F800000
    edges = [0, 1, 2, 0x007FFFFF, 0x00800000, 0x00800001, 0x01000000, 0x33000000,
             0x33800000, 0x33800001, 0x34000000, 0x3EFFFFFF, 0x3F000000, 0x3F000001,
             0x3F7FFFFF, one, one + 1, one + 2, 0x3FC00000, 0x40000000, 0x40200000,
             0x40400000, 0x40600000, 0x4AFFFFFF, 0x4B000000, 0x4B000001, 0x4B800000,
             0x4EFFFFFF, 0x4F000000, 0x7F000000, 0x7F7FFFFF, 0x7F800000, 0x7FC00000]  # fmt: skip
    signed = [w | s for w in edges for s in (0, 1 << 31)]
    rng = random.Random(0xF0A)
    out = [(a, b, rng.choice(signed)) for a in signed for b in signed]
    for _ in range(4000):
        a, b = rng.getrandbits(32), rng.randrange(0x3B000000, 0x43800000)
        # The third operand cancels the leading part of the product half of the time.
        near = b + rng.randrange(-3, 4) & 0xFFFFFFFF
        out += [
            (a, near, a),
            (b, near, near ^ 1 << 31),
            (one + (a & 0xFFF), b, b ^ 1 << 31),
        ]
    # Halves decide a tie by the parity of the integer below.
    for _ in range(1000):
        half = struct.unpack("<I", struct.pack("<f", rng.randrange(1 << 22) + 0.5))[0]
        out.append((half | rng.getrandbits(1) << 31, half, one))
    # Conversions of integers with a tie at the 24th bit.
    for shift in range(1, 8):
        for low in (0, 1, 2, 3):
            n = (((1 << 23) + low) * 2 + 1) << (shift - 1)
            out += [(n & 0xFFFFFFFF, n, n), (-n & 0xFFFFFFFF, n, n)]
    return out


# One C expression in a, b, c for each operation that the Lean program names.
OPERATIONS = {
    "fadd": "U(a + b)", "fsub": "U(a - b)", "fmul": "U(a * b)", "fdiv": "U(a / b)",
    "fmaf": "U(fmaf(a, b, c))", "fneg": "U(-a)", "fabsf": "U(fabsf(a))",
    "sqrtf": "U(sqrtf(a))", "rintf": "U(rintf(a))", "floorf": "U(floorf(a))",
    "flt": "a < b", "fle": "a <= b", "feq": "a == b",
    "toInt": "a >= -0x1p31f && a < 0x1p31f ? (uint32_t)(int)a : 0",
    "ofInt": "U((float)(int)i)", "ofUInt": "U((float)i)",
    "clz": "i ? (uint32_t)__builtin_clz(i) : 0",
    "clzll": "(i || j) ? (uint32_t)__builtin_clzll((uint64_t)i << 32 | j) : 0",
}  # fmt: skip


def inventory():
    """Read the unary functions in C declaration order and check membership independently."""
    names = re.findall(
        r"^static inline float as_if_(\w+)_cr\(float \w+\)",
        HEADER.read_text(),
        re.MULTILINE,
    )
    if len(names) != 100 or len(set(names)) != 100:
        raise ValueError("expected 100 distinct unary binary32 functions")
    manifest = sorted(MANIFEST.read_text().splitlines())
    if manifest != sorted(f"FUNCTION({n})" for n in names):
        raise ValueError("functions.inc differs from the unary C functions")
    return names


def check_rows(output, names):
    if output.splitlines() != [*names, *(f"= {op}" for op in OPERATIONS)]:
        raise ValueError("unexpected binary32 functions or operations from core-run")


def compiled(names, words, edges, folder):
    calls = "".join(f"    RUN(as_if_{n}_cr)\n" for n in names)
    calls += "".join(f"    OPERATION({x})\n" for x in OPERATIONS.values())
    source = folder / "core.c"
    source.write_text(f"""#include <stdio.h>
#include <stdlib.h>
#include "kernels/x86_64/math_core_cr.h"
#define U asif_mc_f2u
#define F asif_mc_u2f
#define RUN(f) for (size_t k = 0; k < n; k++) y[k] = U(f(F(x[k]))); \\
    if (fwrite(y, 4, n, stdout) != n) return 1;
#define OPERATION(e) for (size_t k = 0; k < m; k++) {{ \\
        uint32_t i = t[3*k], j = t[3*k+1]; float a = F(i), b = F(j), c = F(t[3*k+2]); \\
        (void)i; (void)j; (void)a; (void)b; (void)c; z[k] = (e); }} \\
    if (fwrite(z, 4, m, stdout) != m) return 1;
int main(void) {{
    size_t n = {len(words)}, m = {len(edges)};
    // The two passes use n = 0 or m = 0. malloc(0) can return NULL.
    uint32_t *x = malloc(4 * (n + 1)), *y = malloc(4 * (n + 1));
    uint32_t *t = malloc(12 * (m + 1)), *z = malloc(4 * (m + 1));
    if (!x || !y || !t || !z || fread(x, 4, n, stdin) != n || fread(t, 12, m, stdin) != m)
        return 1;
{calls}    return 0;
}}
""")
    exe = folder / "core"
    subprocess.run(
        ["clang", "-std=c11", "-O2", "-ffp-contract=off", "-fno-fast-math", "-I", ROOT,
         source, "-lm", "-o", exe], check=True, stderr=subprocess.DEVNULL,
    )  # fmt: skip
    data = encode(words) + encode(w for t in edges for w in t)
    return subprocess.run([exe], input=data, capture_output=True, check=True).stdout


def encode(words):
    words = list(words)
    return struct.pack(f"<{len(words)}I", *words)


def nan(w):
    return w & 0x7FFFFFFF > 0x7F800000


# These return integers, which must agree even where the word would be a NaN.
INTEGERS = {"flt", "fle", "feq", "toInt", "clz", "clzll"}


def compare(words, edges):
    """Run both programs. Return the names that ran and stop if a result differs."""
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        (tmp / "words").write_bytes(encode(words))
        (tmp / "triples").write_bytes(encode(w for t in edges for w in t))
        lean = subprocess.run(
            [EXE, tmp / "words", tmp / "triples", tmp / "out"],
            check=True, capture_output=True, text=True,
        )  # fmt: skip
        names = inventory()
        check_rows(lean.stdout, names)
        operations = list(OPERATIONS)
        got = (tmp / "out").read_bytes()
        want = compiled(names, words, edges, tmp)
    size = 4 * (len(names) * len(words) + len(operations) * len(edges))
    if not len(got) == len(want) == size:
        sys.exit(f"incomplete run: {len(got)} and {len(want)} of {size} bytes")
    bad = at = 0
    for name in names + operations:
        keys = words if name in names else edges
        end = at + 4 * len(keys)
        a, b = (struct.unpack(f"<{len(keys)}I", data[at:end]) for data in (got, want))
        at = end
        wrong = [
            (x, p, q)
            for x, p, q in zip(keys, a, b, strict=True)
            if p != q and (name in INTEGERS or not (nan(p) and nan(q)))
        ]
        if wrong:
            x, p, q = wrong[0]
            x = " ".join(f"{w:08x}" for w in (x if isinstance(x, tuple) else (x,)))
            print(f"{name}: {len(wrong)} differ, at {x} Lean={p:08x} C={q:08x}")
            bad += len(wrong)
    if bad:
        sys.exit(f"{bad} results differ")
    return names, operations


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--sample", type=int, default=150)
    args = parser.parse_args()
    words, edges = inputs(args.sample), triples()
    os.environ.setdefault("LEAN_NUM_THREADS", str(max(1, (os.cpu_count() or 2) // 2)))
    # The operations take a second. Stop there if one is wrong.
    _, operations = compare([], edges)
    print(
        f"{len(operations)} operations agree with C on {len(edges)} operands",
        flush=True,
    )
    names, _ = compare(words, [])
    print(f"{len(names)} functions agree with C on {len(words)} words each")


if __name__ == "__main__":
    main()
