"""Compare the complete ordered square loop and its block guards with exact integers."""

import argparse
import hashlib
import random
import struct
import subprocess
import tempfile
from array import array
from pathlib import Path

N = 1 << 23
SIGN = 1 << 31
INF = 255 * N
QNAN = INF + N // 2
NONE = 0xFFFFFFFF


def units(w):
    """Magnitude in units of the smallest positive subnormal."""
    e, m = divmod(w & (SIGN - 1), N)
    return (m + (N if e else 0)) << max(0, e - 1)


def nearest(z):
    """Round z * 2^-298 once, retaining a negative underflow sign."""
    magnitude = abs(z)
    k = max(149, magnitude.bit_length() - 24)
    q, r = divmod(magnitude, 1 << k)
    if r > 1 << (k - 1) or (r == 1 << (k - 1) and q & 1):
        q += 1
    return (SIGN if z < 0 else 0) | min(INF, q + (k - 149) * N)


def step(a, w):
    x, y = w & (SIGN - 1), a & (SIGN - 1)
    if x > INF or y > INF or (x == INF and a == (SIGN | INF)):
        return QNAN
    if x == INF:
        return INF
    if y == INF:
        return a
    seed = units(y) << 149
    return nearest(units(x) ** 2 + (-seed if a & SIGN else seed))


def oracle(a, row):
    return prefix(a, row)[-1]


def prefix(a, row):
    words = [a]
    for x in row:
        words.append(step(words[-1], x))
    return words


def block(a, row, result):
    if len(row) not in (16, 64, 128) or a >= INF:
        return NONE
    # Each step is nondecreasing, so the final exponent decides containment.
    if result // N != a // N:
        return INF
    if len(row) == 128:
        # This width also rejects ties. Detect them from the exact product
        # and the exponent spacing, independently of the two FMA probes.
        step_size = 1 << (149 + max(0, a // N - 1))
        if any(units(w) ** 2 % step_size == step_size // 2 for w in row):
            return INF
    return result


def visits(row, words):
    # The serial prefixes already decide every speculative endpoint.
    if len(row) < 160:
        return
    i = 32
    while len(row) - i >= 16 and words[i] < INF:
        e = words[i] // N
        for width in (128, 64, 16):
            mode = 0 if e and e % 2 == 0 else 1 if width == 128 else 2
            while len(row) - i >= width:
                end = i + width
                q = block(words[i], row[i:end], words[end])
                yield f"{i}/{width}/{mode}/{words[i]:08x}/{q:08x}"
                if q == INF:
                    break
                i = end
        i += 16


def cases():
    one = 127 * N
    # At +1 the exact increment exceeds an even midpoint by 2^-48.
    # Rounding the product first erases this difference.
    for n in (16, 64, 128):
        row = [0x3F000001] + [0] * (n - 1)
        yield one, row
        yield one, [0] * 32 + row + [0] * (128 - n)
        # Two overflows and two minimal normal squares. Removing the
        # per-lane cap makes their four probe words sum to exactly 2^32.
        wrap = [INF - 1] * 2 + [64 * N] * 2 + [0] * (n - 4)
        yield 0, wrap
        yield 0, [0] * 32 + wrap + [0] * (128 - n)
    yield one + N - 1, [0] * 32 + [115 * N + N // 2] + [0] * 255
    special = (
        0,
        SIGN,
        1,
        SIGN + 1,
        N - 1,
        N,
        one,
        one + 1,
        SIGN | one,
        INF - 1,
        INF,
        INF | SIGN,
        INF + 1,
        QNAN + 3,
        NONE,
    )
    for a in special:
        for n in (0, 1, 16, 64, 128, 160, 191, 192, 257):
            yield a, [SIGN] * n
        for x in special:
            yield a, [x]
            yield a, [0] * 32 + [x] + [0] * 127
    for x in special:
        for i in (0, 7, 8, 15, 16, 31, 32, 47, 63, 64, 95, 127):
            row = [0] * i + [x] + [0] * (127 - i)
            for a in (0, one + 1, one + N, INF - N):
                yield a, row
                yield a, [0] * 32 + row
    # At each exponent use both parities and seeds near either edge.
    for e in range(255):
        for m in (0, 1, N - 2, N - 1):
            a = e * N + m
            # 2^k squares to half an ulp for e=0 or e odd.
            x = (127 + (max(1, e) - 151) // 2) * N
            yield a, [x] * 16
            yield a, [x - 1, x + 1, x, x + N + N // 2] * 16
            yield a, [x] * 128
            yield a, [0] * 32 + [x, x + 1, x + N, x + N + N // 2] * 32
    # Place a single reset at every bit, with an earlier parity change.
    for i in range(64):
        for m in (0, 1):
            row = [0] * 64
            row[i] = 115 * N
            if i:
                row[i - 1] = 115 * N + N // 2
            yield one + m, row
            yield one + m, [0] * 32 + row + [0] * 64
    rng = random.Random(0xAB1620)
    for n in (*range(144, 226), 255, 256, 287, 288, 511, 2304, 4096, 65536):
        yield 0, [rng.randrange(112 * N, 128 * N) for _ in range(n)]
    for k in range(1400):
        n = rng.choice((16, 64, 128, 160, 192, 257))
        e = rng.randrange(255)
        a = e * N + rng.randrange(N)
        if k % 5 == 0:
            yield a, [rng.randrange(2 * SIGN) for _ in range(n)]
        else:
            hi = (e + 127) // 2 - rng.randrange(2, 10)
            mask = ~((1 << rng.choice((0, 7, 12, 13, 16, 22))) - 1)
            yield (
                a,
                [
                    (rng.randrange((hi - 10) * N, hi * N) & mask)
                    | rng.choice((0, SIGN))
                    for _ in range(n)
                ],
            )


def data():
    raw = array("I", [0])
    want = []
    for a, row in cases():
        n = len(row)
        raw.extend((a, n))
        raw.extend(row)
        words = prefix(a, row)
        want.append(
            (a, n, words[-1], block(a, row, words[-1]), list(visits(row, words)))
        )
    raw[0] = len(want)
    return raw.tobytes(), want


def verify(output, isa, raw, want):
    rows = output.splitlines()
    if (
        len(rows) != len(want) + 2
        or rows[0] != f"{isa} scan=1063074 mxcsr={0 if isa == 'portable' else 15}"
        or rows[-1] != f"end {len(want)}"
    ):
        raise ValueError(f"incomplete {isa} check ({len(rows)} lines)")
    digest = hashlib.sha256(raw)
    accept = reject = visited = 0
    for i, ((a, n, expected, guard, trace), line) in enumerate(
        zip(want, rows[1:-1], strict=True)
    ):
        fields = line.split()
        fast, serial, actual = (int(word, 16) for word in fields[:3])
        if fields[3:] != trace:
            raise ValueError(
                f"{isa} dispatch case={i} n={n} actual={fields[3:6]} expected={trace[:3]}"
            )
        for w in (fast, serial):
            if n and expected == QNAN and QNAN <= (w & (SIGN - 1)) < SIGN:
                continue
            if w != expected:
                raise ValueError(
                    f"{isa} case={i} a={a:08x} n={n} got={line} expected={expected:08x}"
                )
        if actual != guard:
            raise ValueError(f"{isa} guard case={i} got={line} expected={guard:08x}")
        accept += guard < INF
        reject += guard == INF
        visited += len(trace)
        digest.update(struct.pack("<4I", a, n, expected, guard))
        digest.update((" ".join(trace) + "\n").encode())
    print(
        f"Ordered squares {isa} cases={len(want)} accept={accept} reject={reject} "
        f"trials={visited} sha256={digest.hexdigest()}"
    )


def run(isa, exe, raw, want):
    result = subprocess.run([exe], input=raw, stdout=subprocess.PIPE, check=True)
    verify(result.stdout.decode("ascii"), isa, raw, want)


def mutations(raw, want):
    # All mutants must build, complete the protocol and produce a wrong
    # value, guard, or trace. A crash or a malformed reply fails the test.
    changes = {
        "split": (
            "fmaf(x[i], x[i], as_if_sq_float(b))",
            "(x[i]*x[i]+as_if_sq_float(b))",
        ),
        "wrap": ("r < limit ? r : limit", "r + 0u * limit"),
        "odd": ("as_if_sq_active(t, resets, j)", "as_if_sq_active(t, resets, j & 0u)"),
        "ties": ("if (!((r | o) & 1))", "if (0 && !((r | o) & 1))"),
        "boundary": ("if (q >= AS_IF_SQ_N)", "if (q > AS_IF_SQ_N)"),
        "bypass": ("n < 160", "1 || n < 160"),
    }
    source = Path("kernels/ordered_sq.h").read_text()
    with tempfile.TemporaryDirectory(dir="build") as tmp:
        path = Path(tmp)
        exe = path / "probe"
        for name, (old, new) in changes.items():
            if source.count(old) != 1:
                raise ValueError(f"stale square mutation: {name}")
            (path / "ordered_sq.h").write_text(source.replace(old, new))
            subprocess.run(
                [
                    "clang",
                    "-std=c11",
                    "-O3",
                    "-fno-fast-math",
                    "-ffp-contract=off",
                    "-fno-lto",
                    "-DAS_IF_SQ_PORTABLE",
                    "-I",
                    path,
                    "tests/kernels/ordered_sq.c",
                    "tests/kernels/ordered_sq_visits.c",
                    "-o",
                    exe,
                    "-lm",
                ],
                check=True,
            )
            try:
                run("portable", exe, raw, want)
            except ValueError as err:
                if not str(err).startswith(
                    (
                        "portable case=",
                        "portable guard case=",
                        "portable dispatch case=",
                    )
                ):
                    raise
                print(f"Rejected {name} by {err}")
            else:
                raise ValueError(f"surviving square mutation: {name}")
    print("Ordered squares rejected " + " ".join(changes))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("isa", choices=("portable", "avx2", "avx512"))
    parser.add_argument("executable", type=Path)
    parser.add_argument("--mutations", action="store_true")
    args = parser.parse_args()
    raw, want = data()
    run(args.isa, args.executable.resolve(), raw, want)
    if args.mutations:
        probe = subprocess.run(
            [args.executable.resolve(), "--guard-probe"], check=False
        )
        if probe.returncode != 62:
            raise ValueError(f"guard control failed with status {probe.returncode}")
        print("Ordered squares blocked the empty-row overread at the guard page")
        mutations(raw, want)
