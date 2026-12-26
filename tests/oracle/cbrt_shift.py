"""Distinguish a C shift obligation from its modular bit-vector translation.

Run the real header and the historical one under the same shift sanitizer.
Compare the corrected answers with exact cubes of adjacent midpoints.
Independently rebuild the complete candidate object of the pinned oracle.
That last comparison is specific to its x86-64 Linux compiler and flags.
"""

import hashlib
import itertools
import json
import os
import re
import subprocess
import tempfile
from pathlib import Path

from revisions import CURRENT, FLAGS, ORACLE, PLAN

from tools.math32_history import SCALAR, before_shift

SIGN = 1 << 31
HALF = 0x3F000000  # 2^-1, where q - 50 is -1.


def count_shifts():
    """Count encodings by floor(log2(abs(x))) without floating arithmetic."""
    affected = total = 0
    for exponent in range(-149, 128):
        size = 2 << min(exponent + 149, 23)  # both signs
        q = ((exponent + 150) * 43691) >> 17
        if q != (exponent + 150) // 3 or (q < 50) != (exponent < 0):
            raise ValueError(f"wrong cube-root reduction at exponent {exponent}")
        total += size
        if q < 50:
            affected += size
    if total != 2 * (0x7F800000 - 1) or affected != 2 * (0x3F800000 - 1):
        raise ValueError("wrong count of nonzero finite inputs")
    print(
        f"Cube-root shift operand negative on {affected} of {total} nonzero finite words"
    )


def inputs():
    """Raw magnitudes immediately below and at each power of two."""
    edges = [0, *(1 << i for i in range(23)), *(i << 23 for i in range(1, 256))]
    magnitudes = {
        i for start, stop in itertools.pairwise(edges) for i in (start, stop - 1)
    }
    yield HALF
    for sign in (0, SIGN):
        for x in sorted(magnitudes):
            if (sign | x) != HALF:
                yield sign | x


def units(word):
    """A nonnegative finite word in units of the smallest subnormal."""
    exp, tail = divmod(word, 1 << 23)
    return ((1 << 23 | tail) << (exp - 1)) if exp else tail


def correct(x, y):
    if x & SIGN != y & SIGN:
        return False
    a, b = x & ~SIGN, y & ~SIGN
    if a == 0:
        return b == 0
    if not 0 < b < 0x7F7FFFFF:
        return False
    # In these units y is B*2^-149. The midpoint with its neighbor C is
    # (B+C)*2^-150. Cube it and multiply both sides by 2^450.
    scaled = units(a) << 301
    lower = (units(b) + units(b - 1)) ** 3
    upper = (units(b) + units(b + 1)) ** 3
    return lower < scaled < upper or (not b & 1 and scaled in (lower, upper))


def probe(root, data):
    (root / SCALAR.name).write_bytes(data)
    exe = root / "probe"
    subprocess.run(
        [
            "clang",
            "-std=c11",
            *FLAGS,
            # The Nix wrapper supplies -fwrapv, which can suppress the
            # signed-shift diagnostic. Only the sanitizer probes override it.
            "-fno-wrapv",
            "-fsanitize=shift",
            "-fno-sanitize-recover=shift",
            "-I",
            root,
            ORACLE / "cbrt_shift.c",
            "-lm",
            "-o",
            exe,
        ],
        check=True,
    )
    env = dict(
        os.environ, UBSAN_OPTIONS="halt_on_error=1:exitcode=1:color=never:symbolize=0"
    )
    return subprocess.run([exe], capture_output=True, text=True, check=False, env=env)


def check(root):
    source = SCALAR.read_bytes()
    live = probe(root, source)
    if live.returncode or live.stderr:
        raise ValueError(f"cube-root shift sanitizer: {live.stderr}")
    seen = set()
    for x, line in zip(inputs(), live.stdout.splitlines(), strict=True):
        if x in seen or not re.fullmatch(rf"{x:08x} [0-9a-f]{{8}}", line):
            raise ValueError(f"wrong cube-root probe {line}")
        y = int(line[9:], 16)
        if not correct(x, y) or correct(x, y ^ 1):
            raise ValueError(f"cube-root midpoint disagreement at {line}")
        seen.add(x)
    historical = before_shift(SCALAR, source)
    old = probe(root, historical)
    prefix = historical.index(b"(uint32_t)((q - 50) << 23)")
    line = 1 + historical[:prefix].count(b"\n")
    message = (
        rf"math_core_cr\.h:{line}:\d+: runtime error: left shift of negative value -1$"
    )
    if (
        old.returncode != 1
        or old.stdout
        or not re.search(message, old.stderr, re.MULTILINE)
    ):
        raise ValueError(
            f"expected the historical shift diagnostic at 0.5f: {old.stderr}"
        )
    print(
        f"Cube-root shifts checked {len(seen)} endpoints and rejected the signed shift at 0.5f"
    )


def candidate(root):
    path = root / "candidate.o"
    subprocess.run(
        [
            "clang",
            "-std=c11",
            *FLAGS,
            "-mfma",
            "-c",
            ORACLE / "candidate.c",
            "-o",
            path,
        ],
        check=True,
    )
    digest = hashlib.sha256(path.read_bytes()).hexdigest()
    if digest != json.loads(PLAN.read_bytes())["builds"][CURRENT]["object"]:
        raise ValueError(f"corrected candidate object differs from {CURRENT}: {digest}")
    print(f"Corrected scalar candidate reproduces the oracle object {digest}")


if __name__ == "__main__":
    count_shifts()
    with tempfile.TemporaryDirectory() as directory:
        check(Path(directory))
        candidate(Path(directory))
