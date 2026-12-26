"""Regenerate the six AdamW fingerprints in tests/kernels/llm_frontiers.c.

Use exact integer binary32 operations throughout, including the square root.
This checks the source constants. Run make llm-frontiers for the native paths.
"""

import re
import sys
from fractions import Fraction
from pathlib import Path
from typing import TYPE_CHECKING

TESTS = Path(__file__).resolve().parents[1]
if TYPE_CHECKING:
    from tests.cross import binary32 as f
else:
    sys.path.insert(0, str(TESTS / "cross"))
    import binary32 as f

# Round decimal parameters directly to binary32.
SCALE = f.encode(f.UNIT, 100_000)
LR = f.encode(f.UNIT, 1_000)
B1 = f.encode(9 * f.UNIT, 10)
B2 = f.encode(999 * f.UNIT, 1_000)
EPS = f.encode(f.UNIT, 100_000_000)
DECAY = f.encode(99_999 * f.UNIT, 100_000)


def gradient(i):
    """Quantize each worker separately in units of 2^-24, then add."""
    total = 0
    for worker in range(8):
        x = worker * 1009 + i * 37
        for shift, factor in ((16, 0x7FEB352D), (15, 0x846CA68B)):
            x = ((x ^ (x >> shift)) * factor) & 0xFFFFFFFF
        sample = ((x ^ (x >> 16)) & 0xFFFF) - 32768
        g = f.mul(f.encode(sample * f.UNIT), SCALE)
        total += round(Fraction(f.units(g), f.UNIT >> 24))
    return f.encode(total * (f.UNIT >> 24))


def fingerprint(words):
    h = 14695981039346656037
    for word in words:
        h = ((h ^ word) * 1099511628211) % (1 << 64)
    return h


def reference():
    gradients = [gradient(i) for i in range(1024)]
    theta = [f.mul(f.encode((i - 512) * f.UNIT), LR) for i in range(1024)]
    m, v = [0] * 1024, [0] * 1024
    p1 = p2 = f.ONE
    expected = {}
    for step in range(1, 17):
        p1, p2 = f.mul(p1, B1), f.mul(p2, B2)
        c1 = f.divide(f.ONE, f.sub(f.ONE, p1))
        c2 = f.divide(f.ONE, f.sub(f.ONE, p2))
        for i, g in enumerate(gradients):
            m[i] = f.add(f.mul(B1, m[i]), f.mul(f.sub(f.ONE, B1), g))
            v[i] = f.add(f.mul(B2, v[i]), f.mul(f.sub(f.ONE, B2), f.mul(g, g)))
            denom = f.add(f.root(f.mul(v[i], c2)), EPS)
            update = f.mul(LR, f.divide(f.mul(m[i], c1), denom))
            theta[i] = f.sub(f.mul(theta[i], DECAY), update)
        if step in (8, 16):
            state = "saved" if step == 8 else "continuous"
            for field, words in (("theta", theta), ("m", m), ("v", v)):
                expected[f"{state}.{field}"] = fingerprint(words)
    return expected


def verify(source, expected):
    # Keep duplicates visible. A stale comparison followed by a correct one
    # must not be silently replaced by the latter.
    checks = re.findall(
        r"fingerprint\((\w+\.\w+)\)\s*!=\s*UINT64_C\(0x([\da-fA-F]{16})\)", source
    )
    got = sorted((field, int(value, 16)) for field, value in checks)
    if got != sorted(expected.items()):
        raise ValueError(f"AdamW fingerprint drift, expected {expected}, found {got}")


if __name__ == "__main__":
    values = reference()
    verify((TESTS / "kernels/llm_frontiers.c").read_text(), values)
    for key, value in values.items():
        print(f"{key} {value:016x}")
