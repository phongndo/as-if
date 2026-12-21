"""Compare sparse RMSNorm rows against integer arithmetic, including all zeros."""

import hashlib
import subprocess
import sys
from array import array

from binary32 import ONE, UNIT, add, divide, encode, fma, mul, root, rsqrt

EPS = encode(UNIT, 100000)
BATCH = 4096


def stages(i: int, d: int) -> tuple[int, ...]:
    x = encode(i * UNIT, 128)
    total, inv_d = mul(x, x), encode(UNIT, d)
    mean = fma(total, inv_d, EPS)
    separate = add(mul(total, inv_d), EPS)
    rms = root(mean)
    inv = divide(ONE, rms)
    return x, total, inv_d, separate, mean, rms, inv, mul(x, inv)


def split_witness() -> None:
    """Changing to a single RN reciprocal square root changes this row."""
    x, _, _, _, mean, rms, inv, out = stages(3, 32)
    direct = rsqrt(mean)
    words = (mean, rms, inv, direct, out, mul(x, direct))
    expected = (0x37E3E2D6, 0x3BAACA63, 0x433FDC57, 0x433FDC58, 0x408FE541, 0x408FE542)
    if words != expected:
        raise ValueError(f"unexpected split-rsqrt trace {words}")


def outputs(program: list[str], d: int) -> memoryview:
    raw = subprocess.check_output([*program, "--sparse", str(d)])
    if len(raw) != d * BATCH * 4:
        raise ValueError(f"d={d} expected {d * BATCH} words, got {len(raw)} bytes")
    return memoryview(raw).cast("I")


def check(program: list[str], d: int) -> bool:
    got = outputs(program, d)
    expected = array("I", [0]) * (d * BATCH)
    for b in range(BATCH):
        expected[b * d] = stages(b + 1, d)[-1]
    bad = [i for i, (a, b) in enumerate(zip(got, expected, strict=True)) if a != b]
    print(
        f"d={d} errors={len(bad)}/{d * BATCH} sha256={hashlib.sha256(got).hexdigest()}"
    )
    for idx in bad[:3]:
        i, j = divmod(idx, d)
        trace = " ".join(f"{u:08x}" for u in stages(i + 1, d))
        print(f"row={i} col={j} got={got[idx]:08x} want={expected[idx]:08x} {trace}")
    return not bad


def main() -> None:
    split_witness()
    if len(sys.argv) < 3 or sys.byteorder != "little":
        raise SystemExit("usage on little-endian host: rms_rows.py BIN SHADER [--soft]")
    result = [check(sys.argv[1:], d) for d in (32, 96, 576)]
    if not all(result):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
