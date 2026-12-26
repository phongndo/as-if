"""Portable FP32 words, integer BF16 oracle and per-row assembly path model.

The source and expected output are little-endian, without allocation padding.
Offsets count elements in each buffer. Only the native driver observes execution.
"""

import hashlib
import struct
from functools import lru_cache

SEEDS = (11, 29, 47)
_WIDTH = 4096
_EQUAL = {
    "same": (),
    "first": (0,),
    "last": (_WIDTH - 64,),
    "group": range(64),
    "spread": range(0, _WIDTH, 64),
    "all": range(_WIDTH),
}
CASES = ("dense", "early", "late", "zero", "bits", "tiny", "tail", *_EQUAL, "stream")


def size(name: str) -> tuple[int, int]:
    """Return (elements, offset in elements)."""
    if name not in CASES:
        raise ValueError(f"unknown BF16 workload {name!r}")
    if name == "tiny":
        return 33, 0
    if name == "tail":
        return 4099, 1
    if name == "stream":
        return _WIDTH * 4096, 0
    return _WIDTH, 0


def _bf16(word: int) -> int:
    """Round by exact distance in units of 2**-149, retaining NaN sign and high payload."""
    sign = (word >> 16) & 0x8000
    exponent = (word >> 23) & 255
    fraction = word & 0x7FFFFF
    if exponent == 255:
        return (word >> 16) | (0x40 if fraction else 0)
    units = ((1 << 23) + fraction) << (exponent - 1) if exponent else fraction
    # BF16 has eight significant bits and minimum spacing 2**-133.
    shift = max(16, units.bit_length() - 8)
    lower = units >> shift
    nearest = min((lower, lower + 1), key=lambda k: (abs(units - (k << shift)), k % 2))
    # The leading bit contributes one exponent step. A carry can reach infinity.
    return sign | ((shift - 16) * 128 + nearest)


def _block(name: str, seed: int) -> list[int]:
    """One row or the aligned block repeated to make the stream."""
    n, _ = size(name)
    if type(seed) is not int or seed not in SEEDS:
        raise ValueError(f"unknown BF16 seed {seed!r}")
    if name in _EQUAL:
        # Both sides of the FP32 normal/subnormal boundary narrow to 0x0080.
        row = [0x00800000] * n
        for i in _EQUAL[name]:
            row[i] = 0x007FFFFF
        return row

    # Reproduce bf16.c's uint32_t xorshift and kinds 0 through 3.
    x = seed
    row = []
    for i in range(_WIDTH if name == "stream" else n):
        x ^= (x << 13) & 0xFFFFFFFF
        x ^= x >> 17
        x ^= (x << 5) & 0xFFFFFFFF
        if name == "bits":
            value = x
        elif name == "zero" and i % 3 == 0:
            value = x & 0x80000000
        else:
            value = (x & 0x807FFFFF) | ((116 + (x >> 24) % 16) << 23)
        row.append(value)
    if name == "tail":
        row[-4] = row[-3] = row[-1] = 0x00010000
    if name in ("early", "late"):
        row[0] = 0x00010000
        if name == "late":
            row[0], row[-64] = row[-64], row[0]
    return row


def _packed(row: list[int]) -> tuple[bytes, bytes]:
    src = struct.pack(f"<{len(row)}I", *row)
    dst = struct.pack(f"<{len(row)}H", *map(_bf16, row))
    return src, dst


def words(name: str, seed: int) -> tuple[bytes, bytes]:
    """Return the unpadded FP32 input and exact BF16 output."""
    row = _block(name, seed)
    src, dst = _packed(row)
    copies = size(name)[0] // len(row)
    return src * copies, dst * copies


def _digest(block: bytes, copies: int) -> str:
    h = hashlib.sha256()
    for _ in range(copies):
        h.update(block)
    return h.hexdigest()


@lru_cache(maxsize=len(CASES) * len(SEEDS), typed=True)
def _description(name: str, seed: int) -> dict[str, int | str]:
    n, offset = size(name)
    row = _block(name, seed)
    src, dst = _packed(row)
    copies = n // len(row)
    # Only stream repeats a block, and its period contains whole probes.
    suspect = [i for i, x in enumerate(row) if x & 0x7F800000 == 0]
    full = len(row) // 64 * 64
    reread = [i for i in suspect if i < full]
    failed = {i // 64 for i in reread}
    prefix = min(failed, default=n // 64)
    # Half the smallest BF16 subnormal still rounds to signed zero.
    changed = sum((row[i] & 0x7FFFFF) > 0x8000 for i in suspect)
    return {
        "n": n,
        "offset": offset,
        "input_sha256": _digest(src, copies),
        "output_sha256": _digest(dst, copies),
        "source_tag": f"{row[0]:08x}{row[1]:08x}{row[min(4032, n - 1)]:08x}",
        "zero_exponent_lanes": len(suspect) * copies,
        "nonzero_corrections": changed * copies,
        "failed_probe_groups": len(failed) * copies,
        "masked_reload_lanes": len(reread) * copies,
        "old_prefix_commits": prefix,
        "old_corrected_groups": (n - 64 * prefix + 31) // 32,
        "masked_suffix_groups": (n % 64 + 31) // 32,
    }


def source_tag(name: str, seed: int) -> str:
    """Expected FP32 words at 0, 1 and 4032 (last if short), in index order.

    This distinguishes all six equal-output workloads. The full source and
    output digests are still required at comparison boundaries.
    """
    tag = _description(name, seed)["source_tag"]
    if not isinstance(tag, str):
        raise TypeError("invalid generated source tag")
    return tag


def describe(name: str, seed: int) -> dict[str, int | str]:
    """Model row.S and row_masked.S per call, without measuring memory traffic.

    Failed probes count every full 64-lane group with a zero exponent. The
    masked path reloads just those lanes. The original commits a prefix of
    successful groups, then uses 32-lane correction for the rest. Both suffix
    counts include any partial 32-lane pass. Nonzero corrections include the
    tail and count outputs that would differ if signed zeros were used instead.
    """
    return _description(name, seed).copy()


def check_description(name: str, seed: int, record: object) -> None:
    """Validate a JSON description, including exact integer field types."""
    expected = describe(name, seed)
    if not isinstance(record, dict) or record.keys() != expected.keys():
        raise ValueError(f"{name} BF16 description fields")
    for key, value in expected.items():
        if type(record[key]) is not type(value) or record[key] != value:
            raise ValueError(f"{name} BF16 mismatch in {key}")
