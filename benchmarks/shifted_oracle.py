"""Replay the shared-offset fixtures and their 32-bit row counts.

Search each offset's last failing input by rounding exact differences to
24 significant bits. The search uses neither midpoint formulas nor FMAs.
Input and output bytes follow the recorded little-endian x86-64 ABI.
"""

from bisect import bisect_left
from functools import cache
from hashlib import sha256
from struct import Struct

_SIZES = {
    "full": 262144,
    "tiny": 64,
    "panel": 256,
    "tile": 4096,
    "raw": 259,
    "pair": 128,
    "half": 512,
    "chunk": 1024,
    "same": 256,
}
_FIXED = (
    0,
    0x80000000,
    1,
    0x80000001,
    0x7F800000,
    0xFF800000,
    0x7F800001,
    0xFFC01234,
    0x7F7FFFFF,
    0xFF7FFFFF,
    0xBF317217,
    0xBF317216,
    0x3EBC5AB2,
    0x3EBC5AB3,
    0x3E45C85A,
    0xBDF16ACA,
)
_WORD = Struct("<I")
_FLOAT = Struct("<f")
_INF = 0x7F800000


@cache
def _sample(low: int) -> bytes:
    # For 0 < low < 65535 this scales low / 65535 into [2^23, 2^24).
    # The odd denominator excludes half ties. Both endpoints are exact.
    shift = 40 - low.bit_length()
    significand = ((low << shift) + 32767) // 65535
    # Scaling by eight and subtracting four are exact in binary64.
    return _FLOAT.pack(significand / (1 << (shift - 3)) - 4)


def _source(n: int, seed: int, name: str) -> bytearray:
    state = 0x9E3779B9 ^ (seed - 11)
    src = bytearray()
    for i in range(n):
        state ^= (state << 13) & 0xFFFFFFFF
        state ^= state >> 17
        state ^= (state << 5) & 0xFFFFFFFF
        if name == "raw":
            src.extend(_WORD.pack(_FIXED[i % 16] if i < 32 else state))
        else:
            src.extend(_sample(state & 0xFFFF))
            if name == "same":
                return src * n
    return src


def _ordinal(word: int) -> int:
    """Signed magnitude, with both zeros at 0 and NaNs outside ±infinity."""
    return -(word & 0x7FFFFFFF) if word >> 31 else word


def _units(rank: int) -> int:
    """Finite value in units of 2^-149."""
    exponent, fraction = divmod(abs(rank), 1 << 23)
    mag = ((1 << 23) + fraction) << (exponent - 1) if exponent else fraction
    return -mag if rank < 0 else mag


def _nearest(z: int) -> int:
    # Exact differences are already multiples of the least subnormal.
    # Overflow has the same ordering as an unbounded exponent here since
    # both comparison constants are finite and strictly inside (-1, 1).
    shift = abs(z).bit_length() - 24
    if shift <= 0:
        return z
    step = 1 << shift
    q, r = divmod(abs(z), step)
    if 2 * r > step or (2 * r == step and q % 2):
        q += 1
    return (-q if z < 0 else q) << shift


def _last(offset: int, cutoff: int) -> int:
    # A NaN or +infinity offset always fails. For a -infinity offset
    # only -infinity fails among ordered queries.
    if abs(offset) >= _INF:
        return -_INF if offset == -_INF else _INF
    y = _units(offset)
    lo, hi = -_INF, _INF
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if _nearest(_units(mid) - y) > cutoff:
            hi = mid
        else:
            lo = mid
    return lo


@cache
def _fixture(n: int, seed: int, name: str) -> tuple[str, str]:
    src = _source(n, seed, name)
    cuts = (_units(_ordinal(0xBF317217)), _units(_ordinal(0x3EBC5AB2)))
    limits = sorted(
        _last(_ordinal(y), c) for (y,) in _WORD.iter_unpack(src[:256]) for c in cuts
    )
    dst = bytearray()
    for (word,) in _WORD.iter_unpack(src):
        rank = _ordinal(word)
        count = 0 if abs(rank) > _INF else bisect_left(limits, rank)
        dst.extend(_WORD.pack(count))
    return sha256(src).hexdigest(), sha256(dst).hexdigest()


def digests(n: int, seed: int, name: str) -> tuple[str, str]:
    """Return the input and output SHA-256 hex strings for one planned case."""
    # Reject e.g. 64.0 before it can compare equal to 64 in the cache.
    if (
        type(n) is not int
        or type(seed) is not int
        or type(name) is not str
        or seed not in (11, 29, 47)
        or _SIZES.get(name) != n
    ):
        raise ValueError("invalid shifted fixture")
    return _fixture(n, seed, name)


def _self_test():
    # At exact cancellation, opposite tie rules select different neighbors.
    for offset, expected in ((0x3F317217, 0x32FFFFFF), (-0x3EBC5AB2, 0x32800000)):
        if _last(offset, _units(-offset)) != expected:
            raise ValueError("wrong cancellation boundary")
    if digests(256, 11, "same")[1] != sha256(_WORD.pack(64) * 256).hexdigest():
        raise ValueError("wrong duplicate count")
    for args in ((64, 12, "tiny"), (63, 11, "tiny"), (259, 29, "unknown")):
        try:
            digests(*args)
        except ValueError:
            continue
        raise ValueError("accepted an unplanned fixture")


if __name__ == "__main__":
    _self_test()
    print("Shared-offset oracle controls passed")
