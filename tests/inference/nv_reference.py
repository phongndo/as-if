"""Exact row-major NVFP4 GEMV before tensor-wide scaling.

Each 16-lane block starts with an unsigned finite E4M3FN byte, followed by
eight bytes of adjacent E2M1 codes, earlier lane in the low nibble. A row
has the same length as the activation. The outputs are integer grid counts
in units of 2^-20 and binary32 words rounded once, nearest with even ties.
"""

import hashlib
import struct
from collections.abc import Iterator
from fractions import Fraction

# Signed E2M1 in half units and unsigned E4M3FN in units of 2^-9.
_HALF = (0, 1, 2, 3, 4, 6, 8, 12, 0, -1, -2, -3, -4, -6, -8, -12)
_SCALE = tuple(i if i < 16 else (8 + i % 8) << (i // 8 - 1) for i in range(127))


def _lanes(row: bytes) -> Iterator[int]:
    for offset in range(0, len(row), 9):
        code = row[offset]
        if code > 126:
            raise ValueError(f"invalid NVFP4 scale {code} at row offset {offset}")
        scale = _SCALE[code]
        for byte in row[offset + 1 : offset + 9]:
            yield _HALF[byte & 15] * scale
            yield _HALF[byte >> 4] * scale


def _rn32(count: int) -> int:
    if count == 0:
        return 0
    # Every nonzero magnitude lies in [2^-20, 2^35), hence is normal.
    magnitude = abs(count)
    top = magnitude.bit_length() - 1
    unit = 1 << top
    sig, rem = divmod(magnitude << 23, unit)
    if 2 * rem > unit or (2 * rem == unit and sig % 2):
        sig += 1
    # Addition lets a rounding carry from the significand raise the exponent.
    exponent = top - 20 + 127
    return ((count < 0) << 31) | ((exponent << 23) + sig - (1 << 23))


def reference(weights: bytes, activation: bytes) -> tuple[list[int], list[int]]:
    """Return exact counts and unsigned RN32 bits for all complete rows."""
    stride = len(activation)
    if not 9 <= stride <= 256 * 9 or stride % 9:
        raise ValueError("activation must contain 1 through 256 whole blocks")
    if not weights or len(weights) % stride:
        raise ValueError("expected a nonempty matrix of whole rows")
    x = tuple(_lanes(activation))
    counts = []
    for offset in range(0, len(weights), stride):
        w = _lanes(weights[offset : offset + stride])
        counts.append(sum(a * b for a, b in zip(w, x, strict=True)))
    return counts, [_rn32(n) for n in counts]


def _block(scale: int, *codes: int) -> bytes:
    """Pack a block, filling any unused trailing lanes with positive zero."""
    if len(codes) > 16 or any(not 0 <= n <= 15 for n in codes):
        raise ValueError("bad fixture nibbles")
    lanes = codes + (0,) * (16 - len(codes))
    return bytes([scale] + [a + 16 * b for a, b in zip(lanes[::2], lanes[1::2])])


def _fill(scale: int, code: int) -> bytes:
    return _block(scale, *([code] * 16))


def _both_signs(rows: list[bytes]) -> bytes:
    w = b"".join(rows)
    return w + bytes(b if i % 9 == 0 else b ^ 0x88 for i, b in enumerate(w))


_MAX = _fill(126, 7)
_TINY = _block(1, 1)


def _scale_power(p: int) -> int:
    """E4M3FN code for 2^p grid units, 0 <= p <= 17."""
    return 1 << p if p < 3 else 8 * (p - 2)


def _power(p: int) -> tuple[bytes, bytes]:
    """Construct a paired prefix with exact count 2^p for 24 <= p <= 54."""
    if p < 34:
        return _block(120, 1), _block(_scale_power(p - 17), 1)
    # In units of 2^34, each maximal lane contributes 21^2. At scale
    # code 120, paired codes 6 or 1 contribute 64 or 1 respectively.
    full, rest = divmod(1 << (p - 34), 16 * 21**2)
    eights, ones = divmod(rest, 64)
    codes = [6] * eights + [1] * ones
    row = _MAX * full + b"".join(
        _block(120, *codes[i : i + 16]) for i in range(0, len(codes), 16)
    )
    return row, row


def _rounding(p: int) -> tuple[bytes, bytes]:
    """Both tie parities and their neighbors, plus carry to the next binade."""
    w, x = _power(p)
    # A half-ulp above 2^p is 2^(p-24) counts. Below that power it is
    # 2^(p-25), with no integer halfway point below 2^24.
    high, low = p - 24, max(0, p - 25)
    a, b = min(17, high), min(17, low)
    x += _block(_scale_power(a), 1) + _block(_scale_power(b), 1) + _TINY
    offsets = [(k, 0, d) for k in (1, 3) for d in (9, 0, 1)] + [(0, 9, 0), (0, 0, 0)]
    rows = [
        w
        + _block(_scale_power(high - a), k)
        + _block(_scale_power(low - b), c)
        + _block(1, d)
        for k, c, d in offsets
    ]
    return _both_signs(rows), x


def _reverse(row: bytes) -> bytes:
    return b"".join(row[i : i + 9] for i in reversed(range(0, len(row), 9)))


def cases() -> Iterator[tuple[str, bytes, bytes]]:
    """Yield deterministic synthetic matrices and their shared activations."""
    basis = b"".join(_block(1, *([8] * i), 1) for i in range(16))
    yield "lane-order", basis, _block(1, *range(16))
    for a in range(16):
        w = b"".join(_fill(15, i) for i in range(16))
        yield f"nibble-{a}", w, _fill(15, a)

    # Every ordered scale pair, with every possible packed byte in each input.
    for batch in range(8):
        data = bytearray(hashlib.shake_256(bytes([batch])).digest(17 * 127 * 9))
        data[::9] = bytes(range(127)) + bytes(
            (16 * batch + i + j) % 127 for i in range(16) for j in range(127)
        )
        yield f"scales-{batch}", bytes(data[127 * 9 :]), bytes(data[: 127 * 9])

    # NVGrid.boundary_pass, boundary_word and NVBlock.coeff_odd.
    rows = [
        _block(1, n, 3) + _block(13, 2) + _block(53, 3, 7)
        for n in (9, 11, 8, 10, 12, 13, 14, 15)
    ]
    yield "grid", _both_signs(rows), _block(1, 11, 7) + _block(13, 7) + _block(46, 7, 7)
    rows = [_block(119, i, *([7] * 15)) for i in range(8)]
    yield "odd-coefficient", _both_signs(rows), rows[1]
    yield "max-coefficient", _both_signs(rows), _fill(119, 7)

    # The right folds in NVBound.witness and NVEven.witness150 lose
    # the small leading term. Reverse both operands for a left fold too.
    for size, small, scale, lane in ((76, 1, 125, 3), (150, 2, 126, 1)):
        tail = _MAX * (size - 2)
        bridge = _block(scale, 1, *([7] * 15)) + tail
        x = _TINY + _block(126, lane, *([7] * 15)) + tail
        rows = [_block(small, i) + bridge for i in (1, 9, 0, 2, 10, 3, 11, 7)]
        yield f"fp64-{size}", _both_signs(rows), x
        yield (
            f"fp64-{size}-reverse",
            _both_signs([_reverse(r) for r in rows]),
            _reverse(x),
        )

    # NVBlock.tile75_overflow and NVSplit.overflow149, each with the
    # preceding length. Include tight_2304 and the largest allowed width.
    for size in (74, 75, 144, 148, 149, 256):
        rows = [_fill(126, i) * size for i in reversed(range(8))]
        yield f"max-{size}", _both_signs(rows), _MAX * size
    rows = [_block(1, i) + _MAX * 143 for i in range(8)]
    yield "odd-2304", _both_signs(rows), _TINY + _MAX * 143
    rows = [_block(1, i) * 256 for i in range(8)]
    yield "low-256", _both_signs(rows), _TINY * 256
    rows = [_MAX * 127 + _block(1, i) + _fill(126, 15) * 127 for i in range(8)]
    yield "cancel", _both_signs(rows), _MAX * 127 + _TINY + _MAX * 127

    for p in range(24, 55):
        yield f"round-{p}", *_rounding(p)
    for size in (2, 4, 8, 16, 32, 48, 64, 72, 80, 96, 128, 144, 192, 224, 255, 256):
        name = f"dense-{size}"
        data = bytearray(hashlib.shake_256(name.encode("ascii")).digest(33 * size * 9))
        data[::9] = bytes(i % 127 for i in data[::9])
        yield name, bytes(data[size * 9 :]), bytes(data[: size * 9])


# Independent checks use rational field decoding and binary32 cell boundaries.
def _finite(code: int, bits: int, bias: int) -> Fraction:
    exponent, fraction = divmod(code, 1 << bits)
    significand = Fraction(fraction, 1 << bits) + int(exponent != 0)
    return significand * Fraction(2) ** (max(exponent, 1) - bias)


def _check_decoding() -> None:
    # A literal byte sequence fixes the low/high order independently of _block.
    for scale in range(127):
        row = bytes([scale]) + bytes.fromhex("10 32 54 76 98 ba dc fe")
        for i, value in enumerate(_lanes(row)):
            exact = _finite(scale, 3, 7) * _finite(i % 8, 1, 1)
            if Fraction(value, 1024) != (exact if i < 8 else -exact):
                raise ValueError(f"bad lane {i} at scale {scale}")


def _check_word(count: int, word: int) -> None:
    mag = word & 0x7FFFFFFF
    if count == word == 0:
        return
    if word >> 31 != int(count < 0) or not 0x00800000 <= mag < 0x7F7FFFFF:
        raise ValueError(f"bad sign or exponent for {count}, {word:#x}")
    exact = Fraction(abs(count), 1 << 20)

    def rank(code: int) -> tuple[Fraction, int]:
        return abs(_finite(code, 23, 127) - exact), code % 2

    if min((mag - 1, mag, mag + 1), key=rank) != mag:
        raise ValueError(f"wrong rounding for {count}, {word:#x}")


def _reject(w: bytes, x: bytes) -> None:
    try:
        reference(w, x)
    except ValueError:
        return
    raise ValueError("accepted malformed input")


def _check_inputs() -> None:
    for invalid in (b"", bytes(8), bytes(10)):
        _reject(invalid, invalid)
    # NVSplit.overflow257 lies one block outside the accepted domain.
    _reject(_block(1, 9) * 257, _TINY * 257)
    _reject(b"", _TINY)
    _reject(_TINY * 3, _TINY * 2)
    _reject(bytes(10), _TINY)
    for code in range(127, 256):
        _reject(bytes(27) + _block(code), bytes(18))
        _reject(bytes(18), bytes(9) + _block(code))
    for rows in (1, 3, 17):
        if reference(_TINY * rows, _TINY) != ([1] * rows, [0x35800000] * rows):
            raise ValueError(f"failed on {rows} rows")


def _check_examples(results: dict[str, tuple[list[int], list[int]]]) -> None:
    for name, count, direct in (
        ("fp64-76", 9076039527432193, 0x5000FA71),
        ("fp64-150", 18054428678422530, 0x508048D1),
    ):
        counts, words = results[name]
        # Here the last 1 or 2 counts put us halfway between adjacent
        # binary64 values. The even neighbor is itself a binary32 tie.
        spacing = 1 << (count.bit_length() - 53)
        via64 = round(Fraction(count, spacing)) * spacing
        if (counts[0], words[0]) != (count, direct) or _rn32(via64) != direct - 1:
            raise ValueError(f"lost double-rounding example {name}")
        if results[name + "-reverse"] != results[name]:
            raise ValueError(f"order dependence in {name}")
    grid, bits = results["grid"]
    if grid[:2] != [16777215, 16777221] or bits[1] != 0x41800002:
        raise ValueError("lost NVGrid boundary")
    if results["max-144"][0][0] != 17455846602571776:
        raise ValueError("lost NVBlock.tight_2304")
    if results["max-75"][0][0] != 2167603200 << 22:
        raise ValueError("lost grid-2 signed overflow")
    if results["max-149"][0][0] != 2153152512 << 23:
        raise ValueError("lost signed high-word overflow")
    if results["low-256"][0][9] != -256 or results["cancel"][0][1] != 1:
        raise ValueError("lost low bits")


# Bind the ordered case list, raw inputs, dimensions and every paired output.
SHA256 = "49d5adde5b2c8accce2dcf1349f03bb5d08a180db1bc923676ca6192ec4ffecd"


def main() -> None:
    _check_decoding()
    _check_inputs()
    digest = hashlib.sha256(b"nv-reference-v1\0")
    results = {}
    lanes = 0
    for name, w, x in cases():
        counts, words = reference(w, x)
        rows = len(w) // len(x)
        if not name or name in results or rows not in (16, 32):
            raise ValueError(f"invalid case {name!r}")
        results[name] = counts, words
        lanes += rows * (len(x) // 9) * 16
        digest.update(struct.pack("<IIII", len(name), len(w), len(x), rows))
        digest.update(name.encode("ascii") + w + x)
        for _, count, word in zip(range(rows), counts, words, strict=True):
            _check_word(count, word)
            digest.update(struct.pack("<qI", count, word))
    _check_examples(results)
    digest.update(struct.pack("<I", len(results)))
    if digest.hexdigest() != SHA256:
        raise ValueError(f"unexpected NVFP4 digest {digest.hexdigest()}")
    print(f"NVFP4 {len(results)} cases, {lanes} lanes, sha256 {SHA256}")


if __name__ == "__main__":
    main()
