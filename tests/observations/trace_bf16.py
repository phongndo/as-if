"""Check BF16 conversions, product collisions, packed blocks and the preview protocol."""

from itertools import combinations

from tests.llvm import bfone_message as bf
from tests.llvm import bfone_preview as preview
from tests.observations.trace import expect, read


def conversions(lines):
    def one(x):
        hi, lo = divmod(x, 65536)
        magnitude = x & 0x7FFFFFFF
        answer = hi + int(lo > 32768 or (lo == 32768 and hi % 2))
        if magnitude > 0x7F800000:
            answer = hi | 64
        flush = hi & 0x8000 if magnitude < 0x00800000 else answer
        reply = 65536 if flush in (0, 32768) else flush
        expect(lines, "bf16", x, flush, answer, reply, answer - flush)
        return flush, answer

    for z in (0, 32768):
        for k in range(129):
            if one(z * 65536 + k * 65535) != (z, z + k):
                raise ValueError(f"lost signed-zero witness for {z} + {k}")
    for top in range(65536):
        one((top << 16) | (0x7FFF, 0x8000, 0x8001, 0xFFFF)[top % 4])


def collision(side, words):
    a, b, c, wide, wanted, got, hint, recovered = words
    if c != side or not (0 <= a < 65536 and 0 <= b < 65536):
        raise ValueError(f"bad inputs for {side}: {words}")
    if bf.probe(a, b, c) != (wide, wanted) or got != wanted or recovered != wanted:
        raise ValueError(f"wrong BF16 repair for {words}")
    # Every selected wide result is a midpoint. The single bit must pick
    # the upper neighbor in magnitude exactly when the target does.
    if wide % 65536 != 0x8000 or hint != wanted - (wide >> 16):
        raise ValueError(f"wrong midpoint bit for {words}")
    return wide, wanted


def messages(lines):
    magnitudes = [1] + [128 * (9 * g - 6) for g in range(1, 27)]
    clique = [0, *magnitudes, *(x | bf.SIGN for x in magnitudes)]
    for a, b in combinations(clique, 2):
        words = read(lines, "fma-collision")
        x, r = collision(a, words[:8])
        y, s = collision(b, words[8:])
        if x != y or r == s:
            raise ValueError(f"not a collision for {a} and {b}")
    for j in range(5960):
        tags = [
            bf.message(0xF200 if j == 5959 else (11 * j + i) * 40503 % 65536)
            for i in range(11)
        ]
        packed = sum(t * 55**i for i, t in enumerate(tags))
        expect(lines, "pack", j, packed, *tags)


def exchange(lines, a, b, c, special=None):
    """Compute the entire truth table first, then project it onto each group."""
    if special is None:
        n = 0x7FC00000
        product = bf.rounded(bf.value(a) * bf.value(b), 23)
        wide, answer = bf.probe(a, b, c)
    else:
        n, product, wide, answer = special
    sign = (wide >> 31) ^ ((wide >> 16) & 1)
    exponent = (wide >> 23) & 255
    row = 27 * sign + max(0, exponent - 18) // 9
    results = [a, b, c, n, product, bf.product_message(c), wide, answer, answer, row]
    bits = [bf.reply(c, 2 * (i % 27) + i // 27) for i in range(54)]
    for width in range(1, 55):
        q = row // width
        block = bits[q * width : (q + 1) * width]
        slot = 1 + block.index(1) if any(block) else 0
        results.extend((q, slot, answer))
    expect(lines, "preview", *results)


def protocols(lines):
    count = 0
    for s in (0, 1):
        for g in range(27):
            e = 18 + 9 * g
            factors = bf.factors(e, s << 15)
            exchange(lines, *factors, 0)
            count += 1
            for j in range(g + 1):
                for sign in (0, 1):
                    exchange(lines, *factors, preview.power(j, sign))
                    count += 1
            if g < 26:
                exchange(lines, *bf.factors(e, s << 15, True), preview.power(g + 1, s))
                count += 1
    if count != 1618:
        raise ValueError("incomplete preview witnesses")
    for a in (0x0940, 0x8940, 0x3FC0, 0x08E0, 0x88E0):
        for c in (0, 0x8000, 1, 0x8001):
            exchange(lines, a, 0x3F94 if a & 0x7FFF == 0x08E0 else 0x3F83, c)
    exchange(lines, 0x08A9, 0x3FE7, 0x0180)
    exchange(lines, 0x3F80, 0x3FFF, 0x3B80)
    nan, inf = 0x7FC00000, 0x7F800000
    exchange(lines, 0x3F80, 0x3F80, 0xBF80, (nan, 0x3F800000, 0, 0))
    exchange(lines, 0x8000, 0x3F80, 0x8000, (nan, 0, 0x80000000, 0x8000))
    exchange(lines, 0x7F80, 0, 1, (0xFF800001, 0xFF800001, 0xFF800001, 0xFFC0))
    exchange(lines, 0x7F80, 0x3F80, 0xFF80, (inf + 1, inf, inf + 1, 0x7FC0))
    exchange(lines, 0x7F80, 0x3F80, 0, (nan, inf, inf, 0x7F80))
