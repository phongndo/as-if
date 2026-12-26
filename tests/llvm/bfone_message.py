"""Check BF16 FMA message constructions with independent integer arithmetic.

In the first two cases the message depends only on the addend. The decoder sees the
ordinary nearest-even binary32 FMA word. Every pair of the 55 chosen addends
must admit that same word with different required BF16 results. We also check
the threshold argument and sample reachable midpoints for every finite magnitude.
With the separately rounded product as well, the decoder needs just three
messages. A different clique fixes the two factors within each collision.
The third case lets the decoder send a preview of the wide word to the
encoder. We check 54 mutually incompatible previews for a one-bit reply.
"""

from collections import Counter
from itertools import combinations

SIGN = 0x8000
INF = 0x7F80


def value(word):
    """Finite BF16 value in units of 2^-133."""
    exponent, fraction = divmod(word % SIGN, 128)
    if exponent == 255:
        raise ValueError(f"nonfinite operand {word:04x}")
    units = (fraction + 128 * bool(exponent)) << max(0, exponent - 1)
    return -units if word & SIGN else units


def rounded(z, bits):
    """Round a signed integer in 2^-266 units, with 7 or 23 stored bits."""
    sign = int(z < 0) << (8 + bits)
    minimum = 266 - 126 - bits
    shift = max(minimum, abs(z).bit_length() - 1 - bits)
    q, r = divmod(abs(z), 1 << shift)
    half = 1 << (shift - 1)
    q += int(r > half or (r == half and q % 2))
    return sign | min(255 << bits, q + ((shift - minimum) << bits))


def message(c):
    k = c % SIGN
    group = (k + 895) // 1152
    return 0 if k == 0 or group >= 27 else 1 + 2 * group + (c >> 15)


def representative(m):
    if m == 0:
        return 0
    group, sign = divmod(m - 1, 2)
    return (9 * group + 2) * 128 + (sign << 15)


def narrow(wide, rep):
    magnitude = wide & 0x7FFFFFFF
    if magnitude > 0x7F800000:
        return (wide >> 16) | 64
    far = rep % SIGN != 0 and (rep % SIGN + 2048) <= magnitude >> 16
    up = (wide >> 31) == (rep >> 15) if far else (wide >> 16) & 1
    return (wide + 32767 + up) >> 16


def product_message(c):
    """Both zeros send 0. The other words send 1 for positive or 2 for negative."""
    return 0 if c % SIGN == 0 else 1 + (c >> 15)


def product_narrow(wide, product, tag):
    high, low = divmod(wide, 65536)
    if wide & 0x7FFFFFFF > 0x7F800000:
        return high | 64
    if low == 0x8000 and product == wide and tag:
        return high + int(tag - 1 == high >> 15)
    return high + int(low > 0x8000 or (low == 0x8000 and high % 2))


def preview(wide):
    """A band of nine exponents and the sign that would reverse an even tie."""
    exponent = (wide >> 23) & 255
    if not 18 <= exponent <= 254:
        return 0
    direction = (wide >> 31) ^ ((wide >> 16) & 1)
    return 2 * ((exponent - 18) // 9) + direction


def reply(c, hint):
    band, direction = divmod(hint, 2)
    return int(c >> 15 == direction and 0 < c % SIGN <= 128 * (9 * band + 2))


def preview_narrow(wide, bit):
    magnitude = wide & 0x7FFFFFFF
    if magnitude > 0x7F800000:
        return (wide >> 16) | 64
    up = (wide >> 16) & 1
    if magnitude >> 23 >= 18 and wide % 65536 == 0x8000:
        up ^= bit
    return (wide + 32767 + up) >> 16


def probe(a, b, c):
    """All probes have finite operands and nonzero exact sums."""
    exact = value(a) * value(b)
    product = rounded(exact, 23)
    z = exact + (value(c) << 133)
    wide, answer = rounded(z, 23), rounded(z, 7)
    got = narrow(wide, representative(message(c)))
    other = product_narrow(wide, product, product_message(c))
    decoded = preview_narrow(wide, reply(c, preview(wide)))
    if z == 0 or got != answer or other != answer or decoded != answer:
        raise ValueError(
            f"{a:04x} {b:04x} {c:04x} wide {wide:08x} product {product:08x}: "
            f"55 messages gave {got:04x}, 3 gave {other:04x}, "
            f"preview gave {decoded:04x}, want {answer:04x}"
        )
    return wide, answer


def factors(e, sign, other=False):
    # 160 * 244 = 39040 and 169 * 231 = 39039. The first product is the
    # midpoint above 128*e + 24. The gap is 2^(e-9) in units of 2^-133.
    a, b = (41, 103) if other else (32, 116)
    return sign | ((e - 1) * 128 + a), 127 * 128 + b


def collision(c, d):
    if c == 0 or (c ^ d) & SIGN:
        # The largest chosen addend is half a wide ulp here.
        small, large, e, other = d, c, 252, False
    else:
        small, large = sorted((c, d), key=lambda x: abs(value(x)))
        e = abs(value(large)).bit_length() - 1 + 9
        other = True
    sign = small & SIGN
    left = probe(*factors(e, sign), small)
    right = probe(*factors(e, sign, other), large)
    lower = sign | (128 * e + 24)
    midpoint = (lower << 16) + 0x8000
    if left != (midpoint, lower + 1) or right != (midpoint, lower):
        raise ValueError(f"failed collision for {c:04x} and {d:04x}: {left}, {right}")


def check_clique():
    # Construct the clique independently of the proposed group boundaries.
    powers = [1] + [(9 * g - 6) * 128 for g in range(1, 27)]
    if any(value(x) != 1 << (9 * g) for g, x in enumerate(powers)):
        raise ValueError("wrong powers of two")
    words = [0] + [x | sign for x in powers for sign in (0, SIGN)]
    if sorted(map(message, words)) != list(range(55)):
        raise ValueError("the encoder fails to separate the clique")

    def coarser(c):
        # Negative control: use ten exponent bins per group instead of nine.
        k = c % SIGN
        return 0 if k == 0 else 1 + 2 * ((k + 1023) // 1280) + (c >> 15)

    checked = merged = 0
    for c, d in combinations(words, 2):
        collision(c, d)
        checked += 1
        merged += coarser(c) == coarser(d)
    if checked != 1485 or merged != 6:
        raise ValueError(f"checked {checked} pairs, ten-bin encoder merged {merged}")
    return checked


def check_thresholds():
    # Where the original and substituted far tests disagree, no midpoint
    # can be reached. Check U/2 < |C| <= 255 U at the two extreme spacings.
    # The product grid argument in BFOne.isolate then excludes this interval.
    cells = probes = 0
    for k in range(1, INF):
        rep = representative(message(k))
        if rep and not k <= rep < INF:
            raise ValueError(f"bad representative for {k:04x}")
        first = k + 2048
        last = min(INF, rep + 2048 if rep else INF) - 1
        if first <= last:
            low = 1 << (116 + first // 128)
            high = 1 << (116 + last // 128)
            addend = value(k) << 133
            if 2 * addend <= high or addend > 255 * low:
                raise ValueError(f"unexplained far disagreement for {k:04x}")
            cells += last - first + 1

        # The first exponent where the addend fits half a wide ulp.
        t = 18 + (value(k) - 1).bit_length()
        for e in {min(t, 254), min(t - 1, 254), 18, 252, 254}:
            midpoint = ((128 * e + 24) << 16) + 0x8000
            for c in (k, k | SIGN):
                wide, _ = probe(*factors(e, 0), c)
                if (wide == midpoint) != (e >= t):
                    raise ValueError(f"midpoint reachability for {c:04x} at {e}")
                probes += 1
    if cells != 17_343_552 or probes != 312_822:
        raise ValueError(f"checked {cells} disagreement cells and {probes} probes")
    return probes


def check_boundaries():
    # Signed zeros, subnormal midpoints, infinity and a low-only NaN payload.
    for wide, expected in (
        (0, 0),
        (0x80000000, SIGN),
        (0x00008000, 0),
        (0x00018000, 2),
        (0x7F800000, INF),
        (0xFF800001, 0xFFC0),
    ):
        for m in range(55):
            if narrow(wide, representative(m)) != expected:
                raise ValueError(f"boundary {wide:08x} with message {m}")
        if product_narrow(wide, wide, 0) != expected:
            raise ValueError(f"product boundary {wide:08x}")
        for bit in (0, 1):
            if preview_narrow(wide, bit) != expected:
                raise ValueError(f"preview boundary {wide:08x} with reply {bit}")
    # Even when the low half looks like a midpoint, NaNs must be quieted.
    for tag in range(3):
        if product_narrow(0xFF808000, 0xFF808000, tag) != 0xFFC0:
            raise ValueError(f"wide NaN with product message {tag}")
    # Just below the overflow midpoint, the wide result hides the subtraction.
    if probe(0x7F60, 0x3F92, 0x8001) != (0x7F7F8000, 0x7F7F):
        raise ValueError("overflow midpoint")


def check_product():
    words = (0, 1, 0x8001)
    counts = Counter(product_message(c) for c in range(65536))
    if counts != {0: 2, 1: 32767, 2: 32767} or product_message(SIGN) != 0:
        raise ValueError(f"unexpected product message populations: {counts}")

    pairs = set()
    probes = no_message = no_test = 0
    # Zero ties down on the first row and up on the second. Each pair
    # of addends needs a distinction on at least one of the two rows.
    for a, b, midpoint, expected in (
        (0x3FC0, 0x3F83, 0x3FC48000, (0x3FC4, 0x3FC5, 0x3FC4)),
        (0x08E0, 0x3F94, 0x09018000, (0x0902, 0x0902, 0x0901)),
    ):
        product = rounded(value(a) * value(b), 23)
        answers = {c: probe(a, b, c) for c in words}
        if product != midpoint or tuple(answers.values()) != tuple(
            (midpoint, result) for result in expected
        ):
            raise ValueError(f"failed fixed-factor witness for {a:04x} {b:04x}")
        for c, d in combinations(words, 2):
            if answers[c] != answers[d]:
                if product_message(c) == product_message(d):
                    raise ValueError(f"merged product witnesses {c:04x}, {d:04x}")
                pairs.add((c, d))

        # Exhaust finite addends at each product and its negation. Compare
        # two broken decoders independently against the exact sum in probe.
        for sign in (0, SIGN):
            p = product | (sign << 16)
            for k in range(INF):
                for c in (k, k | SIGN):
                    wide, answer = probe(a | sign, b, c)
                    no_message += product_narrow(wide, p, 0) != answer
                    no_test += product_narrow(wide, wide, product_message(c)) != answer
                    probes += 1
    # The product and the sum can agree in their high halves. A decoder
    # comparing only those halves would increment this exact even tie.
    p = rounded(value(0x08A9) * value(0x3FE7), 23)
    wide, answer = probe(0x08A9, 0x3FE7, 0x0180)
    altered = product_narrow(wide, wide, product_message(0x0180))
    if (p, wide, answer, altered) != (0x09187F00, 0x09188000, 0x0918, 0x0919):
        raise ValueError("truncated product comparison escaped the even tie control")
    results = len(pairs), probes, no_message, no_test
    if results != (3, 261120, 26370, 542):
        raise ValueError(f"unexpected rounded product checks: {results}")
    return results


def check_previews():
    # At each wide word both answers occur. Its decoder must distinguish
    # the two replies, even if it interprets the bits differently elsewhere.
    rows = {}
    for e in range(18, 253, 9):
        for sign in (0, SIGN):
            lower = sign | (128 * e + 24)
            wide = (lower << 16) + 0x8000
            for c, up in ((0, 0), (sign | 1, 1)):
                if probe(*factors(e, sign), c) != (wide, lower + up):
                    raise ValueError(f"constant preview witness at {wide:08x}")
            rows[e, sign] = wide, lower

    # If two rows use one preview, a given c must differ from the zero
    # reply either in both rows or in neither. Force exactly one difference.
    same = opposite = 0
    for (e, s), (f, t) in combinations(rows, 2):
        if s == t:
            # Compensate the product gap at e. At f the same addend is hidden.
            c = s | (128 * (e - 15))
            if f < e + 9 or abs(value(c)) != 1 << (e - 9):
                raise ValueError(f"wrong compensating addend for {e} and {f}")
            same += 1
        else:
            c = s | 1
            opposite += 1
        left = probe(*factors(e, s, s == t), c)
        right = probe(*factors(f, t), c)
        w, x = rows[e, s]
        v, y = rows[f, t]
        if left != (w, x + (s != t)) or right != (v, y + (s == t)):
            raise ValueError(f"no preview conflict for {w:08x}, {v:08x}, {c:04x}")
    if (same, opposite) != (702, 729) or sorted(
        preview(w) for w, _ in rows.values()
    ) != list(range(54)):
        raise ValueError("incomplete preview separation")

    # Ignore parity, ignore the sign, or include the next band too early.
    for fault, a, b, c, wrong in (
        ("parity", 0x08E0, 0x3F94, 0x8001, 0),
        ("sign", 0x8940, 0x3F83, 0x8001, 0),
        ("band", 0x08A9, 0x3FE7, 0x0180, 2),
    ):
        wide, answer = probe(a, b, c)
        if preview_narrow(wide, reply(c, wrong)) == answer:
            raise ValueError(f"preview {fault} error escaped the control")
    return same + opposite


def main():
    counts = Counter(message(c) for c in range(65536))
    if [counts[m] for m in range(55)] != [5120, 256, 256] + [1152] * 52:
        raise ValueError(f"unexpected message populations: {counts}")
    pairs = check_clique()
    probes = check_thresholds()
    check_boundaries()
    # Moving the representative by two misses this odd midpoint.
    wide, answer = probe(0x08E0, 0x3F94, 0x8001)
    altered = narrow(wide, representative(message(0x8001)) + 2)
    if (wide, answer, altered) != (0x09018000, 0x0901, 0x0902):
        raise ValueError("changed representative escaped the odd midpoint control")
    collisions, samples, no_message, no_test = check_product()
    conflicts = check_previews()
    print(f"BF16 FMA: 55 messages, {pairs} collisions, {probes} threshold probes")
    print(
        f"BF16 FMA with rounded product: 3 messages, {collisions} fixed-factor "
        f"collisions, {samples} finite probes, {no_message} errors without the "
        f"message, {no_test} without the product test"
    )
    print(
        f"BF16 FMA with one-bit reply: 54 previews, {conflicts} conflicting pairs, "
        f"{probes} threshold probes"
    )


if __name__ == "__main__":
    main()
