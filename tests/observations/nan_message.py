"""Exact raw word costs with public bits of the Apple slot permutation.

Apple logf has one common output on NaNs and negative nonzero arguments.
For the joint T4 prediction, sinf marks all NaNs and both infinities.
The logf marker inputs are a subset with the same required answers, and
unmarked results pass through. Thus one message suffices for both whenever
it separates the sinf marker answers. No capture is read here.

The small model enumerates every linear view up to a change of basis.
The full-width histogram counts coordinate subsets only.
"""

import argparse
import itertools
import math
from collections import Counter
from dataclasses import dataclass


def require(test, message):
    if not test:
        raise ValueError(message)


def low(n):
    return (1 << n) - 1


@dataclass(frozen=True)
class Format:
    payload: int
    exponent: int
    offset: int

    @property
    def width(self):
        return 2 + self.payload + self.exponent

    @property
    def inf(self):
        return low(self.exponent) << (self.payload + 1)

    def slot(self, x):
        # XOR exponent-1 high exponent bits and the sign with a
        # contiguous group of low payload bits. This is its own inverse.
        group = (x >> self.offset) & low(self.exponent)
        return x ^ (group << (self.payload + 2))

    def answer(self, x, *, t4=False):
        """Required tag on the common output, or None outside that fiber."""
        magnitude = x & low(self.width - 1)
        if magnitude > self.inf:
            return (x >> (self.width - 1) << self.payload) | (x & low(self.payload))
        if t4:
            return 1 << self.payload if magnitude == self.inf else None
        if x > 1 << (self.width - 1):
            return 0
        return None

    def cost(self, mask, *, t4=False):
        # Low exponent and quiet bits do not carry tag information.
        p, e = self.payload, self.exponent
        high = mask >> (p + 2)
        tail = (mask & low(p)) | ((high & low(e - 1)) << self.offset)
        rank = tail.bit_count() + (high >> (e - 1))
        # All exponent bits can be recovered exactly when the low one and
        # both members of every XOR pair for the others are visible.
        need = (low(e - 1) << self.offset) | (low(e) << (p + 1))
        extra = extra_symbol(
            rank,
            mask & need == need,
            bool(mask >> (self.width - 1)),
            bool(mask & (1 << p)),
            t4=t4,
        )
        return (1 << (p + 1 - rank)) + extra


def extra_symbol(rank, exponent_known, top, quiet, *, t4=False):
    if t4:
        # +Inf adds the negative canonical tag only if its quiet counterpart
        # shares the view but the negative quiet NaN belongs to another view.
        return int(top and not quiet)
    return int(rank != 0 and (not exponent_known or (top and not quiet)))


def optimum(tag_bits, width, budget):
    if budget == 0:
        return 1 << tag_bits
    if budget == width:
        return 1
    return (1 << max(0, tag_bits - budget)) + 1


def t4_optimum(tag_bits, budget):
    # At exactly tag_bits, full rank puts quiet in the tag span. A nonzero
    # column doubles the cost and a zero column gives the +Inf collision.
    return 2 if budget == tag_bits else 1 << max(0, tag_bits - budget)


def rank(columns):
    pivots = {}
    for c in columns:
        while c:
            bit = c.bit_length()
            if bit not in pivots:
                pivots[bit] = c
                break
            c ^= pivots[bit]
    return len(pivots)


def columns(fmt, rows):
    """Map input unit vectors through slot() and the supplied parity rows."""
    return [
        sum(
            ((fmt.slot(1 << i) & row).bit_count() & 1) << j
            for j, row in enumerate(rows)
        )
        for i in range(fmt.width)
    ]


def contains(span, x):
    return rank(span) == rank([*span, x])


def preimages(source, offset, target):
    """Number of source coefficient vectors landing in offset + span(target).

    The map into the quotient has rank rank(source + target) - rank(target).
    Every attainable coset has the same number of preimages.
    """
    joined = [*source, *target]
    if not contains(joined, offset):
        return 0
    return 1 << (len(source) + rank(target) - rank(joined))


def apple_parities(fmt, rows):
    """Exact logf alphabet for arbitrary public parities of the slot.

    Center the public labels at +infinity. Quiet and signaling NaNs occupy
    at most two cosets of the projected tag space. Only 0, sign and quiet
    can be missing a signaling tag or already contain the canonical tag.
    Check these labels individually. For each remaining coset it suffices
    to count ordinary negative inputs anywhere in its remaining labels.
    """
    p = fmt.payload
    bits = columns(fmt, rows)
    sign, quiet = bits[-1], bits[p]
    tags = [*bits[:p], sign]
    width = rank(tags)
    size = 1 << (p + 1 - width)
    delta = 0
    for bit in bits[p + 1 : -1]:
        delta ^= bit

    def ordinary(offset, target):
        # All negative words less the all-ones exponent slice, plus
        # negative infinity and minus negative zero.
        shift = offset ^ sign
        return (
            preimages(bits[:-1], shift, target)
            - preimages(bits[: p + 1], shift, target)
            + int(contains(target, shift))
            - int(contains(target, shift ^ delta))
        )

    special = {h: ordinary(h, []) for h in {0, sign, quiet}}
    best = 1
    for offset in {0, quiet}:
        # If the quiet bit vanishes, a signaling tag is already present
        # in its quiet copy. Otherwise the two sets at one label are disjoint.
        merged = contains(tags, offset)
        n = size * (int(contains(tags, offset ^ quiet)) + int(merged and quiet != 0))
        count = ordinary(offset, tags)
        labels = 1 << width
        for h, seen in special.items():
            if not contains(tags, h ^ offset):
                continue
            missing = (int(h == 0) + int(h == sign)) if quiet else 0
            best = max(best, n - missing + int(seen > 0 and h != quiet))
            count -= seen
            labels -= 1
        require(count >= 0 and (labels > 0 or count == 0), "coset accounting")
        if labels:
            best = max(best, n + int(count > 0))
    return best


def t4_parities(fmt, rows):
    """Exact joint alphabet from projected columns, without listing tags."""
    bits = columns(fmt, rows)
    sign, quiet = bits[-1], bits[fmt.payload]
    tags = [sign, *bits[: fmt.payload]]
    r = rank(tags)
    size = 1 << (len(tags) - r)
    if not quiet:
        # +Inf shares the view of the positive quiet NaN with zero payload.
        return size + int(bool(sign))
    if rank([*tags, quiet]) > r:
        # The quiet and signaling halves occupy disjoint public views.
        return size
    # Two disjoint tag classes share each view. Replacing +Inf's answer
    # can shrink only one bucket, and nonzero quiet ensures at least two.
    return 2 * size


def spaces(n):
    """One reduced basis per subspace. Each row pivots on its top bit."""
    if n == 0:
        yield ()
        return
    for rows in spaces(n - 1):
        yield rows
        pivots = sum(1 << (r.bit_length() - 1) for r in rows)
        for row in range(1 << (n - 1), 1 << n):
            if not row & pivots:
                yield (*rows, row)


def capacity(words, rows):
    # A separate codebook for each public view is free. A codeword
    # may be reused precisely where the reference value is unchanged.
    by_view = {}
    for slot, answer in words:
        view = tuple((slot & row).bit_count() & 1 for row in rows)
        by_view.setdefault(view, set()).add(answer)
    return max(map(len, by_view.values()))


def distribution(fmt, *, t4=False):
    """Count all slot masks by (number of public bits, required alphabet).

    An XOR pair can contribute zero, one or two public bits. The last
    two cases give exactly one independent payload bit. Singletons
    contribute one each. Keep the sign mixture, quiet bit and low
    exponent bit separate since they affect the extra symbol.
    """
    pairs, singles = fmt.exponent - 1, fmt.payload - fmt.exponent + 1
    histogram = Counter()
    for both in range(pairs + 1):
        for one in range(pairs - both + 1):
            mult = math.comb(pairs, both) * math.comb(pairs - both, one) * (1 << one)
            for bits in range(singles + 1):
                for top, q, least in itertools.product((0, 1), repeat=3):
                    size = 2 * both + one + bits + top + q + least
                    rank = both + one + bits + top
                    extra = extra_symbol(rank, both == pairs and least, top, q, t4=t4)
                    cost = (1 << (fmt.payload + 1 - rank)) + extra
                    histogram[size, cost] += mult * math.comb(singles, bits)
    return histogram


def small():
    fmt = Format(2, 2, 0)
    rows = [(fmt.slot(x), fmt.answer(x)) for x in range(1 << fmt.width)]
    words = [(s, a) for s, a in rows if a is not None]
    require(len(words) == 31 + 7, "small log domain")
    require(
        len(set(rows)) == 64 and all(fmt.slot(s) == x for x, (s, _) in enumerate(rows)),
        "slot map",
    )
    marker = [
        (fmt.slot(x), tag)
        for x in range(1 << fmt.width)
        if (tag := fmt.answer(x, t4=True)) is not None
    ]
    require(len(marker) == 16, "small T4 marker domain")
    distinct = set()
    counts, best, joint = Counter(), {}, {}
    masks, t4_masks = Counter(), Counter()
    for basis in spaces(fmt.width):
        k = len(basis)
        span = {0}
        for row in basis:
            span |= {w ^ row for w in span}
        require(len(span) == 1 << k, "dependent parity rows")
        distinct.add(frozenset(span))
        m = capacity(words, basis)
        n = capacity(marker, basis)
        require(apple_parities(fmt, basis) == m, f"Apple parities {basis}")
        require(t4_parities(fmt, basis) == n, f"T4 parities {basis}")
        counts[k] += 1
        best[k] = min(m, best.get(k, m))
        joint[k] = min(n, joint.get(k, n))
        if all(r.bit_count() == 1 for r in basis):
            mask = sum(basis)
            masks[k, m] += 1
            t4_masks[k, n] += 1
            require(fmt.cost(mask) == m, f"small mask {mask:06b}")
            require(fmt.cost(mask, t4=True) == n, f"small T4 mask {mask:06b}")
    require(
        [counts[k] for k in range(7)] == [1, 63, 651, 1395, 651, 63, 1], "row spaces"
    )
    require(len(distinct) == sum(counts.values()), "duplicate row space")
    require(masks == distribution(fmt), "small histogram")
    require(t4_masks == distribution(fmt, t4=True), "small T4 histogram")
    answers = [best[k] for k in range(7)]
    require(answers == [optimum(3, 6, k) for k in range(7)], "linear minimum")
    paired = [joint[k] for k in range(7)]
    require(paired == [t4_optimum(3, k) for k in range(7)], "T4 linear minimum")
    # Hide only the quiet bit. A negative quiet NaN and -infinity
    # project to the same slot bits, with different reference tags.
    pair = 0b111100, 0b111000
    require(
        fmt.slot(pair[0]) ^ fmt.slot(pair[1]) == 4
        and [fmt.answer(x) for x in pair] == [4, 0],
        "infinity witness",
    )
    # Dropping +Inf falsely makes a sign-bearing bit as good as a payload
    # bit. Mixing quiet into that payload bit can erase its entire benefit.
    missing = [(s, a) for s, a in marker if s != fmt.slot(fmt.inf)]
    require(
        capacity(missing, (32,)) == 4
        and capacity(marker, (32,)) == 5
        and capacity(missing, (1, 2, 32)) == 1
        and capacity(marker, (1, 2, 32)) == 2,
        "T4 missing positive infinity",
    )
    require(
        capacity(marker, (1,)) == capacity(marker, (1, 4)) == 4
        and capacity(marker, (1 ^ 4,)) == 8,
        "T4 mixed quiet and payload",
    )
    print(
        f"NaN messages small linear={sum(counts.values())} masks={sum(masks.values())} minimum={','.join(map(str, answers))}"
    )
    print(
        f"T4 joint small linear={sum(counts.values())} masks={sum(t4_masks.values())} minimum={','.join(map(str, paired))}"
    )


def large(table):
    fmt = Format(22, 8, 4)
    hist = distribution(fmt)
    joint = distribution(fmt, t4=True)
    prefix = []
    for k in range(33):
        mask = low(k) << (32 - k)
        row = []
        for t4, counts in ((False, hist), (True, joint)):
            count = {m: n for (size, m), n in counts.items() if size == k}
            require(sum(count.values()) == math.comb(32, k), f"mask count at {k}")
            m = min(count)
            want = t4_optimum(23, k) if t4 else optimum(23, 32, k)
            require(m == want, f"coordinate minimum at {k}, T4={t4}")
            c = fmt.cost(mask, t4=t4)
            row.extend((m, count[m], c, (c - 1).bit_length()))
            if t4:
                rows = [1 << i for i in range(32 - k, 32)]
                require(c == t4_parities(fmt, rows), f"T4 prefix rank at {k}")
            else:
                prefix.append(c)
        if table:
            print(k, *row)

    # For an eight-bit view to attain the minimum, all chosen bits must
    # be independent on quiet NaNs. Choose at most one of each duplicate
    # pair and neither of the constant bits. The other 16 are independent.
    def count_best(singles):
        return sum(math.comb(7, j) * 2**j * math.comb(singles, 8 - j) for j in range(8))

    require(hist[8, 32769] == count_best(16) == 3_520_070, "optimal byte masks")
    # To fit exactly 15 bits on T4, also exclude the top slot bit.
    require(joint[8, 32768] == count_best(15) == 2_476_905, "optimal T4 byte masks")
    require(
        fmt.cost(0xFF000000) == 32769 and fmt.cost(0x00FF0000) == 131073,
        "two unequal views of the same width",
    )
    # For every nonempty prefix up to 27 bits the second input is a
    # finite negative word occupying the same prefix as a negative NaN.
    a, b = 0xFFC00000, 0xFEC00010
    require(fmt.slot(a) ^ fmt.slot(b) == 16 and fmt.answer(b) == 0, "prefix witness")
    require(
        fmt.answer(a) == 1 << 22 and fmt.cost(low(32) ^ (1 << 22)) == 2, "sign witness"
    )
    # A repeated row never supplies an extra bit. A mixed row can
    # have rank one on quiet inputs while still requiring every tag.
    for cost in (apple_parities, t4_parities):
        require(cost(fmt, [0, 1, 1]) == cost(fmt, [1]) < 1 << 23, "dependent rows")
        require(cost(fmt, [1 << 22 | 1]) == 1 << 23, "mixed quiet parity")
        for k in range(33):
            for start in (0, 32 - k):
                mask = low(k) << start
                rows = [1 << i for i in range(start, start + k)]
                require(
                    cost(fmt, rows) == fmt.cost(mask, t4=cost == t4_parities),
                    "parity prefix",
                )
    high, low_byte = fmt.cost(0xFF000000, t4=True), fmt.cost(255, t4=True)
    require((high, low_byte) == (32769, 32768), "T4 public byte choice")
    require(
        fmt.slot(fmt.inf) >> 24 == fmt.slot(0x7FC00000) >> 24 == 127
        and fmt.slot(a) >> 24 == 255
        and fmt.answer(0x7FC00000, t4=True) == 0
        and all(fmt.answer(x, t4=True) == 1 << 22 for x in (fmt.inf, 0xFF800000, a)),
        "T4 positive infinity witness",
    )
    print(
        f"NaN messages binary32 masks={sum(hist.values())} optimal_batch_masks={hist[8, 32769]} prefix={','.join(map(str, prefix))}"
    )
    print(
        f"T4 joint binary32 masks={sum(joint.values())} optimal_byte_masks={joint[8, 32768]} batch={high} low_byte={low_byte}"
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--table",
        action="store_true",
        help="budget, then minimum, attaining masks, prefix alphabet and bits for Apple then T4",
    )
    parser.add_argument(
        "--rows",
        nargs="+",
        type=lambda s: int(s, 16),
        metavar="HEX",
        help="one 32-bit hex mask per public parity of the slot word",
    )
    args = parser.parse_args()
    if args.rows:
        if not all(0 <= n < (1 << 32) for n in args.rows):
            parser.error("row outside a 32-bit slot")
        fmt = Format(22, 8, 4)
        print(
            f"rank={rank(args.rows)} Apple={apple_parities(fmt, args.rows)} T4={t4_parities(fmt, args.rows)}"
        )
    else:
        small()
        large(args.table)
