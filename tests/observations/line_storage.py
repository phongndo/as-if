"""Independent finite checks of two things a buffered filter must remember.

For a row, compare literal reflected sums with the predicted partition of
binary inputs. For a vertical strip, enumerate actual final writers, including
all small layouts with congruent aliases. No SciPy dependency or timing.
"""

from collections import Counter
from itertools import product
from math import comb, gcd
from struct import pack


def require(condition, message):
    if not condition:
        raise ValueError(message)


def distinct(n, size):
    """Number of different output rows on +0 and +1, before rounding."""
    g = gcd(n, size)
    h, t = g // 2, n // g
    # A reflected pair occupies 2t places. The two constant patterns
    # can trade places while preserving the number set to one.
    mixed = (1 << (2 * t)) - 2
    options = sum(comb(h, k) * mixed ** (h - k) * (k + 1) for k in range(h + 1))
    return (1 << t) * options


def signature(row, size):
    """Predict a fiber and its multiplicity from just one input."""
    g = gcd(len(row), size)
    h = g // 2
    key = [row[h::g]]
    uniform = ones = 0
    for i in range(h):
        pair = row[i::g] + row[g - i - 1 :: g]
        if all(pair) or not any(pair):
            uniform += 1
            ones += pair[0]
            key.append(None)
        else:
            key.append(pair)
    return (tuple(key), ones), comb(uniform, ones)


def reflected(n, size):
    """Count directly, including repetitions at both ends. No rolling sum."""
    radius = size // 2
    seen = {}
    inputs = Counter()
    signatures = set()
    for row in product(range(2), repeat=n):
        period = row + row[::-1]
        padded = [period[i % (2 * n)] for i in range(-radius, n + radius)]
        sums = bytes(sum(padded[i : i + size]) for i in range(n))
        item = signature(row, size)
        require(seen.setdefault(sums, item) == item, "one output, two signatures")
        signatures.add(item[0])
        inputs[sums] += 1
    require(
        len(signatures) == len(seen) == distinct(n, size),
        "wrong image size or split signature",
    )
    require(
        (len(seen) == 1 << n) == (gcd(n, size) <= 3),
        "wrong binary injectivity criterion",
    )
    for output, (_, multiplicity) in seen.items():
        require(inputs[output] == multiplicity, "wrong fiber size")
    if size <= 7:
        rounded = {pack("<f", i / size) for i in range(size + 1)}
        require(len(rounded) == size + 1, "rounded counts collided")
    return sum(inputs.values()), len(seen), max(inputs.values())


def cap(page, width, height):
    """Largest strip whose every possible conflicting pair stays ordered."""
    return min([width, *(1 + (d * width - 1) % page for d in range(1, height))])


def layouts(offsets, page):
    """Represent each physical word by the offset of its first writer."""

    def visit(index, mapping):
        if index == len(offsets):
            yield mapping
            return
        addr = offsets[index]
        for label in (*sorted(set(mapping)), addr):
            if (addr - label) % page == 0:
                yield from visit(index + 1, (*mapping, label))

    yield from visit(0, ())


def scatter(page, width, height, strip):
    """Store distinct labels. Agreement then implies agreement on every image."""
    cells = list(product(range(height), range(strip)))
    offsets = [r * width + c for r, c in cells]
    columns = sorted(range(len(cells)), key=lambda i: cells[i][::-1])
    safe = True
    tried = 0
    for addresses in layouts(offsets, page):
        stock = {addresses[i]: i for i in columns}
        trial = {addr: i for i, addr in enumerate(addresses)}
        safe &= stock == trial
        tried += 1
    require(safe == (strip <= cap(page, width, height)), "wrong safe strip")
    return tried, int(not safe)


def repeat_page(page, width, height):
    """One duplicated whole page must suffice at the first unsafe width."""
    gap = cap(page, width, height)
    require(gcd(width, page) <= gap <= width, "common divisor shortcut")
    if gap == width:
        return 0
    d = next(d for d in range(1, height) if (d * width - gap) % page == 0)
    first = gap // page
    second = d * width // page
    require(first < second, "same page")
    # Check which cells can hit this particular physical word. Other
    # words on these pages may alias too. No other pages share storage.
    hits = []
    for virtual in (first, second):
        r, c = divmod(virtual * page + gap % page, width)
        if r < height and c <= gap:
            hits.append((r, c))
    require(hits == [(0, gap), (d, 0)], "missing inversion")
    return 1


def main():
    rows = replies = biggest = 0
    cases = [*product(range(1, 12), range(1, 26, 2)), (14, 7), (15, 5)]
    for n, size in cases:
        count, image, worst = reflected(n, size)
        rows += count
        replies += image
        biggest = max(biggest, worst)
    require(distinct(5, 5) == 30 and distinct(7, 7) == 108, "small alphabets")
    # At the stock cut for 2,000 columns and size five, fifteen
    # independent binary lines need all 30,000 bits in the worst case.
    image = distinct(2000, 5)
    require(
        image == (1 << 2000) - (1 << 400) and (image**15 - 1).bit_length() == 30000,
        "wrong fixed-length message",
    )
    total = unsafe = strips = 0
    for page, width, height in product(range(1, 7), range(1, 7), range(1, 9)):
        for strip in range(1, min(width, 8 // height) + 1):
            count, bad = scatter(page, width, height, strip)
            strips += 1
            total += count
            unsafe += bad
    inversions = sum(
        repeat_page(p, w, h)
        for p, w, h in product(range(1, 17), range(1, 33), range(1, 21))
    )
    require(
        [cap(1024, w, h) for h, w in ((32, 1025), (32, 1028), (32, 1537), (128, 1280))]
        == [1, 4, 2, 256],
        "page regressions",
    )
    print(
        f"Line storage checked {rows} rows, {replies} outputs, largest fiber {biggest}, "
        f"{strips} strips, {total} layouts, {unsafe} unsafe strips, "
        f"{inversions} whole-page inversions"
    )


if __name__ == "__main__":
    main()
