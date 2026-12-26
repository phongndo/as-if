"""Post hoc recovery from the stock SciPy digit replies.

An observation is a prefix of the four recorded digit images. Observe
every returned row in these images. Derive additional boundary answers
or parity bits from the prescribed partition, without calling a filter.
"""

import base64
import gzip
import json
from collections import Counter
from io import BytesIO
from struct import iter_unpack

import line_codes
from record import require, unique_fields


def partial(labels, period):
    """Return forced cuts and the positions that could still go either way."""
    require(labels and labels[0] == 0 and period > 0, "first row must be fresh")
    cuts = holes = 0
    for j in range(1, len(labels)):
        fresh = labels[j] == j % period
        carry = labels[j] == labels[j - 1]
        require(fresh or carry, "inconsistent row label")
        if carry:
            if fresh:
                holes |= 1 << (j - 1)
            else:
                cuts |= 1 << (j - 1)
    return cuts, holes


def windows(n, period):
    """Gap j has bit j-1. Block zero needs no parity."""
    return tuple(
        ((1 << min(period, n - j)) - 1) << (j - 1) for j in range(period, n, period)
    )


def recover(known, holes, blocks, fresh_parities):
    """Reconstruct from the image reply and one fixed check bit per block."""
    cuts = known
    for mask, expected in zip(blocks, fresh_parities, strict=True):
        missing = mask & holes
        require(missing.bit_count() <= 1, "two hidden decisions in a block")
        if (mask & ~known).bit_count() % 2 != expected:
            require(missing, "parity conflict in resolved block")
            cuts |= missing
        holes &= ~mask
    require(not holes, "uncovered decisions")
    return cuts


def review(width, planes):
    """Compare the complete equivalence classes against the proposed decoder."""
    period = 1 << len(planes)
    total = 1 << (width - 1)
    require(all(len(column) == total for column in planes), "partial table")
    blocks = windows(width, period)
    count = Counter()
    union = maximum = 0
    for mask in range(total):
        output = tuple(col[mask] for col in planes)
        labels = [
            sum(((word >> j) & 1) << bit for bit, word in enumerate(output))
            for j in range(width)
        ]
        known, holes = partial(labels, period)
        # Restoring only the requested positions must suffice.
        require(known | (mask & holes) == mask, "incorrect pulse recovery")
        saved = [(block & ~mask).bit_count() % 2 for block in blocks]
        require(
            recover(known, holes, blocks, saved) == mask, "incorrect parity recovery"
        )
        union |= holes
        maximum = max(maximum, holes.bit_count())
        count[output, holes] += 1
    require(
        all(size == 1 << holes.bit_count() for (_, holes), size in count.items()),
        "hidden choices are not independent",
    )
    require(
        union.bit_count() == max(0, width - period)
        and maximum == (width - 1) // period,
        "wrong worst-case cost",
    )
    return len(count), maximum, union.bit_count()


def main():
    data = json.loads(line_codes.ARCHIVE.read_bytes(), object_pairs_hook=unique_fields)
    line_codes.verify(data)
    with gzip.GzipFile(
        fileobj=BytesIO(base64.b64decode(data["responses"], validate=True))
    ) as src:
        packed = src.read(10 * line_codes.PARTITIONS + 1)
    # Skip the separately acquired certificate. Each plane stores a
    # little-endian row vector for every mask, in ascending mask order.
    step = 2 * line_codes.PARTITIONS
    planes = [
        tuple(x for (x,) in iter_unpack("<H", packed[i : i + step]))
        for i in range(step, len(packed), step)
    ]
    print(
        "Stock digit replies, all 32768 prescribed partitions. Extra bits are simulated."
    )
    print("images,distinct_replies,max_pulses_or_parity_bits,fixed_positions")
    for depth in range(len(planes) + 1):
        print(depth, *review(line_codes.N, planes[:depth]), sep=",")


if __name__ == "__main__":
    main()
