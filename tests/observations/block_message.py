"""Preserve a sparse mask with one private bit per occupied block.

The public field is zero precisely at ordinary positions. Tags are in
[0, q). Nonempty groups can use only [1, q) for their public symbols.
See real/AsIfReal/BlockEscape.lean for the range and inverse arguments.
"""

import itertools

from nan_message import require

TAGS = 1 << 23


def fields(tags, q):
    """Escape zero without converting the packet to a large integer."""
    t = len(tags)
    if not t or t * (t + 1) > q or not all(0 <= a < q for a in tags):
        raise ValueError("invalid group")
    if 0 not in tags:
        return list(tags), 0
    j = tags.index(0)
    seen = set(tags)
    c = next(a for a in range(1, t + 1) if a not in seen)
    # Consume the zero at j. Its position will be in the header, so
    # that space can hold the original first tag.
    labels = [a or c for a in tags]
    labels[j] = labels[0]
    labels[0] = j * (t + 1) + c
    return labels, 1


def restore(labels, bit, q):
    t = len(labels)
    if not t or t * (t + 1) > q or not all(0 < u < q for u in labels):
        raise ValueError("invalid public labels")
    if bit == 0:
        return list(labels)
    j, c = divmod(labels[0], t + 1)
    if bit != 1 or j >= t or c == 0:
        raise ValueError("invalid escape")
    tags = [0 if a == c else a for a in labels]
    tags[0] = tags[j]
    tags[j] = 0
    return tags


def encode(tags, width, q):
    """Encode consecutive blocks with independent public maps."""
    if width < 1:
        raise ValueError("empty block width")
    public = []
    message = 0
    for i in range(0, len(tags), width):
        block = tags[i : i + width]
        used = [a for a in block if a is not None]
        if not used:
            public.extend([0] * len(block))
            continue
        row, bit = fields(used, q)
        message = 2 * message + bit
        it = iter(row)
        public.extend(next(it) if a is not None else 0 for a in block)
    return public, message


def decode(public, message, width, q):
    if width < 1:
        raise ValueError("empty block width")
    out = [None] * len(public)
    for i in reversed(range(0, len(public), width)):
        block = public[i : i + width]
        used = [u for u in block if u]
        if used:
            message, bit = divmod(message, 2)
            it = iter(restore(used, bit, q))
            out[i : i + len(block)] = [next(it) if u else None for u in block]
    if message:
        raise ValueError("unused bits")
    return out


def check(tags, width, q):
    public, m = encode(tags, width, q)
    count = len({i // width for i, a in enumerate(tags) if a is not None})
    require(0 <= m < 1 << count, "private cost")
    require([(u == 0) for u in public] == [(a is None) for a in tags], "damaged mask")
    require(decode(public, m, width, q) == list(tags), "block inverse")


def self_test():
    total = 0
    # Exhaust the exact alphabet boundaries, including a partial last
    # block, all masks, and empty blocks with no private message.
    for width in (1, 2, 3):
        q = width * (width + 1)
        for row in itertools.product([None, *range(q)], repeat=4):
            check(row, width, q)
            total += 1

    # The lower bound is attained by this encoder. One public vector
    # conceals all choices of the private bits, simultaneously.
    for width in (1, 2, 4, 8):
        # Each occupied block has exactly one tag. Its two possible
        # inputs have the same public representation.
        values = set()
        for bits in itertools.product((0, 1), repeat=8):
            tags = [a for v in bits for a in [v, *([None] * (width - 1))]]
            out, message = encode(tags, width, TAGS)
            require(out == [1, *([0] * (width - 1))] * 8, "bad collision")
            values.add(message)
        require(len(values) == 256, "private bits merged")

    count = 0
    for t in range(1, 33):
        for j in range(t):
            for missing in range(1, t + 1):
                row = list(range(1, missing)) + [TAGS - 1] * (t - missing)
                row.insert(j, 0)
                labels, flag = fields(row, TAGS)
                require(divmod(labels[0], t + 1) == (j, missing), "wrong header")
                require(flag and restore(labels, flag, TAGS) == row, "tag loss")
                count += 1
        for marker in (None, 0, 1, 1 << 22, TAGS - 1):
            for width in (1, 2, 3, 5, 8, 16, 32):
                check([marker, None, 0, 1] * 8, width, TAGS)
                check([marker] * t, width, TAGS)
    for row, bit, q in (
        ([0], 1, 2),
        ([3, 1], 1, 6),
        ([6, 1], 1, 7),
        ([1], 2, 2),
    ):
        try:
            restore(row, bit, q)
        except ValueError:
            continue
        raise ValueError("bad header accepted")
    return total, count
