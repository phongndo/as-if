"""Test the BF16 preview and reply tradeoff with finite integer witnesses.

The decoder sends a preview of the wide FMA word. The encoder replies
using only the preview and the BF16 addend. With k previews and m+1 reply
symbols, the sharp condition is k*m >= 54. Slot zero is the empty reply.
The upper check uses contiguous blocks. The lower check allows arbitrary
sets of rows to share a preview and examines their actual collision graph.
"""

from itertools import combinations, product
from typing import TYPE_CHECKING

if TYPE_CHECKING or __package__:
    from tests.llvm import bfone_message as bf
else:
    import bfone_message as bf

ROWS = tuple(range(54))


def blocks(k, m):
    """Group the 27 positive directions first, followed by the 27 negative."""
    if type(k) is not int or type(m) is not int or min(k, m) <= 0:
        raise ValueError("positive integer preview count and block width required")
    groups = [ROWS[i : i + m] for i in range(0, len(ROWS), m)]
    if len(groups) > k:
        raise ValueError("too few previews")
    return groups


def send(tag, start, width):
    """The first eligible row of this sign in the block, as a one-based slot."""
    if not tag:
        return 0
    band, sign = divmod(tag - 1, 2)
    first = max(start, 27 * sign + band)
    if first >= min(start + width, 27 * (sign + 1)):
        return 0
    return first - start + 1


def receive(row, start, slot):
    first = start + slot - 1
    return int(slot != 0 and first // 27 == row // 27 and first <= row)


def reply_table():
    """Compare every raw addend at every row with the independent one-bit rule.

    That rule numbers the rows by interleaving the two directions. Check
    that every addend assigned the same tag has the same entire table.
    """
    hints = [2 * (row % 27) + row // 27 for row in ROWS]
    table = {}
    entries = 0
    for c in range(65536):
        tag = bf.message(c)
        bits = bytes(bf.reply(c, hint) for hint in hints)
        if table.setdefault(tag, bits) != bits:
            raise ValueError(f"different replies at tag {tag}, addend {c:04x}")
        entries += len(bits)
    if sorted(table) != list(range(55)) or entries != 3_538_944:
        raise ValueError("incomplete reply table")
    return table, entries


def check_block(group, width, table):
    for tag, bits in table.items():
        target = bits[group[0] : group[-1] + 1]
        slot = send(tag, group[0], width)
        if slot != target.find(b"\x01") + 1:
            raise ValueError(f"wrong first slot for tag {tag} in {group}")
        if bytes(receive(row, group[0], slot) for row in group) != target:
            raise ValueError(f"wrong reply for tag {tag} in {group}")


def power(band, sign):
    """Signed 2^(9*band) in units of 2^-133."""
    return (sign << 15) | (1 if band == 0 else 128 * (9 * band - 6))


def observations():
    """A partial table of attainable answers. Missing entries give no edge."""
    table = {}
    for row in ROWS:
        sign, g = divmod(row, 27)
        e = 18 + 9 * g
        lower = (sign << 15) | (128 * e + 24)
        midpoint = (lower << 16) + 0x8000
        if bf.preview(midpoint) != 2 * g + sign:
            raise ValueError(f"wrong direction or band at row {row}")
        cases = [(0, False)]
        cases.extend((power(j, s), False) for j in range(g + 1) for s in (0, 1))
        if g < 26:
            cases.append((power(g + 1, sign), True))
        answers = {}
        for c, compensate in cases:
            factors = bf.factors(e, sign << 15, compensate)
            wide, answer = bf.probe(*factors, c)
            if wide != midpoint or answer not in (lower, lower + 1) or c in answers:
                raise ValueError(f"bad witness at row {row}, addend {c:04x}")
            answers[c] = answer
        table[row] = answers
    count = sum(map(len, table.values()))
    if count != 1618:
        raise ValueError(f"observed {count} witnesses")
    return table, count


def check_subset(group, table):
    """Exhibit |group|+1 mutually confusable addends for one preview."""
    chosen = [0]
    for sign in (0, 1):
        bands = sorted(row % 27 for row in group if row // 27 == sign)
        if bands:
            chosen.append(power(0, sign))
            # Each successor fills one selected product gap exactly and
            # is hidden at the next selected row, even across skipped bands.
            chosen.extend(power(g + 1, sign) for g in bands[:-1])
    if len(set(chosen)) != len(group) + 1:
        raise ValueError(f"wrong clique size for {group}")
    for c, d in combinations(chosen, 2):
        if not any(
            c in table[row] and d in table[row] and table[row][c] != table[row][d]
            for row in group
        ):
            raise ValueError(f"missing edge {c:04x}, {d:04x} for {group}")


def check_budgets():
    for k, m in ((0, 54), (54, 0), (-1, -54), (True, 54), (1, 54.0)):
        try:
            blocks(k, m)
        except ValueError as error:
            if "positive integer" not in str(error):
                raise
            continue
        raise ValueError(f"accepted invalid budget {k}, {m}")
    for k, m in product(range(1, 56), repeat=2):
        try:
            blocks(k, m)
        except ValueError as error:
            if k * m >= 54 or str(error) != "too few previews":
                raise
        else:
            if k * m < 54:
                raise ValueError(f"accepted insufficient budget {k}, {m}")


def controls(table):
    # With a block crossing the sign boundary, dropping the sign check
    # would incorrectly select both rows from a single positive slot.
    slot = send(1, 26, 2)
    if slot != 1 or not receive(26, 26, slot) or receive(27, 26, slot):
        raise ValueError("reply crossed signs")
    # The hidden power and its successor agree at row 2. Removing the
    # compensating product at row 0 must destroy their only witness here.
    damaged = {i: table[i].copy() for i in (0, 2)}
    del damaged[0][power(1, 0)]
    try:
        check_subset((0, 2), damaged)
    except ValueError as error:
        if "missing edge 0001, 0180" not in str(error):
            raise
    else:
        raise ValueError("accepted an incomplete clique")


def main():
    check_budgets()
    replies, entries = reply_table()
    table, witnesses = observations()
    groups = set()
    widths = 0
    for m in range(1, 55):
        k = (54 + m - 1) // m
        parts = blocks(k, m)
        if len(parts) != k or tuple(i for group in parts for i in group) != ROWS:
            raise ValueError(f"incomplete partition at width {m}")
        for group in parts:
            check_block(group, m, replies)
            groups.add(group)
        widths += 1
    # Also test noncontiguous classes for every possible preview count.
    for k in range(1, 55):
        groups.update(ROWS[i::k] for i in range(k))
    small = 0
    for size in range(1, 4):
        for group in combinations(ROWS, size):
            check_subset(group, table)
            small += 1
    large = 0
    for group in sorted(groups):
        if len(group) > 3:
            check_subset(group, table)
            large += 1
    if (widths, small, large) != (54, 26289, 268):
        raise ValueError(f"incomplete frontier checks: {widths}, {small}, {large}")
    controls(table)
    print(
        f"BF16 FMA preview frontier: {widths} block widths, {entries} reply entries, "
        f"{witnesses} witness observations, {small} small subsets"
    )


if __name__ == "__main__":
    main()
