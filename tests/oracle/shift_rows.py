"""Read the shift experiment in both directions.

For each entry point and high byte the driver partitions inputs by a
triple of site sets. In a second table each input belongs to a vector
of failed rows, with zeros for all other entries. The projection of
each column must recover its failed rows, including the first input
and the sum of the input words. A joint row is one feasible batch of
tests. Treating the columns as independent would invent batches.
"""

import hashlib
import re
from collections import defaultdict
from dataclasses import dataclass
from typing import NamedTuple

import scalar_record
import scalar_words as scalar
from scalar_words import ENTRY, require


class Counts(NamedTuple):
    count: int
    first: int
    total: int


def combine(rows):
    return Counts(
        sum(r.count for r in rows),
        min(r.first for r in rows),
        sum(r.total for r in rows),
    )


class Trace(NamedTuple):
    reached: int
    negative: int
    overflow: int

    @property
    def bad(self):
        return self.negative | self.overflow


def decimal(raw):
    require(re.fullmatch(r"0|[1-9][0-9]*", raw), "malformed count")
    return int(raw)


def number(raw, width):
    require(len(raw) == width and re.fullmatch("[0-9a-f]+", raw), "malformed word")
    return int(raw, 16)


def parse_trace(words, size):
    width = 16 * ((size + 63) // 64)
    t = Trace(*(number(s, width) for s in words))
    require(t.reached < 1 << size and not t.bad & ~t.reached, "bad reach mask")
    # Two different evaluations of a site can fail in different ways.
    return t


@dataclass(frozen=True)
class Domain:
    group: int
    full: bool

    @property
    def width(self):
        return (1 << 24) if self.full else 256

    def word(self, i):
        return (self.group << 24) + (i if self.full else (i << 16) + i % 16)

    def prefix(self, n):
        """Sum of the first n inputs in this group."""
        pairs = n * (n - 1) // 2
        if self.full:
            offset = pairs
        else:
            blocks, rest = divmod(n, 16)
            offset = (pairs << 16) + blocks * 120 + rest * (rest - 1) // 2
        return (self.group << 24) * n + offset

    def counts(self, fields):
        count = decimal(fields[1])
        first, total = number(fields[2], 8), number(fields[3], 16)
        pos = (first & 0xFFFFFF) >> (0 if self.full else 16)
        require(
            self.word(pos) == first and 0 < count <= self.width - pos,
            "invalid count or first input",
        )
        lo = self.prefix(pos + count) - self.prefix(pos)
        hi = first + self.prefix(self.width) - self.prefix(self.width - count + 1)
        require(lo <= total <= hi, "impossible input sum")
        return Counts(count, first, total)

    def partition(self, parts):
        require(
            parts
            and combine(parts)
            == Counts(self.width, self.word(0), self.prefix(self.width))
            and len({p.first for p in parts}) == len(parts),
            "incomplete input partition",
        )


@dataclass
class Observations:
    entries: dict[tuple[int, Trace], Counts]
    batches: dict[tuple[tuple[int, Trace], ...], Counts]
    # The first input of each trace and of each joint row is independently
    # replayed. None means that any passing trace of this entry is acceptable.
    witnesses: dict[tuple[int, int], Trace | None]


def batch_key(fields, rows):
    result = []
    previous = -1
    for word in fields:
        entry, index = map(decimal, word.split("."))
        require(
            previous < entry < len(rows) and 1 <= index <= len(rows[entry]),
            "out-of-range or unsorted joint index",
        )
        trace = rows[entry][index - 1]
        require(trace.bad, "joint refers to a passing trace")
        previous = entry
        result.append((entry, trace))
    return tuple(result)


def projected(table, rows):
    by_trace = defaultdict(list)
    for key, part in table.items():
        for item in key:
            by_trace[item].append(part)
    require(
        {k: combine(v) for k, v in by_trace.items()} == rows,
        "joint projection disagrees with failed traces",
    )


def output_rows(sums, quiet, width):
    results = []
    for name, side in scalar.rows():
        key = name, side
        totals = " ".join(f"{s:016x}" for s in sums[key])
        results.append(
            f"{name} {side} {totals} inputs={width * 256} quiet={quiet[key]}"
        )
    return results


def check_words(results, full):
    if full:
        require(
            results == scalar_record.reference(),
            "historical result sums or quiet counts",
        )
    else:
        # Reuse the original 65,536-input sample, independently accumulated.
        digest = hashlib.sha256(("\n".join(results) + "\n").encode()).hexdigest()
        require(digest == scalar.SAMPLE, "sample sums or quiet counts")


def parse(lines, size, mode):
    full = mode == "full"
    sums = {key: [0] * 64 for key in scalar.rows()}
    quiet = defaultdict(int)
    by_entry, by_batch = defaultdict(list), defaultdict(list)
    witnesses = {}
    cursor = 0

    def peek():
        require(cursor < len(lines), "truncated shift report")
        return lines[cursor]

    def take():
        nonlocal cursor
        line = peek()
        cursor += 1
        return line

    for g in range(256):
        dom = Domain(g, full)
        require(take() == f"group {g}", "missing or repeated group")
        rows, failed = [], {}
        for entry, name in enumerate(ENTRY):
            fields = take().split(" ")
            sides = 2 if name == "sincosf" else 1
            require(
                fields[:3] == ["entry", name, str(dom.width)]
                and len(fields) == 3 + 2 * sides,
                "incomplete or reordered entry",
            )
            for k in range(sides):
                total = number(fields[3 + 2 * k], 16)
                nan = decimal(fields[4 + 2 * k])
                require(
                    total < 2**32 * dom.width and nan <= dom.width,
                    "invalid output totals",
                )
                sums[name, k][g // 4] += total
                quiet[name, k] += nan
            traces = {}
            previous = -1
            while peek().startswith("trace "):
                fields = take().split(" ")
                require(len(fields) == 7, "malformed trace")
                part = dom.counts(fields)
                t = parse_trace(fields[4:], size)
                require(
                    t not in traces and part.first > previous,
                    "unordered or repeated trace",
                )
                traces[t] = part
                previous = part.first
                by_entry[entry, t].append(part)
                witnesses[entry, part.first] = t
                if t.bad:
                    failed[entry, t] = part
            dom.partition(list(traces.values()))
            rows.append(list(traces))
        joint = {}
        while peek().startswith("joint "):
            fields = take().split(" ")
            require(len(fields) >= 4, "malformed joint row")
            part = dom.counts(fields)
            key = batch_key(fields[4:], rows)
            require(key not in joint, "repeated joint row")
            joint[key] = part
            by_batch[key].append(part)
            expected = dict(key)
            for entry in range(len(ENTRY)):
                t = expected.get(entry)
                first = witnesses.setdefault((entry, part.first), t)
                require(
                    t == first or t is None and first is not None and not first.bad,
                    "contradictory first input",
                )
        require(take() == f"end {g}", "missing group end")
        dom.partition(list(joint.values()))
        projected(joint, failed)
    require(
        take() == f"complete {mode} 256 {len(ENTRY)} {size}" and cursor == len(lines),
        "missing completion or extra output",
    )
    check_words(output_rows(sums, quiet, dom.width), full)
    return Observations(
        {key: combine(v) for key, v in by_entry.items()},
        {key: combine(v) for key, v in by_batch.items()},
        witnesses,
    )


def check_witnesses(expected, lines, size):
    for ((entry, word), target), line in zip(
        sorted(expected.items()), lines, strict=True
    ):
        fields = line.split(" ")
        require(
            len(fields) == 5 and fields[:2] == [str(entry), f"{word:08x}"],
            "missing or reordered witness",
        )
        actual = parse_trace(fields[2:], size)
        require(
            actual == target if target is not None else not actual.bad,
            f"shift witness disagrees for {ENTRY[entry]} {word:08x}",
        )
