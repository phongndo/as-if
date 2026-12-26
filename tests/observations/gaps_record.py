"""Replay a Metal gap sweep. Reconstruct row masks and least indices from runs.

This verifies retained classes, endpoints and counts. Interior words of a run
were checked by the device host and discarded. The checks here cannot recover
an unrecorded transition or verify how Metal compiled exp.

mask_diff uses the recorder's equality mask for the final lane.
maximum_mask_diff compares against the true maximum mask. If another lane
beats the final lane, the proposed mask is necessarily wrong because it
includes that lane. Calibration probes are a separate one-row dispatch.
"""

import argparse
import re
import subprocess
import sys
from bisect import bisect_right
from collections import Counter
from datetime import datetime
from itertools import pairwise
from pathlib import Path
from typing import NamedTuple

sys.path.insert(0, str(Path.cwd()))
from tests.observations import gaps
from tests.observations.apple import read_json, require

DOMAIN = 0x7F800000
ROWS = DOMAIN // 15
ONE = 0x3F800000
PEAK = 1 << 15
HEX = r"([0-9a-f]{8})"
DEC = r"(0|[1-9][0-9]*)"


class Run(NamedTuple):
    start: int
    stop: int
    symbol: int

    @property
    def weight(self):
        return self.symbol & 3

    @property
    def cmp(self):
        return self.symbol >> 2 & 3

    @property
    def bit(self):
        return self.symbol >> 4 & 1

    @property
    def high(self):
        return self.symbol >> 5


def parse(line, command, fields):
    pats = {"d": DEC, "x": HEX}
    pattern = " ".join([command, *(pats[k] for k in fields)])
    m = re.fullmatch(pattern, line)
    if not m:
        raise ValueError(f"expected {command} in {line!r}")
    return tuple(
        int(s, 16 if k == "x" else 10) for k, s in zip(fields, m.groups(), strict=True)
    )


def weight_class(exp):
    return bisect_right((ONE - 1, ONE, ONE + 1), exp)


def read_run(line, strided, peaks, endpoints):
    start, stop, symbol, *points = parse(line, "run", "xxdxxxxxx")
    r = Run(start, stop, symbol)
    require(start < stop <= DOMAIN and symbol < 64, "invalid interval")
    require(not r.high or r.cmp == 2, "impossible new high")
    if start + 1 == stop:
        require(points[:3] == points[3:], "singleton endpoints")
    for pos, (exp, value, peak) in ((start, points[:3]), (stop - 1, points[3:])):
        require(exp < DOMAIN and value < DOMAIN and 0 < peak <= ONE, "endpoint range")
        row = pos % ROWS if strided else pos // 15
        require(peaks.setdefault(row, peak) == peak, "inconsistent row peak")
        endpoints[pos] = exp, value
        cmp = 1 if value == peak else 2 if value > peak else 0
        require(
            (r.weight, r.cmp) == (weight_class(exp), cmp), "endpoint classification"
        )
    return r


def lookup(runs, pos):
    r = runs[bisect_right(runs, pos, key=lambda r: r.start) - 1]
    require(r.start <= pos < r.stop, "uncovered row")
    return r


def positions(i, strided):
    return range(i, DOMAIN, ROWS) if strided else range(15 * i, 15 * (i + 1))


def check_highs(runs, strided, peaks, endpoints):
    # Keep the possible running maxima as a word interval. A new high
    # must advance at least one word. A retained value without that flag
    # must fit under the existing upper bound, including on exact ties.
    for i, peak in peaks.items():
        lo = hi = peak
        for pos in positions(i, strided):
            r = lookup(runs, pos)
            if r.high:
                lo += 1
                hi = DOMAIN - 1
            if pos in endpoints:
                value = endpoints[pos][1]
                lo = max(lo, value)
                if r.high:
                    hi = value
            require(lo <= hi, f"inconsistent running maximum at {pos:08x}")


def compare_probes(probes, runs, endpoints, counts):
    # The one-row calibration dispatch and the batched dispatch can differ.
    # Preserve such findings. Only endpoints retain the entire weight word.
    for pos, exp in probes.items():
        if pos == DOMAIN:  # -infinity anchors calibration only
            continue
        counts["probe_classes"] += 1
        counts["probe_class_diff"] += lookup(runs, pos).weight != weight_class(exp)
        if pos in endpoints:
            counts["probe_endpoints"] += 1
            counts["probe_word_diff"] += endpoints[pos][0] != exp


def least(mask):
    return (mask & -mask).bit_length() - 1


def row(lanes):
    # The host's tie mask tests equality with lane 15. A strict high
    # above that lane changes the true maximum, even if both masks agree.
    tied = proposed = PEAK
    high = None
    for j, r in enumerate(lanes):
        tied |= (r.cmp == 1) << j
        proposed |= r.bit << j
        if r.high:
            high = j
        require(r.cmp != 2 or high is not None, "missing new high")
    best = high if high is not None else least(tied)
    return best, least(proposed), tied, proposed


def replay(runs, strided, n, cut):
    # A transition at any magnitude can affect at most two row boundaries.
    # Partition rows at all such points. Within each block every lane has a
    # constant symbol, even if its unretained numerical value changes.
    boundaries = {0, n}
    counts = Counter()
    for r in runs:
        if strided:
            boundaries.add(r.start % ROWS)
        else:
            boundaries.update((r.start // 15, 1 + r.start // 15))
        size = r.stop - r.start
        counts[f"exp{r.weight}"] += size
        counts["above"] += size * (r.cmp == 2)
        counts["tie_vs_one"] += size * ((r.cmp == 1) != (r.weight == 2))
        if cut is not None:
            expected = max(0, min(r.stop, cut + 1) - r.start)
            counts["cut_diff"] += abs(size * r.bit - expected)
    first = None
    for lo, hi in pairwise(sorted(boundaries)):
        lanes = [lookup(runs, pos) for pos in positions(lo, strided)]
        best, got, ref, bits = row(lanes)
        if best != got and first is None:
            first = lo, best, got, ref, bits
        counts["mask_diff"] += (hi - lo) * (ref != bits)
        # The proposed mask must contain lane 15. Any higher lane refutes it.
        counts["maximum_mask_diff"] += (hi - lo) * (
            ref != bits or any(r.cmp == 2 for r in lanes)
        )
        counts["winner_diff"] += (hi - lo) * (best != got)
        counts["rows"] += hi - lo
    return counts, first


def sweep(lines, strided, cut, *, n=ROWS, probes=None):
    """The three-row host controls use the true lane stride with a short prefix."""
    tails = {}
    peaks = {}
    endpoints = {}
    runs = []
    first = None
    previous = -1
    for line in lines:
        if line.startswith("first "):
            require(first is None, "two first disagreements")
            first = parse(line, "first", "ddddd")
            require(previous <= first[0] * 15 + 14, "late first disagreement")
            previous = first[0] * 15 + 14
            continue
        if not line.startswith("run "):
            totals = parse(line, "end" if n == ROWS else "partial", "ddddd")
            break
        r = read_run(line, strided, peaks, endpoints)
        lane = r.start // ROWS if strided else 0
        base = lane * ROWS
        end = base + n if strided else 15 * n
        prior = tails.get(lane, Run(base, base, -1))
        require(prior.stop == r.start and r.stop <= end, "gap sequence")
        require(prior.symbol != r.symbol, "split identical runs")
        # A host flush occurs at the first changed row or the final drain.
        event = (r.stop - base) * 15 + lane if strided else r.stop
        require(event > previous, "out of order host flush")
        previous = event
        tails[lane] = r
        runs.append(r)
    else:
        raise ValueError("no sweep totals")
    require(sum(r.stop - r.start for r in runs) == n * 15, "incomplete sweep")
    runs.sort()
    check_highs(runs, strided, peaks, endpoints)
    counts, mismatch = replay(runs, strided, n, cut)
    if probes is not None:
        compare_probes(probes, runs, endpoints, counts)
    require(mismatch == first, "incorrect first disagreement")
    require(
        totals
        == (strided, n, counts["above"], counts["mask_diff"], counts["winner_diff"]),
        "incorrect sweep totals",
    )
    return runs, counts


def report(stdout):
    lines = iter(stdout)
    device = next(lines)
    require(device.startswith("device Apple "), "Metal device")
    mode = re.fullmatch(
        r"mode 196610 safe precise ([1-9]\d*) ([1-9]\d*) ([1-9]\d*)", next(lines)
    )
    require(mode and int(mode[2]) >= 16, "Metal mode or group width")

    probes = {}

    def probe(i):
        gap, exp = parse(next(lines), "probe", "xx")
        require(gap == i and exp < DOMAIN, "calibration probe")
        probes[gap] = exp
        return exp

    lo, hi = 0, DOMAIN
    require(probe(lo) == ONE and probe(hi) == 0, "calibration endpoints")
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if probe(mid) == ONE:
            lo = mid
        else:
            hi = mid
    require(next(lines) == f"cut {lo:08x}", "calibrated threshold")
    results = []
    for layout in range(2):
        require(next(lines) == f"begin {layout}", "layout order")
        results.append(sweep(lines, layout, lo, probes=probes))
    require(next(lines, None) is None, "trailing transcript")
    return device.removeprefix("device "), lo, results


def check(record):
    require(
        set(record)
        == {
            "schema",
            "revision",
            "sources",
            "commands",
            "environment",
            "executable_sha256",
            "start",
            "end",
            "stdout",
            "stdout_sha256",
        }
        and record["schema"] == "metal-gaps-1"
        and re.fullmatch("[0-9a-f]{40}", record["revision"])
        and re.fullmatch("[0-9a-f]{64}", record["executable_sha256"]),
        "archive identity",
    )
    require(
        record["sources"] == gaps.sources() and record["commands"] == gaps.COMMANDS,
        "sources or commands",
    )
    begin, end = (
        datetime.strptime(record[k], "%Y-%m-%dT%H:%M:%SZ") for k in ("start", "end")
    )
    require(begin <= end, "clock reversed")
    env = record["environment"]
    require(
        set(env)
        == {"cpu", "arch", "kernel", "compiler", "macos", "build", "sdk", "python"}
        and all(type(x) is str and x for x in env.values())
        and env["arch"] == "arm64"
        and "clang" in env["compiler"]
        and env["cpu"].startswith("Apple "),
        "environment",
    )
    lines = record["stdout"]
    require(
        isinstance(lines, list)
        and all(type(x) is str and x.splitlines() == [x] for x in lines),
        "output lines",
    )
    require(
        record["stdout_sha256"] == gaps.sha(("\n".join(lines) + "\n").encode()),
        "transcript digest",
    )
    try:
        return report(lines)
    except StopIteration:
        raise ValueError("incomplete transcript") from None


def check_panel(lines, strided, high_first):
    # Two rows miss the winner. Putting each first in turn also tests the
    # C host's index, which is absent from all subsequent disagreement rows.
    expected = [
        (2, 15, 0x8004, 0x8000),
        (7, 15, 0x8000, 0x8000),
        (4, 4, 0x8010, 0x8110),
    ]
    if high_first:
        expected[0], expected[1] = expected[1], expected[0]
    tie = positions(int(high_first), strided)
    # Displace two calibration words. Only the first changes class. The
    # second is an unretained interior word in one order of the stride test.
    probes = {tie[2]: 0, tie[3]: ONE - 3}
    retained = 1 if high_first and strided else 2
    it = iter(lines)
    runs, counts = sweep(it, strided, None, n=3, probes=probes)
    require(next(it, None) is None, "trailing host controls")
    for i, want in enumerate(expected):
        lanes = [lookup(runs, pos) for pos in positions(i, strided)]
        require(row(lanes) == want, f"host decision at row {i}")
    require(
        [lookup(runs, p).symbol for p in tie[:4]] == [3, 2, 5, 0],
        "exp classes",
    )
    require(
        counts
        == Counter(
            exp0=42,
            exp1=1,
            exp2=1,
            exp3=1,
            rows=3,
            above=3,
            mask_diff=2,
            maximum_mask_diff=3,
            winner_diff=2,
            tie_vs_one=3,
            probe_classes=2,
            probe_class_diff=1,
            probe_endpoints=retained,
            probe_word_diff=retained,
        ),
        "host decision classes or probe coverage",
    )
    if not high_first:
        # Falsely report a new high at the second equal maximum. Neither
        # aggregate mismatch count nor the first disagreement changes.
        pos = positions(1, strided)[12]
        prefix = f"run {pos:08x} {pos + 1:08x} "
        bad = [line.replace(prefix + "8 ", prefix + "40 ") for line in lines]
        try:
            sweep(iter(bad), strided, None, n=3)
        except ValueError as exc:
            require(str(exc) == f"inconsistent running maximum at {pos:08x}", str(exc))
        else:
            raise ValueError("accepted a new high on an exact tie")


def controls(exe):
    faults = {
        "duplicate": "gap input or echo",
        "stale": "gap input or echo",
        "zero": "invalid peak",
        "peak": "peak control",
        "unwritten": "invalid shader result",
        "missing": "row sequence",
        "skip": "gap sequence",
        "mask": "invalid winner or mask",
        "first": "invalid winner or mask",
        "incomplete": "incomplete row sweep",
    }
    for key, error in faults.items():
        p = subprocess.run([exe, key], check=False, text=True, capture_output=True)
        require(
            p.returncode == 2 and p.stderr == f"metal gaps: {error}\n",
            f"missed control {key}",
        )
    for layout, name in enumerate(("packed", "stride")):
        for prefix in ("", "high-"):
            lines = subprocess.check_output(
                [exe, prefix + name], text=True
            ).splitlines()
            check_panel(lines, layout, bool(prefix))
    print(
        f"Metal gap recorder rejected {len(faults)} host faults, replayed 2 layouts with 3 rows each in 2 orders"
    )


def describe(record):
    gpu, cut, results = check(record)
    print(f"{gpu} Metal gap threshold {cut:08x}")
    for label, (runs, counts) in zip(("packed", "stride"), results, strict=True):
        print(
            label,
            len(runs),
            "runs",
            " ".join(f"{k}={v}" for k, v in sorted(counts.items())),
        )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--check", type=Path)
    action.add_argument("--controls", type=Path)
    args = parser.parse_args()
    if args.controls:
        controls(args.controls.resolve())
    else:
        describe(read_json(args.check.read_bytes()))
