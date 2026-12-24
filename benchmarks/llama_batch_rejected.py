"""Were the rounds that the host rejected slower for one arm? Then their rejection would be a choice.

A rejected try shows no time, but its manifest has the length of each load window. A window ends with
a request, and the seed fixes the order of the requests. So the windows can be laid along that order
with the median times of the accepted rounds as a ruler. Windows with one arm alone give its speed
relative to the accepted rounds. The method comes from the audit of this study.
"""

import argparse
import csv
import io
import json
import math
import statistics
from collections import defaultdict
from pathlib import Path

from llama_batch_evidence import ROOT, SESSIONS, archive, collect
from llama_batch_time import GROUPS, NEW, orders

WINDOWS = ROOT / "llama-batch-rejected-windows.json"
STUDY = "1.5b-8", "stock", 2  # group, baseline and session with 94 of the 140 tries
MOST = 6  # requests in one window
LEAST = 1.5  # seconds of each arm in windows of its own


def requests(group, base, blocks):
    """The requests of a round: one of each process before the first block, then the plan."""
    cells = next(cells for b, cells, *_ in GROUPS[group] if b == base)
    found = [(base, "p512"), (NEW, "p512")]
    for block in blocks:
        for unit, new_first in orders(f"{group}-{base}", block, cells):
            arms = (NEW, base) if new_first else (base, NEW)
            found += [(arm, c) for arm in arms for c in unit]
    return found


def ruler(rounds, group, base):
    """The median time of each request in the accepted rounds."""
    times = defaultdict(list)
    for name, files in rounds.items():
        if name.rsplit("-", 1)[0] != base:
            continue
        for file, data in files.items():
            if not file.endswith(".csv"):
                continue
            cell = file.removeprefix(f"{group}-").removesuffix(f"-{base}-vs-{NEW}.csv")
            for row in csv.DictReader(io.StringIO(data.decode())):
                times[base, cell].append(int(row["baseline_ns"]) / 1e9)
                times[NEW, cell].append(int(row["candidate_ns"]) / 1e9)
    return {key: statistics.median(v) for key, v in times.items()}


def lay(windows, asked, usual):
    """Requests first to last of each window after the first one, which also holds the start of the processes."""
    at = [0.0]
    for key in asked:
        at.append(at[-1] + usual[key])
    best = [{j: (0.0, 0) for j in range(MOST - 1)}]
    for length in windows[1:]:
        row = {}
        for j in range(1, len(at)):
            costs = [
                (best[-1][i][0] + math.log(length / (at[j] - at[i])) ** 2, i)
                for i in range(max(0, j - MOST), j)
                if i in best[-1]
            ]
            if costs:
                row[j] = min(costs)
        best.append(row)
    j = min(best[-1], key=lambda j: best[-1][j][0])
    cuts = []
    for row in best[:0:-1]:
        i = row[j][1]
        cuts.append((i, j))
        j = i
    return cuts[::-1]


def relative(windows, asked, usual, base):
    """Speed ratio of the two arms in this try, relative to the accepted rounds, or None if it is too short."""
    if len(windows) < 4:
        return None
    took, expected = defaultdict(float), defaultdict(float)
    for length, (i, j) in zip(windows[1:], lay(windows, asked, usual), strict=True):
        arms = {arm for arm, _ in asked[i:j]}
        if len(arms) == 1:
            arm = arms.pop()
            took[arm] += length
            expected[arm] += sum(usual[key] for key in asked[i:j])
    if min(expected[base], expected[NEW]) < LEAST:
        return None
    return took[base] / expected[base] * expected[NEW] / took[NEW]


def tries(directories):
    """The windows of every rejected try, in seconds."""
    for session, out in zip(SESSIONS, directories, strict=True):
        for group in GROUPS:
            whole = out.glob(f"{group}.rejected*/manifest.json")
            parts = (out / group / "rejected").glob("*/manifest.json")
            for path in sorted([*whole, *parts]):
                m = json.loads(path.read_bytes())
                yield {
                    "session": session,
                    "group": group,
                    "round": m.get("round", ""),
                    "utc_start": m["utc_start"],
                    "blocks": m.get("blocks", []),
                    "windows": [round(w["elapsed_ns"] / 1e9, 6) for w in m["windows"]],
                }


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--save", nargs=2, type=Path, help="archive two result directories")
    a = p.parse_args()
    if a.save:
        rows = ",\n".join(json.dumps(r) for r in tries(a.save))
        WINDOWS.write_text(f"[\n{rows}\n]\n")
    group, base, session = STUDY
    usual = ruler(collect(archive(group, session)), group, base)
    mine = [
        t
        for t in json.loads(WINDOWS.read_text())
        if (t["group"], t["session"]) == (group, session)
        and t["round"].rsplit("-", 1)[0] == base
    ]
    found = [
        relative(t["windows"], requests(group, base, t["blocks"]), usual, base)
        for t in mine
    ]
    ratios = sorted(r for r in found if r is not None)
    low, middle, high = statistics.quantiles(ratios, n=4)
    print(
        f"{group} against {base}, session {session}: {len(ratios)} of {len(mine)} rejected tries are long enough"
    )
    print(
        f"speed ratio relative to the accepted rounds: median {middle:.3f}, "
        f"quartiles {low:.3f} and {high:.3f}, range {ratios[0]:.3f} to {ratios[-1]:.3f}"
    )


if __name__ == "__main__":
    main()
