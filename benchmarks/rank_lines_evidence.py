"""Replay the sessions of rank-lines-plan.md and its decisions. See docs/rank-lines.md."""

import argparse
import re
from collections import defaultdict
from pathlib import Path

from parts import load_parts
from rank_lines_cells import PARTS, PROGRAMS, SEEDS, plan, title
from record import require
from trial import digest

ROOT = Path(__file__).with_name("evidence")
BUILD = "build/rank_lines"
CPUS = (11, 14)
REVISION = "02a398a6657a10e71239111736454be38cd9ec49"
LAYOUTS = 2 * len(SEEDS)
# The lowest 95% bound of all 12 runs must lie above these.
PRIMARY = {"effects-hpss": 4, "decompose-hpss": 4, "remove-stripe": 2}
FIELDS = "baseline_ns_per_unit", "candidate_ns_per_unit", "median_speedup"


def path(cell):
    """What the driver must see: whether the call reaches the new function, and its answer."""
    call, lines, length, _, window, _, special = cell
    if call in PROGRAMS:
        return "taken"
    if window * (window if call == "square" else 1) < 21 or lines * length < 1000:
        return "never"
    return "declined" if call == "square" or special != "none" else "taken"


def schedule(todo):
    """The comparisons of a part, in the driver's order."""
    for candidate, cells in todo:
        for seed in SEEDS:
            for cell in cells:
                yield f"ndimage-{title(cell)}-stock-vs-{candidate}-s{seed}", cell, seed


def judge(rows, way):
    """The verdict on a comparison, or nothing if no run lost.

    A call that never reaches the new function is a control. A call that the new function
    declines can only lose, and the rule for it is the same as for the others.
    """
    lost = [r["median_speedup"] < 0.95 for r in rows]
    if not any(lost):
        return ""
    if way == "never":
        return "control"
    for i in range(0, len(rows), LAYOUTS):
        if sum(lost[i : i + LAYOUTS]) >= 2:
            return "BLOCKS"
    return "accident"


def span(rows, field):
    values = [r[field] for r in rows]
    return min(values), max(values)


def sessions():
    """The parts of both sessions, and how many were excluded for their host."""
    for cpu in CPUS:
        parts, excluded = load_parts(ROOT / f"rank-lines-{cpu}.tar.gz")
        yield cpu, parts, len(excluded)


def read(found, revision, sources):
    """The runs of each comparison, session after session."""
    outputs, seen, cells = {}, [], defaultdict(list)
    for cpu, parts, _ in found:
        require(len(parts) == PARTS, "parts")
        first = parts[0]
        for name, sha in sources.items():
            require(first["artifacts"].get(name) == sha, f"{name} is not the timed one")
        for i, m in enumerate(parts):
            require(m["cpu"] == cpu and m["exploratory"] is False, "wrong session")
            require(m["revision"].startswith(revision), "wrong revision")
            require(m["schedstat"] == "thread-self", "scheduler counters")
            for field in ("artifacts", "packages"):
                require(m[field] == first[field], f"parts differ in {field}")
            todo = plan(i)
            want = list(schedule(todo))
            require(list(m["runs"]) == [key for key, _, _ in want], "runs or order")
            for key, cell, seed in want:
                s = m["runs"][key]
                words = s["input_sha256"], s["output_sha256"]
                require(
                    outputs.setdefault((title(cell), seed), words) == words,
                    f"{key}: outputs",
                )
                cells[cell].append(s)
            ways = {title(cell): path(cell) for _, some in todo for cell in some}
            require(m["paths"] == ways, "a call took another path")
            require(len(m["libraries"]) == 2 * len(SEEDS), "one copy for each seed")
            for name, entry in m["libraries"].items():
                module = re.fullmatch(r".*/(\w+)-s(?:11|29|47)\.so", name)
                if module is None:
                    raise ValueError(f"unexpected module {name}")
                sha = m["artifacts"][f"{BUILD}/{module[1]}.so"]
                require(entry["sha256"] == sha, f"{name} is not that of the build")
        seen.append((first["artifacts"], first["packages"]))
    require(all(s == seen[0] for s in seen), "the sessions differ in build")
    for cell, rows in cells.items():
        require(len(rows) == LAYOUTS * len(found), f"{title(cell)}: runs")
    return cells


def committed():
    """The hashes of the sources in this tree, which must be the timed ones."""
    here = Path(__file__).parent
    names = ("build.sh", "graft.py", "lines.py.in", "requirements.txt")
    return {
        f"benchmarks/rank_lines/{n}": digest((here / "rank_lines" / n).read_bytes())
        for n in names
    }


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--show", action="store_true", help="print every comparison")
    a = p.parse_args()
    found = list(sessions())
    cells = read(found, REVISION, committed())
    lost = defaultdict(list)
    for cell, rows in cells.items():
        old, new, gain = (span(rows, f) for f in FIELDS)
        mark = judge(rows, path(cell))
        if mark:
            lost[mark].append(title(cell))
        if a.show or mark or path(cell) == "never":
            print(
                f"{title(cell):36} {path(cell):8} {old[0]:10.3f}-{old[1]:<10.3f}"
                f"{new[0]:10.3f}-{new[1]:<10.3f}{gain[0]:7.2f}-{gain[1]:<7.2f} {mark}"
            )
    print(
        f"rank lines at {REVISION}: {sum(map(len, cells.values()))} runs of 30 paired blocks, "
        f"{len(cells)} comparisons, {len(lost['accident'])} accidents, "
        f"{len(lost['control'])} losses in controls, {len(lost['BLOCKS'])} blocking, "
        f"{sum(n for _, _, n in found)} parts repeated"
    )
    for name, least in PRIMARY.items():
        rows = next(rows for cell, rows in cells.items() if title(cell) == name)
        low = min(r["bootstrap_95"][0] for r in rows)
        gain = span(rows, "median_speedup")
        print(
            f"primary {name}: {gain[0]:.2f}-{gain[1]:.2f}, lowest 95% bound {low:.2f}"
        )
        require(low > least, f"primary comparison {name}: {low}")
    require(not lost["BLOCKS"], f"blocking losses {lost['BLOCKS']}")


if __name__ == "__main__":
    main()
