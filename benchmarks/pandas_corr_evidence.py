"""Replay the sessions of pandas-corr-plan.md and its decisions. See docs/pandas-corr.md."""

import argparse
import re
from collections import defaultdict
from pathlib import Path

from pandas_corr_cells import PARTS, SEEDS, plan, title
from parts import load_parts
from record import require

ROOT = Path(__file__).with_name("evidence")
CPUS = (11, 14)
REVISION = "pending"
LAYOUTS = 2 * len(SEEDS)
PRIMARY = ("corr-2520x100-first", "corr-2520x100-gaps1", "spearman-252x100-gaps1")
# pandas calls np.cov when no value is missing. The driver counts the calls.
CONTROLS = ["cov-2520x100-none"]
FIELDS = "baseline_ns_per_unit", "candidate_ns_per_unit", "median_speedup"


def schedule(todo):
    """The comparisons of a part, in the driver's order."""
    for candidate, cells in todo:
        for seed in SEEDS:
            for cell in cells:
                key = f"pandas-{title(cell)}-{cell[4]}-vs-{candidate}-s{seed}"
                yield key, (title(cell), cell[4]), seed


def judge(name, rows, controls=()):
    """The verdict on a comparison, or nothing if no run lost."""
    lost = [r["median_speedup"] < 0.95 for r in rows]
    if not any(lost):
        return ""
    if name in controls:
        return "control"
    # One of the six runs of a session: where a module is loaded, not what it does.
    if all(sum(lost[i : i + LAYOUTS]) < 2 for i in range(0, len(lost), LAYOUTS)):
        return "accident"
    return "BLOCKS"


def span(rows, field):
    values = [r[field] for r in rows]
    return min(values), max(values)


def sessions():
    """The parts of both sessions, and how many were excluded for their host."""
    for cpu in CPUS:
        parts, excluded = load_parts(ROOT / f"pandas-corr-{cpu}.tar.gz")
        yield cpu, parts, len(excluded)


def read(found, revision):
    """The controls and the runs of each comparison, session after session."""
    outputs, seen, cells = {}, [], defaultdict(list)
    for cpu, parts, _ in found:
        require(len(parts) == PARTS, "parts")
        first, controls, libraries = parts[0], set(), {}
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
                    outputs.setdefault((cell[0], seed), words) == words,
                    f"{key}: outputs",
                )
                cells[cell].append(s)
            names = {title(cell) for _, part in todo for cell in part}
            require(m["controls"] == sorted(names.intersection(CONTROLS)), "controls")
            controls.update(m["controls"])
            for path, entry in m["libraries"].items():
                arm = re.fullmatch(r".*/algos-([a-z-]+)-s(?:11|29|47)\.so", path)
                require(arm is not None, f"unexpected module {path}")
                want_sha = m["artifacts"][f"build/pandas/algos-{arm[1]}.so"]
                require(entry["sha256"] == want_sha, f"{path} is not that of the build")
                require(libraries.setdefault(path, entry) == entry, f"{path} changed")
        require(len(libraries) == 4 * len(SEEDS), "one copy of each module per seed")
        seen.append((first["artifacts"], first["packages"], libraries, controls))
    require(all(s == seen[0] for s in seen), "the sessions differ in build")
    count = LAYOUTS * len(found)
    require(all(len(rows) == count for rows in cells.values()), "runs per comparison")
    return sorted(seen[0][3]), cells


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--show", action="store_true", help="print every comparison")
    a = p.parse_args()
    found = list(sessions())
    controls, cells = read(found, REVISION)
    lost = defaultdict(list)
    for (name, base), rows in cells.items():
        old, new, gain = (span(rows, f) for f in FIELDS)
        mark = judge(name, rows, controls)
        if mark:
            lost[mark].append((name, base))
        if a.show or mark:
            print(
                f"{name:26} {base:5} {old[0]:10.3f}-{old[1]:<10.3f}"
                f"{new[0]:10.3f}-{new[1]:<10.3f}{gain[0]:7.2f}-{gain[1]:<7.2f} {mark}"
            )
    print(
        f"pandas corr at {REVISION}: {sum(map(len, cells.values()))} runs of 30 paired blocks, "
        f"{len(cells)} comparisons, {len(lost['accident'])} accidents, "
        f"{len(lost['control'])} losses in controls, {len(lost['BLOCKS'])} blocking, "
        f"{sum(n for _, _, n in found)} parts repeated"
    )
    print(f"controls: {', '.join(controls)}")
    for name in PRIMARY:
        rows = cells[name, "stock"]
        low = min(r["bootstrap_95"][0] for r in rows)
        gain = span(rows, "median_speedup")
        print(
            f"primary {name}: {gain[0]:.2f}-{gain[1]:.2f}, lowest 95% bound {low:.2f}"
        )
        require(low > 1.5, f"primary comparison {name}: {low}")
    require(not lost["BLOCKS"], f"blocking losses {lost['BLOCKS']}")


if __name__ == "__main__":
    main()
