"""Replay the sessions of pandas-corr-plan.md and its decisions. See docs/pandas-corr.md."""

import argparse
import re
from collections import defaultdict
from pathlib import Path

from pandas_corr_cells import (
    PARTS,
    SEEDS,
    baseline,
    cells,
    modules,
    new_code,
    plan,
    title,
)
from parts import load_parts
from record import require

ROOT = Path(__file__).with_name("evidence")
CPUS = (11, 14)
REVISION = "f6c685e41efb4fd77033f2bd055688d1d7d19781"
LAYOUTS = 2 * len(SEEDS)
PRIMARY = ("corr-2520x100-first", "corr-2520x100-gaps1", "spearman-252x100-gaps1")
# No new function runs in these tables. Both arms run the same function of the same file,
# or np.cov. The driver counts the calls of the new functions.
CONTROLS = sorted({title(c) for c in cells() if not new_code(c)})
FIELDS = "baseline_ns_per_unit", "candidate_ns_per_unit", "median_speedup"


def schedule(todo):
    """The comparisons of a part, in the driver's order."""
    for candidate, some in todo:
        arm = candidate.removesuffix("-alt")
        for seed in SEEDS:
            for cell in some:
                name, base = title(cell), baseline(cell, candidate)
                key = f"pandas-{name}-{base}-vs-{candidate}-s{seed}"
                yield key, (name, cell[4], arm), seed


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
    outputs, seen, rows = {}, [], defaultdict(list)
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
                rows[cell].append(s)
            names = {title(cell) for _, part in todo for cell in part}
            require(m["controls"] == sorted(names.intersection(CONTROLS)), "controls")
            controls.update(m["controls"])
            used = []
            for path, entry in m["libraries"].items():
                name = re.fullmatch(r".*/([a-z-]+)-s(\d+)\.so", path)
                if name is None:
                    raise ValueError(f"unexpected module {path}")
                used.append((name[1], int(name[2])))
                want_sha = m["artifacts"].get(f"build/pandas/{name[1]}.so")
                require(entry["sha256"] == want_sha, f"{path} is not that of the build")
                require(libraries.setdefault(path, entry) == entry, f"{path} changed")
            # So the old loop comes from one file in both arms of a control.
            ((arm, _),) = todo
            files = sorted((name, seed) for name in modules(arm) for seed in SEEDS)
            require(sorted(used) == files, "modules of the part")
        seen.append((first["artifacts"], first["packages"], libraries, controls))
    require(all(s == seen[0] for s in seen), "the sessions differ in build")
    count = LAYOUTS * len(found)
    require(all(len(r) == count for r in rows.values()), "runs per comparison")
    return sorted(seen[0][3]), rows


def report(runs, controls, everything=False):
    """A line for each control and each loss, or for every comparison; and the losses."""
    lines, lost = [], defaultdict(list)
    for (name, base, arm), rows in runs.items():
        old, new, gain = (span(rows, f) for f in FIELDS)
        mark = judge(name, rows, controls)
        if mark:
            lost[mark].append((name, base, arm))
        if everything or mark or name in controls:
            lines.append(
                f"{name:26} {base:5} {arm:5} {old[0]:10.3f}-{old[1]:<10.3f}"
                f"{new[0]:10.3f}-{new[1]:<10.3f}{gain[0]:7.2f}-{gain[1]:<7.2f} {mark}"
            )
    for base in ("again", "stock"):
        slowest = min(
            (span(rows, "median_speedup")[0], name)
            for (name, b, arm), rows in runs.items()
            if name in controls and (b, arm) == (base, "pass")
        )
        lines.append(f"slowest run of a control against {base}: {slowest}")
    return lines, lost


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--show", action="store_true", help="print every comparison")
    a = p.parse_args()
    found = list(sessions())
    controls, runs = read(found, REVISION)
    lines, lost = report(runs, controls, a.show)
    print("\n".join(lines))
    print(
        f"pandas corr at {REVISION}: {sum(map(len, runs.values()))} runs of 30 paired blocks, "
        f"{len(runs)} comparisons, {len(lost['accident'])} accidents, "
        f"{len(lost['control'])} losses in controls, {len(lost['BLOCKS'])} blocking, "
        f"{sum(n for _, _, n in found)} parts repeated"
    )
    print(f"{len(controls)} tables are controls")
    for name in PRIMARY:
        rows = runs[name, "stock", "pass"]
        low = min(r["bootstrap_95"][0] for r in rows)
        gain = span(rows, "median_speedup")
        print(
            f"primary {name}: {gain[0]:.2f}-{gain[1]:.2f}, lowest 95% bound {low:.2f}"
        )
        require(low > 1.5, f"primary comparison {name}: {low}")
    require(not lost["BLOCKS"], f"blocking losses {lost['BLOCKS']}")


if __name__ == "__main__":
    main()
