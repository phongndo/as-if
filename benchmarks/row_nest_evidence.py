"""Replay the RowNest sessions and the decisions of row-nest-plan.md. See docs/row-nest.md."""

import argparse
from collections import defaultdict
from pathlib import Path

from parts import load_parts
from record import require
from row_nest import PARTS, SEEDS, STRICT, plan, title

ROOT = Path(__file__).with_name("evidence")
CPUS = (11, 14)
REVISION = "a545ed18"
# llama2.c with stories15M at two targets, each judged alone
PRIMARY = ("stories15M-v3", "stories15M-v5")
FIELDS = "baseline_ns_per_unit", "candidate_ns_per_unit", "median_speedup"
LAYOUTS = 2 * len(SEEDS)


def program(suite, cell):
    return "rownest" if suite == "kernels" else cell[0]


def schedule(suite, todo):
    """The run names of a plan, in the driver's order"""
    for alt, cells in todo:
        for seed in SEEDS:
            for c in cells:
                label = f"bench-{program(suite, c)}{alt}"
                yield f"{label}-{title(c)}-{c[3]}-vs-pass-s{seed}"


def verdict(suite, cell):
    """What the plan says about a loss in this comparison"""
    what, base = cell[0], cell[3]
    if base not in STRICT:
        return "context"
    if what in ("llama2", "darknet"):
        return "BLOCKS"
    if suite == "kernels":
        level, (m, n, _) = cell[1:3]
    else:
        (_, n, m), level = cell[1:3]
    if base == "stock" and m >= 16 and n >= 16:
        return "BLOCKS"
    if what == "kmeans":
        few = base == "stock" and m <= 8 and n <= 4
    elif base == "stock":
        few = (m, n) == (5, 16)
    else:
        few = (
            m <= 3
            or (m, n) == (5, 16)
            or (what == "gemvd" and m == 64 and n <= 8)
            or (what == "pearson" and base == "gcc" and (n == 8 or level == "v1"))
        )
    return "expected" if few else "unexpected"


def judge(suite, cell, rows, controls=()):
    """The verdict on a comparison, or nothing if no run lost"""
    lost = [r["median_speedup"] < 0.95 for r in rows]
    if not any(lost):
        return ""
    if cell[3] == "stock" and f"{cell[0]}-{cell[1]}" in controls:
        return "control"
    mark = verdict(suite, cell)
    if mark == "BLOCKS" and all(
        sum(lost[i : i + LAYOUTS]) < 2 for i in range(0, len(lost), LAYOUTS)
    ):
        return "accident"
    return mark


def span(rows, field):
    values = [r[field] for r in rows]
    return min(values), max(values)


def sessions(suite):
    """The parts of both sessions, and how many were excluded for their host"""
    for cpu in CPUS:
        parts, excluded = load_parts(ROOT / f"row-nest-{suite}-{cpu}.tar.gz")
        require(len(parts) == PARTS[suite], f"{suite}: parts")
        yield cpu, [(m, plan(suite, i)) for i, m in enumerate(parts)], len(excluded)


def read(suite, found, revision):
    """The hash of the pass, the controls, and the runs of each comparison"""
    outputs, seen, cells = {}, [], defaultdict(list)
    for cpu, parts, _ in found:
        artifacts, libraries, names = [], {}, []
        same = parts[0][0].get("controls", [])
        for m, todo in parts:
            require(m["cpu"] == cpu and m["exploratory"] is False, "wrong session")
            require(m["revision"].startswith(revision), "wrong revision")
            require(m["schedstat"] == "thread-self", "scheduler counters")
            require(m.get("controls", []) == same, "parts differ in controls")
            names += m["runs"]
            require(
                list(m["runs"]) == list(schedule(suite, todo)), "runs or their order"
            )
            order = [(c, seed) for _, cs in todo for seed in SEEDS for c in cs]
            for (cell, seed), s in zip(order, m["runs"].values(), strict=True):
                # The bits of stock Clang, whatever the baseline, layout and session
                words = s["output_sha256"], s["input_sha256"]
                key = title(cell), seed
                require(outputs.setdefault(key, words) == words, f"{key}: outputs")
                cells[cell].append(s)
            artifacts.append(m["artifacts"])
            for path, entry in m["libraries"].items():
                require(libraries.setdefault(path, entry) == entry, f"{path} changed")
        # The parts together are the whole plan, each run once.
        whole = list(schedule(suite, plan(suite)))
        require(sorted(names) == sorted(whole), f"{suite}: comparisons of a session")
        require(all(a == artifacts[0] for a in artifacts), "parts differ in build")
        files = {path.rsplit("-s", 1)[0] for path in libraries}
        require(3 * len(files) == len(libraries), "one library copy per seed")
        seen.append((artifacts[0], libraries, same))
    require(all(s == seen[0] for s in seen), f"{suite}: sessions differ in build")
    count = LAYOUTS * len(found)
    require(all(len(rows) == count for rows in cells.values()), "runs per comparison")
    return seen[0][0]["RowNest.so"], seen[0][2], cells


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--show", action="store_true", help="print every comparison")
    a = p.parse_args()
    passes, blocks = set(), []
    for suite in ("programs", "kernels"):
        found = list(sessions(suite))
        built, controls, cells = read(suite, found, REVISION)
        require(bool(controls) == (suite == "kernels"), f"{suite}: controls")
        passes.add(built)
        lost = defaultdict(list)
        for cell, rows in cells.items():
            old, new, gain = (span(rows, f) for f in FIELDS)
            mark = judge(suite, cell, rows, controls)
            name = f"{program(suite, cell)} {title(cell)} {cell[3]}"
            if mark:
                lost[mark].append(name)
            if a.show or mark in ("unexpected", "accident", "control"):
                other = "*" if any(r["baseline_other_words"] for r in rows) else " "
                print(
                    f"{name:40}{other}{old[0]:12.4f}-{old[1]:<12.4f}"
                    f"{new[0]:12.4f}-{new[1]:<12.4f}{gain[0]:7.3f}-{gain[1]:<7.3f} {mark}"
                )
        print(
            f"{suite} at {REVISION}: {sum(map(len, cells.values()))} runs of 30 paired blocks, "
            f"{len(cells)} comparisons, {len(lost['expected'])} expected losses, "
            f"{len(lost['unexpected'])} unexpected, {len(lost['accident'])} accidents, "
            f"{len(lost['control'])} in controls, {len(lost['BLOCKS'])} blocking, "
            f"{sum(n for _, _, n in found)} parts repeated"
        )
        if controls:
            print(f"controls: {', '.join(controls)}")
        blocks += lost["BLOCKS"]
        for name in PRIMARY if suite == "programs" else ():
            rows = {c[3]: r for c, r in cells.items() if title(c) == name}
            low = min(r["bootstrap_95"][0] for b in STRICT for r in rows[b])
            gains = {b: span(rows[b], "median_speedup") for b in STRICT}
            shown = ", ".join(f"{b} {x:.3f}-{y:.3f}" for b, (x, y) in gains.items())
            print(f"primary {name}: {shown}, lowest 95% bound {low:.3f}")
            require(low > 1.5, f"primary comparison {name}: {low}")
    require(not blocks, f"blocking losses {blocks}")
    require(len(passes) == 1, "both suites time one pass")


if __name__ == "__main__":
    main()
