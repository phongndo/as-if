"""Replay the sessions of the block random kernels and the decisions of torch-rng-plan.md."""

import argparse
from collections import defaultdict
from pathlib import Path

from parts import load_parts
from record import require
from torch_rng import FILES, LAYOUTS, PARTS, SEEDS, SOURCES, plan
from trial import digest

ROOT = Path(__file__).with_name("evidence")
CPUS = (11, 14)
REVISION = "pending"  # the lead sets the revision of the sessions
PRIMARY = "avx2-llama"
CONTROLS = ["avx2-none"]
CELLS = len(LAYOUTS) * len(SEEDS)  # of one workload in one session
FIELDS = "baseline_ns_per_unit", "candidate_ns_per_unit", "median_speedup"


def schedule(todo):
    """The run name, workload and seed of each comparison, in the driver's order."""
    for layout, work in todo:
        for seed in SEEDS:
            for name, *_ in work:
                label = layout.replace("rng", "bench-rng")
                yield f"{label}-{name}-stock-vs-block-s{seed}", name, seed


def judge(name, rows, controls=()):
    """What the plan says about the losses of a workload, or nothing if no cell lost."""
    lost = [r["median_speedup"] < 0.95 for r in rows]
    if not any(lost):
        return ""
    if name in controls:
        return "control"
    worst = max(sum(lost[i : i + CELLS]) for i in range(0, len(lost), CELLS))
    return "BLOCKS" if worst >= 2 else "accident"


def span(rows, field):
    values = [r[field] for r in rows]
    return min(values), max(values)


def read(found, revision):
    """The build and the runs of each workload, those of the first session first."""
    committed = {f: digest((SOURCES / f).read_bytes()) for f in FILES}
    outputs, seen, cells = {}, [], defaultdict(list)
    for (parts, _), cpu in zip(found, CPUS, strict=True):
        require(len(parts) == PARTS, "parts")
        for i, m in enumerate(parts):
            require(m["cpu"] == cpu and m["exploratory"] is False, "wrong session")
            require(m["revision"].startswith(revision), "wrong revision")
            order = list(schedule(plan(i)))
            require(list(m["runs"]) == [r[0] for r in order], "runs or their order")
            names = {name for _, name, _ in order}
            require(
                sorted(m["controls"]) == sorted(names & {*CONTROLS}),
                f"controls {m['controls']}",
            )
            for key, name, seed in order:
                s = m["runs"][key]
                # Both sessions, both link orders and all copies return the same bytes.
                words = s["input_sha256"], s["output_sha256"]
                require(
                    outputs.setdefault((name, seed), words) == words, f"{name}: outputs"
                )
                cells[name].append(s)
            # The timed copies are the modules of the build, and the build is of these sources.
            built = m["build"]["sha256"]
            require(
                {f: built.get(f) for f in FILES} == committed,
                "timed another build than that of the committed sources",
            )
            copies = {
                f"{layout}-s{s}.so": built[f"{layout}.so"]
                for layout, _ in plan(i)
                for s in SEEDS
            }
            require(
                {Path(f).name: e["sha256"] for f, e in m["libraries"].items()}
                == copies,
                "timed another module than that of the build",
            )
            seen.append((m["build"], m["wheel"]))
    require(all(s == seen[0] for s in seen), "parts differ in build or wheel")
    require(
        all(len(rows) == CELLS * len(CPUS) for rows in cells.values()),
        "runs per workload",
    )
    return seen[0][0], cells


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--show", action="store_true", help="print every workload")
    p.add_argument(
        "archives", nargs="*", type=Path, help="other archives than the evidence"
    )
    a = p.parse_args()
    paths = a.archives or [ROOT / f"torch-rng-{cpu}.tar.gz" for cpu in CPUS]
    found = [load_parts(path) for path in paths]
    built, cells = read(found, REVISION)
    marks, moved = defaultdict(list), []
    for name, rows in cells.items():
        old, new, gain = (span(rows, f) for f in FIELDS)
        mark = judge(name, rows, CONTROLS)
        if mark:
            marks[mark].append(name)
        if any(high > 1.25 * low for low, high in (old, new)):
            moved.append(name)
        if a.show or mark:
            print(
                f"{name:24}{old[0]:13.3f}-{old[1]:<13.3f}{new[0]:13.3f}-{new[1]:<13.3f}"
                f"{gain[0]:7.3f}-{gain[1]:<7.3f} {mark}"
            )
    print(
        f"{sum(map(len, cells.values()))} runs of 30 paired blocks, {len(cells)} workloads, "
        f"{len(marks['BLOCKS'])} blocking, {len(marks['accident'])} accidents, "
        f"{len(marks['control'])} in controls, {len(moved)} moved over 1.25x {moved}, "
        f"{sum(len(excluded) for _, excluded in found)} parts repeated, "
        f"{built['compiler']}"
    )
    low = min(r["bootstrap_95"][0] for r in cells[PRIMARY])
    gain = span(cells[PRIMARY], "median_speedup")
    print(f"primary {PRIMARY}: {gain[0]:.3f}-{gain[1]:.3f}, lowest 95% bound {low:.3f}")
    require(low > 1.5, f"primary workload: {low}")
    require(not marks["BLOCKS"], f"blocking losses {marks['BLOCKS']}")


if __name__ == "__main__":
    main()
