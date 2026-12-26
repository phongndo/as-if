"""Replay the linked uniform-filter study without NumPy, SciPy or an x86 CPU."""

import argparse
import csv
import sys
from collections import Counter
from pathlib import Path

import activity_check
import batch_stats
import paired_batches
import paired_evidence as paired
import record
import resample
import study_series
from record import require
from scipy_ndimage import plan
from scipy_ndimage.scenes import SCENES
from scipy_ndimage.visits import counts, predict

ROOT = Path(__file__).with_name("evidence")
IDENTITY = ROOT / "ndimage-linked.json"


def batches(cell, trace, copies, reps, rows):
    require(isinstance(trace, dict) and trace.keys() == {"batches"}, "image batch log")
    expected = counts(predict(SCENES[cell.case]))

    def verify(receipt, name, count, ns):
        require(
            receipt.keys() == {"name", "copy", "repetitions", "elapsed_ns", "native"}
            and receipt["name"] == name
            and receipt["copy"] == copies[cell.link(name)]
            and type(receipt["repetitions"]) is type(receipt["elapsed_ns"]) is int
            and receipt["repetitions"] == count
            and receipt["elapsed_ns"] == ns,
            "image batch selection or clock",
        )
        if name == "checked":
            expected.check(receipt["native"], count)
        else:
            require(receipt["native"] is None, "untraced extension has native counts")

    return paired_batches.replay(cell, trace["batches"], reps, rows, verify)


def replay(files, cpu, part, identity):
    m = record.validate(files)
    cells = plan.schedule(cpu)[part]
    study_series.environment(
        plan,
        m,
        cpu,
        part,
        identity,
        plan.copy_keys(cells),
        controls=plan.controls(cells),
        utc_end_ns=m.get("utc_end_ns"),
    )
    return replay_cells(files, m, cells, cpu, part)


def replay_cells(files, m, cells, cpu, part):
    """Rebuild every cell before checking the clock, even for a refused part."""
    require(
        list(m["runs"]) == list(m["traces"]) == [c.key for c in cells],
        "comparison order",
    )
    inputs = plan.fixture()["inputs"]
    expected = {c.fixture: inputs[c.fixture] for c in cells}
    require(
        paired.checksum(m["inputs"]) == paired.checksum(expected), "image input records"
    )
    results = []
    spent = 0
    for c in cells:
        n = SCENES[c.case].units
        stats = m["runs"][c.key]

        def oracle(_n, _seed, _case, entry=inputs[c.fixture]):
            return entry["input_sha256"], entry["output_sha256"]

        paired.check_run(c.key, stats, oracle, c.case, n, c.seed)
        reps = stats["repetitions"]
        data = files[c.key + ".csv"]
        rows = record.measurements(data, c.key)
        _, losses, ties = paired.observations(c.key, data, reps)
        count, warm, elapsed = batches(c, m["traces"][c.key], m["copies"], reps, rows)
        spent += elapsed
        results.append(
            batch_stats.result(
                cpu, part, c, n, reps, count, warm, rows, stats, losses, ties
            )
        )
    return results, *activity_check.budget(m, spent), set(m["copies"].values())


def series(path, cpu, identity, previous, seen):
    return study_series.series(plan, replay, path, cpu, identity, previous, seen)


def archive(cpu):
    return ROOT / f"ndimage-linked-{cpu}.tar.gz"


def save():
    import ndimage_linked

    study_series.save(
        plan, ndimage_linked.artifacts, series, plan.analyze, archive, IDENTITY
    )


def display(rows, analysis):
    for base in (
        "wheel",
        "clang",
        "gcc",
        "previous",
        "gccprevious",
        "grouped",
        "gccgroup",
    ):
        results = [
            r for r in analysis if r.candidate == "checked" and r.baseline == base
        ]
        tally = Counter(r.decision for r in results)
        print(
            f"Against {base}",
            *(f"{k}={tally[k]}" for k in ("advantage", "loss", "inconclusive")),
        )
    arms = {a for a, _ in plan.STANDARD}
    ahead = [
        case
        for case in SCENES
        if {
            r.baseline
            for r in analysis
            if r.candidate == "checked" and r.case == case and r.decision == "advantage"
        }
        >= arms
    ]
    print(
        "Checked ahead of the wheel and both stock rebuilds on",
        ", ".join(ahead) or "no case",
    )
    [control] = [r for r in analysis if (r.baseline, r.candidate) == plan.PLACEBO]
    print(
        f"Identical copies on spots {control.decision} range=[{control.median_min:.5f},{control.median_max:.5f}]"
    )
    calls = groups = 0
    for r in rows:
        if r.candidate == "checked":
            native = counts(predict(SCENES[r.case])).repeated(30 * r.repetitions)
            calls += native.calls
            groups += native.groups
    print(f"Measured checked helper entries={calls} complete groups={groups}")
    print(
        f"Short cells={sum(r.short_cells for r in analysis)}",
        f"drifting cells={sum(r.drifting_cells for r in analysis)}",
    )


def verify(show=False, table=False):
    identity = study_series.read_identity(IDENTITY)
    rows, summaries, seen, previous = [], [], set(), 0
    for cpu in plan.CPUS:
        results, excluded, previous = series(
            archive(cpu), cpu, identity, previous, seen
        )
        summaries.append(
            f"ndimage CPU {cpu} parts={len(plan.schedule(cpu))} exclusions={len(excluded)} "
            f"cells={len(results)} blocks={30 * len(results)} batches={sum(r.batches for r in results)} "
            f"sha256={paired.checksum(results)}"
        )
        rows.extend(results)
    analysis = plan.analyze(rows)
    if show or table:
        writer = csv.writer(sys.stdout, lineterminator="\n")
        writer.writerow(
            batch_stats.Result._fields if show else batch_stats.Comparison._fields
        )
        writer.writerows(rows if show else analysis)
    else:
        print(*summaries, sep="\n")
        display(rows, analysis)
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--save", action="store_true")
    detail = parser.add_mutually_exclusive_group()
    detail.add_argument("--show", action="store_true", help="CSV of cell statistics")
    detail.add_argument(
        "--report", action="store_true", help="CSV of comparison decisions"
    )
    args = parser.parse_args()
    resample.use()
    if args.save:
        save()
    verify(args.show, args.report)


if __name__ == "__main__":
    main()
