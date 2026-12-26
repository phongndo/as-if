"""Replay the exact-row study on any host. See row-study-plan.md."""

import argparse
import csv
import sys
from pathlib import Path

import activity_check
import batch_stats
import paired_batches
import paired_evidence as paired
import record
import resample
import row_plan as plan
import row_report as report
import study_series
from record import require
from row_dispatch import check_receipt
from row_inputs import SEEDS, check_description, size, source_tag

ROOT = Path(__file__).with_name("evidence")
IDENTITY = ROOT / "row-study.json"


def environment(m, cpu, part, identity):
    """Bind the measured command, machine, images and live controls."""
    keys = {f"{k}-s{s}" for k in (*plan.LAYOUTS, "ggml") for s in SEEDS}
    study_series.environment(
        plan,
        m,
        cpu,
        part,
        identity,
        keys,
        ggml_commit=plan.LLAMA,
        ggml_flags=plan.FLAGS,
        controls={f"{k}-s{s}": list(plan.CONTROL) for k in plan.LAYOUTS for s in SEEDS},
    )


def batches(cell, trace, copies, reps, rows):
    """Infer every phase independently from the returned times and pair CSV."""
    a, b = cell.baseline, cell.candidate
    keys = {
        k: copies[f"ggml-s{cell.seed}" if k == plan.GGML else cell.link] for k in (a, b)
    }
    require(
        isinstance(trace, dict)
        and trace.keys() == {"timer", "selected", "batches"}
        and trace["timer"] == copies[cell.link]
        and trace["selected"] == keys,
        "batch image selection",
    )
    receipts = trace["batches"]
    evidence = plan.images()[cell.layout]
    n, off = size(cell.case)
    tag = source_tag(cell.case, cell.seed)

    def verify(receipt, name, count, ns):
        check_receipt(receipt, evidence, name, n, count, ns, off, source_tag=tag)

    return paired_batches.replay(cell, receipts, reps, rows, verify)


def replay(files, cpu, part, identity):
    """All cells in one part share the host admission and CPU budget."""
    m = record.validate(files)
    environment(m, cpu, part, identity)
    cells = plan.schedule(cpu)[part]
    keys = [c.key for c in cells]
    require(list(m["runs"]) == list(m["traces"]) == keys, "BF16 comparison order")
    require(m["inputs"].keys() == {c.fixture for c in cells}, "row input set")
    results = []
    spent = 0
    for c in cells:
        fixture = m["inputs"][c.fixture]
        check_description(c.case, c.seed, fixture)
        stats = m["runs"][c.key]
        n = size(c.case)[0]

        def oracle(_n, _s, _c, fixture=fixture):
            return fixture["input_sha256"], fixture["output_sha256"]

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
    return ROOT / f"row-study-{cpu}.tar.gz"


def save():
    """Create the frozen identity independently of the manifest fields."""
    import row_study

    study_series.save(
        plan, row_study.artifacts, series, report.analyze, archive, IDENTITY
    )


def verify(show=False, table=False):
    identity = study_series.read_identity(IDENTITY)
    data, summaries, seen, previous = [], [], set(), 0
    for cpu in plan.CPUS:
        results, excluded, previous = series(
            archive(cpu), cpu, identity, previous, seen
        )
        summaries.append(
            f"BF16 CPU {cpu} parts={len(plan.schedule(cpu))} exclusions={len(excluded)} "
            f"cells={len(results)} blocks={30 * len(results)} batches={sum(r.batches for r in results)} "
            f"sha256={paired.checksum(results)}"
        )
        data.extend(results)
    analysis = report.analyze(data)
    if show or table:
        writer = csv.writer(sys.stdout, lineterminator="\n")
        writer.writerow(
            batch_stats.Result._fields if show else batch_stats.Comparison._fields
        )
        writer.writerows(data if show else analysis)
    else:
        print(*summaries, sep="\n")
        report.display(data, analysis)
    return data


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--save", action="store_true")
    detail = p.add_mutually_exclusive_group()
    detail.add_argument(
        "--show", action="store_true", help="CSV with all cell statistics"
    )
    detail.add_argument(
        "--report", action="store_true", help="CSV with all comparison decisions"
    )
    args = p.parse_args()
    resample.use()
    if args.save:
        save()
    verify(args.show, args.report)


if __name__ == "__main__":
    main()
