"""Replay a paired study and check the exact tables shown in its study page."""

import argparse
import sys
from contextlib import redirect_stdout
from pathlib import Path

import batch_stats
import resample
from record import require

DOCS = Path(__file__).resolve().parents[1] / "docs"
OUTCOME = {"advantage": "A", "loss": "L", "inconclusive": "I"}


def table(columns, rows):
    def line(values):
        require(len(values) == len(columns), "incomplete table row")
        return "| " + " | ".join(values) + " |"

    return "\n".join(
        [line(columns), line(["---"] + ["---:"] * (len(columns) - 1))]
        + [line(row) for row in rows]
    )


def check(document: str, expected: str) -> None:
    """Require exactly one complete copy, without extra rows."""
    header = expected.splitlines()[0]
    lines = document.splitlines()
    require(lines.count(header) == 1, f"missing or repeated header {header}")
    start = lines.index(header)
    n = len(expected.splitlines())
    if "\n".join(lines[start : start + n]) != expected:
        raise ValueError(f"changed table under {header}")
    for i in (start - 1, start + n):
        if 0 <= i < len(lines):
            require(not lines[i].lstrip().startswith("|"), f"extra row near {header}")


def ratio(r: batch_stats.Comparison):
    # Classify on full-precision interval endpoints, never on rounded medians.
    return f"{r.median_min:.3f}–{r.median_max:.3f} {OUTCOME[r.decision]}"


def bf16(comparisons):
    from row_report import CASES, MASKED, ROW, field_wins

    masked = {(c.case, c.baseline): c for c in comparisons if c.candidate == MASKED}
    require(field_wins(comparisons) == ["bits"], "BF16 portfolio result")
    require(
        all(masked[case, ROW].decision == "loss" for case in ("spread", "all")),
        "BF16 fallback comparison",
    )
    rows = []
    for case in CASES:
        wins = sum(c.decision == "advantage" for c in masked.values() if c.case == case)
        show = (ROW, "probe64", "ggml_cpu_fp32_to_bf16")
        rows.append([f"`{case}`", *(ratio(masked[case, b]) for b in show), str(wins)])
    return [table(["Row", "Original", "`probe64`", "ggml CPU", "Wins"], rows)]


def micros(low, high):
    return f"{low / 1000:,.2f}–{high / 1000:,.2f}"


def filters(comparisons):
    from scipy_ndimage import plan

    cells = {(r.case, r.baseline, r.candidate): r for r in comparisons}
    require(len(cells) == len(comparisons), "duplicate filter comparison")
    for case in plan.FULL:
        require(
            all(cells[case, *pair].decision == "advantage" for pair in plan.STANDARD)
            and all(
                cells[case, base, "checked"].decision == "loss"
                for base in ("previous", "gccprevious")
            ),
            f"filter portfolio result on {case}",
        )

    def get(case, pair):
        return cells.pop((case, *pair))

    cases = [*plan.FULL, "camera", "coins"]
    cases += [c for c in plan.SCENES if c not in cases]
    rows = []
    for case in cases:
        wheel, clang, gcc = (get(case, p) for p in plan.STANDARD)
        rows.append(
            [
                f"`{case}`",
                ratio(wheel),
                ratio(clang),
                ratio(gcc),
                micros(wheel.baseline_ns_per_call_min, wheel.baseline_ns_per_call_max),
                micros(
                    wheel.candidate_ns_per_call_min, wheel.candidate_ns_per_call_max
                ),
            ]
        )
    results = [
        table(
            ["Call", "Wheel", "Stock Clang", "Stock GCC", "Wheel µs", "Checked µs"],
            rows,
        )
    ]
    groups = (
        (
            ["New copy", "Stock Clang", "Stock GCC", "Earlier Clang", "Earlier GCC"],
            [
                ("clang", "grouped"),
                ("gcc", "gccgroup"),
                ("previous", "grouped"),
                ("gccprevious", "gccgroup"),
            ],
        ),
        (
            ["Checked", "New Clang", "New GCC", "Earlier Clang", "Earlier GCC"],
            [
                (b, "checked")
                for b in ("grouped", "gccgroup", "previous", "gccprevious")
            ],
        ),
    )
    for columns, pairs in groups:
        results.append(
            table(
                columns,
                [
                    [f"`{case}`", *(ratio(get(case, pair)) for pair in pairs)]
                    for case in plan.FULL
                ],
            )
        )
    control = get("spots", plan.PLACEBO)
    results.append(
        table(["Control", "Stock Clang vs copy"], [["`spots`", ratio(control)]])
    )
    require(not cells, "unreported filter comparison")
    return results


def replay(name):
    resample.use()
    if name == "bf16":
        import row_evidence
        import row_report

        return "bf16-masked.md", bf16(row_report.analyze(row_evidence.verify()))

    import ndimage_linked_evidence
    from scipy_ndimage import plan

    return "ndimage-linked.md", filters(plan.analyze(ndimage_linked_evidence.verify()))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("study", choices=("bf16", "filters"))
    p.add_argument(
        "--markdown",
        action="store_true",
        help="print tables instead of checking the study page",
    )
    args = p.parse_args()
    with redirect_stdout(sys.stderr if args.markdown else sys.stdout):
        page, tables = replay(args.study)
    if args.markdown:
        print("\n\n".join(tables))
        return
    doc = (DOCS / page).read_text()
    for expected in tables:
        check(doc, expected)
    print(f"Matched paired result tables in {page} ({len(tables)})")


if __name__ == "__main__":
    main()
