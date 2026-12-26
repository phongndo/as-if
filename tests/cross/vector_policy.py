"""Compare the observed replies, fixed questions and two decision trees in Lean."""

import subprocess
import sys
from itertools import combinations
from math import prod
from pathlib import Path

if not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from tests.cross import leaf_record

CAPACITIES = (4, 8, 16)


def choices(m, n):
    if n <= m:
        return range(n, n + 1)
    # Include the upper endpoint. At 2*m-1 even the smaller endpoint is m.
    return range(min((n + 1) // 2, m), m + 1)


def explore(traces):
    """Only the finite set of requests in the archive. The proof treats every Nat."""
    positions = range(33)
    bands = {m: [n for n in positions if len(choices(m, n)) > 1] for m in CAPACITIES}
    counts = [prod(len(choices(m, n)) for n in positions) for m in CAPACITIES]
    if counts != [4, 576, 1625702400]:
        raise ValueError("unexpected legal policy counts")
    if len(traces) != 6 or any(len(row) != 33 for row in traces):
        raise ValueError("missing recorded modes or requests")
    for i, row in enumerate(traces):
        m = CAPACITIES[i // 2]
        if any(row[n] != choices(m, n)[0 if i % 2 else -1] for n in positions):
            raise ValueError(f"wrong policy for capacity {m}")

    def separates(qs):
        return len({tuple(row[q] for q in qs) for row in traces}) == 6

    if any(separates(qs) for qs in combinations(positions, 2)):
        raise ValueError("two fixed requests distinguish every mode")
    triples = {qs for qs in combinations(positions, 3) if separates(qs)}
    if len(triples) != 168 or (5, 9, 17) not in triples:
        raise ValueError("unexpected fixed request sets")
    # For each possible first request, can each group sharing the first
    # answer finish in one further query? The second question may differ.
    starts = []
    for first in positions:
        groups = [
            [row for row in traces if row[first] == v]
            for v in {row[first] for row in traces}
        ]
        if all(
            any(len({row[q] for row in g}) == len(g) for q in positions) for g in groups
        ):
            starts.append(first)
    if starts != list(range(9, 33)):
        raise ValueError("wrong first questions for six modes")
    return bands


def statements(traces):
    bands = explore(traces)
    source = [
        "import AsIfReal.VectorPolicy",
        "open AsIfReal.VectorPolicy",
        "example : Fixed Configured [5,9,17] := configured_requests",
        f"example : allRequests = {[q for band in bands.values() for q in band]} := by decide +kernel",
        "example : ∀ d, Adaptive Configured d ↔ 2 ≤ d := configured_adaptive",
        "example : ∀ d, Adaptive Legal d ↔ 14 ≤ d := legal_adaptive",
    ]
    # Only the first 33 replies are known. The total function used by the
    # test is zero elsewhere. Check every query on the actual path.
    for i, row in enumerate(traces):
        m = CAPACITIES[i // 2]
        rule = "balanced" if i % 2 else "maximal"
        other = "maximal" if i % 2 else "balanced"
        # Reverse only the choice at the last ambiguous request. The
        # two-query protocol never asks it. The legal protocol must.
        switch = bands[m][-1]
        small = [17] if m == 16 else [17, m + 1]
        large = [17] + [n for n in bands[m] if n != 17]
        source.extend(
            [
                f"private def observed{i} : List Nat := {list(row)}",
                f"private def reply{i} (n : Nat) := (observed{i}[n]?).getD 0",
                f"private def edit{i} (n : Nat) := if n = {switch} then {other} {m} n else {rule} {m} n",
                f"example : Legal {m} edit{i} := by",
                "  intro n",
                f"  have cap : Capacity {m} := by unfold Capacity; decide",
                f"  unfold edit{i}",
                "  split",
                f"  · exact configured_legal (f := {other} {m}) cap (.{'inl' if i % 2 else 'inr'} rfl) n",
                f"  · exact configured_legal (f := {rule} {m}) cap (.{'inr' if i % 2 else 'inl'} rfl) n",
                f"theorem trace{i} :",
                f"  (List.range 33).map ({rule} {m}) = observed{i} ∧",
                f"  path configuredPlan reply{i} = {small} ∧",
                f"  path legalPlan reply{i} = {large} ∧",
                f"  answer configuredPlan reply{i} = {[row[n] for n in small]} ∧",
                f"  answer legalPlan reply{i} = {[row[n] for n in large]} ∧",
                f"  answer configuredPlan edit{i} = answer configuredPlan reply{i} ∧",
                f"  answer legalPlan edit{i} ≠ answer legalPlan reply{i} ∧",
                f"  answer configuredPlan reply{i} ≠ {[traces[i ^ 1][n] for n in small]} :=",
                "  by decide +kernel",
                f"#print axioms trace{i}",
            ]
        )
    return "\n".join(source) + "\n"


def main():
    traces = leaf_record.verify(leaf_record.load())
    result = subprocess.run(
        ["lake", "env", "lean", "-j1", "-DwarningAsError=true", "--stdin"],
        cwd="real",
        input=statements(traces),
        text=True,
        capture_output=True,
        check=False,
    )
    expected = [
        f"'trace{i}' depends on axioms: [propext, Classical.choice]" for i in range(6)
    ]
    if result.returncode or result.stderr or result.stdout.splitlines() != expected:
        raise ValueError(f"unexpected Lean check: {result.stdout}{result.stderr}")
    print(
        "Vector policies matched 6 traces and 12 Lean paths, separated 6 hidden edits and 6 mode swaps"
    )


if __name__ == "__main__":
    main()
