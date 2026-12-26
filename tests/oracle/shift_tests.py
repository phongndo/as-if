"""Compute minimum shift-test suites from the archived masks and batches.

The cost can be a single entry call, a vector of verdicts on one input
or the conjunction of all verdicts on one input. The last choice can
permanently lose distinctions. It gets its own masks and message count.
"""

import argparse
import json
import sys
from collections import Counter
from pathlib import Path

import shift_decisions as decision
import shift_record
from scalar_words import ENTRY, ORACLE, require

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from tests.observations import guards as g

SUITES = ORACLE / "evidence/shift-suites.json"


def indices(mask):
    return [i.bit_length() - 1 for i in g.bits(mask)]


def positions(data):
    # Store one concrete witness per mask, choosing the least unsigned
    # input first and breaking ties in the order of functions.inc.
    singles = {}
    for (entry, trace), count in data.entries.items():
        key = count.first, entry
        singles[trace.bad] = min(key, singles.get(trace.bad, key))
    yield "call", {key: (mask,) for mask, key in singles.items()}
    vectors = {
        part.first: tuple(t.bad for _, t in row) for row, part in data.batches.items()
    }
    require(len(vectors) == len(data.batches), "joint witnesses coincide")
    require(
        set(singles) - {0} == {m for row in vectors.values() for m in row},
        "joint masks",
    )
    yield "vector", vectors
    yield "conjunction", {x: (g.union(ms),) for x, ms in vectors.items()}


def show(x):
    if isinstance(x, tuple):
        word, entry = x
        return [ENTRY[entry], f"{word:08x}"]
    return f"{x:08x}"


def certificate(batches, target):
    hits = g.choices(batches, target)
    required = set().union(*hits.values())
    best = g.minimum(hits)
    require(set().union(*(hits[w] for w in best)) == required, "incomplete suite")
    bound = g.incompatible(hits, len(best))
    result = {"inputs": list(map(show, sorted(best)))}
    if bound is not None:
        chosen = set(bound)
        require(len(chosen) == len(best) and chosen <= required, "invalid packing")
        require(
            all(len(row & chosen) <= 1 for row in hits.values()), "overlapping packing"
        )
        result["incompatible"] = [indices(m) for m in sorted(chosen)]
    return result


def describe(data):
    result = {}
    for name, batches in positions(data):
        family = {m for row in batches.values() for m in row} - {0}
        basis = g.essential(family)
        all_sites = g.union(family)
        # Every witnessed behavior must be reproducible from the basis.
        require(all(g.support(basis, m) == m for m in family), "incorrect mask basis")
        result[name] = {
            "masks": len(family),
            "active": all_sites.bit_count(),
            "essential": [indices(m) for m in sorted(basis)],
            "messages": g.messages(family),
            "all_pairs": certificate(batches, None),
            "unsigned": certificate(batches, all_sites),
            "signed": certificate(batches, 0),
        }
    return result


def identification(data, fixed):
    """Challenge the lower bounds by enumerating literal answer strings."""
    positions_by_mode = dict(positions(data))
    calls = positions_by_mode["call"]
    merged = positions_by_mode["conjunction"]
    raw = {m: w for w, (m,) in calls.items() if m}
    single = set(raw)
    joined = {m for (m,) in merged.values() if m}
    active = g.union(single)
    adaptive = decision.solve(merged, active)
    # Site 96 is the window shift, 101 the normalization in the same helper.
    # No row can expose the former alone. Every other singleton occurs.
    window, norm = 1 << 96, 1 << 101
    require(
        all(not m & window or m & norm for m in single)
        and (window | norm) in single
        and set(g.bits(active ^ window)) <= single,
        "changed Bessel implication",
    )
    exact = {decision.answers(single, s) for s in decision.subsets(active)}
    coarser = {decision.answers(joined, s) for s in decision.subsets(active)}
    n = len(exact)
    require(
        n
        == fixed["call"]["messages"]
        == fixed["vector"]["messages"]
        == 3 * 2 ** (active.bit_count() - 2)
        and len(coarser) == adaptive["states"] == fixed["conjunction"]["messages"],
        "literal answer strings",
    )
    # No decision tree can recover a per-call answer from merged verdicts.
    require(
        decision.answers(joined, 0) == decision.answers(joined, norm)
        and decision.answers(single, 0) != decision.answers(single, norm),
        "expected the merged observer to lose the normalization distinction",
    )
    # Any adaptive procedure must also certify its answer on this path.
    forced = {}
    for name in ("call", "vector"):
        case = certificate(positions_by_mode[name], norm)
        high = len(fixed[name]["all_pairs"]["inputs"])
        require(len(case["incompatible"]) == high, "adaptive lower bound gap")
        forced[name] = case
    require(
        len(fixed["vector"]["unsigned"]["inputs"])
        == len(fixed["conjunction"]["unsigned"]["inputs"]),
        "all-pass certificate changed under conjunction",
    )
    return {
        "active_assignments": 1 << active.bit_count(),
        "same_merged_verdicts": {
            "waived": [[], indices(norm)],
            "distinction": show(raw[norm]),
        },
        "waive_normalization_only": forced,
        "conjunction_tree": adaptive,
    }


def counts(data):
    masks = Counter()
    for (_, trace), part in data.entries.items():
        masks[trace.bad] += part.count
    require(sum(masks.values()) == len(ENTRY) << 32, "wrong count of calls")
    words = sum(part.count for row, part in data.batches.items() if row)
    return {
        "words_with_failure": words,
        "calls_with_failure": sum(masks.values()) - masks[0],
        "frequencies": [[indices(k), v] for k, v in sorted(masks.items())],
    }


def study(sample, full):
    fixed = describe(full)
    return {
        "sample": describe(sample),
        "full": fixed,
        "identification": identification(full, fixed),
        **counts(full),
    }


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("record", type=Path, nargs="?", default=shift_record.RECORD)
    p.add_argument("--suites", action="store_true")
    args = p.parse_args()
    _, sample, full, _, _ = shift_record.read(args.record)
    results = study(sample, full)
    rendered = json.dumps(results, indent=2) + "\n"
    if args.suites:
        print(rendered, end="")
        return
    require(SUITES.read_text() == rendered, "different shift suites")
    for mode, obs in results["full"].items():
        amounts = " ".join(
            f"{label}={len(obs[label]['inputs'])}"
            for label in ("all_pairs", "unsigned", "signed")
        )
        depth = (
            results["identification"]["conjunction_tree"]["depth"]
            if mode == "conjunction"
            else len(obs["all_pairs"]["inputs"])
        )
        print(
            f"Shift tests {mode} messages={obs['messages']} {amounts} adaptive={depth}"
        )


if __name__ == "__main__":
    main()
