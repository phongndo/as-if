"""Reconstruct the greedy trials from retained IDs, traces and phase clocks."""

import argparse
import csv
import io
import statistics
import struct
from pathlib import Path

from greedy import EOG, IMAGES
from greedy_check import REFERENCES, checksum
from greedy_inputs import ARMS, LIMIT, SEEDS, SUITES, prompt
from greedy_time import BINARIES, PLAN, WEIGHTS, fixtures
from inference_wait import verify_samples
from pairs import summarize
from record import digest, load, require, validate

ROOT = Path(__file__).with_name("evidence")
REVISION = "d9266d772531545cce5b83c6b55ae0f6456008d4"


def continuation(h, method, room):
    """Independent forward search. h includes the first, known token."""
    if not room or method == "-" or h[-1] in EOG:
        return []
    if method == "B":
        return [h[-1]] * room
    if method in ("N", "n"):
        size, cap = (12, 48) if method == "N" else (2, 5)
        old = h[:-1]
        if len(old) < size + cap + 2:
            return []
        # Match an n-gram starting after index 0 with at least one
        # committed follower. Upstream uses only the last match.
        tails = [
            old[j : j + cap]
            for j in range(size + 1, len(old))
            if old[j - size : j] == h[-size:]
        ]
        return tails[-1][:room] if tails and len(tails[-1]) >= size else []
    require(method in ("A", "I", "L"), "unexpected proposer")
    draft = []
    while len(draft) < room:
        # Rank every available continuation by length (capped at 4),
        # breaking ties in favor of the later occurrence.
        key = h + draft

        def match(j, key=key):
            k = 0
            while k < j and h[j - 1 - k] == key[-1 - k]:
                k += 1
            return min(4, k), j, k

        length, j, actual = max(map(match, range(len(h))))
        if length < 2:
            break
        if method == "I":
            draft.append(h[j])
            continue
        if method == "A":
            room = min(room, 2 + 3 * sum(actual >= b for b in (3, 5, 8)))
        for i in range(room):
            draft.append(h[j + (i % (len(h) - j))])
        break
    return draft


def replay(ref, arm, trace):
    _, method, width = ARMS[arm]
    prefix, result = ref["prompt"], ref["generated"]
    require(
        0 < len(result) <= LIMIT
        and (len(result) == LIMIT or result[-1] in EOG)
        and not EOG.intersection(result[:-1])
        and ref["stopped"] == int(result[-1] in EOG),
        "truncated or continued past stop",
    )
    pos = 0
    for ids, kept in trace:
        require(
            pos < len(result)
            and type(kept) is int
            and 1 <= kept <= len(ids)
            and all(type(i) is int for i in ids),
            "invalid commitment",
        )
        first = result[pos]
        room = min(width, LIMIT - pos) - 1
        suffix = continuation(prefix + result[: pos + 1], method, room)
        require(ids == [first, *suffix], "wrong draft")
        require(ids[:kept] == result[pos : pos + kept], "kept a mismatch")
        pos += kept
        require(
            kept == len(ids) or pos == len(result) or result[pos] != ids[kept],
            "discarded a match",
        )
    require(pos == len(result), "missing continuation")


def work(trace):
    return (
        len(trace),
        sum(n - 1 for _, n in trace),
        sum(len(t) - 1 for t, _ in trace),
        sum(n < len(t) for t, n in trace),
    )


def positions(trace):
    return [
        (sum(n > i for _, n in trace), sum(len(t) > i for t, _ in trace))
        for i in range(1, max(len(t) for t, _ in trace))
    ]


def phases(stats, rows, arms):
    verify_samples(stats, rows, arms)
    times = stats["phases_ns"]
    order = list(arms) * 3
    for r in rows:
        order.extend(arms if r["first"] == arms[0] else reversed(arms))
    require(len(times) == len(order) == 66, "wrong number of phases")
    for (label, pre, gen), (total, _), name in zip(times, stats["inference_ns"], order):
        require(
            name == label
            and type(pre) is int
            and type(gen) is int
            and pre > 0
            and gen > 0
            and pre + gen <= total,
            "phase order or clock",
        )
    # Re-pair the generation interval using the recorded command order.
    paired = []
    for i, r in enumerate(rows):
        pair = {name: gen for name, _, gen in times[6 + 2 * i : 8 + 2 * i]}
        paired.append(dict(r, baseline_ns=pair[arms[0]], candidate_ns=pair[arms[1]]))
    return paired


def study(files, suite, m, refs):
    require(
        m["revision"] == REVISION
        and m["suite"] == suite
        and m["command"]
        == [
            "benchmarks/greedy_time.py",
            "--cpu",
            "11",
            "--out",
            f".local/results/greedy-{suite}-1",
            "--suite",
            suite,
        ],
        "different experiment",
    )
    require(
        m["cpu"] == 11
        and m["topology/thread_siblings_list"] == "11,27"
        and m["hardware"]["microcode"] == "0xb404035"
        and "9950X" in m["hardware"]["model name"]
        and m["kernel"] == "6.18.67"
        and m["cpufreq/scaling_governor"] == "performance"
        and m["cpufreq/scaling_driver"] == "amd-pstate-epp"
        and m["clang"] == "clang version 23.1.5"
        and m["clock"] == "CLOCK_MONOTONIC_RAW",
        "unexpected host or timer",
    )
    require(
        m.get("schedstat") == m.get("inference_wait") == "thread-self"
        and m["controller_cpu"] == 6
        and m["controller_cache"] == "0-7,16-23"
        and m["cache/index3/shared_cpu_list"] == "8-15,24-31",
        "thread measurements or placement",
    )
    require(
        m["plan"] == PLAN
        and m["weights_sha256"] == WEIGHTS
        and m["reference_sha256"] == REFERENCES
        and checksum(refs) == REFERENCES
        and checksum({p: data["sha256"] for p, data in m["libraries"].items()})
        == BINARIES,
        "plan, model, references or build",
    )
    group, before, after = SUITES[suite]
    arms = (before, after)
    comparisons = {}
    for seed in SEEDS:
        fmt, text = prompt(group, seed)
        src = struct.pack("<II", fmt, LIMIT) + text.encode()
        ref = refs[f"{group}-{seed}"]
        for image in IMAGES:
            name = f"{image}-{suite}-{before}-vs-{after}-s{seed}"
            require(name in m["runs"], f"missing {name}")
            stats = m["runs"][name]
            require(
                stats["seed"] == seed
                and stats["units"] == 1
                and stats["input_sha256"] == digest(src)
                and stats["output_sha256"] == ref["observation"],
                "normalization, input or returned bytes",
            )
            require(list(stats["proposals"]) == list(arms), "wrong arms")
            for arm in arms:
                replay(ref, arm, stats["proposals"][arm])
            rows = list(
                csv.DictReader(io.StringIO(files[name + ".csv"].decode(), newline=""))
            )
            comparisons[name] = phases(stats, rows, arms)
    require(
        list(m["runs"]) == list(comparisons), "missing, extra or reordered comparison"
    )
    return comparisons


def metrics(stats, paired):
    generation = summarize(paired)
    result = []
    for side in ("baseline", "candidate"):
        total = stats[f"{side}_ns_per_unit"]
        gen = statistics.median(r[f"{side}_ns"] for r in paired)
        result.extend([total / 1e6, gen / 1e6])
    return (
        *result,
        stats["median_speedup"],
        generation["median_speedup"],
        *stats["bootstrap_95"],
        *generation["bootstrap_95"],
    )


def report(suite, runs, comparisons, refs, details):
    group, before, after = SUITES[suite]
    for seed in SEEDS:
        tag = f"{group}-{seed}"
        ref = refs[tag]
        n = len(ref["generated"])
        matched = [key for key in runs if key.endswith(f"-s{seed}")]
        both = [metrics(runs[k], comparisons[k]) for k in matched]

        def span(index, places=4, both=both):
            a, b = sorted(row[index] for row in both)
            return f"{a:.{places}f}–{b:.{places}f}"

        print(
            f"| `{suite}` | {seed} | {span(0, 2)} | {span(2, 2)} | {span(4)}× | "
            f"{span(1, 2)} | {span(3, 2)} | {span(5)}× |"
        )
        if details:
            for k, m in zip(matched, both):
                print(
                    f"{k}: request {m[4]:.4f} [{m[6]:.4f},{m[7]:.4f}] "
                    f"generation {m[5]:.4f} [{m[8]:.4f},{m[9]:.4f}] "
                    f"tokens/s {1000 * n / m[1]:.2f} → {1000 * n / m[3]:.2f}"
                )
            for arm in (before, after):
                trace = runs[matched[0]]["proposals"][arm]
                print(f"{tag} {arm}: {work(trace)} {positions(trace)}")


def appendix(studies, seen, refs):
    yield "# Greedy decoding: individual measurements"
    yield ""
    yield "See the [report](greedy-results.md) for scope, interpretation and caveats."
    yield "Regenerate with `python3 -B benchmarks/greedy_evidence.py --appendix`."
    yield "Each input number selects a different prompt in its group. A and B are"
    yield "the ordinary and alternate link layouts. Times are medians, in ms;"
    yield "ratios are medians of 30 paired ratios with separate 95% bootstrap"
    yield "intervals. Rates count all committed IDs, including any terminal ID,"
    yield "per second of median generation time. The request includes generation."
    for suite, (runs, comparisons) in studies.items():
        group, before, after = SUITES[suite]
        yield ""
        yield f"## `{suite}`: `{before}` → `{after}`, {group} prompts"
        yield ""
        yield (
            "| Input | Layout | Request ms | Request ratio [95%] | Generation ms | "
            "Generation ratio [95%] | IDs/s |"
        )
        yield "|---:|:---:|---:|---:|---:|---:|---:|"
        for k, stats in runs.items():
            seed = stats["seed"]
            n = len(refs[f"{group}-{seed}"]["generated"])
            layout = "B" if k.startswith("greedy-alt-") else "A"
            a, b, c, d, x, y, xlo, xhi, ylo, yhi = metrics(stats, comparisons[k])
            yield (
                f"| {seed} | {layout} | {a:.3f} → {c:.3f} | {x:.4f} [{xlo:.4f}, {xhi:.4f}] | "
                f"{b:.3f} → {d:.3f} | {y:.4f} [{ylo:.4f}, {yhi:.4f}] | "
                f"{1000 * n / b:.2f} → {1000 * n / d:.2f} |"
            )
    yield ""
    yield "## Work per request"
    yield ""
    yield "The two layouts and all occurrences of a given arm and input had"
    yield "identical proposals and cutoffs. Each generation call contributes one"
    yield "known ID. Add the accepted guesses to the calls to get the output length."
    yield "Rollbacks count calls removing any suffix. The final column gives the"
    yield "accepted/offered count by guess position starting at 1. Offers beyond"
    yield "an earlier rejection or end marker count in the denominator."
    yield ""
    yield "| Input | Arm | Calls | Accepted/offered | Rollbacks | By position |"
    yield "|---|---|---:|---:|---:|---|"
    for (group, seed, arm), trace in sorted(seen.items()):
        calls, yes, guesses, back = work(trace)
        by_pos = " ".join(f"{a}/{b}" for a, b in positions(trace))
        yield (
            f"| {group}-{seed} | `{arm}` | {calls} | {yes}/{guesses} | "
            f"{back} | {by_pos or '—'} |"
        )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=ROOT)
    parser.add_argument("--show", action="store_true")
    parser.add_argument("--details", action="store_true")
    parser.add_argument("--appendix", action="store_true")
    parser.add_argument("--verify", type=Path, help="check the full results appendix")
    args = parser.parse_args()
    if args.appendix and (args.show or args.details):
        parser.error("--appendix cannot be combined with --show or --details")
    refs = fixtures()
    seen = {}
    studies = {}
    n = 0
    for suite, (group, _, _) in SUITES.items():
        files = load(args.root / f"greedy-{suite}.tar.gz")
        m = validate(files)
        runs = m["runs"]
        comparisons = study(files, suite, m, refs)
        studies[suite] = runs, comparisons
        n += len(comparisons)
        for s in runs.values():
            for arm, trace in s["proposals"].items():
                k = (group, s["seed"], arm)
                require(
                    seen.setdefault(k, trace) == trace,
                    "different trajectory across sessions",
                )
        if args.show or args.details:
            report(suite, runs, comparisons, refs, args.details)
    require(n == 96 and len(seen) == 60, "greedy study coverage")
    if args.verify or args.appendix:
        data = "\n".join(appendix(studies, seen, refs)) + "\n"
        if args.verify:
            require(
                args.verify.read_bytes() == data.encode(), "changed greedy appendix"
            )
        if args.appendix:
            print(data, end="")
            return
    print(
        f"Greedy: {len(refs)} requests, {len(seen)} trajectories, {n} comparisons, "
        f"{n * 30:,} pairs, {n * 66:,} inference and phase observations"
    )


if __name__ == "__main__":
    main()
