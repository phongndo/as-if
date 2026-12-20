"""Replay all team trials: host activity, worker clocks, outputs and proposals."""

import argparse
import csv
import io
import struct
from pathlib import Path

from greedy_check import REFERENCES as GREEDY
from greedy_check import checksum
from greedy_evidence import metrics, phases, replay, work
from greedy_inputs import LIMIT, SEEDS, prompt
from greedy_time import fixtures
from llama import WEIGHTS
from record import digest, load, require, validate
from team import IMAGES, verify_team
from team_time import BINARIES, PLAN, REFERENCES, SUITES, TEACHERS, records

ROOT = Path(__file__).with_name("evidence")
REVISION = "d8b8ea0a3a95489e793701a48270d5ea85a6850d"
ARCHIVES = "3e8193c0a33a0a7845672267d06d51ce58b927abe9654f915ccee10201398ecb"


def counters(m):
    """The disjoint activity windows are a prefix of the whole session.
    Both sets of cumulative ticks include all complete windows. The final
    save happens just after the last activity check."""
    total, windows = m["activity"], m["windows"]
    for sample in [*windows, total]:
        require(
            all(type(sample[k]) is int for k in ("elapsed_ns", "wait_ns"))
            and sample["elapsed_ns"] >= 500_000_000,
            "short or invalid activity window",
        )
    dt, dw = [
        total[key] - sum(w[key] for w in windows) for key in ("elapsed_ns", "wait_ns")
    ]
    require(0 <= dw <= dt, "inconsistent controller counters")
    for cpu, (t, b) in total["ticks_by_cpu"].items():
        ticks, busy = (sum(w["ticks_by_cpu"][cpu][i] for w in windows) for i in (0, 1))
        end, end_busy = m["cpu_ticks_total_busy"][cpu]
        require(
            0 <= b - busy <= t - ticks and 0 <= end_busy - b <= end - t,
            "inconsistent cumulative ticks",
        )
    timed = sum(t for s in m["runs"].values() for t, _, _ in s["pool"]["samples"])
    require(timed < total["elapsed_ns"], "overlapping timers")


def study(files, suite, m, refs, greedy):
    size, group, before, after = SUITES[suite]
    arms = (before, after)
    cores = [15, *range(16 - size, 15)]
    require(
        m["revision"] == REVISION
        and m["suite"] == suite
        and m["command"]
        == [
            "benchmarks/team_time.py",
            "--cpu",
            "15",
            "--out",
            f".local/results/team-{suite}-1",
            "--suite",
            suite,
        ],
        "different experiment",
    )
    require(
        m["cpu"] == 15
        and m["topology/thread_siblings_list"] == "15,31"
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
        m["schedstat"] == "thread-self"
        and m["inference_wait"] == "task/schedstat"
        and m["controller_cpu"] == 6
        and m["controller_cache"] == "0-7,16-23"
        and m["cache/index3/shared_cpu_list"] == "8-15,24-31"
        and m["team_cpus"] == cores
        and m["team_siblings"] == [i + 16 for i in cores]
        and set(m["cpu_ticks_total_busy"]) == {f"cpu{i}" for i in range(32)},
        "thread measurements or placement",
    )
    require(
        m["plan"] == PLAN
        and m["weights_sha256"] == WEIGHTS
        and m["reference_sha256"] == REFERENCES == checksum(refs)
        and m["greedy_sha256"] == GREEDY == checksum(greedy)
        and checksum({p: data["sha256"] for p, data in m["libraries"].items()})
        == BINARIES,
        "plan, model, references or build",
    )
    results = {}
    for seed in SEEDS:
        tag = f"{group}-{seed}"
        if group in TEACHERS:
            src, dst = refs[tag]["input"], refs[tag]["output"]
        else:
            fmt, text = prompt(group, seed)
            src = digest(struct.pack("<II", fmt, LIMIT) + text.encode())
            dst = greedy[tag]["observation"]
        for image in IMAGES:
            name = f"{image}-{suite}-{before}-vs-{after}-s{seed}"
            require(name in m["runs"], f"missing {name}")
            s = m["runs"][name]
            require(
                s["seed"] == seed
                and s["units"] == 1
                and s["input_sha256"] == src
                and s["output_sha256"] == dst,
                "normalization, input or returned bytes",
            )
            rows = list(
                csv.DictReader(io.StringIO(files[name + ".csv"].decode(), newline=""))
            )
            verify_team(s, rows, arms, cores)
            if group in TEACHERS:
                require(
                    "proposals" not in s and "phases_ns" not in s,
                    "unexpected generation",
                )
                results[name] = None
            else:
                require(list(s["proposals"]) == list(arms), "wrong generation arms")
                for arm in arms:
                    replay(greedy[tag], arm, s["proposals"][arm])
                results[name] = phases(s, rows, arms)
    require(list(m["runs"]) == list(results), "missing, extra or reordered comparison")
    counters(m)
    return results


def timing(a, b, ratio, low, high):
    return f"{a:.3f} → {b:.3f} | {ratio:.4f} [{low:.4f}, {high:.4f}]"


def appendix(studies, seen, greedy):
    yield "# Multicore SmolLM2 measurements"
    yield ""
    yield "See the [plan](../benchmarks/team-plan.md) and [report](team-results.md)."
    yield "Times are medians in milliseconds. Ratios are medians of 30 paired"
    yield "baseline/candidate ratios with 95% paired bootstrap intervals. A and"
    yield "B identify ordinary and reversed link layouts. Each seed selects a"
    yield "specific input. Generation is a subinterval of the complete request."
    yield "IDs/s counts committed tokens, including any end marker, per second of"
    yield "median generation time. Rebuild with `python3 -B benchmarks/team_evidence.py --appendix`."
    for suite, (runs, results) in studies.items():
        count, group, b, c = SUITES[suite]
        yield ""
        yield f"## `{suite}`: `{b}` → `{c}`, {group}, {count} worker{'s' if count > 1 else ''}"
        yield ""
        head = "| Input | Layout | Time | Ratio [95%] |"
        rule = "|---:|:---:|---:|---:|"
        if group not in TEACHERS:
            head += " Generation | Generation ratio [95%] | IDs/s |"
            rule += "---:|---:|---:|"
        yield head
        yield rule
        for name, s in runs.items():
            seed = s["seed"]
            layout = "B" if name.startswith("team-alt-") else "A"
            first = f"| {seed} | {layout} | "
            if group in TEACHERS:
                yield (
                    first
                    + timing(
                        s["baseline_ns_per_unit"] / 1e6,
                        s["candidate_ns_per_unit"] / 1e6,
                        s["median_speedup"],
                        *s["bootstrap_95"],
                    )
                    + " |"
                )
            else:
                n = len(greedy[f"{group}-{seed}"]["generated"])
                a, g, t, h, x, y, xl, xh, yl, yh = metrics(s, results[name])
                yield (
                    first
                    + timing(a, t, x, xl, xh)
                    + " | "
                    + timing(g, h, y, yl, yh)
                    + f" | {1000 * n / g:.2f} → {1000 * n / h:.2f} |"
                )
    yield ""
    yield "## Committed work"
    yield ""
    yield "One known ID per call plus accepted guesses gives total committed IDs,"
    yield "including any end marker. Count all offers, including those beyond an"
    yield "earlier rejection or end marker. Rollbacks count discarded suffixes."
    yield "The proposals and cutoffs for each arm and input agreed across all"
    yield "occurrences, worker counts and layouts."
    yield ""
    yield "| Input | Arm | Calls | Accepted/offered | Rollbacks |"
    yield "|---|---|---:|---:|---:|"
    for (group, seed, arm), trace in sorted(seen.items()):
        calls, kept, offered, cuts = work(trace)
        yield f"| {group}-{seed} | `{arm}` | {calls} | {kept}/{offered} | {cuts} |"


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--root", type=Path, default=ROOT)
    p.add_argument("--appendix", action="store_true")
    p.add_argument("--verify", type=Path)
    args = p.parse_args()
    refs, greedy = records(), fixtures()
    paths = {k: args.root / f"team-{k}.tar.gz" for k in SUITES}
    require(
        digest(b"".join(p.read_bytes() for p in paths.values())) == ARCHIVES,
        "team archive set changed",
    )
    seen, studies = {}, {}
    n = worker = post = 0
    for suite, (size, group, _, _) in SUITES.items():
        files = load(paths[suite])
        m = validate(files)
        pairs = study(files, suite, m, refs, greedy)
        studies[suite] = m["runs"], pairs
        n += len(pairs)
        for s in m["runs"].values():
            worker += size * len(s["pool"]["samples"])
            post += len(s.get("phases_ns", []))
            for arm, trace in s.get("proposals", {}).items():
                tag = group, s["seed"], arm
                require(
                    seen.setdefault(tag, trace) == trace,
                    "different trajectory across sessions",
                )
    require(
        (len(studies), n, worker, post, len(seen)) == (22, 132, 42372, 3564, 33),
        "team coverage",
    )
    if args.verify or args.appendix:
        text = "\n".join(appendix(studies, seen, greedy)) + "\n"
        if args.verify:
            require(args.verify.read_bytes() == text.encode(), "changed team appendix")
        if args.appendix:
            print(text, end="")
            return
    print(
        f"Teams: {len(studies)} sessions, {n} comparisons, {n * 30:,} pairs, "
        f"{n * 66:,} inference samples, {worker:,} worker and {post:,} phase records, "
        f"{len(seen)} trajectories"
    )


if __name__ == "__main__":
    main()
