"""Check the fixed-pitch study from the retained observations alone."""

import argparse
import csv
import io
import json
from pathlib import Path

from evidence import SEEDS
from inference_wait import verify_samples
from record import digest, load, require, validate
from tiles import BATCH, FULL, IMAGES, MODES, SUITES, WEIGHTS, images, workload

ROOT = Path(__file__).with_name("evidence")
REVISION = "736b5ab286d1523fb320fac7de84f8fed8fb0b0f"
BINARIES = "1f4c60fda54fcb0566625fd74c7182387e3b355bcf87d5d7057bd88e7d81eb02"
REFERENCES = "033e19bb4301d4bd3579072f02134aca09fd692a69f635f4ecf4aa63dbbb665c"
SCHEDULE = "5ee9375028e6199487c0fe7380337ec5af00632b2279f3c54b88c5e0e62fb280"


def checksum(mapping):
    return digest(json.dumps(mapping, sort_keys=True).encode())


def study(files, suite, m, references):
    require(
        m["revision"] == REVISION and m["suite"] == suite,
        "unexpected suite or revision",
    )
    attempt = 3 if suite == "repro" else 1
    require(
        m["command"]
        == [
            "benchmarks/tiles.py",
            "--cpu",
            "11",
            "--out",
            f".local/results/tiles-{suite}-{attempt}",
            "--suite",
            suite,
        ],
        "unexpected timing command",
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
        m.get("schedstat") == m.get("inference_wait") == "thread-self",
        "missing thread observations",
    )
    require(
        m["controller_cpu"] == 6
        and m["controller_cache"] == "0-7,16-23"
        and m["cache/index3/shared_cpu_list"] == "8-15,24-31",
        "unexpected controller or inference CPU",
    )
    require(
        m["modes"] == MODES and m["weights_sha256"] == WEIGHTS,
        "unexpected dispatch or weights",
    )
    require(
        checksum({p: data["sha256"] for p, data in m["libraries"].items()}) == BINARIES,
        "unexpected build",
    )
    base, candidate, prompt, steps = SUITES[suite]
    require(
        (base in BATCH) == (candidate in BATCH)
        and (base == "serial") == (images(suite) == FULL),
        "different output contracts",
    )
    order = "batch" if base in BATCH else "serial" if base == "serial" else "row"
    want = []
    for seed in SEEDS:
        for image in images(suite):
            work = workload(prompt, steps)
            key = f"{image}-{work}-{base}-vs-{candidate}-s{seed}"
            want.append(key)
            require(key in m["runs"], f"missing {key}")
            stats = m["runs"][key]
            require(
                stats["seed"] == seed and stats["units"] == 1, f"{key}: normalization"
            )
            tokens = stats["input_sha256"]
            logits = stats["output_sha256"]
            for label, value in (("tokens", tokens), (order, logits)):
                identity = f"{work}-{label}-s{seed}"
                require(
                    references.setdefault(identity, value) == value,
                    f"{key}: changed {label}",
                )
            rows = csv.DictReader(io.StringIO(files[key + ".csv"].decode(), newline=""))
            verify_samples(stats, list(rows), (base, candidate))
    require(
        list(m["runs"]) == want,
        f"{suite}: unexpected comparison order or extra measurements",
    )


def summary(suite, runs):
    def span(field, divisor=1, places=4):
        ns = [s[field] / divisor for s in runs.values()]
        return f"{min(ns):.{places}f}–{max(ns):.{places}f}"

    a, b, _, _ = SUITES[suite]
    return (
        f"| `{suite}` | {MODES[a]} → {MODES[b]} | {span('baseline_ns_per_unit', 1e6, 3)} | "
        f"{span('candidate_ns_per_unit', 1e6, 3)} | {span('median_speedup')}× |"
    )


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--show", action="store_true", help="print report rows, times in ms")
    p.add_argument("--root", type=Path, default=ROOT)
    args = p.parse_args()
    require(
        checksum([SUITES, MODES, sorted(BATCH), IMAGES, FULL]) == SCHEDULE,
        "changed plan",
    )
    references = {}
    count = 0
    for suite in SUITES:
        files = load(args.root / f"tiles-{suite}.tar.gz")
        m = validate(files)
        study(files, suite, m, references)
        count += len(m["runs"])
        if args.show:
            print(summary(suite, m["runs"]))
    require(count == 216 and len(SUITES) == 36, "expected 36 × 6 comparisons")
    require(
        references["prefill41-decode0-tokens-s29"]
        == "ec252fd4a263ce8134d3d76f2f2ddfab0a66402d2ba7f0557bc16b07b83c7d57"
        and references["prefill41-decode0-row-s29"]
        == "623a9f01581fd776173431b3726389f2e4574623f30deebb0eb89b3a1bbe8565",
        "changed 41-token witness",
    )
    require(
        len(references) == 48 and checksum(references) == REFERENCES,
        "unexpected reference data",
    )
    print(
        f"BF16 tiles: {count} comparisons, {count * 30:,} pairs, "
        f"{count * 66:,} child-thread samples; inputs and outputs matched"
    )


if __name__ == "__main__":
    main()
