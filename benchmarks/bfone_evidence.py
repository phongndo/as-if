"""Replay the BF16-only FMA study from its archives, without the compiler or ISA."""

import argparse
import gzip
import json
from collections import defaultdict
from pathlib import Path

import bfone
from passes import show
from record import load, require, validate

ROOT = Path(__file__).with_name("evidence")
REVISION = "3b893538b310029619464578966ea3abd3d206a3"
PLUGIN = "8b0615d07392c838cab1d712645836fc49569db5f305dce6153ba021bf321c16"
FIXTURES = "d9e4d2db299ad30ac76766bd03e45053cdf3f3876afae142b228ac492a9a97bd"
ARTIFACTS = "045fa6f3e72afd8120cd07dafde15cc74a72c9dd9917e98a574e8b9ec1873635"
IMAGES = "56029e5a198b1e82df5d09dc6de2fcf2e0789dd667b566c4d16b25084b70bd77"
# Includes the nm listings as well as the library digests.
LIBRARIES = "d4aca48dbd0819b9465cebee5b82f035f830da0b964cf9dd1969a1e815a4bc3e"


def environment(m, program, session, flag, value):
    require(
        m["command"]
        == [
            f"benchmarks/{program}.py",
            "--cpu",
            "11",
            "--out",
            f".local/results/{session}-1",
            flag,
            value,
        ],
        "unexpected command",
    )
    require(
        m["revision"] == REVISION
        and m.get("schedstat") == "thread-self"
        and m["cpu"] == 11
        and m["topology/thread_siblings_list"] == "11,27"
        and m["hardware"]["microcode"] == "0xb404035"
        and "9950X" in m["hardware"]["model name"]
        and m["kernel"] == "6.18.67"
        and m["clang"] == "clang version 23.1.5"
        and m["cpufreq/scaling_governor"] == "performance"
        and m["cpufreq/scaling_driver"] == "amd-pstate-epp",
        "revision, host or toolchain",
    )


def compiler(m):
    environment(m, "passes", "compiler-bfone", "--study", "bfone")
    require(
        m["study"] == "bfone"
        and "LLVM version 23.1.5" in m["opt"]
        and set(m["libraries"]) == {"build/AsIf.so"}
        and m["libraries"]["build/AsIf.so"]["sha256"] == PLUGIN
        and not m["runs"]
        and bfone.checksum(m["inputs"]) == FIXTURES,
        "compiler or fixtures",
    )
    show(m)


def measurements(m, suite, data):
    environment(m, "bfone", f"bfone-{suite}", "--suite", suite)
    require(
        m["suite"] == suite
        and m["clock"] == "CLOCK_MONOTONIC_RAW"
        and m["schedule"] == bfone.schedule() == bfone.SCHEDULE,
        "suite, clock or plan",
    )
    require(
        bfone.checksum(m["libraries"]) == LIBRARIES
        and bfone.checksum(m["images"]) == IMAGES
        and m["artifacts"]["AsIf.so"] == PLUGIN
        and bfone.checksum(m["artifacts"]) == ARTIFACTS,
        "linked or mapped code, IR or objects",
    )
    mode, lengths = bfone.SUITES[suite]
    keys = {bfone.label(mode, n, seed) for seed in bfone.SEEDS for n in lengths}
    require(keys == m["data"].keys(), "missing or extra input")
    for k, value in m["data"].items():
        require(data.setdefault(k, value) == value, f"{k}: changed data or counts")
    names, groups = [], defaultdict(list)
    for layout in bfone.LAYOUTS:
        for seed in bfone.SEEDS:
            for n in lengths:
                ref = data[bfone.label(mode, n, seed)]
                for base, opt in bfone.PAIRS[suite]:
                    pair = f"{suite}-{n}-{base}-vs-{opt}"
                    name = f"{layout}-{pair}-s{seed}"
                    require(name in m["runs"], f"missing {name}")
                    names.append(name)
                    s = m["runs"][name]
                    require(
                        s["seed"] == seed
                        and s["units"] == n
                        and [s["input_sha256"], s["output_sha256"]] == ref[:2],
                        f"{name}: normalization or data",
                    )
                    groups[pair].append(s)
    require(names == list(m["runs"]), "duplicate, extra or out-of-order comparisons")
    return groups


def complete(data):
    require(len(data) == 39 and bfone.checksum(data) == bfone.DATA, "data digest")
    require(bfone.historical(data) == 24, "earlier Odd hash pairs")


def ranges(rows):
    for field in ("baseline_ns_per_unit", "candidate_ns_per_unit", "median_speedup"):
        values = [s[field] for s in rows]
        yield f"{min(values):.4f}–{max(values):.4f}"


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--show", action="store_true")
    args = p.parse_args()
    compiler(json.loads(gzip.decompress((ROOT / "passes-bfone.json.gz").read_bytes())))
    total, data = 0, {}
    for suite in bfone.SUITES:
        m = validate(load(ROOT / f"bfone-{suite}.tar.gz"))
        groups = measurements(m, suite, data)
        total += len(m["runs"])
        if args.show:
            for name, rows in groups.items():
                print(name, *ranges(rows), sep="\t")
    complete(data)
    require(total == 804, "unexpected number of BF16 FMA comparisons")
    print(
        f"BF16 FMA: {total} comparisons, {total * 30:,} paired blocks, {len(data)} datasets, "
        "24 earlier hash pairs and eight compiler workloads passed"
    )


if __name__ == "__main__":
    main()
