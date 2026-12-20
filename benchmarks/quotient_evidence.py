"""Replay the quotient study using recorded data only, without executing LLVM."""

import argparse
import gzip
import json
from collections import defaultdict
from pathlib import Path

from evidence import interval
from passes import show
from quotient import LAYOUTS, SEEDS, SUITES, matrix
from record import digest, load, require, validate

ROOT = Path(__file__).with_name("evidence")
REVISION = "0a6cda2c16b75ce258dea2b6a4c18f6456761a0c"
PLUGIN = "d6c09d65ed3e8ef5bee64c8da8aa5fa3cf88b42b2ae4b9313743e41498253036"
LIBS = {
    "build/bench-quotient-main.so": "f467bc659a796208775431703367178e3bb17fe5860eaf240a2cdaf9ec70ead0",
    "build/bench-quotient-alt.so": "66284de00b956a23ad768ebc3d93933a71be875b8147704a1f4b146e3dd595d9",
}
# Hash the sorted maps of compile artifacts; replicated compiler fixtures;
# and (input, output) per suite, width, length, predicate and seed.
ARTIFACTS = "012db7b41fa309d8de5e26d111d4965152bcdc7392e600e89d97dfdb4ad750ef"
FIXTURES = "9b3bfde9afb9b536f6f32cf7ced9efe0d94872c640cc9fc176558d577f2fa2ca"
DATA = "562271935e64eeb0f0512b45a46a49bba221b652aebde621152f40867b53177d"


def checksum(mapping):
    return digest(json.dumps(mapping, sort_keys=True).encode())


def environment(m, libraries):
    require(
        m["revision"] == REVISION
        and m.get("schedstat") == "thread-self"
        and m["cpu"] == 11
        and m["topology/thread_siblings_list"] == "11,27"
        and m["hardware"]["microcode"] == "0xb404035"
        and "9950X" in m["hardware"]["model name"]
        and m["clang"] == "clang version 23.1.5",
        "wrong revision, host or toolchain",
    )
    require(
        {k: v["sha256"] for k, v in m["libraries"].items()} == libraries,
        "unexpected library",
    )


def compiler(m):
    environment(m, {"build/AsIf.so": PLUGIN})
    require(
        m["study"] == "quotient" and checksum(m["inputs"]) == FIXTURES,
        "wrong pass or fixtures",
    )
    show(m)


def measurements(m, suite, data):
    environment(m, LIBS)
    require(
        m["suite"] == suite
        and m["clock"] == "CLOCK_MONOTONIC_RAW"
        and m["artifacts"].get("AsIf.so") == PLUGIN
        and checksum(m["artifacts"]) == ARTIFACTS,
        f"{suite}: build, clock or suite mismatch",
    )
    expected, groups = set(), defaultdict(list)
    for w in (32, 64):
        for n, _, key, base, opt in matrix(suite, w):
            workload = f"{suite}-f{w}-{n}-{key}"
            pair = f"{workload}-{base}-vs-{opt}"
            for seed in SEEDS:
                ref = f"{workload}-s{seed}"
                for layout in LAYOUTS:
                    name = f"{layout}-{pair}-s{seed}"
                    require(
                        name in m["runs"] and name not in expected,
                        f"missing or duplicate {name}",
                    )
                    expected.add(name)
                    s = m["runs"][name]
                    require(
                        s["units"] == n and s["seed"] == seed, f"{name}: length or seed"
                    )
                    h = (s["input_sha256"], s["output_sha256"])
                    require(
                        data.setdefault(ref, h) == h,
                        f"{name}: inconsistent input or result",
                    )
                    groups[pair].append(s)
    require(expected == set(m["runs"]), f"{suite}: extra comparison")
    return groups


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--show", action="store_true")
    args = p.parse_args()
    compiler(
        json.loads(gzip.decompress((ROOT / "passes-quotient.json.gz").read_bytes()))
    )
    total, data = 0, {}
    for suite in SUITES:
        m = validate(load(ROOT / f"quotient-{suite}.tar.gz"))
        groups = measurements(m, suite, data)
        total += len(m["runs"])
        if args.show:
            for name, rows in groups.items():
                print(
                    name,
                    *(
                        interval(rows, key)
                        for key in (
                            "baseline_ns_per_unit",
                            "candidate_ns_per_unit",
                            "median_speedup",
                        )
                    ),
                    sep="\t",
                )
    require(
        total == 732 and len(data) == 234 and checksum(data) == DATA,
        "unexpected workload, input or output",
    )
    print(
        f"Quotient filters: {total} comparisons, {total * 30:,} pairs; "
        "fixtures, coverage, hashes and statistics passed"
    )


if __name__ == "__main__":
    main()
