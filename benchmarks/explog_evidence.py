"""Replay the explog study (LLVM 23 as-if-explog pass vs stock Clang 23 and AVX-512 libmvec)
from its archive."""

import argparse
from collections import defaultdict
from pathlib import Path

from record import load, require, validate

ROOT = Path(__file__).with_name("evidence")
REVISION = "c2fd76a65cdf6f80acab41fafd0ebbdf73a43191"
ARTIFACTS = {
    "AsIf.so": "ba7aba8a9496bce2d15745a4192728f9718c8a912fe16fe27211b0de95b928d7",
    "explog-llvm-stock.o": "24e59ca09645796b9c00b9f9bb28e06223d3eda2616af3fe8d5542494c9f078f",
    "explog-llvm-opt.o": "5d676edaa82b193ecf358dca860956936bd25b27ed8e1b804a96b5c07bdbcc89",
}
LIBRARIES = {
    "build/bench-explog.so": "17f1941574c5039e2f2f06ef0b30c70e99e2ce28e95fba6dcb9b414ccdf1da44",
    "build/bench-explog-alt.so": "b05d1cdf5c493d98e02acb21b1dbebf4510948606e6ed224952aa372b3b55f8e",
}
LAYOUTS = ("bench-explog", "bench-explog-alt")
SEEDS = (11, 29, 47)
WORKLOADS = [
    ("expf-gt05-4096", 4096, "stock", "asif_llvm"),
    ("expf-gt05-4096-mvec", 4096, "libmvec", "asif_llvm"),
    ("logf-gtneg1-4096", 4096, "stock", "asif_llvm"),
    ("logf-gtneg1-4096-mvec", 4096, "libmvec", "asif_llvm"),
    ("expf-gt05-65536", 65536, "stock", "asif_llvm"),
    ("exp-f64-gt05-4096", 4096, "stock", "asif_llvm"),
    ("exp-f64-gt05-4096-mvec", 4096, "libmvec", "asif_llvm"),
    ("log-f64-gtneg1-4096", 4096, "stock", "asif_llvm"),
    ("log-f64-gtneg1-4096-mvec", 4096, "libmvec", "asif_llvm"),
    ("exp-f64-gt05-65536", 65536, "stock", "asif_llvm"),
]


def check_explog(m):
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
    require(m["artifacts"] == ARTIFACTS, "artifact hashes")
    require(
        {k: v["sha256"] for k, v in m["libraries"].items()} == LIBRARIES,
        "library hashes",
    )

    expected_names = []
    groups = defaultdict(list)
    cross_hash = {}
    for layout in LAYOUTS:
        for seed in SEEDS:
            for name, units, base, cand in WORKLOADS:
                run_name = f"{layout}-{name}-{base}-vs-{cand}-s{seed}"
                require(run_name in m["runs"], f"missing {run_name}")
                expected_names.append(run_name)
                s = m["runs"][run_name]
                require(
                    s["seed"] == seed and s["units"] == units,
                    f"{run_name}: normalization",
                )
                key = (name, seed)
                pair_hash = (s["input_sha256"], s["output_sha256"])
                require(
                    cross_hash.setdefault(key, pair_hash) == pair_hash,
                    f"{run_name}: layout hash mismatch",
                )
                groups[name].append(s)
    require(expected_names == list(m["runs"]), "extra or out-of-order comparisons")
    return groups


def ranges(rows):
    for field in ("baseline_ns_per_unit", "candidate_ns_per_unit", "median_speedup"):
        vals = [s[field] for s in rows]
        yield f"{min(vals):.4f}–{max(vals):.4f}"


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--show", action="store_true")
    args = p.parse_args()
    m = validate(load(ROOT / "explog.tar.gz"))
    groups = check_explog(m)
    total = len(m["runs"])
    if args.show:
        for name, rows in groups.items():
            print(name, *ranges(rows), sep="\t")
    require(total == 60, "unexpected explog comparison count")
    print(f"ExpLog: {total} comparisons, {total * 30:,} paired blocks passed")


if __name__ == "__main__":
    main()
