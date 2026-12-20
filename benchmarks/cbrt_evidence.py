"""Replay the cbrt study (AVX-512 CR cbrtf & LLVM as-if-cbrt) from its archive."""

import argparse
from collections import defaultdict
from pathlib import Path

from record import load, require, validate

ROOT = Path(__file__).with_name("evidence")
REVISION = "ba4367d03b0f2a9b4211950b5bd20b4982a91d5a"
ARTIFACTS = {
    "AsIf.so": "833e7ab31d1d5bd45f0caaee31114f1112ed684441180c6b31d191193029a540",
    "cbrt-llvm-stock.o": "d5df713a606ae2c91f3b1ca81962f3b4c0899c6cc2d33a296abe45043d3fb18e",
    "cbrt-llvm-opt.o": "38f0e6a23fccd7fa5ad389c7b769dfd9fbf8dd081d6e46941e9af3bd11f0fcd0",
}
LIBRARIES = {
    "build/bench-cbrt.so": "090778097cba081ac42257ca8d62611b91ffa2d7cdc56a2ea73e6864271c2c2b",
    "build/bench-cbrt-alt.so": "da953dc43c48d96d3b9e29a1f7cf9d0e692ab1de7929e91618441690581bcc06",
}
LAYOUTS = ("bench-cbrt", "bench-cbrt-alt")
SEEDS = (11, 29, 47)
WORKLOADS = [
    ("coremath-cr-cbrtf-4096", 4096, "coremath", "asif_cr"),
    ("glibc-cr-cbrtf-4096", 4096, "glibc", "asif_cr"),
    ("coremath-cr-cbrtf-65536", 65536, "coremath", "asif_cr"),
    ("coremath-cr-cbrtf-4194304-stream", 4194304, "coremath", "asif_cr"),
    ("llvm-cbrtf-lt2-4096", 4096, "stock", "asif_llvm"),
    ("llvm-cbrtf-lt2-65536", 65536, "stock", "asif_llvm"),
    ("llvm-cbrtf-ltneg-4096", 4096, "stock", "asif_llvm"),
    ("llvm-cbrt-f64-lt3-4096", 4096, "stock", "asif_llvm"),
    ("llvm-cbrt-f64-lt3-65536", 65536, "stock", "asif_llvm"),
]


def check_cbrt(m):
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
    ctrl = m["non_bit_exact_controls"]
    require(
        ctrl["n"] == 4096
        and ctrl.get("have_coremath") is True
        and ctrl["libmvec_cbrtf_rounding_errors"] == 1389
        and ctrl["glibc_scalar_cbrt_f64_rounding_errors"] == 2080,
        "control error counts",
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
    m = validate(load(ROOT / "cbrt.tar.gz"))
    groups = check_cbrt(m)
    total = len(m["runs"])
    if args.show:
        for name, rows in groups.items():
            print(name, *ranges(rows), sep="\t")
    require(total == 54, "unexpected cbrt comparison count")
    print(f"Cbrt: {total} comparisons, {total * 30:,} paired blocks passed")


if __name__ == "__main__":
    main()
