"""Replay the hypot and spatial radius-query study from its archives."""

import argparse
from collections import defaultdict
from pathlib import Path

from record import load, require, validate

ROOT = Path(__file__).with_name("evidence")
REVISION = "175ed41d6ad6e5427777fb3b064a093334244e9e"
ARTIFACTS = {
    "AsIf.so": "6c6da725ebfcf4e4ea7e348c51c2d87b455cc6619e1f2a6af0a5af6c9a2c61c5",
    "hypot_lt-x86_64.o": "fd693484639188a4db76677b3ff28dc7b980854c81e310b24f56fab09f6fb2ec",
    "hypot-llvm-stock.o": "1784cb6bd0e5aaccefe4bd2151a52a43636440d1ea4f04b2776160ddaf485351",
    "hypot-llvm-opt.o": "4823a6cfc3025be69a387cf97306308d6ec7a33bb32bd47ea6c9cd80820f798a",
}
LIBRARIES = {
    "build/bench-hypot.so": "f78c8ec4322fea960b3580e4b5c5cf6424a3a23dc48083ab30127cb689685735",
    "build/bench-hypot-alt.so": "2315e92cc24f1fa910d5877574132e3fb26b9eea8548c07d9c0ed4e63b3598d3",
}
LAYOUTS = ("bench-hypot", "bench-hypot-alt")
SEEDS = (11, 29, 47)
SUITES = {
    "kernels": [
        ("f32-4096-unif", 4096, "stock", "asif"),
        ("f32-4096-near", 4096, "stock", "asif"),
        ("f32-65536-unif", 65536, "stock", "asif"),
        ("f32-4194304-stream", 4194304, "stock", "asif"),
        ("f64-4096-unif", 4096, "stock", "asif"),
        ("f64-65536-unif", 65536, "stock", "asif"),
        ("f64-2097152-stream", 2097152, "stock", "asif"),
        ("f32-3d-4096", 4096, "stock", "asif"),
    ],
    "llvm": [
        ("llvm-f32-4096-unif", 4096, "stock", "asif_llvm"),
        ("llvm-f32-4096-near", 4096, "stock", "asif_llvm"),
        ("llvm-f32-65536-unif", 65536, "stock", "asif_llvm"),
        ("llvm-f64-4096-unif", 4096, "stock", "asif_llvm"),
        ("llvm-f64-65536-unif", 65536, "stock", "asif_llvm"),
    ],
    "cr": [
        ("cr-f32-4096-unif", 4096, "stock", "asif_cr"),
        ("cr-f32-4096-near", 4096, "stock", "asif_cr"),
    ],
    "spatial": [
        ("spatial-f32-16384-llvm", 16384, "stock", "llvm"),
        ("spatial-f32-16384-avx512", 16384, "stock", "avx512"),
        ("spatial-f64-16384-llvm", 16384, "stock", "llvm"),
        ("spatial-f64-16384-avx512", 16384, "stock", "avx512"),
    ],
}


def check_suite(m, suite):
    require(m["revision"] == REVISION and m.get("schedstat") == "thread-self" and
            m["cpu"] == 11 and m["topology/thread_siblings_list"] == "11,27" and
            m["hardware"]["microcode"] == "0xb404035" and "9950X" in m["hardware"]["model name"]
            and m["kernel"] == "6.18.67" and m["clang"] == "clang version 23.1.5" and
            m["cpufreq/scaling_governor"] == "performance" and
            m["cpufreq/scaling_driver"] == "amd-pstate-epp", "revision, host or toolchain")
    require(m["artifacts"] == ARTIFACTS, "artifact hashes")
    require({k: v["sha256"] for k, v in m["libraries"].items()} == LIBRARIES, "library hashes")
    ctrl = m["non_bit_exact_controls"]
    require(ctrl["n"] == 4096 and ctrl["libmvec_f32_rounding_errors"] == 606 and
            ctrl["libmvec_f64_rounding_errors"] == 569 and
            ctrl["glibc_scalar_f64_near_circle_errors"] == 26, "control error counts")

    expected_names = []
    groups = defaultdict(list)
    cross_hash = {}
    for layout in LAYOUTS:
        for seed in SEEDS:
            for name, units, base, cand in SUITES[suite]:
                run_name = f"{layout}-{name}-{base}-vs-{cand}-s{seed}"
                require(run_name in m["runs"], f"missing {run_name}")
                expected_names.append(run_name)
                s = m["runs"][run_name]
                require(s["seed"] == seed and s["units"] == units, f"{run_name}: normalization")
                key = (name, seed)
                pair_hash = (s["input_sha256"], s["output_sha256"])
                require(cross_hash.setdefault(key, pair_hash) == pair_hash,
                        f"{run_name}: layout hash mismatch")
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
    total = 0
    for suite in SUITES:
        m = validate(load(ROOT / f"hypot-{suite}.tar.gz"))
        groups = check_suite(m, suite)
        total += len(m["runs"])
        if args.show:
            print(f"# {suite}")
            for name, rows in groups.items():
                print(name, *ranges(rows), sep="\t")
    require(total == 114, "unexpected hypot comparison count")
    print(f"Hypot & spatial: {total} comparisons, {total * 30:,} paired blocks across 4 archives passed")


if __name__ == "__main__":
    main()
