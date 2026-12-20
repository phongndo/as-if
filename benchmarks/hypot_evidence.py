"""Replay the hypot and 2D/3D spatial radius-query study from its archives."""

import argparse
from collections import defaultdict
from pathlib import Path

from record import load, require, validate

ROOT = Path(__file__).with_name("evidence")
REVISION = "ba4367d03b0f2a9b4211950b5bd20b4982a91d5a"
ARTIFACTS = {
    "AsIf.so": "833e7ab31d1d5bd45f0caaee31114f1112ed684441180c6b31d191193029a540",
    "hypot_lt-x86_64.o": "fd693484639188a4db76677b3ff28dc7b980854c81e310b24f56fab09f6fb2ec",
    "hypot_cr-x86_64.o": "136e9bf8f576f5d8d17878860afe93fb621f0c9bcb29ca12ed7c4879fe817ab7",
    "hypot-llvm-stock.o": "0d45a54232386f6485a2f684ce38c0013ad3516a4b48451e92bdeeed5973b626",
    "hypot-llvm-opt.o": "fbc8a763353c2ccc825c08f69fd5a5bcdcb59fc2b465e76721f9172cdb851a6a",
}
LIBRARIES = {
    "build/bench-hypot.so": "5374365ee3f0f732578f4a519c2a3e018df4529b9cabda8fd5b915a49add23a4",
    "build/bench-hypot-alt.so": "0332120d111420ca33782a751fc4dc83666b4308669495f165eedd1179b3be46",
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
        ("llvm-f32-4096-runtime", 4096, "stock", "asif_llvm"),
        ("llvm-f32-3d-4096", 4096, "stock", "asif_llvm"),
        ("llvm-f64-4096-unif", 4096, "stock", "asif_llvm"),
        ("llvm-f64-65536-unif", 65536, "stock", "asif_llvm"),
    ],
    "cr": [
        ("cr-f32-4096-unif", 4096, "stock", "asif_cr"),
        ("coremath-cr-f32-4096-unif", 4096, "coremath", "asif_cr"),
        ("cr-f32-4096-near", 4096, "stock", "asif_cr"),
        ("coremath-cr-f32-4096-near", 4096, "coremath", "asif_cr"),
        ("coremath-cr-f64-4096-unif", 4096, "coremath", "asif_cr"),
        ("coremath-cr-f64-4096-near", 4096, "coremath", "asif_cr"),
    ],
    "spatial": [
        ("spatial-f32-16384-llvm", 16384, "stock", "llvm"),
        ("spatial-f32-16384-avx512", 16384, "stock", "avx512"),
        ("spatial-f64-16384-llvm", 16384, "stock", "llvm"),
        ("spatial-f64-16384-avx512", 16384, "stock", "avx512"),
        ("spatial-3d-f32-16384-llvm", 16384, "stock", "llvm"),
        ("spatial-3d-f32-16384-avx512", 16384, "stock", "avx512"),
        ("spatial-3d-f64-16384-llvm", 16384, "stock", "llvm"),
        ("spatial-3d-f64-16384-avx512", 16384, "stock", "avx512"),
    ],
}


def check_suite(m, suite):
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
        and ctrl["libmvec_f32_rounding_errors"] == 606
        and ctrl["libmvec_f64_rounding_errors"] == 569
        and ctrl["glibc_scalar_f64_near_circle_errors"] == 26,
        "control error counts",
    )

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
    total = 0
    for suite in SUITES:
        m = validate(load(ROOT / f"hypot-{suite}.tar.gz"))
        groups = check_suite(m, suite)
        total += len(m["runs"])
        if args.show:
            print(f"# {suite}")
            for name, rows in groups.items():
                print(name, *ranges(rows), sep="\t")
    require(total == 174, "unexpected hypot comparison count")
    print(
        f"Hypot & spatial: {total} comparisons, {total * 30:,} paired blocks across 4 archives passed"
    )


if __name__ == "__main__":
    main()
