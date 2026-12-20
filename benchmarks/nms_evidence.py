"""Check the NMS and detector studies without loading LibTorch or any image."""

import argparse
import json
from collections import defaultdict
from pathlib import Path

from evidence import interval
from nms import CAPTURE, IMAGES, LAYOUTS, ORIGINAL
from nms_time import (
    BUILDS,
    OBJECTS,
    PRIMARY,
    SUITES,
    TORCH,
    TORCH_HASH,
    TRACE,
    VISION,
    VISION_HASH,
    inputs,
)
from record import digest, load, require, validate

REVISION = "b27d6335ee10c952492d0fe6cbaa4186d707afbd"
WEIGHTS = "dd69338a24b8d7381807e247652bdc356325bcbaf1cd3e092e00e0a1a58706bf"
# SHA-256 of the sorted JSON maps: all shared objects and .o files, then
# the three workloads × three images (logical requests, padded results).
BINARIES = "6b13e69cd608e389520855e0230b5393ccf0e49a0d5d0bc24ab19849ee9cea53"
TENSORS = "686263cf1ee5e1cb70ff9cfdd4a674c42d4b0627755a446a61b876b9e31d8182"
TEXT = dict(zip(map(str, OBJECTS), (16714, 11461, 59450, 59450, 7050), strict=True))


def checksum(mapping):
    return digest(json.dumps(mapping, sort_keys=True).encode())


def session(root, name, suite, binaries):
    m = validate(load(root / (name + ".tar.gz")))
    metadata(name, suite, m, binaries)
    return m


def metadata(name, suite, m, binaries):
    require(
        m["revision"] == REVISION and m["suite"] == suite and m["capture"] == CAPTURE,
        f"{name}: wrong revision, suite or input manifest",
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
        f"{name}: machine or clock",
    )
    attempt = {"detector-main": 5, "nms-stress": 3}.get(name, 1)
    out = f".local/results/{name}-{attempt}"
    cmd = (
        ["benchmarks/detector.py", "--time", m["layout"], "--cpu", "11", "--out", out]
        if suite == "detector"
        else ["benchmarks/nms_time.py", "--cpu", "11", "--out", out, "--suite", suite]
    )
    require(m["command"] == cmd, f"{name}: invocation")
    runtime = {str(TORCH): TORCH_HASH}
    paths = [*BUILDS, TRACE]
    if suite == "detector":
        runtime[str(VISION)] = VISION_HASH
        require(
            m["weights"] == WEIGHTS and m["versions"] == ["2.16.0+cpu", "0.29.2+cpu"],
            f"{name}: model or wheel",
        )
    else:
        paths.extend([ORIGINAL, *OBJECTS])
        require(m["text_bytes"] == TEXT, f"{name}: text sizes")
    require(
        m["runtime"] == runtime and set(m["libraries"]) == set(map(str, paths)),
        f"{name}: libraries",
    )
    for path, data in m["libraries"].items():
        require(
            binaries.setdefault(path, data["sha256"]) == data["sha256"],
            f"{name}: changed binary: {path}",
        )


def observation(m, key, seed, wanted, groups):
    require(key not in wanted, f"duplicate comparison: {key}")
    wanted.add(key)
    require(key in m["runs"], f"missing comparison: {key}")
    row = m["runs"][key]
    require(row["seed"] == seed and row["units"] == 1, f"{key}: normalization")
    groups[key.split("-", 1)[1].rsplit("-s", 1)[0]].append(row)
    return row["input_sha256"], row["output_sha256"]


def detector(m, layout, groups):
    require(m["layout"] == layout, "detector link order")
    info = m["dispatch"]
    require(
        digest((json.dumps(info, indent=2) + "\n").encode()) == CAPTURE,
        "detector did not reproduce the capture",
    )
    wanted = set()
    for seed, name in IMAGES.items():
        key = f"{layout}-detector-wheel-vs-{PRIMARY}-s{seed}"
        hashes = observation(m, key, seed, wanted, groups)
        require(
            m["runs"][key]["repetitions"] == 1
            and hashes == (info[name]["rgb"], info[name]["outputs"]),
            f"{key}: contract",
        )
    require(set(m["runs"]) == wanted, "unexpected detector comparisons")
    return info


def path(label, variant, t):
    # Identity is applicable only for contiguous, already descending RPN calls.
    # All shuffled synthetic orders and all detection-head orders have inversions.
    order = (
        2
        if variant.startswith("sorted_") and label in ("image", "rpn") and t == 0.7
        else 1
    )
    policy = variant.rsplit("_", 1)[1]
    rule = {"stock": 1, "floor": 2, "twice": 3, "fma": 4}[policy]
    if rule >= 3 and t == 0.7:
        rule = 0 if label == "fallback" else 5
    return [rule, 0 if variant.startswith("scalar_") else order]


def operator(m, entries, info, tensors, groups):
    wanted, dispatch = set(), {}
    for label, pairs in entries.items():
        variants = {v for pair in pairs for v in pair} - {"stock"}
        for seed, name in IMAGES.items():
            calls = info[name]["calls"]
            data = "image" if label == "stride" else label
            key = f"{data}-s{seed}"
            if data == "rpn":
                calls = calls[:-1]
            elif data == "head":
                calls = calls[-1:]
            elif data != "image":
                batch, expected = inputs(label, seed)
                (r,) = batch
                calls = [[len(r), r.threshold, len(expected) // 8 - 1]]
                synthetic = (
                    digest(r.serialize()),
                    digest(expected.ljust(8 * (len(r) + 1), b"\xff")),
                )
            dispatch[f"{label}-s{seed}"] = [
                {
                    "n": n,
                    "kept": k,
                    "threshold": t,
                    "paths": {v: path(label, v, t) for v in variants},
                }
                for n, t, k in calls
            ]
            for layout in LAYOUTS:
                for base, opt in pairs:
                    trial = f"{layout}-{label}-{base}-vs-{opt}-s{seed}"
                    hashes = observation(m, trial, seed, wanted, groups)
                    if data in ("image", "rpn", "head"):
                        require(
                            tensors.setdefault(key, hashes) == hashes,
                            f"{trial}: tensors",
                        )
                        if data == "image":
                            require(
                                hashes[0] == info[name]["requests"],
                                f"{trial}: detector input",
                            )
                    else:
                        require(hashes == synthetic, f"{trial}: synthetic data")
    require(
        m["dispatch"] == dispatch, f"{m['suite']}: arithmetic, order or kept counts"
    )
    require(set(m["runs"]) == wanted, f"{m['suite']}: unexpected comparisons")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--show", action="store_true")
    p.add_argument("--root", type=Path, default=Path(__file__).with_name("evidence"))
    args = p.parse_args()
    binaries, tensors, groups = {}, {}, defaultdict(list)
    for layout in LAYOUTS:
        m = session(args.root, "detector-" + layout, "detector", binaries)
        info = detector(m, layout, groups)
    for suite, entries in SUITES.items():
        m = session(args.root, "nms-" + suite, suite, binaries)
        operator(m, entries, info, tensors, groups)
    require(checksum(binaries) == BINARIES, "unexpected program")
    require(checksum(tensors) == TENSORS, "unexpected request or result")
    require(
        len(groups) == 42 and all(len(rows) == 6 for rows in groups.values()),
        "expected 42 comparisons × two link layouts × three images or seeds",
    )
    if args.show:
        for name, rows in groups.items():
            print(
                name,
                *(
                    interval(rows, k)
                    for k in (
                        "baseline_ns_per_unit",
                        "candidate_ns_per_unit",
                        "median_speedup",
                    )
                ),
                sep="\t",
            )
    print(
        "NMS and Faster R-CNN: 252 comparisons, 7,560 pairs; "
        "coverage, hashes, dispatch and statistics passed"
    )


if __name__ == "__main__":
    main()
