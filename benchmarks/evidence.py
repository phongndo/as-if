"""Replay the first CPU study and check coverage against its frozen plans.

record.py checks one archive. Here we also require both link orders where
planned, all controls, agreement on data across runs and the original
arithmetic order for each inference comparison. No timed code is loaded.
"""

import argparse
import json
from collections import defaultdict
from pathlib import Path

import bf16
import matrix_time
import root
from record import digest, load, require, validate

SEEDS = (11, 29, 47)
STUDY = "7e8bcbff6d511a3b3872ec98dbdbb2da2292bf7c"
EARLY = {
    "bf16-primary": "af5ae1c60d7bf879986c8823081ba677f23f73a4",
    "bf16-controls": "bc6e81e35fb4c2192161078dbf774c6eb4dd5b0f",
}
# The first study recorded library hashes and filtered nm output, plus
# compiler artifacts for root and odd. These pins bind the entire maps,
# including paths unique to one archive. They cannot attest to live linking.
BUILDS = {
    "bf16": "042a0e292b1912e164ec880eabc0f58ff2e94ba948e5e5a9488644777c349614",
    "bf16-stream": "b06f3426dd831596ca09150e6d9d6ac52aa8313227f43ec10c2755df4e56ef6f",
    "matrix": "08140ac6eb2b9a4fea2cbe66f6bd29803eaab5ebca2560c50aa53353aa7854cb",
    "matrix-serial": "74be7a374647b6f854de4c902de905bc511ca53b4fbf996509e30a0f87aeb06e",
    "odd": "0e1cafb957797b3523d69cdaacae31a45e1848f80abb2b32679dd0c654816f27",
    "rms": "c36ee89e0a79172bf5cb118fcd7de59c72b29b56565152a6dfee3f99ba770b9d",
    "root": "cf06be962472c09e60684180f9a0d1e9f4dbe0e9a861938c1eb4c8b81e431c1a",
    "smol": "511b8c01ec49d2fdcb8779568a2ff5ec231b544d83ea76c88ec31a862295beff",
}
SCHEDULE = "655108b0dd290d96ba91d9759a8c7e70cfe510575a921329e99621d88b5d83b4"
DATA = "e1875b34ac163d40db9fc87deab2d8293d9a9ef1f57186f39b51bf01fb0c6d52"


def checksum(value):
    return digest(json.dumps(value, sort_keys=True).encode())


def plans():
    # Archive, layouts, workload, baseline, candidate, normalization,
    # semantic reference. A reference fixes both input and output digests.
    layouts = ("bench-bf16", "bench-bf16-alt")
    for suite in ("primary", "controls", "stream"):
        for n, off, kind, bases in bf16.confirm(suite):
            work = f"{n}-o{off}-k{kind}"
            for base in bases:
                yield f"bf16-{suite}", layouts, work, base, bf16.CANDIDATE, n, work
    for n, steps in ((64, 0), (16, 4)):
        work = f"prefill{n}-decode{steps}"
        yield "smol", ("smol",), work, "stock", bf16.CANDIDATE, 1, work + "-stock"
    for suite in (
        "repro",
        "direct",
        "trees",
        "odd",
        "decode",
        "serial",
        "stock",
        "batch",
    ):
        base, opt, n, steps = matrix_time.SUITES[suite]
        layouts = (
            ("matrix-full",) if suite == "serial" else ("matrix-time", "matrix-alt")
        )
        work = f"prefill{n}-decode{steps}"
        order = "stock" if suite in ("stock", "batch") else "row"
        ref = work + "-" + order + ("-all" if suite == "serial" else "")
        yield f"matrix-{suite}", layouts, work, base, opt, 1, ref
    for work in ("mono", "double", "stereo"):
        for base, opt in (
            ("stock", "combined"),
            ("channels", "combined"),
            ("direct", "cut"),
            ("stock", "direct"),
            ("direct", "channels"),
        ):
            yield f"rms-{work}", ("forward", "reverse"), work, base, opt, 1, work
    layouts = ("bench-root", "bench-root-alt")
    for suite in ("dynamic", "literal", "invariant", "near", "size", "stream"):
        for width in (32, 64):
            for n, pred, opt in root.matrix(suite):
                work = f"{suite}-f{width}-{n}-{pred}"
                yield f"root-{suite}", layouts, work, "stock", opt, n, work
    layouts = ("bench-odd", "bench-odd-alt")
    for suite in ("hot", "mixed", "tiny", "size", "stream"):
        lengths = {"size": (3, 17, 257, 65539), "stream": (16777216,)}.get(
            suite, (4096,)
        )
        for n in lengths:
            for t in ("half", "bfloat"):
                work = f"{suite}-{t}-{n}"
                bases = ["pair", "screen"]
                if t == "bfloat":
                    bases.append("integer")
                if t == "half" or suite not in ("mixed", "tiny"):
                    bases.append("stock")
                if suite not in ("mixed", "tiny"):
                    bases.append("single")
                for base in bases:
                    yield f"odd-{suite}", layouts, work, base, "opt", n, work


def schedule():
    result = defaultdict(dict)
    for name, layouts, work, base, opt, units, ref in plans():
        short = f"{work}-{base}-vs-{opt}"
        for layout in layouts:
            for seed in SEEDS:
                key = f"{layout}-{short}-s{seed}"
                require(key not in result[name], f"duplicate {key}")
                result[name][key] = (short, units, ref, seed)
    require(checksum(result) == SCHEDULE, "changed first CPU study plan")
    return result


def check_suite(name, expected, m, digests, binaries):
    require(m["revision"] == EARLY.get(name, STUDY), f"{name}: wrong revision")
    require(
        m["cpu"] == 11
        and m["hardware"]["microcode"] == "0xb404035"
        and "9950X" in m["hardware"]["model name"]
        and m["clang"] == "clang version 23.1.5",
        f"{name}: wrong machine",
    )
    require(set(expected) == set(m["runs"]), f"{name}: missing or extra comparisons")
    if name.startswith("matrix-") or name == "smol":
        require(m["weights_sha256"] == matrix_time.WEIGHTS, f"{name}: model weights")
    if name.startswith("matrix-"):
        require(
            m["modes"] == matrix_time.MODES and name == "matrix-" + m["suite"],
            f"{name}: matrix dispatch",
        )
    build = {field: m[field] for field in ("libraries", "artifacts") if field in m}
    family = name if name in BUILDS else name.partition("-")[0]
    require(checksum(build) == BUILDS.get(family), f"{name}: changed build records")
    for path, sha in [(p, d["sha256"]) for p, d in m["libraries"].items()] + list(
        m.get("artifacts", {}).items()
    ):
        require(
            binaries.setdefault((m["revision"], path), sha) == sha,
            f"{name}: inconsistent build of {path}",
        )
    groups = defaultdict(list)
    for key, (label, units, ref, seed) in expected.items():
        s = m["runs"][key]
        require(s["units"] == units and s["seed"] == seed, key)
        hashes = (s["input_sha256"], s["output_sha256"])
        require(
            digests.setdefault((ref, seed), hashes) == hashes, f"{key}: data mismatch"
        )
        groups[label].append(s)
    return groups


def check_data(digests):
    require(
        checksum(sorted(digests.items())) == DATA, "changed input or output digests"
    )
    for seed in SEEDS:
        a = digests["prefill64-decode0-stock", seed]
        b = digests["prefill64-decode0-row", seed]
        c = digests["prefill64-decode0-row-all", seed]
        require(
            a[0] == b[0] == c[0] and a[1] != b[1], "expected distinct logit contracts"
        )
    require(
        digests["prefill41-decode0-row", 29]
        == (
            "ec252fd4a263ce8134d3d76f2f2ddfab0a66402d2ba7f0557bc16b07b83c7d57",
            "623a9f01581fd776173431b3726389f2e4574623f30deebb0eb89b3a1bbe8565",
        ),
        "missing greedy witness",
    )


def interval(rows, key):
    values = [r[key] for r in rows]
    return f"{min(values):.5g}–{max(values):.5g}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--show", action="store_true", help="show ranges over seeds and layouts"
    )
    args = parser.parse_args()
    digests, binaries = {}, {}
    n = 0
    for name, expected in schedule().items():
        path = Path(__file__).with_name("evidence") / (name + ".tar.gz")
        m = validate(load(path))
        groups = check_suite(name, expected, m, digests, binaries)
        print(name, len(expected), flush=True)
        n += len(expected)
        if args.show:
            for label, rows in groups.items():
                print(
                    label,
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
    check_data(digests)
    print(
        f"{n} comparisons, {n * 30} paired blocks; coverage, hashes and statistics passed"
    )


if __name__ == "__main__":
    main()
