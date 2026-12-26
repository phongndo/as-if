"""Replay the paired scalar and vector exponential trials on retained records."""

import argparse
import csv
import json
import math
import subprocess
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path

import paired_evidence
import record
from driver_history import exponential_source
from record import digest, require

ROOT = Path(__file__).parent
REF = ROOT / "exp-reference.json"
NATIVE = ROOT / "exp-native.json"
SEEDS = (11, 29, 47)
SIZES = {
    "compact": 4096,
    "short": 16,
    "offset": 4112,
    "d0": 200064,
    "d1": 200064,
    "stress": 4096,
    "stream": 10485760,
}
# Explicit pairs and contracts, independent of the timing loop.
PAIRS = (
    ("host", "fma8", "host"),
    ("wide8", "rn8x8", "rn"),
    ("core", "rn8x8", "rn"),
    ("old16", "rn8x8", "rn"),
    ("host", "fma4", "host"),
    ("wide4", "rn4x2", "rn"),
    ("via64", "rn8x8", "rn"),
    ("rn8x1", "rn8x8", "rn"),
    ("rn8x2", "rn8x8", "rn"),
    ("rn8x4", "rn8x8", "rn"),
    ("rn8x16", "rn8x8", "rn"),
    ("rn8x32", "rn8x8", "rn"),
    ("rn4x1", "rn4x2", "rn"),
    ("rn4x8", "rn4x2", "rn"),
    ("mvec8", "mvec16", "relaxed"),
)


@dataclass(frozen=True)
class Plan:
    name: str
    archive: str
    libraries: str
    revision = "521da14cfe4d925167e0c017aa996052fd287ec2"
    artifacts = "7c8f12fd268d7915c6ac60f7d7e0fcf085895eb935d9d7dce1d8656d449550af"
    driver = "benchmarks/exp_trial.py"

    @property
    def options(self):
        return f"--layout {self.name} --out .local/lead/exp-speed/{self.name}"

    @property
    def layouts(self):
        return (self.name,)


PLANS = (
    Plan(
        "xp-clang",
        "27e38b151fac4f552bb1b983f71247b368ee12101752b79c53d63ae7df73d4d0",
        "cfd04454da680fb086c1100e141a61b750e6f2968463c680c9e82cc7569e5ba7",
    ),
    Plan(
        "xp-clang-alt",
        "2e1a9a708d9bfb398233a6797831a2ff94666bec782808cdeb1bafd73295b41a",
        "29d8d2929b1499bd4d3436c8260f09860e9baccd33e275450a29968d002449ed",
    ),
    Plan(
        "xp-gcc",
        "8a9433e3bebd87567a5d74730d29897f705d47b6ac567112b296911aa0899e18",
        "a69afb24c1ab3f53d4e992e0581ba85b3256c91c32780057e1975ff564b33c40",
    ),
    Plan(
        "xp-gcc-alt",
        "9305aaa15cdbaa9ef72198fe5817519c4c5468ee4b1132d1eb1001e0f6175125",
        "6aca6a3ebd269c054f9f4e615fdfb1a077d50b1494b0f1040389d9d96f2b2065",
    ),
)


def schedule(plan):
    for seed in SEEDS:
        for case, n in SIZES.items():
            count = 2 if case == "stream" else 15 if case in ("compact", "d0") else 6
            for a, b, kind in PAIRS[:count]:
                yield f"{plan.name}-{case}-{a}-vs-{b}-s{seed}", ((case, kind), n, seed)


def references():
    require(
        digest(REF.read_bytes())
        == "5fe43937b7b421b90b214db1c1462b3ffd725b6a07266c645293a3f4c6717743",
        "fixture pin",
    )
    require(
        digest(NATIVE.read_bytes())
        == "bce1c00c67f23548eae8c4d6532d877bedbb87ac0c58220f6a01bea76131475a",
        "object pin",
    )
    refs = json.loads(REF.read_bytes(), object_pairs_hook=record.unique_fields)
    require(set(refs) == {f"{s}/{c}" for s in SEEDS for c in SIZES}, "input coverage")
    for case, n in SIZES.items():
        rows = [refs[f"{s}/{case}"] for s in SEEDS]
        require(all(t["n"] == n for t in rows), "array extent")
        require(
            len({r["input"] for r in rows}) == (1 if case in ("d0", "d1") else 3),
            "seed diversity",
        )
        if case in ("compact", "d0"):
            require(
                all(len({t[k] for k in ("rn", "host", "relaxed")}) == 3 for t in rows),
                "collapsed numerical contracts",
            )
    return refs


def current(manifest, objects=False):
    pins = manifest["artifacts"]
    for name, h in pins.items():
        if name.startswith(("benchmarks/", "tests/", "kernels/")):
            require(
                digest(exponential_source(name, Path(name).read_bytes())) == h,
                f"changed exponential source {name}",
            )
    info = json.loads(NATIVE.read_bytes(), object_pairs_hook=record.unique_fields)
    for key in ("sources", "images", "libraries"):
        require(all(pins[name] == h for name, h in info[key].items()), f"unbound {key}")
    require(pins["core.c"] == info["core.c"], "CORE-MATH identity")
    if objects:
        import exp_build

        actual = exp_build.report(exp_build.identity())
        for name in actual["sources"]:
            data = Path(name).read_bytes()
            require(
                actual["sources"][name] == digest(data), f"changed live input {name}"
            )
            actual["sources"][name] = digest(exponential_source(name, data))
        require(actual == info, "exponential objects")


def order_interval(rows, summary):
    # Independent exact median and central order statistics, with 30 blocks.
    a = sorted(Fraction(int(r["baseline_ns"]), int(r["candidate_ns"])) for r in rows)
    require(len(a) == 30, "median sample count")
    m = float((a[14] + a[15]) / 2)
    saved = summary["median_speedup"]
    require(abs(m - saved) <= math.ulp(m), "paired median")
    return float(a[9]), float(a[20])


def checks(plan, files):
    refs = references()

    def hashes(n, seed, task):
        case, kind = task
        ref = refs[f"{seed}/{case}"]
        require(ref["n"] == n, "case size")
        return ref["input"], ref[kind]

    return paired_evidence.study(
        plan,
        files,
        plan.driver,
        schedule,
        hashes,
        observed_cpus=[f"cpu{i}" for i in range(32)],
        gcc="gcc (GCC) 16.2.0",
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--objects", action="store_true")
    parser.add_argument("--full", type=Path, metavar="CPU_CAPTURE")
    parser.add_argument("--show", action="store_true")
    args = parser.parse_args()
    if args.show:
        print(
            "configuration ns_base ns_candidate paired boot_lo boot_hi rank_lo rank_hi losses ties"
        )
    for plan in PLANS:
        path = ROOT / "evidence" / (plan.name + ".tar.gz")
        require(digest(path.read_bytes()) == plan.archive, "archive identity")
        files = record.load(path)
        stats, counts = checks(plan, files)
        m = record.validate(files)
        current(m, args.objects)
        for name, result in stats.items():
            rows = list(csv.DictReader(files[name + ".csv"].decode().splitlines()))
            lo, hi = order_interval(rows, result)
            if args.show:
                print(
                    name,
                    result["baseline_ns_per_unit"],
                    result["candidate_ns_per_unit"],
                    result["median_speedup"],
                    *result["bootstrap_95"],
                    lo,
                    hi,
                    *counts[name],
                )
        print(f"{plan.name} paired exponential trial matched {plan.archive}")
    if args.full:
        subprocess.run(
            ["python3", "-BO", Plan.driver, "--check", "--fixture", args.full],
            check=True,
        )


if __name__ == "__main__":
    main()
