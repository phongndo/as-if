"""Rebuild paired Zen 5 reciprocal results and cross-check both trials."""

import json
from collections import defaultdict
from pathlib import Path

from record import digest, load, require, validate
from staged import CASES, INVERSE_CASES, INVERSE_LIBS, LIBS, SEEDS, comparisons, second

DATA = "7592f12c3eefe02e0f9a65b4b549d88df15ad132104a5d065341b1448db849ae"
ROOT = Path(__file__).with_name("evidence")
TRIALS = {
    "root": (
        "a1af1357dee340f41dd067997ddaf1a64d2a0a2d",
        "8800e58efe0f23fa71a1f2683ed96401e9af749bf8504450ec8feea75fbafed6",
        "a9cbf661ed776d2a6bba5e6f30f99d6dbc490709aad47c0394bc9fd0bbfac0d8",
    ),
    "inverse": (
        "3792a9d40bd6737867b99cde3cd862835d32964f",
        "7e23e974e20de328c82ec7e73c82ec0d62800c6ad85cf3195b69e161e400ff00",
        "09c7edbb8358dab6b1c0e93dd57d8f743eee0edd49520077c1d135c3222146ee",
    ),
}


def trial(name, m, data):
    revision, lib, alt = TRIALS[name]
    libraries, cases, pairs = (
        (LIBS, CASES, comparisons)
        if name == "root"
        else (INVERSE_LIBS, INVERSE_CASES, second)
    )
    require(
        m["revision"] == revision
        and m["cpu"] == 14
        and m["topology/thread_siblings_list"] == "14,30"
        and m["schedstat"] == "thread-self"
        and m["hardware"]["microcode"] == "0xb404035"
        and "9950X" in m["hardware"]["model name"]
        and m["clang"] == "clang version 23.1.5"
        and {k: v["sha256"] for k, v in m["libraries"].items()}
        == {str(libraries[0]): lib, str(libraries[1]): alt},
        f"{name} environment",
    )
    groups, expected = defaultdict(list), set()
    for case, n, _, _ in cases:
        for first, other in pairs(case):
            group = f"{case}-{first}-vs-{other}"
            for library in libraries:
                for seed in SEEDS:
                    key = f"{library.stem}-{group}-s{seed}"
                    expected.add(key)
                    row = m["runs"].get(key)
                    require(
                        row
                        and row["units"] == n
                        and row["blocks"] == 30
                        and row["seed"] == seed,
                        key,
                    )
                    values = [row["input_sha256"], row["output_sha256"]]
                    require(data.setdefault(f"{case}-s{seed}", values) == values, key)
                    groups[group].append(row)
    require(expected == set(m["runs"]), f"{name} matrix")
    return groups


def tables(sessions):
    data = {}
    require(set(sessions) == set(TRIALS), "missing or unexpected trial")
    results = {k: trial(k, sessions[k], data) for k in TRIALS}
    require(
        digest(json.dumps(data, sort_keys=True).encode()) == DATA,
        "unexpected workload or output",
    )
    return results


def span(values):
    return f"{min(values):.3f}–{max(values):.3f}"


def main():
    sessions = {name: validate(load(ROOT / f"staged-{name}.tar.gz")) for name in TRIALS}
    print("trial, case, paired speed ratios, outer span of per-run 95% intervals")
    for name, groups in tables(sessions).items():
        for group, rows in groups.items():
            print(
                name,
                group,
                span([r["median_speedup"] for r in rows]),
                span([v for r in rows for v in r["bootstrap_95"]]),
                sep="\t",
            )


if __name__ == "__main__":
    main()
