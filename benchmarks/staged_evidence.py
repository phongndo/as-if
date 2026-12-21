"""Rebuild paired Zen 5 reciprocal results and cross-check all trials."""

import json
from collections import defaultdict
from pathlib import Path

from record import digest, load, require, validate
from staged import (
    CASES,
    INVERSE_CASES,
    INVERSE_LIBS,
    LATE_CASES,
    LATE_LIBS,
    LIBS,
    LIFT_CASES,
    LIFT_LIBS,
    SEEDS,
    comparisons,
    fourth,
    second,
    third,
)

DATA = "c99be14096aafbcbee0a14e1ef420c7186dee6ae78f4cd33a34fd9b536e1fda2"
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
    "lift": (
        "d9628471925c6a9eb7b8c915bfc37b06228a826c",
        "5c9bd96702d445cac4c5218031c4708883497b4cb0d3db35a80da423c5ec0663",
        "954520747fb782b2df66fe2b23a35501910f5423b4f5d41c7b51872ac44bffc0",
    ),
    "late": (
        "2e7ed29bbb5195ad95f9c5ae3992e3d4c7bc7b2c",
        "ce2b21c977ef8cccdc3e27d317b63313f18febf1d436795a52819dc65c94f95f",
        "c069c8eb863b4bea12c1e50d393f490eeadff3ce662e9dc82ef9aef5fc31676e",
    ),
}


def trial(name, m, data):
    revision, lib, alt = TRIALS[name]
    libraries, cases, pairs = {
        "root": (LIBS, CASES, comparisons),
        "inverse": (INVERSE_LIBS, INVERSE_CASES, second),
        "lift": (LIFT_LIBS, LIFT_CASES, fourth),
        "late": (LATE_LIBS, LATE_CASES, third),
    }[name]
    if name == "lift":
        tiny = {
            "subnormals": [[4096, 256]] * 3,
            "cluster": [[256, 16]] * 3,
            "scattered": [[260, 170], [264, 173], [244, 161]],
            "rare": [[3, 3], [3, 3], [2, 2]],
        }
        require(
            m["tiny_lanes_vectors"]
            == {
                f"{case}-s{seed}": tiny.get(case.removeprefix("sqrt"), [[0, 0]] * 3)[i]
                for case, *_ in cases
                for i, seed in enumerate(SEEDS)
            },
            "distribution of tiny inputs",
        )
    if name == "late":
        require(
            m["gcc"] == "gcc (GCC) 16.2.0"
            and digest(json.dumps(m["artifacts"], sort_keys=True).encode())
            == "e5751da90f68df7ced99db5741246bc74b013d3f819a09ca38cb4be7de3ad8d2",
            "late compiler or artifact mismatch",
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
    for case, n, _, op in cases:
        fixture = "scalar-chain" if op == "chain" else case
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
                    require(
                        data.setdefault(f"{fixture}-s{seed}", values) == values, key
                    )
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
