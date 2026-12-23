"""Replay the vector math sessions and the decisions of vmath-plan.md. See docs/vmath.md.

--explore DIR reads one exploratory session and decides nothing.
"""

import argparse
import json
from collections import defaultdict
from pathlib import Path

import resample
from record import load, require, validate
from vmath import FUNCTIONS, ISAS, SEEDS, WORKLOADS, baselines

resample.use()

ROOT = Path(__file__).with_name("evidence")
CPUS = (11, 14)
REVISION = "e0c19173"
PRIMARY = [(f"tanhf-{isa}-normal-4096x1", "sleef_u10") for isa in ISAS]
FIELDS = "baseline_ns_per_unit", "candidate_ns_per_unit", "median_speedup"


def workloads(isa):
    """(comparison, function, input kind)."""
    for function in FUNCTIONS:
        for kind, n in WORKLOADS:
            yield f"{function}-{isa}-{kind}-{n}x{max(1, 4096 // n)}", function, kind


def schedule():
    """Every comparison of the plan, in the driver's order."""
    for alt in ("", "-alt"):
        for seed in SEEDS:
            for function in FUNCTIONS:
                for isa in ISAS:
                    for name, f, _ in workloads(isa):
                        for base in baselines(function, isa) if f == function else ():
                            yield f"bench-vmath{alt}", name, base, seed


def split(key):
    """Invert the driver's run name: label, comparison, baseline, seed."""
    label = "bench-vmath-alt" if key.startswith("bench-vmath-alt-") else "bench-vmath"
    name, seed = key[len(label) + 1 :].rsplit("-s", 1)
    name, base = name.removesuffix("-vs-kernel").rsplit("-", 1)
    return label, name, base, int(seed)


def expected(name, base):
    """The losses that the plan names."""
    function, isa, kind, _ = name.split("-")
    edge = kind in ("subnormal", "special")
    if function == "cbrtf":
        return base == "libmvec" or (isa == "avx2" and base == "sleef_u35")
    if base == "libmvec":
        return kind != "special" or function in ("erff", "geluf")
    if base == "sleef_u35":
        return isa == "avx512" or kind != "subnormal"
    if base == "core":
        return (
            edge
            if function == "tanhf"
            else kind == "special" and function != "softplusf"
        )
    if base == "sleef_u10" and function == "geluf":
        return kind not in ("core", "special")
    return (function, isa, kind, base) in (
        ("erff", "avx2", "small", "sleef_u10"),
        ("geluf", "avx2", "subnormal", "scalar"),
    )


def span(rows, field):
    values = [r[field] for r in rows]
    return min(values), max(values)


def collect(manifests):
    outputs, cells, wrong = {}, defaultdict(list), defaultdict(list)
    for m in manifests:
        runs = [split(key) for key in m["runs"]]
        require(runs == list(schedule()), "comparisons or their order")
        for (label, name, base, seed), s in zip(runs, m["runs"].values(), strict=True):
            words = s["input_sha256"], s["output_sha256"]
            require(
                outputs.setdefault((name, seed), words) == words, f"{name}: outputs"
            )
            cells[name, base].append(s)
            found = m["differences"][f"{label}-{name}-s{seed}"]
            for exact in ("kernel", *(("core",) if "core" in found else ())):
                require(
                    found[exact] == {"words": 0, "nan": 0, "steps": 0},
                    f"{name}: {exact}",
                )
            wrong[name, base].append(found[base] | {"units": s["units"]})
    return cells, wrong


def official():
    manifests = []
    for cpu in CPUS:
        m = validate(load(ROOT / f"vmath-{cpu}.tar.gz"))
        require(m["cpu"] == cpu and m["exploratory"] is False, "wrong session")
        require(m["revision"].startswith(REVISION), "wrong revision")
        require(m["schedstat"] == "thread-self", "scheduler counters")
        manifests.append(m)
    require(
        all(
            manifests[0][k] == manifests[1][k]
            for k in ("artifacts", "libraries", "differences")
        ),
        "sessions differ in build or in the libraries' results",
    )
    return manifests


def tables(cells, wrong):
    """The two tables of the study."""
    for function in FUNCTIONS:
        for isa in ISAS:
            name = f"{function}-{isa}-normal-4096x1"
            bases = baselines(function, isa)
            own = span([r for b in bases for r in cells[name, b]], FIELDS[1])
            row = [f"{own[0]:.3f} to {own[1]:.3f}"]
            for base in bases:
                low, high = span(cells[name, base], FIELDS[2])
                row.append(f"{base} {low:.2f} to {high:.2f}")
            print(f"{function:10}{isa:8}" + " | ".join(row))
    print("wrong words on core inputs, and the largest distance in binary32 steps:")
    for function in FUNCTIONS:
        for isa in ISAS:
            row = []
            for base in baselines(function, isa):
                found = wrong[f"{function}-{isa}-core-4096x1", base]
                share = sum(f["words"] for f in found) / sum(f["units"] for f in found)
                row.append(f"{base} {share:.2%} {max(f['steps'] for f in found):,}")
            print(f"{function:10}{isa:8}" + " | ".join(row))


def main():
    p = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    p.add_argument("--show", action="store_true", help="print every comparison")
    p.add_argument("--explore", type=Path, metavar="DIR")
    a = p.parse_args()
    if a.explore:
        manifests = [json.loads((a.explore / "manifest.json").read_text())]
        require(manifests[0]["status"] == "complete", "the session is not complete")
    else:
        manifests = official()
    cells, wrong = collect(manifests)
    require(
        all(len(rows) == 6 * len(manifests) for rows in cells.values()),
        "cells per comparison",
    )
    lost, blocked, moved = [], [], []
    for (name, base), rows in cells.items():
        old, new, gain = (span(rows, f) for f in FIELDS)
        mark = ""
        if gain[0] < 0.95:
            lost.append((name, base))
            mark = "  loss" if expected(name, base) else "  LOSS OUTSIDE THE PLAN"
            if base == "sleef_u10" and not expected(name, base):
                blocked.append((name, base))
        if any(high > 1.25 * low for low, high in (old, new)):
            moved.append((name, base))
        if a.show or mark.isupper():
            print(
                f"{name:32} {base:11}{old[0]:9.4f}-{old[1]:<9.4f}"
                f"{new[0]:9.4f}-{new[1]:<9.4f}{gain[0]:7.3f}-{gain[1]:<7.3f}{mark}"
            )
    print(
        f"{sum(map(len, cells.values()))} runs, {len(cells)} comparisons, {len(lost)} losses, "
        f"{sum(not expected(*c) for c in lost)} outside the plan, {len(blocked)} of these "
        f"against sleef_u10, {len(moved)} with an arm that moved over 1.25x"
    )
    tables(cells, wrong)
    for key in PRIMARY:
        low = min(r["bootstrap_95"][0] for r in cells[key])
        gain = span(cells[key], "median_speedup")
        print(
            f"primary {key}: {gain[0]:.3f} to {gain[1]:.3f}, lowest 95% bound {low:.3f}"
        )
        require(bool(a.explore) or low > 1.15, f"primary comparison {key}: {low}")
    require(bool(a.explore) or not blocked, f"remove from the result: {blocked}")


if __name__ == "__main__":
    main()
