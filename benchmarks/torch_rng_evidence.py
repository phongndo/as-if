"""Replay the sessions of the block random kernels and the decisions of torch-rng-plan.md.

Version 1 of the patch split large fills over threads and has three faults. It was timed against the wheel. Version 2 runs on one
thread and is timed against the wheel and against PyTorch's own source, compiled as the patch is. Each decision holds for both.
Each has two sessions of its own, and both are checked. An archive named on the command line is one of version 2.
"""

import argparse
from collections import defaultdict, namedtuple
from pathlib import Path
from statistics import median

from parts import load_parts
from record import require
from torch_rng import BASELINES, FILES, LAYOUTS, SEEDS, SOURCES, identity, plan
from trial import digest

ROOT = Path(__file__).with_name("evidence")
CPUS = (11, 14)
# The sources of version 1, as its sessions recorded them. They are in benchmarks/pytorch at its revision.
FIRST = {
    "BlockRandom.h": "e5bcc065603cdad031db0e899ff30bf2fe748cffc9aabef90193a5317b9ca74e",
    "block_random.patch": "a51634e54690a3e6e6071926cfef36d2ceb930d97344b78f696836dc9ea5f650",
    "build-rng.sh": "d63a887b786521218f8077323825f0c92fac5c168e822c69cc3688c983810d01",
    "rng_kernels.cpp": "eee589b0f4d0d14914f99d83e90e7126889001d9a499420a15fcc9724f4af0c3",
    "rng_kernels.h": "cb329860b4eed9a4072a5d4c9bf247ff1ab35c922e42e47cdc0a10d603f7c273",
    "rng_module.cpp": "2813d55bf82da4c1cda8aec222ae3568404658ce45118a122cd32ab971aaa94c",
}
# What the sessions of each version time, as the plan names it: the compiler and the finished modules.
TIMED = {
    1: ("g++ (GCC) 14.4.0", "905d45e137fa84e56676febb511edf293324557ef3a6eb528fd21353a49199b4",
        "e8cda6e1198f4fcb600af39680a7bbdb317ef9e4abe740494baf470b7241b980"),
    2: ("g++ (GCC) 13.5.0", "b64b627b19c9d994540d228c4d8d3f44d0ec8eb31f7317758cf5133174bd26ac",
        "41324241cd0f9b1566bd44e1998f3ff9a51e24f1144f24d588fb7e7836e9e629"),
}  # fmt: skip
# libtorch_cpu.so of the wheel
WHEEL = "a5c589a3f16b1784c8b340f1a94b1568da1342c88cf0badf94a07356c1f016e0"
Version = namedtuple("Version", "number archive revision")
VERSIONS = (
    Version(1, "torch-rng", "e2eff6ced0b9e6c74da6a815022a5679c081ef8c"),
    Version(
        2, "torch-rng2", "60e55d58c43f3dfe7fb083c323487ff6144705c1"
    ),  # the revision of its sessions
)
AGAINST = {1: ("stock",), 2: BASELINES}
PRIMARY = "avx2-llama"
CONTROLS = ["avx2-none"]
# An exploratory run of these calls chose the limits of version 2, so their results do not confirm them.
CHOSE = {
    f"{tag}-{fill}"
    for tag in ("avx2", "avx512")
    for fill in (
        *(f"{name}-{n}" for name in ("uniform-f32", "randint-i64") for n in (1, 8, 16)),
        "normal-f32-16",
    )
}
CELLS = len(LAYOUTS) * len(SEEDS)  # of one workload and baseline in one session
FIELDS = "baseline_ns_per_unit", "candidate_ns_per_unit", "median_speedup"


LIMITS = ROOT / "torch-rng2-limits.json"


def limit_cells(record):
    """The speed of each arm against the faster baseline in both rounds of the exploratory run."""
    cells = {}
    for kind, dtype, isa, n, *rounds in record["cells"]:
        times = [dict(zip(record["arms"], ns, strict=True)) for ns in rounds]
        cells[kind, dtype, isa, n] = {
            arm: [min(t["wheel"], t["unpatched"]) / t[arm] for t in times]
            for arm in ("unpatched", "serial", "blocks")
        }
    return cells


def smallest(cells, normal):
    """The rule of the plan: from which size on do the blocks lose no cell in both rounds?"""
    mine = {k: v["blocks"] for k, v in cells.items() if (k[0] == "normal") == normal}
    lost = [k[3] for k, v in mine.items() if max(v) < 0.95]
    return min(n for *_, n in mine if n > max(lost, default=0))


def limit_lines(record):
    """The lines of the plan that hold numbers of the exploratory run, the lower of two rounds."""
    cells, isas = limit_cells(record), ("SSE2", "AVX2", "AVX-512")

    def low(cell, arm):
        return min(cells[cell][arm])

    def span(values):
        a, b = f"{min(values):.2f}", f"{max(values):.2f}"
        return a if a == b else f"{a} to {b}"

    fills = dict.fromkeys(k[:2] for k in cells)
    others = [f for f in fills if f[0] != "normal"]
    lines = []
    for kind, dtype in others:
        row = (
            span([low((kind, dtype, isa, n), arm) for isa in isas])
            for n in (1, 4, 8)
            for arm in ("serial", "blocks")
        )
        lines.append(f"| `{record['calls'][kind]}` {dtype} | {' | '.join(row)} |")
    for kind, dtype in fills:
        for isa in isas:
            under = [k for k in cells if k[:3] == (kind, dtype, isa) and k[3] >= 16 and low(k, "blocks") < 1]  # fmt: skip
            row = (
                ", ".join(f"{k[3]}: {low(k, arm):.3f}" for k in under)
                for arm in ("blocks", "serial", "unpatched")
            )
            if under:
                name = f"`{record['calls'][kind]}` {dtype}"
                lines.append(f"| {name} | {isa} | {' | '.join(row)} |")
    wide = [
        span([low(k, "unpatched") for k in cells if k[2] == "AVX-512" and (k[0] == "normal") == normal])
        for normal in (True, False)
    ]  # fmt: skip
    lines.append(
        f"{wide[0]} of the faster baseline's speed in `normal_` and {wide[1]} in the other fills"
    )
    slower = {
        n: [max(v["blocks"][i] / v["serial"][i] for i in (0, 1)) < 1 for k, v in cells.items() if k[0] != "normal" and k[3] == n]
        for n in (1, 16, 24, 32, 64)
    }  # fmt: skip
    lines.append(
        f"slower than the serial loop in {sum(slower[1])} of {len(slower[1])} cells"
    )
    lines.append(
        f"slower in both rounds in {sum(map(sum, list(slower.values())[1:])) or 'none'}."
    )
    return lines


def schedule(todo):
    """The run name, workload, baseline and seed of each comparison, in the driver's order."""
    for layout, baseline, work in todo:
        for seed in SEEDS:
            for name, *_ in work:
                label = layout.replace("rng", "bench-rng")
                yield (
                    f"{label}-{name}-{baseline}-vs-block-s{seed}",
                    name,
                    baseline,
                    seed,
                )


def judge(name, rows, controls=()):
    """What the plan says about the losses of a workload, or nothing if no cell lost."""
    lost = [r["median_speedup"] < 0.95 for r in rows]
    if not any(lost):
        return ""
    if name in controls:
        return "control"
    worst = max(sum(lost[i : i + CELLS]) for i in range(0, len(lost), CELLS))
    return "BLOCKS" if worst >= 2 else "accident"


def span(rows, field):
    values = [r[field] for r in rows]
    return min(values), max(values)


def headline(cells, name, version):
    """The baseline against which a workload gains less, by the median of its runs. The page leads with this gain."""
    return min(
        AGAINST[version],
        key=lambda b: median(r["median_speedup"] for r in cells[name, b]),
    )


def sources(version):
    """The hashes that the build of a version must have. Those of version 2 are of the files here."""
    if version == 1:
        return FIRST
    return {f: digest((SOURCES / f).read_bytes()) for f in FILES}


def build(version):
    """What the driver records of the build that a version is timed with."""
    compiler, *modules = TIMED[version]
    names = (f"{layout}.so" for layout in LAYOUTS)
    return {
        "compiler": compiler,
        "sha256": sources(version) | dict(zip(names, modules, strict=True)),
    }


def read(found, version, revision):
    """The build and the runs of each workload, those of the first session first.

    The second session may begin in the second in which the first one ended. The records have whole seconds, cut off,
    so an overlap of less than one second stays unseen.
    """
    expected, todo = build(version), plan(AGAINST[version])
    outputs, seen, cells = {}, [], defaultdict(list)
    for (parts, excluded), cpu in zip(found, CPUS, strict=True):
        require(len(parts) == len(todo), "parts")
        tries = defaultdict(list)
        for r in excluded:
            tries[r["part"]].append(r["try"])
        for part, numbers in tries.items():
            whole = sorted(numbers) == list(range(len(numbers)))
            require(whole, f"part {part}: a try is missing in {numbers}")
        for i, m in enumerate(parts):
            require(m["cpu"] == cpu and m["exploratory"] is False, "wrong session")
            require(m["revision"] == revision, "wrong revision")
            order = list(schedule([todo[i]]))
            require(list(m["runs"]) == [r[0] for r in order], "runs or their order")
            names = {name for _, name, *_ in order}
            require(
                sorted(m["controls"]) == sorted(names & {*CONTROLS}),
                f"controls {m['controls']}",
            )
            work = {name: (kind, shape) for name, _, kind, *shape in todo[i][2]}
            for key, name, baseline, seed in order:
                s = m["runs"][key]
                planned = identity(*work[name], seed)
                require(
                    (s["input_sha256"], s["units"]) == planned,
                    f"{name}: input or units",
                )
                # Both sessions, both link orders and all copies return the same bytes.
                words = s["input_sha256"], s["output_sha256"]
                require(
                    outputs.setdefault((name, seed), words) == words, f"{name}: outputs"
                )
                cells[name, baseline].append(s)
            # The timed copies are the modules of the build, and the build is the one that the plan names.
            require(m["build"] == expected, "timed another build than the plan names")
            require(m["wheel"]["libtorch_cpu"] == WHEEL, "timed another wheel")
            copies = {
                f"{layout}-s{s}.so": expected["sha256"][f"{layout}.so"]
                for layout in todo[i][:1]
                for s in SEEDS
            }
            require(
                {Path(f).name: e["sha256"] for f, e in m["libraries"].items()}
                == copies,
                "timed another module than that of the build",
            )
            seen.append((m["build"], m["wheel"]))
    require(all(s == seen[0] for s in seen), "parts differ in build or wheel")
    ended = max(m["utc_end"] for m in found[0][0])
    began = min(m["utc_start"] for m in found[1][0])
    require(
        ended <= began,
        f"CPU {CPUS[1]} began at {began}, CPU {CPUS[0]} ended at {ended}",
    )
    require(
        all(len(rows) == CELLS * len(CPUS) for rows in cells.values()),
        "runs per workload",
    )
    return seen[0][0], cells


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--show", action="store_true", help="print every workload")
    p.add_argument("--revision", help="of the sessions in other archives")
    p.add_argument(
        "archives", nargs="*", type=Path, help="two of version 2, before they are kept"
    )
    a = p.parse_args()
    if a.archives:
        if len(a.archives) != len(CPUS) or not a.revision:
            p.error("give two archives and --revision")
        report(2, a.archives, a.revision, a.show)
        return
    for number, name, revision in VERSIONS:
        paths = [ROOT / f"{name}-{cpu}.tar.gz" for cpu in CPUS]
        if revision == "pending":
            require(not any(p.exists() for p in paths), f"{name}: no revision")
            print(f"version {number}: no session yet")
            continue
        report(number, paths, revision, a.show)


def report(version, paths, revision, show):
    found = [load_parts(path) for path in paths]
    built, cells = read(found, version, revision)
    print(f"version {version}, against {' and '.join(AGAINST[version])}")
    marks, moved = defaultdict(list), []
    for (name, baseline), rows in cells.items():
        old, new, gain = (span(rows, f) for f in FIELDS)
        mark = judge(name, rows, CONTROLS)
        if mark:
            marks[mark].append(f"{name} against {baseline}")
        if any(high > 1.25 * low for low, high in (old, new)):
            moved.append(f"{name} against {baseline}")
        note = ""
        if version == 2 and baseline == headline(cells, name, version):
            note = " headline"
        if version == 2 and name in CHOSE:
            note += " chose a limit"
        if show or mark:
            print(
                f"{name:30}{baseline:10}{old[0]:13.3f}-{old[1]:<13.3f}{new[0]:13.3f}-{new[1]:<13.3f}"
                f"{gain[0]:7.3f}-{gain[1]:<7.3f} {mark}{note}"
            )
    print(
        f"{sum(map(len, cells.values()))} runs of 30 paired blocks, {len({name for name, _ in cells})} workloads, "
        f"{len(marks['BLOCKS'])} blocking, {len(marks['accident'])} accidents, "
        f"{len(marks['control'])} in controls, {len(moved)} moved over 1.25x {moved}, "
        f"{sum(len(excluded) for _, excluded in found)} parts repeated, "
        f"{built['compiler']}"
    )
    for baseline in AGAINST[version]:
        rows = cells[PRIMARY, baseline]
        low, gain = min(r["bootstrap_95"][0] for r in rows), span(rows, FIELDS[2])
        first = (
            ", the headline"
            if version == 2 and baseline == headline(cells, PRIMARY, version)
            else ""
        )
        print(
            f"primary {PRIMARY} against {baseline}: {gain[0]:.3f}-{gain[1]:.3f}, lowest 95% bound {low:.3f}"
            f"{first}"
        )
        require(low > 1.5, f"primary workload against {baseline}: {low}")
    require(not marks["BLOCKS"], f"blocking losses {marks['BLOCKS']}")


if __name__ == "__main__":
    main()
