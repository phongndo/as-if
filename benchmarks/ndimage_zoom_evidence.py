"""Replay the sessions of ndimage-zoom-plan.md and its decisions. See docs/ndimage-zoom.md.

An archive lists the refused tries of each part, and a missing one is seen by its number. But if
somebody deletes the last refused try of a part, no number is missing, and this reader cannot see it.
Only the log of the session shows that.
"""

import argparse
import re
from collections import defaultdict
from itertools import pairwise
from math import prod
from pathlib import Path
from statistics import median

from ndimage_zoom_cells import (
    CONTROLS,
    PARTS,
    SEEDS,
    other_versions,
    plan,
    title,
    turns,
)
from parts import load_parts
from record import require
from trial import digest

ROOT = Path(__file__).with_name("evidence")
SOURCES = [
    *(
        f"benchmarks/scipy_zoom/{name}"
        for name in (
            "build.sh",
            "lanes.patch",
            "main.sha256",
            "plain.py",
            "requirements.txt",
        )
    ),
    "benchmarks/scipy_ndimage/shift.py",
    "benchmarks/scipy_ndimage/unchanged.py",
    "benchmarks/scipy_ndimage/unchanged_addresses.py",
]
CPUS = (11, 14)
REVISION = "274661fc2f4a256bf5aa9277f719d5683b23f6f0"
# What was timed, by its content, so that a session that is wrong in all of its parts is seen too.
COMPILER = "gcc (GCC) 14.4.0"
MODULES = {
    "build/ndimage-zoom/nd_image-stock.so": "adb8dd67507f4bc775f1ff66b3c2107673967620e36ceb6405612b188b6873ad",
    "build/ndimage-zoom/nd_image-main.so": "28a109328e1ef5d07416957a71025de310581bea889889745226832b0fa160f5",
    "build/ndimage-zoom/nd_image-pass.so": "b93abc460a026b9e22cb7935410ddb68c935c3a5377c17dd6286c2e502618b45",
    "build/ndimage-zoom/nd_image-pass-alt.so": "d57b93474cb586c722d2b2df0cac0ffed41061c30b455be0eab7b556e4d4a99b",
}
INPUTS = "29b0d68a984757a368be1315e3c85b7697c44590fda0d7162bc22dde2ea486c8"  # of all comparisons and seeds together, see inputs()
BUILD = "stock", "main"  # SciPy's main branch, built here, against the wheel
LAYOUTS = 2 * len(SEEDS)
PLANNED = {title(cell): turns(cell) for cell, _ in plan()}
UNITS = {title(cell): prod(cell[1]) for cell, _ in plan()}
# The gain that a comparison must exceed. The plan has the reasons. A primary one that
# misses its limit refutes the claim. SECOND only decides what the study may say.
PRIMARY = {
    "zoom2-3-raw-512x512-f8": 8.0,
    "zoom2-1-512x512-f8": 5.5,
    "rotate30-1-512x512-f8": 2.0,
}
SECOND = {"rotate30-3-512x512-f8": 2.0}
FIELDS = "baseline_ns_per_unit", "candidate_ns_per_unit", "median_speedup"
STUDY = Path("docs/ndimage-zoom.md")
ORDERS = {"Order 1": "1", "Order 3, no prefilter": "3-raw", "Order 3": "3"}
CALLS = {
    "`zoom` by 2": "zoom2",
    "`zoom` by one half": "half",
    "`shift` by 2.5": "shift2.5",
    "`rotate` by 30 degrees": "rotate30",
    "`map_coordinates`": "map",
}


def schedule(todo):
    """The comparisons of a part, in the driver's order."""
    for seed in SEEDS:
        for cell, pairs in todo:
            for base, new in pairs:
                key = f"ndimage-zoom-{title(cell)}-{base}-vs-{new}-s{seed}"
                yield key, title(cell), (base, new), seed


def judge(rows, control=False, build=()):
    """The verdict on a comparison, or nothing if no run lost.

    For a comparison with the wheel, build has the runs of SciPy's main branch, built here,
    in the same cell. No patched function runs there.
    """
    lost = [r["median_speedup"] < 0.95 for r in rows]
    if not any(lost):
        return ""
    if control:
        return "control"
    # One of the six runs of a session: where a module is loaded, not what it does.
    found = "accident"
    for i in range(len(rows) // LAYOUTS):
        if sum(lost[i * LAYOUTS : (i + 1) * LAYOUTS]) < 2:
            continue
        own = build[i * len(SEEDS) : (i + 1) * len(SEEDS)]
        if not own or median(r["median_speedup"] for r in own) >= 0.97:
            return "BLOCKS"
        found = "build"
    return found


def verdict(cells, name, base, controls):
    """As judge. A loss against the same source, built in the same way, is never excused."""
    build = cells[name, "build"] if base == "stock" else ()
    return judge(cells[name, base], name in controls, build)


def span(rows, field):
    values = [r[field] for r in rows]
    return min(values), max(values)


def without_holes(excluded):
    """Require that the refused tries of a part are numbered from 0. A hole is a deleted try."""
    tries = defaultdict(list)
    for r in excluded:
        tries[r["part"]].append(r["try"])
    for part, some in tries.items():
        require(
            sorted(some) == [*range(len(some))], f"part {part}: a refused try is gone"
        )


def sessions():
    """The parts of both sessions, and how many were excluded for their host."""
    for cpu in CPUS:
        parts, excluded = load_parts(ROOT / f"ndimage-zoom-{cpu}.tar.gz")
        without_holes(excluded)
        yield cpu, parts, len(excluded)


def inputs(outputs):
    """One hash for the inputs of all comparisons and seeds."""
    lines = (
        f"{name} {seed} {words[0]}\n" for (name, seed), words in sorted(outputs.items())
    )
    return digest("".join(lines).encode())


def controls_of(m, todo):
    """The planned controls of a part, if its record proves that they are controls."""
    names = sorted(title(cell) for cell, _ in todo)
    require(sorted(m["functions"]) == names, "functions of each call")
    require(all(m["functions"].values()), "a call without a function")
    same = {k for k, v in m["functions"].items() if set(v) <= set(m["unchanged"])}
    want = {title(cell) for cell, _ in todo if cell in CONTROLS}
    require(same == want, "calls that run the same code in both builds")
    return want


def read(found, revision):
    """The stamp, the controls, and the runs of each comparison, session after session."""
    outputs, seen, cells = {}, [], defaultdict(list)
    for cpu, parts, _ in found:
        require(len(parts) == PARTS, "parts")
        first, controls, libraries = parts[0], set(), {}
        for i, m in enumerate(parts):
            require(m["cpu"] == cpu and m["exploratory"] is False, "wrong session")
            require(m["revision"] == revision, "wrong revision")
            require(m["schedstat"] == "thread-self", "scheduler counters")
            for field in ("artifacts", "packages", "unchanged"):
                require(m[field] == first[field], f"parts differ in {field}")
            want = list(schedule(plan(i)))
            require(list(m["runs"]) == [w[0] for w in want], "runs or order")
            for key, name, pair, seed in want:
                s = m["runs"][key]
                words = s["input_sha256"], s["output_sha256"]
                require(
                    outputs.setdefault((name, seed), words) == words, f"{key}: outputs"
                )
                require(s["inputs"] == PLANNED[name], f"{key}: inputs in turn")
                require(s["units"] == UNITS[name], f"{key}: units")
                cells[name, "build" if pair == BUILD else pair[0]].append((pair, s))
            controls |= controls_of(m, plan(i))
            for path, entry in m["libraries"].items():
                arm = re.fullmatch(r".*/(nd_image-[a-z-]+)-s(?:11|29|47)\.so", path)
                if arm is None:
                    raise ValueError(f"unexpected module {path}")
                built = m["artifacts"].get(f"build/ndimage-zoom/{arm[1]}.so")
                require(entry["sha256"] == built, f"{path} is not that of the build")
                require(libraries.setdefault(path, entry) == entry, f"{path} changed")
        require(len(libraries) == 4 * len(SEEDS), "one copy of each module per seed")
        listed = digest("".join(f"{n}\n" for n in first["unchanged"]).encode())
        require(
            first["artifacts"]["build/ndimage-zoom/unchanged"] == listed,
            "the functions that did not change are not those of the build",
        )
        seen.append((first["artifacts"], first["packages"], libraries, controls))
    require(all(s == seen[0] for s in seen), "the sessions differ in build")
    for path, sha in MODULES.items():
        require(
            seen[0][0].get(path) == sha, f"{path} is not the module that was checked"
        )
    require(seen[0][1].get("compiler") == COMPILER, "not the compiler that was checked")
    require(inputs(outputs) == INPUTS, "not the inputs of the plan")
    for (_, before, _), (_, after, _) in pairwise(found):
        # The clock counts whole seconds.
        end, start = (
            max(m["utc_end"] for m in before),
            min(m["utc_start"] for m in after),
        )
        require(end <= start, "a session began before the end of the one before it")
    requirements = Path(__file__).with_name("scipy_zoom") / "requirements.txt"
    wrong = other_versions(seen[0][1], requirements.read_text())
    require(not wrong, f"not the versions of requirements.txt: {wrong}")
    for (name, base), rows in cells.items():
        count = len(SEEDS) if base == "build" else LAYOUTS
        require(len(rows) == count * len(found), f"{name}: runs per comparison")
    runs = {key: [s for _, s in rows] for key, rows in cells.items()}
    return seen[0][0], sorted(seen[0][3]), runs


def committed(root, artifacts):
    """Require that the committed sources made what was timed."""
    for name in SOURCES:
        now = digest((root / name).read_bytes())
        require(artifacts[name] == now, f"{name} is not what was timed")


def tables(cells=None):
    """The tables and sentences of the study, by name, from the runs against each baseline.

    Without runs every result is an ellipsis, as in the study before the sessions.
    """

    def gain(name, base):
        if name not in PLANNED:
            return "–"
        if cells is None:
            return "…"
        low, high = span(cells[name, base], FIELDS[2])
        return f"{low:.2f} to {high:.2f}"

    def lines(head, rows):
        yield f"| {' | '.join(head)} |"
        yield f"|---|{'---:|' * (len(head) - 1)}"
        for row in rows:
            yield f"| {' | '.join(row)} |"

    def images(base):
        return "\n".join(
            lines(
                ("512 x 512 `float64`", *ORDERS),
                (
                    (
                        words,
                        *(
                            gain(f"{call}-{order}-512x512-f8", base)
                            for order in ORDERS.values()
                        ),
                    )
                    for words, call in CALLS.items()
                ),
            )
        )

    three, two, turned = (gain(name, "stock") for name in PRIMARY)
    headline = (
        "**Against SciPy 1.18.1 on one thread, 512 x 512 `float64`: `rotate` by 30 degrees "
        f"with order 1 is {turned} times as fast, `zoom` by 2 {two} times with order 1 and "
        f"{three} times with order 3 without the prefilter.**"
    )
    older = (
        "Without the patch the main branch runs `rotate` with order 1 at "
        f"{gain('rotate30-1-512x512-f8', 'build')} times the speed of the wheel."
    )
    ((name, limit),) = SECOND.items()
    claim = "`rotate` by 30 degrees with order 3"
    if cells is None:
        claim += ": …"
    elif limits(cells, SECOND)[1]:
        claim += (
            f" is {gain(name, 'stock')} times as fast as the wheel and "
            f"{gain(name, 'main')} times as fast as main. The plan had hoped for {limit:g}."
        )
    else:
        claim += f" is at least {limit:g} times as fast as either."
    return {
        "headline": headline,
        "against the wheel": images("stock"),
        "against main": images("main"),
        "main against the wheel": older,
        "second claim": claim,
    }


def filled(study, cells=None):
    """The study with its tables from these runs."""
    for name, text in tables(cells).items():
        head, end = f"<!-- {name} -->\n", f"\n<!-- end of {name} -->"
        require(study.count(head) == study.count(end) == 1, f"place of {name}")
        before, rest = study.split(head)
        require(end in rest, f"place of {name}")
        study = before + head + text + end + rest.split(end)[1]
    return study


def limits(cells, wanted):
    """A line for each of these comparisons and baselines, and those that miss their limit."""
    kind = "primary" if wanted is PRIMARY else "second"
    lines, missed = [], []
    for name, limit in wanted.items():
        for base in ("main", "stock"):
            rows = cells[name, base]
            low = min(r["bootstrap_95"][0] for r in rows)
            gain = span(rows, "median_speedup")
            lines.append(
                f"{kind} {name} against {base}: {gain[0]:.2f}-{gain[1]:.2f}, "
                f"lowest 95% bound {low:.2f}, limit {limit}"
            )
            if not low > limit:
                missed.append((name, base))
    return lines, missed


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--show", action="store_true", help="print every comparison")
    p.add_argument(
        "--fill", action="store_true", help="write the tables into the study"
    )
    a = p.parse_args()
    found = list(sessions())
    artifacts, controls, cells = read(found, REVISION)
    root = ROOT.parents[1]
    committed(root, artifacts)
    lost = defaultdict(list)
    for (name, base), rows in cells.items():
        old, new, gain = (span(rows, f) for f in FIELDS)
        mark = "" if base == "build" else verdict(cells, name, base, controls)
        if mark:
            lost[mark].append((name, base))
        if a.show or mark:
            print(
                f"{name:36} {base:5} {old[0]:10.3f}-{old[1]:<10.3f}"
                f"{new[0]:10.3f}-{new[1]:<10.3f}{gain[0]:7.2f}-{gain[1]:<7.2f} {mark}"
            )
    print(
        f"ndimage zoom at {REVISION}: {sum(map(len, cells.values()))} runs of 30 paired "
        f"blocks, {len(cells)} comparisons, {len(lost['accident'])} accidents, "
        f"{len(lost['control'])} losses in controls, {len(lost['build'])} that come with "
        f"the build, {len(lost['BLOCKS'])} blocking, "
        f"{sum(n for _, _, n in found)} parts repeated"
    )
    print(f"controls: {', '.join(controls)}")
    lines, missed = limits(cells, PRIMARY)
    print("\n".join(lines + limits(cells, SECOND)[0]))
    require(not lost["BLOCKS"], f"blocking losses {lost['BLOCKS']}")
    require(not missed, f"primary comparisons below their limit {missed}")
    study = (root / STUDY).read_text()
    if a.fill:
        (root / STUDY).write_text(filled(study, cells))
    else:
        require(filled(study, cells) == study, "the study has other tables, use --fill")


if __name__ == "__main__":
    main()
