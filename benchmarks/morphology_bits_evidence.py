"""Replay the sessions of morphology-bits-plan.md and its decisions. See docs/morphology-bits.md."""

import argparse
import json
import re
from collections import defaultdict
from pathlib import Path
from statistics import median

from morphology_bits_cells import (
    CONTROLS,
    OTHERS,
    PARTS,
    PLACES,
    SEEDS,
    inputs,
    plan,
    title,
)
from ndimage_lines_evidence import judge, span
from parts import load_parts
from record import require
from trial import digest

ROOT = Path(__file__).with_name("evidence")
CPUS = (11, 14)
REVISION = "05e0b2851e3446e869baa5591ee4d79e07c0fed5"
# The files that are timed: the two of SciPy's wheel as `stock`, and those that morphology.sh makes.
# With another build in every part the parts would still agree with each other.
TIMED = {
    "build/morphology/morphology-stock.py": "5361c28977347a3bc4ba1240aea0b341a72a803498a5600506c9964a61eeb9ad",
    "build/morphology/morphology-again.py": "74b9bdc88c549da903a71c82c8619f1303ebf13952debde71b3638ac60c86ba4",
    "build/morphology/morphology-pass.py": "9650c21eb5aa73bcc701f6b498425bb033efd4795eccd1ce180ef89a7e630ae7",
    "build/morphology/nd_image-stock.so": "adb8dd67507f4bc775f1ff66b3c2107673967620e36ceb6405612b188b6873ad",
    "build/morphology/nd_image-again.so": "b3e0851c3c20c11704a95f6c9818441d40e76f414578b515712dedd241c9839c",
    "build/morphology/nd_image-pass.so": "944ba201cf7f6483f3028e04a981e27017b15d282799121053f1acc02f74dd4f",
    "build/morphology/nd_image-pass-alt.so": "2c6093cfbc2eec66469b2f6c073a2107744354a191975a01f55f036ffc27a669",
}
BUILD = "stock", "again"  # SciPy's main branch with documented.patch, against the wheel
LAYOUTS = 2 * len(SEEDS)
PLANNED = {title(cell) for cell, _ in plan()}
INPUTS = {title(cell): inputs(cell) for cell, _ in plan()}
# The primary comparisons and the gain that each must exceed. The plan has the reasons.
PRIMARY = {
    "dilation-full-64x64-noise": 3.0,
    "erosion-64x64-blobs": 3.0,
    "erosion-512x512-blobs": 8.0,
    "erosion-disk5-512x512-blobs": 20.0,
    "fill-holes-512x512-blobs": 10.0,
    "fill-holes-128x128x128-blobs": 6.0,
}
FIELDS = "baseline_ns_per_unit", "candidate_ns_per_unit", "median_speedup"
STUDY = Path("docs/morphology-bits.md")
# Written by tests/morphology_bits.py --memory and --count with --save, and no part of the sessions
MEMORY = ROOT / "morphology-bits-memory.json"
COUNTS = ROOT / "morphology-bits-counts.json"
PEAKS = {  # the calls of the record with their words in the study
    "erosion 4096 2": "One erosion, 4096 x 4096",
    "fill_holes 4096 2": "Filling holes, 4096 x 4096",
    "fill_holes 256 3": "Filling holes, 256 x 256 x 256",
    "erosion 512 2 101": "One erosion, 512 x 512, structure of 101 x 101",
    "erosion 7 4 7": "One erosion, 7 x 7 x 7 x 7, structure of the same size",
}
COUNTED = {
    "erosion-cross-1x1-noise": "1 x 1, erosion, cross given",
    "erosion-cross-into-1x1-noise": "1 x 1, erosion, cross and output given",
    "fill-holes-1x1-noise": "1 x 1, filling holes",
    "fill-holes-64x64-true": "64 x 64, filling holes, all true",
    "fill-holes-512x512-blobs": "512 x 512, filling holes",
    "fill-holes-512x512-path": "512 x 512, filling holes, one path along the rows",
    "propagation-512x512-blobs": "512 x 512, propagation",
    "masked-200-512x512-path": "512 x 512, 200 dilations with a mask",
    "dilation-512x512-noise": "512 x 512, dilation",
    "erosion-last-axis-4x4x4x4x4-false": "4 x 4 x 4 x 4 x 4, erosion along the last axis",
    "erosion-last-axis-2-2x2x2x2x2x2x2x2x2x2-false": "Ten axes of 2, 2 erosions along the last axis",
    "erosion-tall-512x512-stripes": "512 x 512, steep stripes, 21 x 1, until nothing changes",
}
MEASURED = "stock", "main", "again", "pass"
CALLS = {
    "Erosion": "erosion",
    "Erosion, cross given": "erosion-cross",
    "Erosion, full 3 x 3 given": "erosion-full",
    "Erosion, disk of radius 5 given": "erosion-disk5",
    "Filling holes": "fill-holes",
}
# The rows of the tables in the study, with the end of their comparisons
IMAGES = {
    "1 x 1, noise": "1x1-noise",
    "8 x 8, noise": "8x8-noise",
    "16 x 16, noise": "16x16-noise",
    "32 x 32, noise": "32x32-noise",
    "64 x 64, blobs": "64x64-blobs",
    "512 x 512, noise": "512x512-noise",
    "512 x 512, blobs": "512x512-blobs",
    "2048 x 2048, blobs": "2048x2048-blobs",
    "128 x 128 x 128, blobs": "128x128x128-blobs",
}
# One case of each kind in which little is gained, chosen before the sessions
LEAST = {
    "8 x 8, erosion, cross given by the caller": "erosion-cross-8x8-noise",
    "1 x 1, erosion, cross and output given": "erosion-cross-into-1x1-noise",
    "1 x 1, erosion, cross given by the caller": "erosion-cross-1x1-noise",
    "512 x 512, erosion, `x.T` in place of `x`": "erosion-512x512-blobs-transposed",
    "100,000 x 2, erosion": "erosion-100000x2-noise",
    "512 x 512, 5 erosions, blobs": "erosion-5-512x512-blobs",
    "512 x 512, filling holes, one path across the rows": "fill-holes-512x512-path-across",
    "512 x 512, steep stripes, structure of 21 x 1, 3 erosions": "erosion-tall-3-512x512-stripes",
    "The same, 10 erosions": "erosion-tall-10-512x512-stripes",
    "The same, until nothing changes": "erosion-tall-512x512-stripes",
    "4 x 4 x 4 x 4 x 4, erosion along the last axis": "erosion-last-axis-4x4x4x4x4-false",
    "Ten axes of 2, erosion along the last axis": "erosion-last-axis-2x2x2x2x2x2x2x2x2x2-false",
    "The same, 2 erosions": "erosion-last-axis-2-2x2x2x2x2x2x2x2x2x2-false",
    "Twelve axes of 2, until nothing changes": "erosion-last-axis-until-2x2x2x2x2x2x2x2x2x2x2x2-false",
    "Seven axes of 3, until nothing changes": "erosion-last-axis-until-3x3x3x3x3x3x3-false",
    "8 x 4 x 4 x 4 x 4, erosion along the last axis": "erosion-last-axis-8x4x4x4x4-false",
    "9 x 9 x 9 x 9, erosion along the last axis": "erosion-last-axis-9x9x9x9-false",
    "8 x 8 x 7, all false, erosion": "erosion-8x8x7-false",
    "The same with a structure of 1 x 1 x 3": "erosion-1x1x3-8x8x7-false",
    "9 x 9 x 9, all false, erosion": "erosion-9x9x9-false",
    "The same with a structure of 3 x 1 x 1": "erosion-3x1x1-9x9x9-false",
    "2048 x 2048, erosion, all memory new": "erosion-new-memory-2048x2048-blobs",
    "Distance between two surfaces in 64 x 64 x 64": "surface-64x64x64-blobs",
}
LIBRARIES = {
    "opencv": "OpenCV 5.1.0",
    "skimage": "scikit-image 0.26.0",
    "fillvoids": "fill_voids 2.1.2",
}
# The names of these libraries in the record, and the wheel that the study is about
RECORDED = {"opencv": "opencv", "skimage": "scikit-image", "fillvoids": "fill-voids"}
WHEEL = "1.18.1"
LOWEST = 8  # so many comparisons with the lowest gains are in the study
# Losses that the plan names before the sessions, with the least gain that each may have
EXPECTED = {
    "erosion-tall-512x512-stripes": 0.70,
    "erosion-cross-into-1x1-noise": 0.90,
    "erosion-last-axis-2-2x2x2x2x2x2x2x2x2x2-false": 0.50,
    "erosion-last-axis-until-2x2x2x2x2x2x2x2x2x2x2x2-false": 0.25,
    "erosion-last-axis-until-3x3x3x3x3x3x3-false": 0.45,
    "erosion-last-axis-8x4x4x4x4-false": 0.70,
    "erosion-last-axis-9x9x9x9-false": 0.75,
    "erosion-1x1x3-8x8x7-false": 0.80,
    "erosion-3x1x1-9x9x9-false": 0.80,
}
# Why a loss does not block
EXCUSES = {
    "expected": "The plan names it, with a lower limit of its own",
    "accident": "Fewer than two of the six runs of a session",
    "control": "The patch leaves its code alone, and `pass-alt` only moves it",
}
WORDS = {
    "erosion": "erosion",
    "erosion-cross": "erosion, cross given",
    "erosion-disk5": "erosion, disk of radius 5",
    "erosion-5": "5 erosions",
    "fill-holes": "filling holes",
}


def schedule(todo):
    """The comparisons of a part, in the driver's order."""
    for seed in SEEDS:
        for cell, pairs in todo:
            for base, new in pairs:
                key = f"ndimage-{title(cell)}-{base}-vs-{new}-s{seed}"
                yield key, title(cell), (base, new), seed


def sessions():
    """The parts of both sessions, and how many were excluded for their host."""
    for cpu in CPUS:
        parts, excluded = load_parts(ROOT / f"morphology-bits-{cpu}.tar.gz")
        for part in range(len(parts)):
            # parts.py counts the tries of a part from 0 on. A hole means that one was taken away.
            tries = sorted(r["try"] for r in excluded if r["part"] == part)
            whole = tries == [*range(len(tries))]
            require(whole, f"CPU {cpu}, part {part}: an excluded try is missing")
        yield cpu, parts, len(excluded)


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
    ended = ""
    for number, (cpu, parts, _) in enumerate(found):
        require(len(parts) == PARTS, "parts")
        # UTC as text in the form of record.py, so the order of the letters is that of the times
        require(
            ended <= min(m["utc_start"] for m in parts),
            "a part began before the session before it had ended",
        )
        ended = max(m["utc_end"] for m in parts)
        first, controls, libraries = parts[0], set(), {}
        require(first["packages"].get("scipy") == WHEEL, "another SciPy")
        for lib, name in RECORDED.items():
            timed = f" {first['packages'].get(name)}"
            require(LIBRARIES[lib].endswith(timed), f"another version of {name}")
        for path, sha in TIMED.items():
            same = first["artifacts"].get(path) == sha
            require(same, f"{path} is not the file of this study")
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
                left = s["left_out"]  # only where another library gives another result
                require(not left or pair[0] in OTHERS, f"{key}: left out")
                same = outputs.setdefault((name, seed, *left), words)
                require(same == words, f"{key}: outputs")
                # The first element of a mirrored image is its last one in memory, and 512 x 512
                # elements are a multiple of 4,096. So it lies one byte before the usual place.
                at = PLACES[seed] - name.endswith("mirrored")
                require(s["place"] == at, f"{key}: place of the image")
                every = s["inputs"] + len(left)
                require(every == INPUTS[name], f"{key}: number of inputs")
                run = s | {"of": (number, seed, pair[1])}
                cells[name, "build" if pair == BUILD else pair[0]].append(run)
            controls |= controls_of(m, plan(i))
            for path, entry in m["libraries"].items():
                arm = re.fullmatch(r".*/(nd_image-[a-z-]+)-s(?:11|29|47)\.so", path)
                if arm is None:
                    raise ValueError(f"unexpected module {path}")
                built = m["artifacts"].get(f"build/morphology/{arm[1]}.so")
                require(entry["sha256"] == built, f"{path} is not that of the build")
                require(libraries.setdefault(path, entry) == entry, f"{path} changed")
        require(len(libraries) == 4 * len(SEEDS), "one copy of each module per seed")
        listed = digest("".join(f"{n}\n" for n in first["unchanged"]).encode())
        require(
            first["artifacts"]["build/morphology/unchanged"] == listed,
            "the functions that did not change are not those of the build",
        )
        seen.append((first["artifacts"], first["packages"], libraries, controls))
    require(all(s == seen[0] for s in seen), "the sessions differ in build")
    for (name, base), rows in cells.items():
        count = LAYOUTS if base in ("stock", "again") else len(SEEDS)
        require(len(rows) == count * len(found), f"{name}: runs per comparison")
    # The pairs of a long comparison may be spread over parts in any way. So the order here is that
    # of the session, the seed and the place in memory, and not that of the parts.
    runs = {key: sorted(rows, key=lambda s: s["of"]) for key, rows in cells.items()}
    return seen[0][0], sorted(seen[0][3]), runs


def committed(root, artifacts):
    """Require that the committed sources made what was timed."""
    for name, sha in artifacts.items():
        if name.startswith("benchmarks/"):
            now = digest((root / name).read_bytes())
            require(sha == now, f"{name} is not what was timed")


def faster(cells, name):
    """The runs of a comparison, each against the faster baseline.

    That is `again` or the wheel, with the same seed, place in memory and session.
    """
    both = [*zip(cells[name, "again"], cells[name, "stock"], strict=True)]
    require(all(a["of"] == b["of"] for a, b in both), f"{name}: runs of other pairs")
    return [min(pair, key=lambda r: r[FIELDS[2]]) for pair in both]


def losses(cells, controls):
    """Every comparison with a run below 0.95: the baseline, the runs and what the plan says."""
    names = dict.fromkeys(name for name, _ in cells)
    for name in names:
        if name in controls:
            # Only `again` has the same code as the patch. The wheel is another build.
            again, wheel = cells[name, "again"], cells[name, "stock"]
            found = ("again", again, judge(again, True)), ("stock", wheel, judge(wheel))
        else:
            rows = faster(cells, name)
            mark = judge(rows)
            if mark and name in EXPECTED:
                least = 0.95 / EXPECTED[name]
                rest = judge([{FIELDS[2]: least * r[FIELDS[2]]} for r in rows])
                mark = "BLOCKS" if rest == "BLOCKS" else "expected"
            found = (("the faster one", rows, mark),)
        for base, rows, mark in found:
            if mark:
                yield name, base, rows, mark


def slower(cells):
    """The comparisons where `again` is slower than the wheel by the rule for losses, with their medians.

    That is at least two of the three runs of a session below 0.95.
    """
    found = {}
    for (name, base), rows in cells.items():
        gains = [r["median_speedup"] for r in rows]
        some = [gains[i : i + len(SEEDS)] for i in range(0, len(gains), len(SEEDS))]
        if base == "build" and any(sum(x < 0.95 for x in part) >= 2 for part in some):
            found[name] = median(gains)
    return found


def checked(record, calls, runs):
    """The medians of a record for memory or instructions, by call and build.

    It must be about the present patches, and have these calls and builds.
    """
    here = Path(__file__).parent
    stamp = dict(reversed(line.split()) for line in record["stamp"])
    for name in ("documented.patch", "bits.patch", "main.sha256"):
        path = f"scipy_ndimage/{name}"
        require(
            stamp.get(f"benchmarks/{path}") == digest((here / path).read_bytes()),
            f"the record is not about this {name}",
        )
    require(record["packages"]["scipy"] == WHEEL, "a record of another SciPy")
    found = {}
    for row in record["calls"]:
        by = row["found"]
        require(
            tuple(by) == MEASURED and all(len(x) == runs for x in by.values()),
            f"other builds or runs in the record: {row['call']}",
        )
        found[row["call"]] = {arm: median(x) for arm, x in by.items()}
    require([*found] == [*calls], "other calls in the record")
    return found


def table(head, rows):
    yield f"| {' | '.join(head)} |"
    yield f"|---|{'---:|' * (len(head) - 1)}"
    for row in rows:
        yield f"| {' | '.join(row)} |"


def recorded(path, calls, runs):
    return checked(json.loads(path.read_text()), calls, runs)


def tables(cells=None, controls=()):
    """The tables of the study by name, each result as the range of its runs.

    A gain is that against the faster baseline, the wheel or `again`.

    Without runs every result is an ellipsis, as in the study before the sessions. Only
    the table for memory has its own record.
    """

    def gain(name):
        if name not in PLANNED:
            return "–"
        if cells is None:
            return "…"
        low, high = span(faster(cells, name), FIELDS[2])
        return f"{low:.2f} to {high:.2f}" if low < 10 else f"{low:.0f} to {high:.0f}"

    def time(name, base, field):
        if cells is None:
            return "…"
        low, high = span(cells[name, base], field)
        return f"{low:.3f} to {high:.3f}"

    def baselines():
        """How much slower than the wheel the code below bits.patch is."""
        count, low, where = "…", "…", "…"
        if cells is not None:
            found = slower(cells)
            count = len(found)
            if not found:
                yield f"`again` is not slower than the wheel in any of the {len(PLANNED)} comparisons."
                return
            where, low = min(found.items(), key=lambda x: x[1])
            where, low = f"`{where}`", f"{low:.2f}"
        yield (
            f"`again` is slower than the wheel in {count} of the {len(PLANNED)} comparisons. "
            f"The lowest median is {low} times the speed of the wheel ({where})."
        )

    def kept():
        """What the default structure costs, which has nothing to do with bits."""
        own, given, turned, holes = (
            gain(name)
            for name in (
                "erosion-16x16-noise",
                "erosion-cross-16x16-noise",
                "dilation-cross-16x16-noise",
                "fill-holes-1x1-noise",
            )
        )
        yield (
            f"At 16 x 16 an erosion with the default structure is {own} times faster, and the same erosion "
            f"with this structure given by the caller {given} times. A dilation with it is {turned} times "
            f"faster. Filling holes at 1 x 1, where there is nothing to pack, is {holes} times faster."
        )

    def repeated():
        """The same call with many images in turn and with a single one."""
        many, one = (gain(f"dilation-full{x}-64x64-noise") for x in ("", "-one"))
        yield (
            f"**A loop that times one small image shows less.** For a dilation with a full 3 x 3 on noise of 64 x 64 "
            f"the patch is {many} times faster if 256 images take turns, as when a program filters one image after "
            f"another. If the same image is repeated it is {one} times faster, because the processor then knows "
            f"the branches of the old code by heart. That is the number for a single image in a loop."
        )

    def lowest():
        names = sorted(PLANNED - {title(cell) for cell in CONTROLS})
        if cells is None:
            return table(("Comparison", "Times faster"), [("…", "…")] * LOWEST)
        names = sorted(names, key=lambda name: span(faster(cells, name), FIELDS[2]))
        return table(
            ("Comparison", "Times faster"),
            ((f"`{name}`", gain(name)) for name in names[:LOWEST]),
        )

    def lost():
        head = "Comparison", "Against", "Times faster", "Why it does not block"
        if cells is None:
            return table(head, [("…",) * 4])
        found = [
            (
                f"`{name}`",
                base,
                "{:.2f} to {:.2f}".format(*span(rows, FIELDS[2])),
                EXCUSES.get(mark, mark),
            )
            for name, base, rows, mark in losses(cells, controls)
        ]
        return table(head, found) if found else ["No run was below 0.95."]

    def primary():
        """Whether the primary comparisons keep their limits. The others do not hide a miss."""
        count = len(PRIMARY)
        if cells is None:
            yield f"The plan names {count} primary comparisons with a limit for each: …"
            return
        missed = primaries(cells)[1]
        for name in missed:
            yield (
                f"**`{name}` missed the limit of {PRIMARY[name]:g}** that the plan set for it. "
                f"Its runs were {gain(name)} times faster, and nothing more is claimed for it."
            )
        rest = count - len(missed)
        if rest:
            yield (
                f"In {rest} of the {count} primary comparisons of the plan the 95% interval of every run "
                f"lies above the limit that was set before."
            )

    others = [(c, lib) for c, some in plan() for lib, _ in some if lib in OTHERS]
    found = {
        "images": table(
            ("Image", *CALLS),
            (
                (words, *(gain(f"{call}-{end}") for call in CALLS.values()))
                for words, end in IMAGES.items()
            ),
        ),
        "baselines": baselines(),
        "kept": kept(),
        "primary": primary(),
        "repeated": repeated(),
        "lowest": lowest(),
        "losses": lost(),
        "memory": table(
            (
                "Call",
                "Today, the wheel",
                "With the small patch alone",
                "With both patches",
            ),
            (
                (PEAKS[call], *(f"{x[arm]:,.2f}" for arm in ("stock", "again", "pass")))
                for call, x in recorded(MEMORY, PEAKS, 3).items()
            ),
        ),
        "costs": table(
            ("Call", "The wheel", "With the small patch alone", "With both patches"),
            (
                (
                    COUNTED[call],
                    *(
                        f"{x[arm] / x['main']:.2f}"
                        for arm in ("stock", "again", "pass")
                    ),
                )
                for call, x in recorded(COUNTS, COUNTED, 1).items()
            ),
        ),
        "least": table(
            ("Image and call", "Times faster"),
            ((words, gain(name)) for words, name in LEAST.items()),
        ),
        "elsewhere": table(
            ("Image and call", "Library", "Its time", "This patch"),
            (
                (
                    f"{' x '.join(map(str, cell[1]))}, {WORDS[cell[0]]}",
                    LIBRARIES[lib],
                    time(title(cell), lib, FIELDS[0]),
                    time(title(cell), lib, FIELDS[1]),
                )
                for cell, lib in others
            ),
        ),
    }
    return {name: "\n".join(text) for name, text in found.items()}


def filled(study, cells=None, controls=()):
    """The study with its tables from these runs."""
    for name, text in tables(cells, controls).items():
        head, end = f"<!-- {name} -->\n", f"\n<!-- end of {name} -->"
        require(study.count(head) == study.count(end) == 1, f"place of {name}")
        before, rest = study.split(head)
        require(end in rest, f"place of {name}")
        study = before + head + text + end + rest.split(end)[1]
    return study


def primaries(cells):
    """A line for each primary comparison, and those with a bound against one baseline below their limit."""
    lines, missed = [], []
    for name, limit in PRIMARY.items():
        both = cells[name, "again"] + cells[name, "stock"]
        low = min(r["bootstrap_95"][0] for r in both)
        gain = span(faster(cells, name), FIELDS[2])
        lines.append(
            f"primary {name} against the faster baseline: {gain[0]:.2f}-{gain[1]:.2f}, "
            f"lowest 95% bound {low:.2f}, limit {limit}"
        )
        if not low > limit:
            missed.append(name)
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
    for (name, base), rows in cells.items() if a.show else ():
        old, new, gain = (span(rows, f) for f in FIELDS)
        pair = "stock against again" if base == "build" else f"{base} against pass"
        print(
            f"{name:40} {pair:24} {old[0]:10.3f}-{old[1]:<10.3f}"
            f"{new[0]:10.3f}-{new[1]:<10.3f}{gain[0]:7.2f}-{gain[1]:<7.2f}"
        )
    for name, base, rows, mark in losses(cells, controls):
        lost[mark].append((name, base))
        low, high = span(rows, FIELDS[2])
        print(f"{name:40} below 0.95 against {base}: {low:.2f}-{high:.2f} {mark}")
    print(
        f"morphology bits at {REVISION}: {sum(map(len, cells.values()))} runs of 30 paired "
        f"blocks, {len(cells)} comparisons, {len(lost['accident'])} accidents, "
        f"{len(lost['control'])} losses in controls, "
        f"{len(lost['expected'])} expected, {len(lost['BLOCKS'])} blocking, "
        f"{sum(n for _, _, n in found)} parts repeated"
    )
    print(f"controls: {', '.join(controls)}")
    behind = slower(cells)
    print(
        f"again slower than stock in {len(behind)} of {len(PLANNED)} comparisons (two of three runs of a "
        f"session below 0.95), lowest median {min(behind.values(), default=1):.3f}"
    )
    lines, missed = primaries(cells)
    print("\n".join(lines))
    require(not lost["BLOCKS"], f"blocking losses {lost['BLOCKS']}")
    if missed:  # The study says so in its own words. Each is judged alone.
        print(f"primary comparisons that missed their limit: {', '.join(missed)}")
    study = (root / STUDY).read_text()
    if a.fill:
        (root / STUDY).write_text(filled(study, cells, controls))
    else:
        # The tables have every loss, so a loss that is not in the study is refused here too
        require(
            filled(study, cells, controls) == study,
            "the study has other tables, use --fill",
        )


if __name__ == "__main__":
    main()
