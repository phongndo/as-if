"""Replay the sessions of morphology-bits-plan.md and its decisions. See docs/morphology-bits.md."""

import argparse
import re
from collections import defaultdict
from pathlib import Path

from morphology_bits_cells import (
    CONTROLS,
    OTHERS,
    PARTS,
    PLACES,
    SEEDS,
    plan,
    title,
)
from ndimage_lines_evidence import judge, span
from parts import load_parts
from record import require
from trial import digest

ROOT = Path(__file__).with_name("evidence")
CPUS = (11, 14)
REVISION = "pending"
BUILD = "stock", "again"  # SciPy's main branch with the small patch, against the wheel
LAYOUTS = 2 * len(SEEDS)
PLANNED = {title(cell) for cell, _ in plan()}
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
CALLS = {
    "Erosion": "erosion",
    "Erosion, full 3 x 3": "erosion-full",
    "Erosion, disk of radius 5": "erosion-disk5",
    "Filling holes": "fill-holes",
}
# The rows of the tables in the study, with the end of their comparisons
IMAGES = {
    "16 x 16, noise": "16x16-noise",
    "64 x 64, blobs": "64x64-blobs",
    "512 x 512, noise": "512x512-noise",
    "512 x 512, blobs": "512x512-blobs",
    "2048 x 2048, blobs": "2048x2048-blobs",
    "128 x 128 x 128, blobs": "128x128x128-blobs",
}
LEAST = {
    "8 x 8, erosion, cross given by the caller": "erosion-cross-8x8-noise",
    "1 x 1, erosion, cross given by the caller": "erosion-cross-1x1-noise",
    "512 x 512, erosion, `x.T` in place of `x`": "erosion-512x512-blobs-transposed",
    "100,000 x 2, erosion": "erosion-100000x2-noise",
    "512 x 512, 5 erosions, blobs": "erosion-5-512x512-blobs",
    "512 x 512, filling holes, one path across the rows": "fill-holes-512x512-path-across",
    "2048 x 2048, erosion, all memory new": "erosion-new-memory-2048x2048-blobs",
    "Distance between two surfaces in 64 x 64 x 64": "surface-64x64x64-blobs",
}
LIBRARIES = {
    "opencv": "OpenCV 5.1.0",
    "skimage": "scikit-image 0.26.0",
    "fillvoids": "fill_voids 2.1.2",
}
WORDS = {
    "erosion": "erosion",
    "erosion-cross": "erosion",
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
    for cpu, parts, _ in found:
        require(len(parts) == PARTS, "parts")
        first, controls, libraries = parts[0], set(), {}
        for i, m in enumerate(parts):
            require(m["cpu"] == cpu and m["exploratory"] is False, "wrong session")
            require(m["revision"].startswith(revision), "wrong revision")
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
                if not name.endswith("mirrored"):  # its first element is the last one
                    require(s["place"] == PLACES[seed], f"{key}: place of the image")
                cells[name, "build" if pair == BUILD else pair[0]].append((pair, s))
            controls |= controls_of(m, plan(i))
            for path, entry in m["libraries"].items():
                arm = re.fullmatch(r".*/(nd_image-[a-z-]+)-s(?:11|29|47)\.so", path)
                require(arm is not None, f"unexpected module {path}")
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
    runs = {key: [s for _, s in rows] for key, rows in cells.items()}
    return seen[0][0], sorted(seen[0][3]), runs


def committed(root, artifacts):
    """Require that the committed sources made what was timed."""
    for name, sha in artifacts.items():
        if name.startswith("benchmarks/"):
            now = digest((root / name).read_bytes())
            require(sha == now, f"{name} is not what was timed")


def table(head, rows):
    yield f"| {' | '.join(head)} |"
    yield f"|---|{'---:|' * (len(head) - 1)}"
    for row in rows:
        yield f"| {' | '.join(row)} |"


def tables(cells=None):
    """The tables of the study by name, each result as the range of its runs.

    Without runs every result is an ellipsis, as in the study before the sessions.
    """

    def gain(name):
        if name not in PLANNED:
            return "–"
        if cells is None:
            return "…"
        low, high = span(cells[name, "again"] + cells[name, "stock"], FIELDS[2])
        return f"{low:.2f} to {high:.2f}" if low < 10 else f"{low:.0f} to {high:.0f}"

    def time(name, base, field):
        if cells is None:
            return "…"
        low, high = span(cells[name, base], field)
        return f"{low:.3f} to {high:.3f}"

    others = [(c, lib) for c, some in plan() for lib, _ in some if lib in OTHERS]
    found = {
        "images": table(
            ("Image", *CALLS),
            (
                (words, *(gain(f"{call}-{end}") for call in CALLS.values()))
                for words, end in IMAGES.items()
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


def filled(study, cells=None):
    """The study with its tables from these runs."""
    for name, text in tables(cells).items():
        head, end = f"<!-- {name} -->\n", f"\n<!-- end of {name} -->"
        require(study.count(head) == study.count(end) == 1, f"place of {name}")
        before, rest = study.split(head)
        require(end in rest, f"place of {name}")
        study = before + head + text + end + rest.split(end)[1]
    return study


def primaries(cells):
    """A line for each primary comparison and baseline, and those that miss their limit."""
    lines, missed = [], []
    for name, limit in PRIMARY.items():
        for base in ("again", "stock"):
            rows = cells[name, base]
            low = min(r["bootstrap_95"][0] for r in rows)
            gain = span(rows, "median_speedup")
            lines.append(
                f"primary {name} against {base}: {gain[0]:.2f}-{gain[1]:.2f}, "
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
        decides = base in ("again", "stock")
        mark = judge(rows, name in controls) if decides else ""
        if mark:
            lost[mark].append((name, base))
        if a.show or mark:
            print(
                f"{name:40} {base:9} {old[0]:10.3f}-{old[1]:<10.3f}"
                f"{new[0]:10.3f}-{new[1]:<10.3f}{gain[0]:7.2f}-{gain[1]:<7.2f} {mark}"
            )
    print(
        f"morphology bits at {REVISION}: {sum(map(len, cells.values()))} runs of 30 paired "
        f"blocks, {len(cells)} comparisons, {len(lost['accident'])} accidents, "
        f"{len(lost['control'])} losses in controls, {len(lost['BLOCKS'])} blocking, "
        f"{sum(n for _, _, n in found)} parts repeated"
    )
    print(f"controls: {', '.join(controls)}")
    lines, missed = primaries(cells)
    print("\n".join(lines))
    require(not lost["BLOCKS"], f"blocking losses {lost['BLOCKS']}")
    require(not missed, f"primary comparisons below their limit {missed}")
    study = (root / STUDY).read_text()
    if a.fill:
        (root / STUDY).write_text(filled(study, cells))
    else:
        require(filled(study, cells) == study, "the study has other tables, use --fill")


if __name__ == "__main__":
    main()
