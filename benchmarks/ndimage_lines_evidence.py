"""Replay the sessions of ndimage-lines-plan.md and its decisions. See docs/ndimage-lines.md."""

import argparse
import re
from collections import defaultdict
from pathlib import Path
from statistics import median

from ndimage_lines_cells import CONTROLS, PARTS, SEEDS, plan, title
from parts import load_parts
from record import require
from trial import digest

ROOT = Path(__file__).with_name("evidence")
FILES = Path("benchmarks/scipy_ndimage")
CPUS = (11, 14)
REVISION = "3f94daafc65ae8cd5ccec72a5568ad403c8ae7bb"
BUILD = "stock", "again"  # the wheel's source, built here, against the wheel
LAYOUTS = 2 * len(SEEDS)
PLANNED = {title(cell) for cell, _ in plan()}
# The primary comparisons and the gain that each must exceed. The plan has the reasons.
PRIMARY = {
    "gaussian1-1080x1920-f4": 2.5,
    "spline3-1080x1920-f4": 3.0,
    "uniform5-1080x1920-f4": 1.8,
    "gaussian1-2000x2000-f4": 1.6,
    "spline3-2000x2000-f4": 2.2,
    "uniform5-2000x2000-f4": 1.2,
}
FIELDS = "baseline_ns_per_unit", "candidate_ns_per_unit", "median_speedup"
STUDY = Path("docs/ndimage-lines.md")
FILTERS = {
    "Gaussian, sigma 1": "gaussian1",
    "Gaussian, sigma 2": "gaussian2",
    "Spline, order 3": "spline3",
    "Uniform, size 5": "uniform5",
}
PACKAGES = {
    "numpy": "2.5.5",
    "scipy": "1.18.1",
    "scikit-image": "0.26.0",
    "compiler": "gcc (GCC) 14.4.0",
}
# scipy/ndimage/_nd_image of that wheel for x86-64 and Python 3.14
STOCK = "adb8dd67507f4bc775f1ff66b3c2107673967620e36ceb6405612b188b6873ad"
# The tables of the study: the first column, and the rows with the end of their comparisons
IMAGES = {
    "images": (
        "Typical images",
        {
            "1080 x 1920 `float32`": "1080x1920-f4",
            "1080 x 1920 `uint8`": "1080x1920-u1",
            "2000 x 2000 `float32`": "2000x2000-f4",
            "2000 x 2000 `float64`": "2000x2000-f8",
            "150 x 150 x 150 `float32`": "150x150x150-f4",
        },
    ),
    "conflicts": (
        "Bad case of the old code",
        {
            "2048 x 2048 `float32`": "2048x2048-f4",
            "160 x 160 x 160 `float32`": "160x160x160-f4",
        },
    ),
}
PROGRAMS = {
    "`canny` of scikit-image, sigma 1": "canny1-512x512-camera",
    "`canny`, sigma 2": "canny2-512x512-camera",
    "`gaussian` of scikit-image": "skimage-gaussian1-512x512-camera",
    "`structural_similarity` of scikit-image": "ssim-512x512-camera",
    "`zoom` by one half, 1080 x 1920": "zoom-half-1080x1920-f4",
    "`rotate` by 30 degrees, 1080 x 1920": "rotate30-1080x1920-f4",
    "`zoom` by two to 1080 x 1920": "zoom-double-1080x1920-f4",
}


def schedule(todo):
    """The comparisons of a part, in the driver's order."""
    for seed in SEEDS:
        for cell, pairs in todo:
            for base, new in pairs:
                key = f"ndimage-{title(cell)}-{base}-vs-{new}-s{seed}"
                yield key, title(cell), (base, new), seed


def judge(rows, control=False, build=()):
    """The verdict on a comparison, or nothing if no run lost.

    For a comparison with the wheel, build has the runs of its own source, built here, in
    the same cell. No patched function runs there.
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


def sessions():
    """The parts of both sessions, and how many were excluded for their host."""
    for cpu in CPUS:
        parts, excluded = load_parts(ROOT / f"ndimage-lines-{cpu}.tar.gz")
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
        first, controls, libraries, arms = parts[0], set(), {}, {}
        wheel = first["artifacts"].get("build/ndimage/nd_image-stock.so")
        require(wheel == STOCK, "the baseline is not the wheel's module")
        for name, version in PACKAGES.items():
            require(first["packages"].get(name) == version, f"another {name}")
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
                cells[name, "build" if pair == BUILD else pair[0]].append((pair, s))
            controls |= controls_of(m, plan(i))
            for path, entry in m["libraries"].items():
                arm = re.fullmatch(r".*/(nd_image-[a-z-]+)-s(?:11|29|47)\.so", path)
                if arm is None:
                    raise ValueError(f"unexpected module {path}")
                built = m["artifacts"].get(f"build/ndimage/{arm[1]}.so")
                require(entry["sha256"] == built, f"{path} is not that of the build")
                require(libraries.setdefault(path, entry) == entry, f"{path} changed")
                arms[arm[1]] = built
        require(len(libraries) == 4 * len(SEEDS), "one copy of each module per seed")
        require(len(set(arms.values())) == 4, "two modules are the same file")
        listed = digest("".join(f"{n}\n" for n in first["unchanged"]).encode())
        require(
            first["artifacts"]["build/ndimage/unchanged"] == listed,
            "the functions that did not change are not those of the build",
        )
        seen.append((first["artifacts"], first["packages"], libraries, controls))
    require(all(s == seen[0] for s in seen), "the sessions differ in build")
    for (name, base), rows in cells.items():
        count = len(SEEDS) if base == "build" else LAYOUTS
        require(len(rows) == count * len(found), f"{name}: runs per comparison")
    runs = {key: [s for _, s in rows] for key, rows in cells.items()}
    return seen[0][0], sorted(seen[0][3]), runs


def committed(root, artifacts):
    """Require that the committed sources made what was timed."""
    for name in (
        "build.sh",
        "lines.patch",
        "main.sha256",
        "requirements.txt",
        "shift.py",
        "unchanged.py",
    ):
        now = digest((root / FILES / name).read_bytes())
        require(artifacts[str(FILES / name)] == now, f"{name} is not what was timed")


def tables(cells=None):
    """The tables of the study by name: the range of all runs against both baselines.

    Without runs every result is an ellipsis, as in the study before the sessions.
    """

    def gain(name):
        if name not in PLANNED:
            return "–"
        if cells is None:
            return "…"
        low, high = span(cells[name, "again"] + cells[name, "stock"], FIELDS[2])
        return f"{low:.2f} to {high:.2f}"

    def lines(head, rows):
        yield f"| {' | '.join(head)} |"
        yield f"|---|{'---:|' * (len(head) - 1)}"
        for row in rows:
            yield f"| {' | '.join(row)} |"

    found = {
        name: lines(
            (first, *FILTERS),
            (
                (words, *(gain(f"{call}-{end}") for call in FILTERS.values()))
                for words, end in rows.items()
            ),
        )
        for name, (first, rows) in IMAGES.items()
    }
    rows = ((words, gain(name)) for words, name in PROGRAMS.items())
    found["programs"] = lines(("Program", "Times faster"), rows)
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
        mark = "" if base == "build" else verdict(cells, name, base, controls)
        if mark:
            lost[mark].append((name, base))
        if a.show or mark:
            print(
                f"{name:36} {base:5} {old[0]:10.3f}-{old[1]:<10.3f}"
                f"{new[0]:10.3f}-{new[1]:<10.3f}{gain[0]:7.2f}-{gain[1]:<7.2f} {mark}"
            )
    print(
        f"ndimage lines at {REVISION}: {sum(map(len, cells.values()))} runs of 30 paired "
        f"blocks, {len(cells)} comparisons, {len(lost['accident'])} accidents, "
        f"{len(lost['control'])} losses in controls, {len(lost['build'])} that come with "
        f"the build, {len(lost['BLOCKS'])} blocking, "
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
