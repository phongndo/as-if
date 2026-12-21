"""Compare repeated sessions with the archived ones, cell by cell.

See retime-plan.md. A cell is one seed and link order. A comparison has six
cells. `--save DIR` archives the local sessions first, `--show` prints all.
"""

import argparse
import json
from pathlib import Path

from record import encode, load, require, validate

HERE = Path(__file__).parent
ROOT = HERE / "evidence"
ROOTS = ("dynamic", "literal", "invariant", "near", "size", "stream")
BFONE = (
    *("hot", "v3", "legal", "mixed", "tiny", "spread"),
    *("ties", "none", "branch", "size", "stream"),
)
STUDIES = {
    "root": [f"root-{s}" for s in ROOTS],
    "staged": ["staged-late"],
    "bfone": [f"bfone-{s}" for s in BFONE],
}


def comparisons(m):
    """Map each comparison to its six cells, dropping the link order and seed."""
    found = {}
    for name, stats in m["runs"].items():
        label = next(
            p for p in sorted(LABELS, key=len, reverse=True) if name.startswith(p + "-")
        )
        key = name[len(label) + 1 :].rsplit("-s", 1)[0]
        found.setdefault(key, {})[label, stats["seed"]] = stats
    require(all(len(c) == 6 for c in found.values()), "expected six cells")
    return found


# Prefixes of the two link orders in the three drivers.
LABELS = ("bench-root", "bench-root-alt", "bench-late", "bench-late-alt", "main", "alt")


def span(cells, field="median_speedup"):
    values = [c[field] for c in cells.values()]
    return min(values), max(values)


def side(low, high):
    return "faster" if low > 1 else "slower" if high < 1 else "mixed"


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument(
        "--save", type=Path, metavar="DIR", help="folder with NAME directories"
    )
    p.add_argument("--show", action="store_true")
    args = p.parse_args()
    for study, names in STUDIES.items():
        total = apart = 0
        turned = []
        for name in names:
            target = ROOT / f"retime-{name}.tar.gz"
            if args.save:
                files = load(args.save / name)
                validate(files)
                target.write_bytes(encode(files))
            old = json.loads(load(ROOT / f"{name}.tar.gz")["manifest.json"])
            new = validate(load(target))
            require(
                all(
                    old["hardware"][k] == new["hardware"][k]
                    for k in ("model name", "microcode")
                )
                and old["clang"] == new["clang"],
                "another CPU, microcode or compiler",
            )
            before, after = comparisons(old), comparisons(new)
            require(list(before) == list(after), f"{name}: comparisons differ")
            for key, cells in before.items():
                again = after[key]
                require(
                    all(
                        cells[c][k] == again[c][k]
                        for c in cells
                        for k in ("input_sha256", "output_sha256", "units")
                    ),
                    f"{key}: another workload",
                )
                (a, b), (c, d) = span(cells), span(again)
                moved = b < c or d < a
                total += 1
                apart += moved
                note = "apart" if moved else ""
                if side(a, b) != side(c, d):
                    note += f" {side(a, b)}, now {side(c, d)}"
                    turned.append(key)
                if args.show or note:
                    times = [
                        "{:.4f}-{:.4f}".format(*span(again, f"{arm}_ns_per_unit"))
                        for arm in ("baseline", "candidate")
                    ]
                    print(
                        f"{key} | {a:.3f}-{b:.3f} | {c:.3f}-{d:.3f} | "
                        f"{times[0]} | {times[1]} | {note.strip()}"
                    )
        print(
            f"{study}: {total} comparisons, {apart} with disjoint ranges of medians, "
            f"{len(turned)} on another side of one"
        )


if __name__ == "__main__":
    main()
