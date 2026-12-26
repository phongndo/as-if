"""What the options of Nix's compilers change in the study of running sums, from the exploratory times in evidence/hardening.json.

Nix's compilers add hardening options and frame pointers to every build. The record holds the four builds of the study ("hard") and
the same four without these options ("bare"): one run of 37 calls, and eight of them again, once with the same files and once with
the other link order. No official session, one processor. The page docs/accumulate.md quotes sentences().
"""

import json
from pathlib import Path
from statistics import median

RECORD = Path(__file__).resolve().parent / "evidence/hardening.json"
SEEDS, ROUNDS = {"11", "29", "47"}, 15
PAIRS = (
    ("stock", "lanes"),
    ("register", "both"),
)  # old and new: main, and pull request 33591
ARMS = {
    f"{arm} {build}" for pair in PAIRS for arm in pair for build in ("hard", "bare")
}
LAYOUTS = ["", "", "-alt"]
# The timed calls that stand in a table of the page. The others are cells of its sessions too, or were added here.
TABLES = [
    "cumsum-1000x100",
    "cumsum-1000x1000",
    "cumsum-1500x2000",
    "cumsum-20x100000",
    "cumsum-10x100",
    "cumsum-100x32",
    "cumsum-m8-100x32",
    "integral-512",
    "integral-1080p",
    "sauvola-720p",
    "frame-cumsum",
    "frame-cumsum-narrow",
    "add-i4-100x32-step2",
    "add-i4-100x32-back1",
    "add-i4-100x32-back2",
    "add-i4-100x40-step2",
    "add-i4-100x40-back1",
    "add-i4-100x40-back2",
    "add-i4-1000x32-step2",
    "add-i1-400x47-back1",
    "add-u1-400x33-back3",
]
HALF = "maximum-f2-1000x32-step1"  # in a table as well, but its result depends on the link order
REPEATED = {
    "add-i4-100x40-back2",
    "cumprod-1000x32",
    "cumsum-1000x32",
    "cumsum-20x100000",
    "cumsum-2x1000",
    "kept-small-10x12",
    "kept-small-3x3",
    HALF,
}
LOSS = 0.95


def runs(record):
    """The three runs, after a check that nothing is missing."""
    found = record["studies"]["numpy_accumulate"]["runs"]
    if [r.get("layout", "") for r in found] != LAYOUTS:
        raise ValueError("not the three runs")
    if len(found[0]["cells"]) != 37 or any(
        set(r["cells"]) != REPEATED for r in found[1:]
    ):
        raise ValueError("expected 37 calls and two repeats of eight calls")
    if found[0]["libraries"] != found[1]["libraries"]:
        raise ValueError("the repeat timed other files")
    for run in found:
        files = run["libraries"]
        if set(files) != ARMS or len(set(files.values())) != len(ARMS):
            raise ValueError("not eight different builds")
        if run["skipped"] or not run["cells"].keys() <= found[0]["cells"].keys():
            raise ValueError("missing or unknown calls")
        for name, cell in run["cells"].items():
            if set(cell["ns"]) != SEEDS or any(
                set(t) != ARMS for t in cell["ns"].values()
            ):
                raise ValueError(f"{name}: missing seeds or builds")
            if any(
                len(v) != ROUNDS or min(v) <= 0
                for t in cell["ns"].values()
                for v in t.values()
            ):
                raise ValueError(f"{name}: missing times")
    if not {*TABLES, HALF} <= found[0]["cells"].keys():
        raise ValueError("a call of the tables is missing")
    return found


def ratio(run, name, old, new):
    """Time of old over time of new: the median over the rounds of all seeds."""
    return median(
        a / b
        for t in run["cells"][name]["ns"].values()
        for a, b in zip(t[old], t[new], strict=True)
    )


def speed(run, name, pair, build):
    old, new = PAIRS[pair]
    return ratio(run, name, f"{old} {build}", f"{new} {build}")


def change(run, name, pair):
    """By how much the speed of the patch changes when the options are left out."""
    return speed(run, name, pair, "bare") / speed(run, name, pair, "hard") - 1


def span(values, digits=1, unit=""):
    low, high = (f"{v:.{digits}f}" for v in (min(values), max(values)))
    return f"{low}{unit}" if low == high else f"{low}{unit} to {high}{unit}"


def sentences(found):
    """The text of the page. It raises an error if a word of it, not only a number, is no longer true."""
    first = found[0]

    def all_of(name, pair, build):
        return [speed(r, name, pair, build) for r in found]

    changes = {
        (n, p): abs(change(r, n, p))
        for r in found
        for n in TABLES
        if n in r["cells"]
        for p in (0, 1)
    }
    changes = {
        k: max(abs(change(r, *k)) for r in found if k[0] in r["cells"]) for k in changes
    }
    wide = "cumsum-20x100000"
    if max(changes, key=changes.__getitem__) != (wide, 0) or any(
        change(r, wide, 0) >= 0 for r in found
    ):
        raise ValueError("another call changes most")
    lost = [(n, p) for n in TABLES for p in (0, 1) if speed(first, n, p, "hard") < LOSS]
    if len(lost) != 12 or any(speed(first, *k, "bare") >= LOSS for k in lost):
        raise ValueError("other losses")
    if (
        min(
            speed(first, n, p, "bare")
            for n in TABLES
            for p in (0, 1)
            if (n, p) not in lost
        )
        < LOSS
    ):
        raise ValueError("a new loss")
    worse = "add-i4-100x40-back2"
    if max(all_of(worse, 1, "bare")) >= min(all_of(worse, 1, "hard")):
        raise ValueError("the loss does not grow in every run")
    short, narrow = "cumsum-2x1000", ("cumsum-1000x32", "cumprod-1000x32")
    if min(change(r, n, p) for r in found for n in narrow for p in (0, 1)) <= 0:
        raise ValueError("a gain of 1,000 x 32 does not rise")
    slower = [100 * ratio(r, short, "stock hard", "stock bare") - 100 for r in found]
    half = {
        b: [v for p in (0, 1) for v in all_of(HALF, p, b)] for b in ("hard", "bare")
    }
    if min(change(r, HALF, p) for r in found for p in (0, 1)) <= max(changes.values()):
        raise ValueError("the exception is none")
    return (
        "Without them, in an exploratory run with two short repeats ([times](../benchmarks/evidence/hardening.json), "
        "[reader](../benchmarks/hardening_evidence.py)), the ratios in the tables above change by at most "
        f"{100 * max(changes.values()):.0f}%, most of all that of `cumsum` of 20 x 100,000 against main, which falls by "
        f"{span([-100 * change(r, wide, 0) for r in found], 0, '%')}, "
        "except for `maximum` of `float16`, for which these three runs measured "
        f"{span(half['hard'], 2)} with the options and {span(half['bare'], 2)} without them. "
        "No loss goes away, and `int32`, 100 x 40, every second column from the last on, reaches only "
        f"{span(all_of(worse, 1, 'bare'), 2)} times the speed of the pull request instead of {span(all_of(worse, 1, 'hard'), 2)}. "
        "`cumsum` of 2 x 1,000, a cell of the archived sessions that no table shows, is "
        f"{span(all_of(short, 0, 'bare'))} times as fast as main instead of {span(all_of(short, 0, 'hard'))}, "
        f"because NumPy's own code takes {span(slower, 0, '%')} longer with the options, "
        "while the gains of `cumsum` and `cumprod` of 1,000 x 32, not shown either, rise."
    )


def main():
    found = runs(json.loads(RECORD.read_text()))
    for run in found:
        print(
            f"{run['start']}, link order {run.get('layout') or 'first'}: old over new, with the options, without them, change"
        )
        for name in run["cells"]:
            for p, pair in enumerate(PAIRS):
                hard, bare = (speed(run, name, p, b) for b in ("hard", "bare"))
                print(
                    f"  {name:26} {'/'.join(pair):14} {hard:6.3f} {bare:6.3f} {100 * change(run, name, p):+6.1f}%"
                )
    print(sentences(found))


if __name__ == "__main__":
    main()
