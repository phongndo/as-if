"""The plan, the driver and the reader of the zoom sessions agree, and refuse what they should."""

import contextlib
import copy
import csv
import gzip
import io
import json
import random
import re
import sys
import tempfile
import unittest
from pathlib import Path
from statistics import median
from types import SimpleNamespace
from unittest import mock

import ndimage_zoom_evidence as reader
import record
from ndimage_zoom_cells import (
    CONTROLS,
    LONGEST,
    MAIN_ONLY,
    PAIRS,
    PARTS,
    SEEDS,
    cells,
    plan,
    seconds,
    title,
    turns,
)
from parts import save
from trial import activity, digest

# The driver needs these only for the calls that the tests replace.
NEEDS = "numpy", "scipy", "scipy.ndimage", "skimage"
with mock.patch.dict(sys.modules, {n: mock.MagicMock() for n in NEEDS}):
    import ndimage_zoom as driver

CELLS = 80
DAYS = dict(zip(reader.CPUS, (24, 25), strict=True))
REQUIREMENTS = Path(__file__).with_name("scipy_zoom") / "requirements.txt"
PACKAGES = dict(line.split("==") for line in REQUIREMENTS.read_text().split())
PACKAGES["compiler"] = reader.COMPILER
REVISION = "abc".ljust(40, "0")
CONTROL = title(CONTROLS[0])
SAME = "correlate1d", "spline_filter1d"
LISTED = "".join(f"{name}\n" for name in SAME)
ARTIFACTS = {
    **{name: "a" * 64 for name in (*driver.SOURCES, *driver.NOTES)},
    **reader.MODULES,
    "build/ndimage-zoom/unchanged": digest(LISTED.encode()),
}


def setUpModule():
    names = {(name, seed): ("1" * 64,) for name in reader.PLANNED for seed in SEEDS}
    fake = mock.patch.object(reader, "INPUTS", reader.inputs(names))
    fake.start()
    unittest.addModuleCleanup(fake.stop)


def functions(cell):
    return ["correlate1d"] if cell in CONTROLS else ["correlate1d", "zoom_shift"]


def session(cpu):
    """A session with the fields that the reader takes from validated parts."""
    return (
        cpu,
        [
            {
                "cpu": cpu,
                "exploratory": False,
                "revision": REVISION,
                "schedstat": "thread-self",
                "utc_start": f"2026-12-{DAYS[cpu]}T00:00:00Z",
                "utc_end": f"2026-12-{DAYS[cpu]}T00:00:10Z",
                "artifacts": dict(ARTIFACTS),
                "packages": dict(PACKAGES),
                "unchanged": list(SAME),
                "functions": {title(c): functions(c) for c, _ in plan(i)},
                "libraries": {
                    f"build/ndimage-zoom/fresh/nd_image-{arm}-s{seed}.so": {
                        "sha256": ARTIFACTS[f"build/ndimage-zoom/nd_image-{arm}.so"]
                    }
                    for arm in driver.ARMS
                    for seed in SEEDS
                },
                "runs": {
                    key: {
                        "input_sha256": "1" * 64,
                        "output_sha256": "0" * 64,
                        "inputs": reader.PLANNED[name],
                        "units": reader.UNITS[name],
                    }
                    for key, name, *_ in reader.schedule(plan(i))
                },
            }
            for i in range(PARTS)
        ],
        0,
    )


def timed(key, names, seed, units=1):
    """What the driver writes for a comparison of these arms: the statistics and the rows."""
    rng, rows = random.Random(f"{seed}:{key}"), []
    for block in range(30):
        order = [0, 1]
        rng.shuffle(order)
        rows.append(
            {
                "block": str(block),
                "baseline_ns": str(400 + block),
                "candidate_ns": str(100 + block),
                "baseline_hash": "0" * 64,
                "candidate_hash": "0" * 64,
                "first": names[order[0]],
                "repetitions": "1",
            }
        )
    stats = {
        "input_sha256": "1" * 64,
        "output_sha256": "0" * 64,
        "baseline_ns_per_unit": 414.5 / units,
        "candidate_ns_per_unit": 114.5 / units,
        "median_speedup": 4,
        "repetitions": 1,
        "seed": seed,
        "units": units,
    }
    return stats, rows


def recorded(out, cpu):
    """All parts of a session on a quiet host, as files, in the format of trial.py."""
    counts = {f"cpu{i}": [1000, 1000 * (i == cpu)] for i in range(32)}
    load = activity(counts, cpu, cpu + 16) | {"elapsed_ns": 10**10, "wait_ns": 0}
    for number, part in enumerate(session(cpu)[1]):
        folder = out / str(number)
        folder.mkdir(parents=True)
        for key, name, arms, seed in reader.schedule(plan(number)):
            stats, rows = timed(key, arms, seed, reader.UNITS[name])
            part["runs"][key] |= stats | record.summarize(rows)
            with gzip.open(folder / f"{key}.csv.gz", "wt", newline="") as file:
                table = csv.DictWriter(file, rows[0])
                table.writeheader()
                table.writerows(rows)
        for entry in part["libraries"].values():
            entry["text"] = ""
        part |= {
            "status": "complete",
            "changes": "",
            "topology/thread_siblings_list": f"{cpu},{cpu + 16}",
            "observed_cpus": list(counts),
            "cpu_ticks_total_busy": counts,
            "activity": load,
            "windows": [load],
        }
        (folder / "manifest.json").write_text(json.dumps(part))


class Archives(unittest.TestCase):
    def test_whole_sessions_pass_through_the_archive(self):
        """From the files of the driver to the reader, with the checks of record.py and parts.py."""
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            for cpu in reader.CPUS:
                recorded(root / str(cpu), cpu)
                save(root / str(cpu), PARTS, root / f"ndimage-zoom-{cpu}.tar.gz")
            with mock.patch.object(reader, "ROOT", root):
                found = list(reader.sessions())
            self.assertEqual([len(parts) for _, parts, _ in found], [PARTS, PARTS])
            _, controls, cells = reader.read(found, REVISION)
            self.assertEqual(controls, sorted(map(title, CONTROLS)))
            self.assertEqual(len(cells), 3 * CELLS - 2 * len(MAIN_ONLY))
            # Without one seed of a comparison the archive takes nothing.
            path = root / "11" / "0" / "manifest.json"
            part = json.loads(path.read_bytes())
            key = next(k for k in part["runs"] if k.endswith("-s29"))
            del part["runs"][key]
            path.write_text(json.dumps(part))
            path.with_name(f"{key}.csv.gz").unlink()
            with self.assertRaisesRegex(ValueError, "missing seed"):
                save(root / "11", PARTS, root / "other.tar.gz")


class Parts(unittest.TestCase):
    def test_parts_are_the_plan(self):
        every = [(title(c), pair) for c, pairs in plan() for pair in pairs]
        self.assertEqual(len({name for name, _ in every}), CELLS)
        self.assertEqual(len(set(every)), CELLS * len(PAIRS) - 3 * len(MAIN_ONLY))
        for (call, *_), pairs in plan():
            self.assertEqual(pairs, PAIRS[:2] if call in MAIN_ONLY else PAIRS)
        parts = [plan(i) for i in range(PARTS)]
        self.assertTrue(all(parts))
        found = [
            (title(c), pair) for part in parts for c, some in part for pair in some
        ]
        self.assertEqual(found, every)
        for part in parts:
            # A part holds a comparison of two arms with all its seeds, as record.py requires.
            seeds = {}
            for key, *_, seed in reader.schedule(part):
                seeds.setdefault(key.rsplit("-s", 1)[0], []).append(seed)
            self.assertEqual({*map(tuple, seeds.values())}, {SEEDS})
            used = sum(seconds(c) * len(some) / len(PAIRS) for c, some in part)
            self.assertLessEqual(used, LONGEST)

    def test_driver_runs_the_schedule(self):
        """Its own loops, without a build or a timing."""
        names = []

        class Session:
            def pair(self, label, seed, name, _in, _want, _out, base, new, _f, units):
                names.append(f"{label}-{name}-{base}-vs-{new}-s{seed}")
                return {}

        with (
            mock.patch.object(driver, "words", lambda _: b"0" * 64),
            mock.patch.object(driver, "load", mock.MagicMock()),
            mock.patch.object(driver, "table", lambda *_: (mock.MagicMock(), None)),
            mock.patch.dict(driver.CALLS, dict.fromkeys(driver.CALLS, lambda *_: str)),
            mock.patch.object(driver, "digest", lambda _: "i"),
            mock.patch.object(driver, "turns", lambda _: 2),
        ):
            for part in (None, *range(PARTS)):
                names.clear()
                driver.drive(Session(), plan(part), mock.MagicMock())
                want = [key for key, *_ in reader.schedule(plan(part))]
                self.assertEqual(names, want)

    def test_the_archive_takes_every_name(self):
        # Its bootstrap is slow and does not look at names.
        fixed = mock.patch.object(record, "summarize", lambda _: {"median_speedup": 4})
        fixed.start()
        self.addCleanup(fixed.stop)
        for key, _, arms, seed in reader.schedule(plan()):
            record.comparison(key, *timed(key, arms, seed))
        # A hyphen in the first arm, another seed and arms in another order are refused.
        for name, arms, seed in (
            ("x-pass-alt-vs-main", ("pass-alt", "main"), 11),
            ("x-main-vs-pass", ("main", "pass"), 12),
            ("x-main-vs-pass", ("pass", "main"), 11),
        ):
            key = f"{name}-s{seed}"
            self.assertRaises(
                ValueError, record.comparison, key, *timed(key, arms, seed)
            )

    def test_reader_takes_whole_sessions_only(self):
        good = [session(11), session(14)]
        artifacts, controls, found = reader.read(good, REVISION)
        self.assertEqual(artifacts, ARTIFACTS)
        self.assertEqual(controls, sorted(map(title, CONTROLS)))
        self.assertEqual(len(found), 3 * CELLS - 2 * len(MAIN_ONLY))
        for (_, base), rows in found.items():
            self.assertEqual(len(rows), 6 if base == "build" else 12)

        def missing(parts):
            parts.pop()

        def twice(parts):
            parts[1] = parts[0]

        def dropped(parts):
            parts[0]["runs"].popitem()

        def swapped(parts):
            runs = parts[0]["runs"]
            name = next(iter(runs))
            runs[name] = runs.pop(name)

        def rebuilt(parts):
            parts[2]["artifacts"]["benchmarks/scipy_zoom/lanes.patch"] = "b" * 64

        def other_module(parts):
            next(iter(parts[0]["libraries"].values()))["sha256"] = "b" * 64

        def other_packages(parts):
            parts[3]["packages"] = {**PACKAGES, "scipy": "1.18.2"}

        def other_words(parts):
            next(iter(parts[0]["runs"].values()))["output_sha256"] = "x"

        def one_input(parts):
            next(iter(parts[0]["runs"].values()))["inputs"] = 1

        def exploratory(parts):
            parts[5]["exploratory"] = True

        def changed_control(parts):
            part = next(p for p in parts if CONTROL in p["functions"])
            part["functions"][CONTROL] = ["zoom_shift"]

        def new_control(parts):
            part = parts[0]["functions"]
            part[next(iter(part))] = ["correlate1d"]

        def no_functions(parts):
            part = next(p for p in parts if CONTROL in p["functions"])
            part["functions"][CONTROL] = []

        for spoil in (
            *(missing, twice, dropped, swapped, rebuilt, other_module, other_packages),
            *(other_words, one_input, exploratory),
            *(changed_control, new_control, no_functions),
        ):
            bad = copy.deepcopy(good)
            spoil(bad[1][1])
            with self.subTest(spoil=spoil.__name__):
                self.assertRaises(ValueError, reader.read, bad, REVISION)

    def test_the_second_session_follows_the_first(self):
        def read(day, *parts):
            found = [session(11), session(14)]
            for m in [found[1][1][i] for i in parts]:
                for at in "utc_start", "utc_end":
                    m[at] = f"2026-12-{day}{m[at][10:]}"
            return reader.read(found, REVISION)

        read(26, *range(PARTS))
        for day, *parts in (
            (24, *range(PARTS)),  # both at the same time
            (23, *range(PARTS)),  # in the other order
            (23, 7),  # only one part of the second
        ):
            with self.subTest(day=day), self.assertRaisesRegex(ValueError, "before"):
                read(day, *parts)

    def test_reader_ties_what_ran_to_the_stamp(self):
        def spoiled(change):
            found = [session(11), session(14)]
            for _, parts, _ in found:
                for m in parts:
                    change(m)
            return found

        def module(m):
            for path, entry in m["libraries"].items():
                if "-pass-s" in path:
                    entry["sha256"] = "b" * 64

        def listed(m):
            m["unchanged"].append("geometric_transform")

        def version(m):
            m["packages"]["numpy"] += ".1"

        for change, why in (
            (version, "requirements.txt: .'numpy'"),
            (module, "not that of the build"),
            (listed, "not those of the build"),
        ):
            self.assertRaisesRegex(
                ValueError, why, reader.read, spoiled(change), REVISION
            )

    def test_the_same_fault_in_every_part_is_seen(self):
        """No comparison of the parts with each other finds these."""
        self.assertEqual({*driver.MODULES}, {*reader.MODULES})

        def rebuilt(name):
            def change(m):
                m["artifacts"][name] = "b" * 64
                for path, entry in m["libraries"].items():
                    if f"{Path(name).stem}-s" in path:
                        entry["sha256"] = "b" * 64

            return change

        def compiler(m):
            m["packages"]["compiler"] = "gcc (GCC) 15.2.0"

        def no_compiler(m):
            del m["packages"]["compiler"]

        def units(m):
            for s in m["runs"].values():
                s["units"] *= 2

        def inputs(m):
            for s in m["runs"].values():
                s["input_sha256"] = "2" * 64

        def cut(m):
            m["revision"] = REVISION[:12]

        def other(m):
            m["revision"] = REVISION[:-1] + "1"

        for change, why in (
            *(
                (rebuilt(name), "not the module that was checked")
                for name in reader.MODULES
            ),
            (compiler, "not the compiler"),
            (no_compiler, "not the compiler"),
            (units, "units"),
            (inputs, "not the inputs"),
            (cut, "wrong revision"),
            (other, "wrong revision"),
        ):
            found = [session(11), session(14)]
            for _, parts, _ in found:
                for m in parts:
                    change(m)
            with self.subTest(change=change.__name__, why=why):
                self.assertRaisesRegex(ValueError, why, reader.read, found, REVISION)
        good = [session(11), session(14)]
        reader.read(good, REVISION)
        with self.assertRaisesRegex(ValueError, "wrong revision"):
            reader.read(good, REVISION[:12])

    def test_a_deleted_try_is_seen(self):
        def tries(*some):
            excluded = [{"part": p, "try": t, "reason": "competing"} for p, t in some]
            with mock.patch.object(reader, "load_parts", lambda _: ([], excluded)):
                return [count for *_, count in reader.sessions()]

        self.assertEqual(tries(), [0, 0])
        self.assertEqual(tries((3, 0), (3, 1), (7, 0)), [3, 3])
        for some in ((3, 1),), ((3, 0), (3, 2)), ((3, 0), (7, 1)), ((3, 0), (3, 0)):
            with self.subTest(some=some), self.assertRaisesRegex(ValueError, "is gone"):
                tries(*some)

    def test_the_committed_sources_made_what_was_timed(self):
        root = Path(__file__).resolve().parents[1]
        now = {name: digest((root / name).read_bytes()) for name in driver.SOURCES}
        reader.committed(root, now)
        for name in now:
            with self.assertRaisesRegex(ValueError, Path(name).name):
                reader.committed(root, now | {name: "0" * 64})


def span(values):
    return f"{min(values):.2f} to {max(values):.2f}"


def middle(values):
    return f"{median(values):.2f} ({span(values)})"


FOUR = {
    "zoom2-3-raw-512x512-f8": "`zoom` by 2, order 3, no prefilter",
    "zoom2-1-512x512-f8": "`zoom` by 2, order 1",
    "rotate30-1-512x512-f8": "`rotate` by 30 degrees, order 1",
    "rotate30-3-512x512-f8": "`rotate` by 30 degrees, order 3",
}
KILLED = {  # the names of the kill test, and those of the plan
    "zoom 2 order 3 512x512 f8 no prefilter": "`zoom` by 2, order 3, no prefilter, 512 x 512 `float64`",
    "zoom 2 order 1 512x512 f8": "`zoom` by 2, order 1, 512 x 512 `float64`",
    "rotate 30 order 1 512x512 f8": "`rotate` by 30 degrees, order 1, 512 x 512 `float64`",
    "rotate 30 order 3 512x512 f8": "`rotate` by 30 degrees, order 3, 512 x 512 `float64`",
    "zoom 2 order 3 512x512 f8 (default)": "`zoom` by 2, order 3 with prefilter",
    "zoom 2 order 1 512x512 u1": "`zoom` by 2, order 1, `uint8`",
    "shift 2.5 order 3 512x512 f8 (default)": "`shift` by 2.5, order 3 with prefilter",
    "zoom (2,2,1) order 1 256x256x3 u1": "RGB image, `zoom` by (2, 2, 1), order 1",
    "map_coordinates order 1 512x512 f8": "`map_coordinates`, order 1",
    "map_coordinates order 1 reflect, 15 of 16 outside": "`map_coordinates`, order 1, `reflect`, 15 of 16 points outside",
    "zoom 2 order 1 48^3 f4": "Volume of 48 x 48 x 48 `float32`, `zoom` by 2, order 1",
    "zoom 2 order 1 1-D 100000": "One line of 100,000 elements, `zoom` by 2, order 1",
    "zoom 2 order 1 8x8": "8 x 8, `zoom` by 2, order 1",
    "shift .5 order 0 8x8": "8 x 8, `shift` by 0.5, order 0",
    "map_coordinates order 1, 1 point": "`map_coordinates` at 1 point, order 1",
    "map_coordinates order 1, 100 points": "`map_coordinates` at 100 points, order 1",
}
# The plan says that these have no record, and why others are no measurement: the limits and the versions.
WITHOUT_RECORD = {"3.3"}
# From the records, and as in the plan, which rounded these to three digits and then to two.
ROUNDED_TWICE = {
    "| 8.68 (8.57 to 8.72) |": "| 8.69 (8.57 to 8.72) |",
    "| 7.54 to 7.70 |": "| 7.54 to 7.71 |",
    "from 2.30 to 2.63 for": "from 2.30 to 2.64 for",
    "the patch had 2.56 for": "the patch had 2.57 for",
}
NO_RESULT = {"8.0", "5.5", "2.0", "2.3", "0.95", "0.97", "0.5", "2.5", "1.18.1"}
NO_RESULT |= {"21.0.0", "2.5.5", "0.26.0"}


def quotes(records):
    """Every piece of the plan with exploratory numbers, written from the records."""
    limits = {**reader.PRIMARY, **reader.SECOND}

    def driver_run(name):
        """The medians and the ends of the intervals of the patch, by comparison and baseline."""
        found = {}
        for cell, bases in records[name]["runs"].items():
            for base, runs in bases.items():
                if some := [r for r in runs if r[0] != "main"]:
                    found[cell, base] = [r[2] for r in some], [r[3] for r in some]
        return found

    killed = records["kill test"]["runs"]
    for name, words in KILLED.items():
        yield f"| {words} | {middle(killed[name]['main'])} |"
    for name, limit in zip(list(KILLED)[:3], reader.PRIMARY.values(), strict=True):
        yield f"| {KILLED[name]} | {limit} | {min(killed[name]['main']):.2f} |"
    turned = killed["rotate 30 order 3 512x512 f8"]["main"]
    yield f"where the lowest run had {min(turned):.2f}."
    yield f"of the {median(records['kill test']['patched rotate with order 3, ns']) / 1e6:.1f} ms,"
    lowest = min(min(runs["main"]) for runs in killed.values())
    yield f"No run of the {len(killed)} calls was below 0.95. The lowest was {lowest:.3f}."
    turned = killed["rotate 30 order 1 512x512 f8"]["main"]
    yield f"which had {span(turned)} against `main` with one input"

    fifth = records["fifth version"]["runs"]
    for name, words in FOUR.items():
        some = fifth[name]
        yield f"| {words} | {middle(some['pass'])} | {median(some['stock']):.2f} |"
    lowest = min(
        min(runs[arm]) for runs in fifth.values() for arm in ("pass", "pass-alt")
    )
    yield f"No run of the patch was below 0.95 against `main`. The lowest had {lowest:.3f}."

    both = {
        name: [median(runs[how]) for how in ("one", "turn")]
        for name, runs in records["one input and inputs in turn"]["runs"].items()
    }
    three = "half-1-512x512-f8", "rotate30-1-512x512-f8", "shift2.5-1-512x512-f8"
    many = "points1000-1-512x512-f8"
    one, two, last = (both[name] for name in three)
    yield (
        f"{len(both)} calls were timed both ways, with one input and with 64 MiB of inputs in turn. "
        f"The gain over `main` fell from {one[0]:.2f} to {one[1]:.2f} for `zoom` by one half, from "
        f"{two[0]:.2f} to {two[1]:.2f} for `rotate` with order 1, and from {last[0]:.2f} to {last[1]:.2f} for `shift` by 2.5. "
        f"It rose from {both[many][0]:.2f} to {both[many][1]:.2f} for `map_coordinates` at 1000 points, "
        "and moved by less than 9% in the other nine."
    )
    other = [
        abs(b / a - 1) for name, (a, b) in both.items() if name not in (*three, many)
    ]
    if len(other) != 9 or max(other) >= 0.09:
        raise AssertionError(other)

    part = driver_run("one part of the fifth version")
    for name in list(FOUR)[1:]:
        gains = (span(part[name, base][0]) for base in ("main", "stock"))
        yield f"| {FOUR[name]} | {' | '.join(gains)} |"
    gains, ends = part["rotate30-1-512x512-f8", "stock"]
    below = ("no", "one", "two", "three", "four", "five", "six")[
        sum(e < 2.3 for e in ends)
    ]
    yield (
        f"exploratory part above had {span(gains)} against the wheel, and {below} of six lower ends of "
        f"the 95% intervals lay below 2.3, the lowest at {min(ends):.2f}."
    )

    sixth, seventh = driver_run("sixth version"), driver_run("seventh version")
    for found in sixth, seventh:
        for name, words in FOUR.items():
            second = " (second claim)" if name in reader.SECOND else ""
            gains = (span(found[name, base][0]) for base in ("main", "stock"))
            low = min(min(found[name, base][1]) for base in ("main", "stock"))
            yield f"| {words}{second} | {limits[name]} | {' | '.join(gains)} | {low:.2f} |"
        slow = {k: v for k, (v, _) in found.items() if min(v) < 0.95}
        line = {(f"zoom2-1-{n}-f8", "stock") for n in (1000, 100000)}
        if {*slow} != line:
            raise AssertionError(slow)
        values = [v for some in slow.values() for v in some]
        yield f"with {min(values):.3f} to {max(values):.3f}"
    lowest = min(min(v) for (_, base), (v, _) in sixth.items() if base == "main")
    yield f"No run was below 0.95 against `main`, the lowest had {lowest:.3f}."
    moved = [median(v) / median(sixth[k][0]) for k, (v, _) in seventh.items()]
    yield f"are {min(moved):.3f} to {max(moved):.3f} times those of the sixth version"
    times = {1: "once", 2: "twice", 5: "five times"}
    gone = {k: times[len(v)] for k, v in records["sixth version"]["refused"].items()}
    if {*gone} != {"11", "12", "13"} or gone["11"] != gone["13"]:
        raise AssertionError(gone)
    yield f"The driver refused part 12 {gone['12']} and parts 11 and 13 {gone['11']} each,"
    ((_, tries),) = records["seventh version"]["refused"].items()
    yield f"The driver refused one of them {times[len(tries)]}."
    used = records["sixth version"]["seconds"]
    yield f"in {len(used)} [parts](parts.py) and takes about 14 minutes: with 9 blocks instead of 30 it took {sum(used.values())} seconds."

    source = records["source of 1.18.1"]["runs"]
    again = {name: median(runs["wheel/again"]) for name, runs in source.items()}
    yield (
        f"It ran at the speed of the wheel: {median(again.values()):.2f} in the median, "
        f"{again['zoom2-1-512x512-f8']:.2f} (`zoom` by 2 with order 1) to {max(again.values()):.2f}."
    )
    if min(again.values()) != again["zoom2-1-512x512-f8"]:
        raise AssertionError(again)
    calls = "rotate", "affine", "map", "far", "points", "zoom2-1-1000", "tall2"
    slower = [
        median(r["again/main"]) for name, r in source.items() if name.startswith(calls)
    ]
    yield f"`main` ran at {span(slower)} times the speed of that build"
    patched = {name: median(runs["wheel/pass"]) for name, runs in source.items()}
    single = {name: source[name] for name in ("zoom2-1-1000-f8", "zoom2-1-100000-f8")}
    (gain,) = {f"{patched[name]:.2f}" for name in single}
    (own,) = {f"{median(runs['wheel/main']):.2f}" for runs in single.values()}
    yield (
        f"Against the wheel the patch had {patched['rotate30-1-512x512-f8']:.2f} for `rotate` with order 1, "
        f"{patched['rotate30-3-512x512-f8']:.2f} with order 3, and **{gain} for `zoom` of one line of 1000 or "
        f"100,000 elements**, where the patch keeps the loop of `main` and `main` itself has {own}."
    )

    old, new = records["instructions of the first version"][
        "map_coordinates, order 1, reflect, 6 of 7 points outside"
    ]
    yield f"took {new / old:.1f} times the instructions of today's code"
    fused = records["fused operations of the third version"]
    yield f"{fused['different']:,} of {fused['calls']:,} random calls differed"
    planted = records["first run of the planted errors"]
    if planted["planted"] - planted["found"] != 3:
        raise AssertionError(planted)
    yield f"**Three of {planted['planted']} planted errors were missed at first.**"
    mac = records["fourth version on a Mac"]["runs"]
    yield f"ran at {span(mac['half-1-1080x1920-u1'])} times the speed, and the"
    yield f"gained {median(mac['half-1-512x512-f8']):.1f} times."
    model = records["cycles for an element in LLVM's model of the Apple M1"]

    def cycles(loop):  # by the two compilers that insert into an old register
        return [v for clang in (18, 21) for v in model[f"{loop}, Clang {clang}"]]

    yield f"gives {min(cycles('fourth version, one byte')):.0f} cycles for each byte."
    yield f"with {min(cycles('fifth version, one byte')):.1f} cycles in the model."
    two = cycles("fifth version, two bytes")
    yield f"the model gives {min(two)} to {max(two)} cycles."
    small = {
        kind: [v for some in cells.values() for v in some]
        for kind, cells in records["small integers, fifth version against the fourth"][
            "runs"
        ].items()
    }
    yield (
        f"ran at {span(small['u1'])} times the speed of the old one for `uint8` "
        f"and {span(small['u2'])} for `uint16`."
    )


class Records(unittest.TestCase):
    def setUp(self):
        here = Path(__file__).parent
        text = (here / "ndimage-zoom-plan.md").read_text()
        self.plan, self.after = (
            " ".join(part.split())
            for part in text.split("## Corrections after the audit on ")
        )
        file = here / "evidence" / "ndimage-zoom-screens.json"
        self.records = json.loads(file.read_text())

    def missing(self, records):
        """The pieces that the plan does not have, and the plan without those that it has."""
        gone, rest = [], self.plan
        for piece in quotes(records):
            for right, wrong in ROUNDED_TWICE.items():
                piece = piece.replace(right, wrong)
            if piece not in rest:
                gone.append(piece)
            rest = rest.replace(piece, " ")
        return gone, rest

    def test_the_plan_quotes_its_records(self):
        """Every number of an exploratory run is that of its record, or the plan says that it has none."""
        gone, rest = self.missing(self.records)
        self.assertEqual(gone, [])
        left = {*re.findall(r"\d+\.\d+(?:\.\d+)*", rest)}
        self.assertEqual(left - NO_RESULT, WITHOUT_RECORD)
        for number in (*WITHOUT_RECORD, "4 of 346"):
            self.assertIn(number, self.after)
        found = " ".join(quotes(self.records))
        for right, wrong in ROUNDED_TWICE.items():
            self.assertIn(right, found)
            ((new, old),) = [
                (x, y)
                for x, y in zip(right.split(), wrong.split(), strict=True)
                if x != y
            ]
            self.assertIn(f"{old} is {new}", self.after)

    def test_another_record_is_seen(self):
        """A run that changes the quoted range, in each of the records with a clock."""
        name = "rotate30-1-512x512-f8"
        for key, pair in (
            ("fifth version", "pass"),
            ("one input and inputs in turn", "turn"),
            ("source of 1.18.1", "wheel/pass"),
            ("one part of the fifth version", "stock"),
            ("sixth version", "stock"),
            ("seventh version", "main"),
        ):
            records = copy.deepcopy(self.records)
            runs = records[key]["runs"][name][pair]
            records[key]["runs"][name][pair] = [
                [r[0], r[1], r[2] + 1, r[3]] if isinstance(r, list) else r + 1
                for r in runs
            ]
            with self.subTest(key=key):
                self.assertNotEqual(self.missing(records)[0], [])

    def test_every_record_says_what_ran(self):
        for name, m in self.records.items():
            with self.subTest(record=name):
                self.assertRegex(m["logs"], "^[0-9a-f]{64}$")
                self.assertTrue({"date", "modules"} <= {*m} or "utc" in m)
                if "version" in m:
                    self.assertTrue({"flags", "compiler"} <= {*m})
                    self.assertTrue("cpu" in m or "machine" in m)
        gone = [k for k, m in self.records.items() if m["modules"] == "not in the log"]
        self.assertEqual(len(gone), 4)
        self.assertIn("Four logs do not have the hash of the module", self.after)
        for name, m in self.records.items():
            if name not in gone and "tool" not in m:
                digits = 12 if name.startswith("small integers") else 64
                for sha in m["modules"].values():
                    self.assertRegex(sha, f"^[0-9a-f]{{{digits}}}$", name)
        load = self.records["fourth version on a Mac"]["load average at the start"]
        self.assertIn(f"The load average was {load:.1f} when it began", self.after)
        sixth, seventh = (self.records[f"{n} version"] for n in ("sixth", "seventh"))
        self.assertEqual(sixth["modules"]["main"], seventh["modules"]["main"])
        timed = {
            f"build/ndimage-zoom/nd_image-{arm}.so": sha
            for arm, sha in seventh["modules"].items()
        }
        self.assertEqual({k: timed[k] for k in reader.MODULES}, reader.MODULES)


def rows(values):
    return [{"median_speedup": x, "bootstrap_95": [x, x]} for x in values]


def planned(more):
    """Runs of the whole plan. The 95% intervals begin this much above each limit."""
    limits = {**reader.PRIMARY, **reader.SECOND}
    return {
        (title(cell), base): [
            {
                "baseline_ns_per_unit": 9.0,
                "candidate_ns_per_unit": 1.0,
                "median_speedup": 9.0,
                "bootstrap_95": [limits.get(title(cell), 1) + more, 10],
            }
            for _ in range(6 if base == "build" else 12)
        ]
        for cell, pairs in plan()
        for base in ("main", "stock", "build")
        if base == "main" or reader.BUILD in pairs
    }


def replay(cells):
    """The study that the reader writes from these runs."""
    text = (Path(__file__).resolve().parents[1] / reader.STUDY).read_text()
    with tempfile.TemporaryDirectory() as folder:
        study = Path(folder, reader.STUDY)
        study.parent.mkdir()
        study.write_text(text)
        with (
            mock.patch.object(reader, "ROOT", Path(folder, "benchmarks/evidence")),
            mock.patch.object(reader, "sessions", lambda: iter(())),
            mock.patch.object(reader, "read", lambda *_: ({}, [CONTROL], cells)),
            mock.patch.object(reader, "committed", lambda *_: None),
            mock.patch.object(sys, "argv", ["reader", "--fill"]),
            contextlib.redirect_stdout(io.StringIO()),
        ):
            reader.main()
        return study.read_text()


class Decisions(unittest.TestCase):
    def test_two_losses_in_one_session_block(self):
        for lost, want in (
            ((), ""),
            ((3,), "accident"),
            ((5, 6), "accident"),  # one in each session
            ((0, 5), "BLOCKS"),
            ((7, 8), "BLOCKS"),
        ):
            some = rows(0.94 if i in lost else 2 for i in range(12))
            self.assertEqual(reader.judge(some), want, lost)
            edge = rows(0.95 if i in lost else 2 for i in range(12))
            self.assertEqual(reader.judge(edge), "")

    def test_a_loss_of_the_build_does_not_block(self):
        slow, fine, new, ok = 0.96, 0.97, 0.94, 1.0
        first, second = [new] * 6 + [ok] * 6, [ok] * 6 + [new] * 6
        for some, build, want in (
            (first, [slow] * 6, "build"),
            (first, [slow] * 3 + [fine] * 3, "build"),
            (first, [fine] * 3 + [slow] * 3, "BLOCKS"),  # slow in the other session
            (second, [slow] * 3 + [fine] * 3, "BLOCKS"),
            ([new] * 12, [slow] * 3 + [fine] * 3, "BLOCKS"),
            (first, [slow, slow, ok] * 2, "build"),  # the median counts
            (first, [slow, fine, ok] * 2, "BLOCKS"),
            (first, (), "BLOCKS"),
            ([ok] * 12, [slow] * 6, ""),
            ([new] + [ok] * 11, [fine] * 6, "accident"),
        ):
            self.assertEqual(reader.judge(rows(some), False, rows(build)), want)

    def test_only_the_wheel_is_excused(self):
        found = {("x", base): rows([0.94] * 12) for base in ("stock", "main")}
        found["x", "build"] = rows([0.94] * 6)
        self.assertEqual(reader.verdict(found, "x", "stock", ()), "build")
        self.assertEqual(reader.verdict(found, "x", "main", ()), "BLOCKS")

    def test_a_control_does_not_block(self):
        found = {(CONTROL, "main"): rows([0.5] * 12)}
        self.assertEqual(reader.verdict(found, CONTROL, "main", [CONTROL]), "control")
        self.assertEqual(reader.verdict(found, CONTROL, "main", []), "BLOCKS")

    def test_plan_names_real_comparisons(self):
        names = {title(c) for c in cells()}
        judged = {*reader.PRIMARY, *reader.SECOND}
        self.assertLessEqual({*judged, *map(title, CONTROLS)}, names)
        self.assertFalse(judged & {*map(title, CONTROLS)})
        self.assertLessEqual({c[0] for c in cells()}, set(driver.CALLS))
        self.assertLessEqual({*MAIN_ONLY}, {c[0] for c in cells()})
        self.assertIn(reader.BUILD, PAIRS)

    def test_a_limit_holds_for_every_run(self):
        for wanted in (reader.PRIMARY, reader.SECOND):
            every = [(name, base) for name in wanted for base in ("main", "stock")]
            self.assertEqual(reader.limits(planned(0.01), wanted)[1], [])
            self.assertEqual(reader.limits(planned(0), wanted)[1], every)
            for key in every:
                some = planned(0.01)
                some[key][7]["bootstrap_95"][0] = wanted[key[0]]
                self.assertEqual(reader.limits(some, wanted)[1], [key])

    def test_a_primary_below_its_limit_stops_the_reader(self):
        self.assertIn("at least 2 times", replay(planned(0.01)))
        for name in reader.PRIMARY:
            for base in ("main", "stock"):
                some = planned(0.01)
                some[name, base][7]["bootstrap_95"][0] = 1.0
                with self.assertRaisesRegex(ValueError, f"below their limit.*{name}"):
                    replay(some)

    def test_a_second_claim_below_its_limit_changes_the_study_only(self):
        ((name, limit),) = reader.SECOND.items()
        for base in ("main", "stock"):
            some = planned(0.01)
            some[name, base][7] = {**some[name, base][7], "median_speedup": 1.93}
            some[name, base][7]["bootstrap_95"] = [1.92, 1.94]
            study = replay(some)
            self.assertNotIn(f"at least {limit:g} times", study)
            slow, fine = "1.93 to 9.00", "9.00 to 9.00"
            wheel, main = (slow, fine) if base == "stock" else (fine, slow)
            self.assertIn(
                f"is {wheel} times as fast as the wheel and {main} times as fast as main",
                study,
            )
        # The rule on losses covers it like every other comparison.
        some[name, "main"] = [{**r, "median_speedup": 0.94} for r in some[name, "main"]]
        self.assertRaisesRegex(ValueError, "blocking losses", replay, some)


class Study(unittest.TestCase):
    def test_the_study_has_a_place_for_each_table(self):
        study = (Path(__file__).resolve().parents[1] / reader.STUDY).read_text()
        full = {
            (title(cell), base): rows([2, other])
            for cell, _ in plan()
            for base, other in (("main", 3), ("stock", 1.5), ("build", 2.5))
        }
        done = reader.filled(study, full)
        self.assertEqual(reader.filled(done, full), done)
        if reader.REVISION == "pending":  # no numbers before the sessions
            self.assertEqual(reader.filled(study), study)
        self.assertEqual(reader.filled(done), reader.filled(study))
        for name, text in reader.tables(full).items():
            self.assertIn(text, done)
            wheel, main = "1.50 to 2.00", "2.00 to 3.00"
            wants = {
                "headline": [wheel],
                "against the wheel": [wheel],
                "against main": [main],
                "main against the wheel": ["2.00 to 2.50"],
                "second claim": [wheel, main],
            }
            for some in wheel, main, "2.00 to 2.50":
                self.assertEqual(some in text, some in wants[name], name)
            self.assertNotIn("…", text)
            for bad in (
                study.replace(f"<!-- {name} -->", ""),
                study.replace(f"<!-- end of {name} -->", ""),
                study + f"<!-- {name} -->\n",
                study
                + f"\n<!-- end of {name} -->",  # would cut the text after the table
            ):
                with self.assertRaisesRegex(ValueError, f"place of {name}"):
                    reader.filled(bad, full)

    def test_only_planned_comparisons_fill_the_tables(self):
        for name in "against the wheel", "against main":
            text = reader.tables()[name]
            # No raw order 3 for shift and rotate, and no whole order 3 for the other two
            self.assertEqual((text.count("–"), text.count("…")), (4, 11))


class Driver(unittest.TestCase):
    def test_inputs_in_turn(self):
        number = {title(cell): turns(cell) for cell in cells()}
        self.assertEqual(number["zoom2-1-512x512-f8"], 32)
        self.assertEqual(number["zoom2-1-1080x1920-u1"], 33)
        self.assertEqual(number["zoom2-1-48x48x48-f4"], 152)
        self.assertEqual(number["zoom2-1-4x4-f8"], 256)
        self.assertEqual(turns(("", (1024, 1024), "f8")), 1)
        self.assertGreater(min(number.values()), 1)

    def timed(self, wrong=None):
        """The inputs that each arm takes, and what a session of two blocks sees."""
        cell, asked, seen = ("zoom2-1", (512, 512), "f8"), [], []
        arms = {arm: SimpleNamespace(arm=arm) for arm in driver.ARMS}
        now = []

        def prepare(x, number):
            def call():
                asked.append((now[0].arm, number))
                return "wrong" if (now[0].arm, number) == wrong else number

            return call

        class Session:
            def pair(self, *names, units):
                *_, want, out, base, new, measure = names
                for reps in 1, 3, 3:
                    for arm in base, new:
                        measure(arm, reps)
                        seen.append((arm, bytes(out.view) == want))
                return {}

        with (
            mock.patch.object(driver, "use", lambda m: now.__setitem__(slice(1), [m])),
            mock.patch.object(
                driver, "Watch", lambda m: SimpleNamespace(**vars(m), names=())
            ),
            mock.patch.object(driver, "table", lambda *a: (mock.MagicMock(), a[3])),
            mock.patch.object(driver, "digest", lambda x: digest(repr(x).encode())),
            mock.patch.object(driver, "words", lambda y: repr(y).encode()),
            mock.patch.dict(driver.CALLS, {cell[0]: prepare}),
        ):
            driver.run(Session(), arms, 11, cell, (("main", "pass"),))
        return asked, seen

    def test_the_arms_take_all_inputs_half_a_round_apart(self):
        asked, seen = self.timed()
        # One call for the functions, and one of each input for the words
        self.assertEqual(asked[:33], [("main", 0), *(("pass", i) for i in range(32))])
        for arm, start in ("main", 0), ("pass", 16):
            mine = [i for a, i in asked[33:] if a == arm]
            self.assertEqual(mine, [start + i for i in range(7)])
        self.assertTrue(all(same for _, same in seen))

    def test_another_word_in_a_timed_call_is_seen(self):
        # What to expect comes from pass, so its error shows in a block of main.
        for wrong in ("main", 3), ("pass", 3):
            _, seen = self.timed(wrong)
            self.assertIn(("main", False), seen)

    def test_controls_take_only_unchanged_functions(self):
        calls = {"a": {"x"}, "b": {"x", "y"}, "c": {"z"}}
        self.assertEqual(driver.controls(calls, {"x", "z"}), ["a", "c"])

    def test_other_controls_stop_before_the_clock(self):
        functions = {title(cell): ["changed"] for cell, _ in plan()}
        with (
            tempfile.TemporaryDirectory() as folder,
            mock.patch.object(sys, "argv", ["", "--out", folder + "/x", "--cpu", "0"]),
            mock.patch.object(driver, "BUILD", Path(folder)),
            mock.patch.object(driver, "built", dict),
            mock.patch.object(driver, "installed", dict),
            mock.patch.object(driver, "fresh_libraries", mock.MagicMock()),
            mock.patch.object(driver, "drive", return_value=functions) as drive,
            mock.patch.object(driver, "Session") as session,
        ):
            Path(folder, "unchanged").write_text("same\n")
            self.assertRaisesRegex(ValueError, "other controls", driver.main)
        session.assert_not_called()
        self.assertEqual([call.args[0] for call in drive.call_args_list], [None])

    def test_watch_notes_the_functions(self):
        watch = driver.Watch(SimpleNamespace(f=lambda x: x + 1, g=None))
        self.assertEqual((watch.f(1), watch.names), (2, {"f"}))

    def test_seeds_must_take_the_same_functions(self):
        with (
            mock.patch.object(driver, "run", lambda *a: [a[2]]),
            mock.patch.object(driver, "load", mock.MagicMock()),
        ):
            self.assertRaises(ValueError, driver.drive, None, plan(0), mock.MagicMock())

    def test_other_versions_are_refused(self):
        timed = "numpy", "scipy", "scikit-image"
        with tempfile.TemporaryDirectory() as folder, contextlib.chdir(folder):
            for path, text in (
                ("benchmarks/scipy_zoom/requirements.txt", REQUIREMENTS.read_text()),
                ("build/ndimage-zoom/compiler", "gcc 14\n"),
            ):
                Path(path).parent.mkdir(parents=True)
                Path(path).write_text(text)
            for other in (None, *timed):
                np, scipy, skimage = (
                    SimpleNamespace(__version__=PACKAGES[n] + ".1" * (n == other))
                    for n in timed
                )
                with mock.patch.multiple(driver, np=np, scipy=scipy, skimage=skimage):
                    if other is None:
                        self.assertEqual(driver.installed()["compiler"], "gcc 14")
                    else:
                        self.assertRaisesRegex(ValueError, other, driver.installed)

    def test_stale_builds_are_refused(self):
        names = [*driver.SOURCES, *driver.MODULES, *driver.NOTES]
        with tempfile.TemporaryDirectory() as folder, contextlib.chdir(folder):
            for name in names:
                Path(name).parent.mkdir(parents=True, exist_ok=True)
                Path(name).write_text(name)
            stamp = Path("build/ndimage-zoom/stamp")
            self.assertRaises(ValueError, driver.built)
            lines = [f"{digest(n.encode())}  {n}\n" for n in names]
            stamp.write_text("".join(lines))
            self.assertEqual(set(driver.built()), set(names))
            for name in names:  # any changed source or module
                Path(name).write_text("changed")
                self.assertRaises(ValueError, driver.built)
                Path(name).write_text(name)
            stamp.write_text("".join(lines[1:]))
            self.assertRaises(ValueError, driver.built)


if __name__ == "__main__":
    unittest.main()
