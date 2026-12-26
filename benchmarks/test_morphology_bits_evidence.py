"""The plan, the driver and the reader of the sessions with packed bits agree, and refuse what they should."""

import ast
import contextlib
import copy
import csv
import gzip
import io
import json
import os
import random
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest import mock

import morphology_bits_evidence as reader
import record
from morphology_bits_cells import (
    CONTROLS,
    ELSEWHERE,
    LONGEST,
    OTHERS,
    PAIRS,
    PARTS,
    PLACES,
    SEEDS,
    cells,
    inputs,
    plan,
    seconds,
    title,
)
from parts import HOST, load_parts, save
from trial import digest

sys.path.insert(0, str(Path(__file__).with_name("scipy_ndimage")))
import shift_half as shift
import unchanged
import unchanged_addresses as addresses

# The driver needs these only for the calls that the tests replace.
NEEDS = "cv2", "fill_voids", "numpy", "scipy", "scipy.ndimage", "skimage"
with mock.patch.dict(sys.modules, {n: mock.MagicMock() for n in NEEDS}):
    import morphology_bits as driver

ROOT = Path(__file__).resolve().parents[1]
CELLS = 176
CONTROL = title(CONTROLS[0])
SAME = "distance_transform_op", "rank_filter"
LISTED = "".join(f"{name}\n" for name in SAME)
ARTIFACTS = {
    **{name: "a" * 64 for name in (*driver.SOURCES, *driver.NOTES)},
    **reader.TIMED,
    "build/morphology/unchanged": digest(LISTED.encode()),
}


PACKAGES = {
    "scipy": "1.18.1",
    "opencv": "5.1.0",
    "scikit-image": "0.26.0",
    "fill-voids": "2.1.2",
}


def functions(cell):
    return [SAME[0]] if cell in CONTROLS else ["binary_erosion", SAME[0]]


def session(cpu):
    """A session with the fields that the reader takes from validated parts. One a day."""
    day = f"2026-12-{24 + reader.CPUS.index(cpu)}"
    return (
        cpu,
        [
            {
                "cpu": cpu,
                "exploratory": False,
                "utc_start": f"{day}T01:{i:02}:00Z",
                "utc_end": f"{day}T01:{i:02}:45Z",
                "revision": "abc",
                "schedstat": "thread-self",
                "artifacts": dict(ARTIFACTS),
                "packages": dict(PACKAGES),
                "unchanged": list(SAME),
                "functions": {title(c): functions(c) for c, _ in plan(i)},
                "libraries": {
                    f"build/morphology/fresh/nd_image-{arm}-s{seed}.so": {
                        "sha256": ARTIFACTS[f"build/morphology/nd_image-{arm}.so"]
                    }
                    for arm in driver.ARMS
                    for seed in SEEDS
                },
                "runs": {
                    key: {
                        "input_sha256": "i",
                        "output_sha256": "o",
                        "place": PLACES[seed] - ("mirrored" in name),
                        "inputs": reader.INPUTS[name],
                        "left_out": [],
                    }
                    for key, name, _, seed in reader.schedule(plan(i))
                },
            }
            for i in range(PARTS)
        ],
        0,
    )


def timed(key, names, seed):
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
        "baseline_ns_per_unit": 414.5,
        "candidate_ns_per_unit": 114.5,
        "median_speedup": 4,
        "repetitions": 1,
        "seed": seed,
        "units": 1,
    }
    return stats, rows


def forge(out, want):
    """The files of a completed part with these comparisons, on a host without other work."""
    out.mkdir()
    runs = {}
    for key, _, names, seed in want:
        stats, rows = timed(key, names, seed)
        runs[key] = stats | record.summarize(rows)
        with gzip.open(out / f"{key}.csv.gz", "wt", newline="", encoding="utf-8") as f:
            w = csv.DictWriter(f, fieldnames=rows[0].keys())
            w.writeheader()
            w.writerows(rows)
    quiet = {"ticks": 100, "foreign": 0.0, "peak": 0.0, "sibling": 0.0}
    quiet |= {"elapsed_ns": 10**9, "wait_ns": 0}
    manifest = session(11)[1][0] | {
        "status": "complete",
        "revision": "a" * 40,
        "changes": "",
        "windows": [quiet],
        "activity": quiet,
        "topology/thread_siblings_list": "11,27",
        "observed_cpus": ["cpu11", "cpu27"],
        "cpu_ticks_total_busy": {"cpu11": [100, 100], "cpu27": [100, 0]},
        "utc_start": "2026-12-24T00:00:00Z",
        "utc_end": "2026-12-24T00:00:01Z",
        "runs": runs,
    }
    for entry in manifest["libraries"].values():
        entry["text"] = ""
    (out / "manifest.json").write_text(json.dumps(manifest))


def functions_of(_module, name, _x, _extra):
    """What a call returns and takes from the module, without a module."""
    control = name in {c[0] for c in CONTROLS}
    return None, ["distance_transform_op" if control else "binary_erosion"]


class Parts(unittest.TestCase):
    def test_parts_are_the_plan(self):
        every = [(title(c), pair) for c, some in plan() for pair in some]
        self.assertEqual(len({name for name, _ in every}), CELLS)
        self.assertEqual(len(set(every)), CELLS * len(PAIRS) + len(ELSEWHERE))
        parts = [plan(i) for i in range(PARTS)]
        self.assertTrue(all(parts))
        found = [
            (title(c), pair) for part in parts for c, some in part for pair in some
        ]
        self.assertEqual(found, every)
        whole = {title(c): len(some) for c, some in plan()}
        for part in parts:
            # A part holds a comparison of two arms with all its seeds, as record.py requires.
            seeds = {}
            for key, *_, seed in reader.schedule(part):
                seeds.setdefault(key.rsplit("-s", 1)[0], []).append(seed)
            self.assertEqual({*map(tuple, seeds.values())}, {SEEDS})
            used = sum(seconds(c) * len(some) / whole[title(c)] for c, some in part)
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
            mock.patch.object(driver, "table", mock.MagicMock()),
            mock.patch.object(driver, "prepare", mock.MagicMock()),
            mock.patch.object(driver, "allocate", mock.MagicMock()),
            mock.patch.object(driver, "digest", lambda _: "i"),
            mock.patch.object(driver, "watched", functions_of),
            mock.patch.object(driver, "inputs", lambda _: 2),
        ):
            for part in (None, *range(PARTS)):
                names.clear()
                driver.drive(Session(), plan(part), mock.MagicMock(), SAME)
                want = [key for key, *_ in reader.schedule(plan(part))]
                self.assertEqual(names, want)
            # Other controls than planned stop it before the first time is taken.
            names.clear()
            for same in ([], ["zoom_shift"], [*SAME, "binary_erosion"]):
                with self.assertRaisesRegex(ValueError, "other controls"):
                    driver.drive(Session(), plan(), mock.MagicMock(), same)
            self.assertEqual(names, [])

    def test_the_archive_takes_every_name(self):
        # Its bootstrap is slow and does not look at names.
        fixed = mock.patch.object(record, "summarize", lambda _: {"median_speedup": 4})
        fixed.start()
        self.addCleanup(fixed.stop)
        for key, _, arms, seed in reader.schedule(plan()):
            record.comparison(key, *timed(key, arms, seed))
        # A hyphen in the first arm, another seed and arms in another order are refused.
        for name, arms, seed in (
            ("x-pass-alt-vs-again", ("pass-alt", "again"), 11),
            ("x-again-vs-pass", ("again", "pass"), 12),
            ("x-again-vs-pass", ("pass", "again"), 11),
        ):
            key = f"{name}-s{seed}"
            self.assertRaises(
                ValueError, record.comparison, key, *timed(key, arms, seed)
            )

    def test_the_archive_takes_a_part(self):
        """A forged part in a folder, as the driver writes it, through save and load_parts with their own checks."""
        number = min(range(PARTS), key=lambda i: len([*reader.schedule(plan(i))]))
        want = [*reader.schedule(plan(number))]
        with tempfile.TemporaryDirectory() as folder:
            out = Path(folder)
            forge(out / "0", want)
            save(out, 1, out / "good.tar.gz")
            found, excluded = load_parts(out / "good.tar.gz")
            self.assertEqual(excluded, [])
            self.assertEqual([[*m["runs"]] for m in found], [[w[0] for w in want]])
            # With only two of the seeds both refuse it
            shutil.rmtree(out / "0")
            forge(out / "0", [w for w in want if w[3] != SEEDS[-1]])
            with self.assertRaisesRegex(ValueError, "missing seed"):
                save(out, 1, out / "bad.tar.gz")
            save(out, 1, out / "unchecked.tar.gz", check=lambda files: files)
            with self.assertRaisesRegex(ValueError, "missing seed"):
                load_parts(out / "unchecked.tar.gz")

    def test_reader_refuses_a_missing_try(self):
        """A forged part with its excluded tries, through save and load_parts."""
        number = min(range(PARTS), key=lambda i: len([*reader.schedule(plan(i))]))
        with tempfile.TemporaryDirectory() as folder:
            out = Path(folder)
            forge(out / "0", [*reader.schedule(plan(number))])
            for tries in ((0, 1, 2), (0, 2), (1,)):
                shutil.rmtree(out / "rejected", ignore_errors=True)
                for turn in tries:
                    place = out / f"rejected/0-{turn}"
                    place.mkdir(parents=True)
                    found = {"status": "excluded", "reason": HOST[0]}
                    (place / "manifest.json").write_text(json.dumps(found))
                root = out / f"archive-{len(tries)}"
                root.mkdir()
                path = root / "morphology-bits-11.tar.gz"
                save(out, 1, path, check=lambda files: files)
                with (
                    self.subTest(tries=tries),
                    mock.patch.object(reader, "ROOT", root),
                    mock.patch.object(reader, "CPUS", (11,)),
                ):
                    if tries == (0, 1, 2):
                        [(cpu, parts, excluded)] = reader.sessions()
                        self.assertEqual((cpu, len(parts), excluded), (11, 1, 3))
                    else:
                        with self.assertRaisesRegex(ValueError, "try is missing"):
                            next(reader.sessions())

    def test_reader_takes_whole_sessions_only(self):
        good = [session(11), session(14)]
        artifacts, controls, found = reader.read(good, "abc")
        self.assertEqual(artifacts, ARTIFACTS)
        self.assertEqual(controls, sorted(map(title, CONTROLS)))
        self.assertEqual(len(found), 3 * CELLS + len(ELSEWHERE))
        for (_, base), rows in found.items():
            self.assertEqual(len(rows), 12 if base in ("stock", "again") else 6)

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
            parts[2]["artifacts"]["benchmarks/scipy_ndimage/bits.patch"] = "b" * 64

        def other_module(parts):
            next(iter(parts[0]["libraries"].values()))["sha256"] = "b" * 64

        def other_packages(parts):
            parts[3]["packages"] = {"scipy": "1.18.2"}

        def other_words(parts):
            next(iter(parts[0]["runs"].values()))["output_sha256"] = "x"

        def moved(parts):
            next(iter(parts[0]["runs"].values()))["place"] += 64

        def one_input(parts):
            next(iter(parts[0]["runs"].values()))["inputs"] = 1

        def left_out(parts):
            run = parts[0]["runs"][next(reader.schedule(plan(0)))[0]]
            run["left_out"], run["inputs"] = [3], run["inputs"] - 1

        def exploratory(parts):
            parts[1]["exploratory"] = True

        def changed_control(parts):
            part = next(p for p in parts if CONTROL in p["functions"])
            part["functions"][CONTROL] = ["binary_erosion"]

        def new_control(parts):
            part = parts[0]["functions"]
            part[next(iter(part))] = [SAME[0]]

        def no_functions(parts):
            part = next(p for p in parts if CONTROL in p["functions"])
            part["functions"][CONTROL] = []

        for spoil in (
            *(missing, twice, dropped, swapped, rebuilt, other_module, other_packages),
            *(other_words, moved, one_input, exploratory, changed_control, new_control),
            *(no_functions, left_out),
        ):
            bad = copy.deepcopy(good)
            spoil(bad[1][1])
            with self.subTest(spoil=spoil.__name__):
                self.assertRaises(ValueError, reader.read, bad, "abc")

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
            m["unchanged"].append("watershed_ift")

        def version(name):
            return lambda m: m["packages"].update({name: "9.9"})

        def another(name):
            """Another file in the stamp and in what ran, so that all parts still agree."""

            def change(m):
                m["artifacts"][name] = "b" * 64
                for path, entry in m["libraries"].items():
                    if Path(path).name.rpartition("-s")[0] == Path(name).stem:
                        entry["sha256"] = "b" * 64

            return change

        self.assertEqual({*reader.TIMED}, {*driver.MODULES, *driver.PYTHON})
        for path in (reader.MEMORY, reader.COUNTS):  # both are about the same build
            lines = json.loads(path.read_text())["stamp"]
            stamp = dict(reversed(line.split()) for line in lines)
            self.assertLessEqual(reader.TIMED.items(), stamp.items())
        for change, why in (
            *((another(n), f"{n} is not the file of this study") for n in reader.TIMED),
            (module, "not that of the build"),
            (listed, "not those of the build"),
            (version("scipy"), "another SciPy"),
            *(
                (version(n), f"another version of {n}")
                for n in PACKAGES
                if n != "scipy"
            ),
        ):
            self.assertRaisesRegex(ValueError, why, reader.read, spoiled(change), "abc")

    def test_reader_refuses_broken_records(self):
        """One change at a time, each with the reason that the reader must give."""

        def all_parts(change):
            def spoil(found):
                for _, parts, _ in found:
                    for m in parts:
                        change(m)

            return spoil

        def first(change):
            return lambda found: change(found[0][1][0])

        def second_session(found):
            for m in found[1][1]:
                m["packages"]["numpy"] = "9.9"

        def times(start, end, parts=range(PARTS)):
            """Other times for parts of the second session."""

            def spoil(found):
                for i in parts:
                    found[1][1][i].update(utc_start=start, utc_end=end)

            return spoil

        def the_same_time(found):
            for a, b in zip(found[0][1], found[1][1], strict=True):
                b.update(utc_start=a["utc_start"], utc_end=a["utc_end"])

        early = "a part began before the session before it had ended"
        last = f"2026-12-24T01:{PARTS - 1:02}"

        def another_entry(found):
            m = found[0][1][1]
            path = next(iter(m["libraries"]))
            m["libraries"][path] = m["libraries"][path] | {"size": 1}

        def strange(m):
            m["libraries"]["build/other-s11.so"] = {"sha256": "b" * 64}

        def mirrored(at):
            def change(m):
                for key, run in m["runs"].items():
                    if "-mirrored-" in key:
                        run["place"] = at

            return change

        for spoil, why in (
            (first(lambda m: m["functions"].popitem()), "functions of each call"),
            (lambda found: found[0][1].pop(), "^parts$"),
            (first(lambda m: m.update(revision="xyz")), "wrong revision"),
            # Only the beginning is that of the study
            (all_parts(lambda m: m.update(revision="abcd")), "wrong revision"),
            (all_parts(mirrored(77)), "mirrored.*place of the image"),
            # The place of an image that is not mirrored
            (all_parts(mirrored(PLACES[SEEDS[0]])), "mirrored.*place of the image"),
            (first(lambda m: m.update(schedstat="none")), "scheduler counters"),
            (first(strange), "unexpected module"),
            (another_entry, "changed"),
            (all_parts(lambda m: m["libraries"].popitem()), "one copy of each module"),
            (second_session, "the sessions differ in build"),
            (the_same_time, early),
            (times("2026-12-23T01:00:00Z", "2026-12-23T01:00:45Z"), early),
            (times(f"{last}:44Z", f"{last}:59Z", [7]), early),  # one part, one second
        ):
            found = [session(11), session(14)]
            reader.read(found, "abc")
            spoil(found)
            with self.assertRaisesRegex(ValueError, why):
                reader.read(found, "abc")
        with (
            mock.patch.object(reader, "LAYOUTS", 5),
            self.assertRaisesRegex(ValueError, "runs per comparison"),
        ):
            reader.read([session(11), session(14)], "abc")
        found = [session(11), session(14)]
        times(f"{last}:45Z", f"{last}:59Z", [7])(
            found
        )  # the clock counts whole seconds
        reader.read(found, "abc")

    def test_the_committed_sources_made_what_was_timed(self):
        now = {name: digest((ROOT / name).read_bytes()) for name in driver.SOURCES}
        reader.committed(ROOT, now | {"build/morphology/compiler": "0" * 64})
        for name in now:
            with self.assertRaisesRegex(ValueError, Path(name).name):
                reader.committed(ROOT, now | {name: "0" * 64})


def rows(values):
    """Runs with these gains. "of" is the session, the seed and the arm in the reader."""
    return [
        {"median_speedup": x, "bootstrap_95": [x, x], "of": i}
        for i, x in enumerate(values)
    ]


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
            self.assertEqual(reader.judge(some, True), want and "control")
            edge = rows(0.95 if i in lost else 2 for i in range(12))
            self.assertEqual(reader.judge(edge), "")

    def test_each_run_is_judged_against_the_faster_baseline(self):
        again, stock = rows((2, 3, 0.9, 2)), rows((3, 2, 2, 0.8))
        found = reader.faster({("x", "again"): again, ("x", "stock"): stock}, "x")
        self.assertEqual([r["median_speedup"] for r in found], [2, 2, 0.9, 0.8])
        for other in (stock[::-1], [stock[1], stock[0], *stock[2:]]):
            with self.assertRaisesRegex(ValueError, "x: runs of other pairs"):
                reader.faster({("x", "again"): again, ("x", "stock"): other}, "x")

        def marks(again, stock, build=(1,) * 6, controls="", name="x"):
            """`build` has the runs of stock against `again`, which excuse nothing."""
            found = {
                (name, "again"): again,
                (name, "stock"): stock,
                (name, "build"): build,
            }
            cells = {key: rows(values) for key, values in found.items()}
            return [(base, mark) for _, base, _, mark in reader.losses(cells, controls)]

        good, bad = (2,) * 12, (0.9, 0.9, *(2,) * 10)
        for case, want in (
            ((good, good), []),
            ((bad, good), [("the faster one", "BLOCKS")]),
            ((good, bad), [("the faster one", "BLOCKS")]),
            # That `again` is slower than the wheel too is no excuse
            ((good, bad, (0.9,) * 6), [("the faster one", "BLOCKS")]),
            # One loss against each baseline, in two runs of a session
            (((0.9, *(2,) * 11), (2, 0.9, *(2,) * 10)), [("the faster one", "BLOCKS")]),
            (((0.9, *(2,) * 11), (0.9, *(2,) * 11)), [("the faster one", "accident")]),
            # Only `again` runs the same machine code in a control
            ((good, good, (1,) * 6, "x"), []),
            ((bad, good, (1,) * 6, "x"), [("again", "control")]),
            ((good, bad, (0.9,) * 6, "x"), [("stock", "BLOCKS")]),
            ((good, (0.9, *(2,) * 11), (1,) * 6, "x"), [("stock", "accident")]),
        ):
            self.assertEqual(marks(*case), want, case)
        # A loss that the plan names has a limit of its own
        for name, limit in reader.EXPECTED.items():
            for value, want in (
                (1.0, []),
                (limit + 0.01, [("the faster one", "expected")]),
                (limit - 0.01, [("the faster one", "BLOCKS")]),
            ):
                self.assertEqual(marks((value,) * 12, good, name=name), want, name)
            one = (limit - 0.01, *(0.92,) * 11)
            want = [("the faster one", "expected")]
            self.assertEqual(marks(one, good, name=name), want, name)

    def test_plan_names_real_comparisons(self):
        names = {title(c) for c in cells()}
        self.assertLessEqual({*reader.PRIMARY, *map(title, CONTROLS)}, names)
        self.assertLessEqual({*reader.LEAST.values()}, names)
        self.assertLessEqual({*reader.EXPECTED}, names)
        self.assertFalse({*reader.PRIMARY} & {*map(title, CONTROLS)})
        self.assertEqual({c[0] for c in cells()} - {*driver.CALLS}, set())
        self.assertEqual({(lib, c[0]) for lib, c in ELSEWHERE}, {*driver.ELSEWHERE})
        self.assertEqual({lib for lib, _ in ELSEWHERE}, {*OTHERS})
        self.assertLessEqual({c for _, c in ELSEWHERE}, {*cells()})
        self.assertIn(reader.BUILD, PAIRS)
        self.assertEqual({*PLACES}, {*SEEDS})
        self.assertTrue(all(0 <= p < 4096 and p % 16 == 0 for p in PLACES.values()))

    def test_a_primary_must_pass_its_limit_in_every_run(self):
        def found(more):
            return {
                (name, base): [
                    {"median_speedup": 99, "bootstrap_95": [limit + more, 100], "of": 0}
                    for _ in range(12)
                ]
                for name, limit in reader.PRIMARY.items()
                for base in ("again", "stock")
            }

        every = [(name, base) for name in reader.PRIMARY for base in ("again", "stock")]
        self.assertEqual(reader.primaries(found(0.01))[1], [])
        self.assertEqual(reader.primaries(found(0))[1], [*reader.PRIMARY])
        for key in every:
            some = found(0.01)
            some[key][7]["bootstrap_95"][0] = reader.PRIMARY[key[0]]
            self.assertEqual(reader.primaries(some)[1], [key[0]])

    def test_another_split_into_parts_pairs_the_same_runs(self):
        """Three pairs of every comparison in one part and the others in the next one."""
        whole = plan()

        def split(part):
            return [(c, some[3:] if part else some[:3]) for c, some in whole]

        with (
            mock.patch.object(reader, "plan", split),
            mock.patch.object(reader, "PARTS", 2),
            mock.patch.dict(globals(), plan=split, PARTS=2),
        ):
            found = reader.read([session(11), session(14)], "abc")[2]
        want = [
            (n, seed, arm)
            for n in range(2)
            for seed in SEEDS
            for arm in ("pass", "pass-alt")
        ]
        for name in reader.PLANNED:
            for base in ("again", "stock"):
                self.assertEqual([r["of"] for r in found[name, base]], want)

    def test_the_plan_states_the_limits(self):
        text = (ROOT / "benchmarks/morphology-bits-plan.md").read_text()
        for name, limit in reader.PRIMARY.items():
            self.assertTrue(f"| `{name}` | {limit:g} |" in text, name)
        self.assertTrue(f"the {CELLS} comparisons" in text)
        self.assertTrue(f"in {PARTS} [parts]" in text)


class Study(unittest.TestCase):
    def test_the_study_has_a_place_for_each_table(self):
        study = (ROOT / reader.STUDY).read_text()
        row = {
            "median_speedup": 2,
            "baseline_ns_per_unit": 1.5,
            "candidate_ns_per_unit": 0.75,
            "bootstrap_95": [2, 3],
            "of": 0,
        }
        full = {
            (title(cell), base): [row, row | {"median_speedup": 3}]
            for cell, some in plan()
            for base, _ in some
        }
        done = reader.filled(study, full)
        self.assertEqual(reader.filled(done, full), done)
        if reader.REVISION == "pending":  # no numbers before the sessions
            self.assertEqual(reader.filled(study), study)
        self.assertEqual(reader.filled(done), reader.filled(study))
        some = {
            "elsewhere": "| 1.500 to 1.500 | 0.750 to 0.750 |",
            "baselines": f"not slower than the wheel in any of the {CELLS}",
            "kept": "is 2.00 to 3.00 times faster",
            "repeated": "is 2.00 to 3.00 times faster if 256 images take turns",
            "losses": "No run was below 0.95.",
            "primary": "were 2.00 to 3.00 times faster, and nothing more is claimed",
            "memory": "| One erosion, 4096 x 4096 |",
            "costs": "| 1 x 1, erosion, cross given |",
        }
        for name, text in reader.tables(full).items():
            self.assertIn(text, done)
            self.assertIn(some.get(name, "| 2.00 to 3.00 |"), text)
            self.assertNotIn("…", text)
            for bad in (
                study.replace(f"<!-- {name} -->", ""),
                study.replace(f"<!-- end of {name} -->", ""),
                study + f"<!-- {name} -->\n",
                # This would cut the text after the table.
                study + f"\n<!-- end of {name} -->",
                # The end comes before the beginning
                f"\n<!-- end of {name} -->\n"
                + study.replace(f"\n<!-- end of {name} -->", ""),
            ):
                with self.assertRaisesRegex(ValueError, f"place of {name}"):
                    reader.filled(bad, full)

    def test_a_gain_is_that_against_the_faster_baseline(self):
        row = {
            "median_speedup": 9,
            "baseline_ns_per_unit": 9,
            "candidate_ns_per_unit": 1,
            "bootstrap_95": [9, 9],
            "of": 0,
        }
        full = {
            (title(cell), base): [row, row | {"of": 1}]
            for cell, some in plan()
            for base, _ in some
        }
        name = reader.LEAST["1 x 1, erosion, cross given by the caller"]
        for base in ("again", "stock"):
            text = reader.tables(full | {(name, base): rows((0.7, 0.8))})["least"]
            self.assertIn("| 0.70 to 0.80 |", text, base)

    def test_the_reader_says_where_again_is_slower_than_the_wheel(self):
        for gains, want in (
            ((0.9, 0.9, 1, 1, 1, 1), 1),
            ((0.9, 1, 1, 0.9, 1, 1), None),  # one run in each session
            ((0.95, 0.95, 0.95, 1, 1, 1), None),
            ((1, 1, 1, 0.8, 1, 0.9), 1),
        ):
            found = reader.slower(
                {("x", "build"): rows(gains), ("x", "stock"): rows((0.5,) * 6)}
            )
            self.assertEqual(found, {} if want is None else {"x": want}, gains)
        row = {
            "median_speedup": 2,
            "baseline_ns_per_unit": 1.5,
            "candidate_ns_per_unit": 0.75,
            "bootstrap_95": [2, 3],
            "of": 0,
        }
        full = {
            (title(cell), "build" if (base, new) == reader.BUILD else base): [row] * 6
            for cell, some in plan()
            for base, new in some
        }
        full["erosion-64x64-blobs", "build"] = rows((0.8, 0.8, 0.8, 0.9, 0.9, 0.9))
        full["fill-holes-64x64-blobs", "build"] = rows((0.7,) * 6)
        text = reader.tables(full)["baselines"]
        self.assertIn(f"in 2 of the {CELLS} comparisons", text)
        self.assertIn("The lowest median is 0.70", text)
        self.assertIn("`fill-holes-64x64-blobs`", text)

    def test_the_whole_reader_runs(self):
        """main() on two made-up sessions, without a fault and with one at a time."""

        def made(change=None):
            found = [session(11), session(14)]
            for _, parts, _ in found:
                for part in parts:
                    for run in part["runs"].values():
                        run |= {
                            "median_speedup": 99,
                            "bootstrap_95": [98, 100],
                            "baseline_ns_per_unit": 9.9,
                            "candidate_ns_per_unit": 0.1,
                        }
            if change:
                change(found)
            return found

        def result(found, *options):
            with (
                mock.patch.object(reader, "sessions", lambda: found),
                mock.patch.object(reader, "REVISION", "abc"),
                mock.patch.object(reader, "ROOT", place / "benchmarks/evidence"),
                mock.patch.object(reader, "committed", lambda *_: None),
                mock.patch.object(sys, "argv", ["reader", *options]),
                contextlib.redirect_stdout(io.StringIO()) as text,
            ):
                reader.main()
            return text.getvalue()

        def lose(key, *cpus, seeds=SEEDS[:2]):
            def change(found):
                for cpu, parts, _ in found:
                    for part in parts:
                        for name, run in part["runs"].items():
                            if cpu in cpus and any(
                                name == f"ndimage-{key}-s{s}" for s in seeds
                            ):
                                run |= {"median_speedup": 0.9, "bootstrap_95": [0.8, 1]}

            return change

        with tempfile.TemporaryDirectory() as folder:
            place = Path(folder)
            (place / "docs").mkdir()
            study = place / reader.STUDY
            study.write_text((ROOT / reader.STUDY).read_text())
            text = result(made(), "--fill", "--show")
            self.assertIn("again slower than stock in 0 of", text)
            self.assertIn(
                "0 accidents, 0 losses in controls, 0 expected, 0 blocking",
                text,
            )
            self.assertNotIn("…", study.read_text())
            result(made())  # the study has these tables now
            name = title(next(c for c in cells() if c not in CONTROLS))
            self.assertIn("No run was below 0.95.", study.read_text())
            slow = made(lose(f"{name}-stock-vs-again", 11))
            self.assertRaisesRegex(ValueError, "use --fill", result, slow)
            text = result(slow, "--fill")
            self.assertIn("again slower than stock in 1 of", text)
            self.assertIn("slower than the wheel in 1 of", study.read_text())
            one = made(lose(f"{name}-again-vs-pass", 11, 14, seeds=SEEDS[:1]))
            self.assertRaisesRegex(ValueError, "use --fill", result, one)
            self.assertIn("1 accidents", result(one, "--fill"))
            text = study.read_text()  # the loss, and its place among the lowest gains
            self.assertIn(f"| `{name}` | the faster one | 0.90 to 99.00 |", text)
            self.assertIn(f"| `{name}` | 0.90 to 99.00 |", text)
            result(one)
            study.write_text(
                text.replace(f"| `{name}` | the faster", "| `other` | the faster")
            )
            self.assertRaisesRegex(ValueError, "use --fill", result, one)
            study.write_text(text)
            named = min(reader.EXPECTED, key=reader.EXPECTED.__getitem__)
            loss = made(lose(f"{named}-again-vs-pass", 11))
            self.assertIn("1 expected, 0 blocking", result(loss, "--fill"))
            self.assertIn(f"| `{named}` | the faster one | 0.90", study.read_text())
            same = made(lose(f"{CONTROL}-again-vs-pass", 11))
            self.assertIn("1 losses in controls", result(same, "--fill"))
            wheel = made(lose(f"{CONTROL}-stock-vs-pass", 11))
            self.assertRaisesRegex(ValueError, "blocking", result, wheel, "--fill")
            for base in ("again", "stock"):
                bad = made(lose(f"{name}-{base}-vs-pass", 14))
                self.assertRaisesRegex(ValueError, "blocking", result, bad, "--fill")
            low = made(
                lose(f"{next(iter(reader.PRIMARY))}-again-vs-pass", 11, seeds=SEEDS[:1])
            )
            # A primary comparison that misses its limit is in the study, by its name
            self.assertRaisesRegex(ValueError, "use --fill", result, low)
            first, limit = next(iter(reader.PRIMARY.items()))
            text = result(low, "--fill")
            self.assertIn(f"missed their limit: {first}", text)
            text = study.read_text()
            self.assertIn(f"**`{first}` missed the limit of {limit:g}**", text)
            self.assertIn("were 0.90 to 99.00 times faster", text)
            self.assertIn("In 5 of the 6 primary comparisons", text)
            result(low)
            text = result(made(), "--fill")
            self.assertNotIn("missed", text + study.read_text())
            self.assertIn("In 6 of the 6 primary comparisons", study.read_text())

    def test_the_study_counts_what_the_sources_have(self):
        """The numbers of the study that need no measurement."""
        study = (ROOT / reader.STUDY).read_text()
        source = ast.parse((ROOT / "tests/morphology_bits.py").read_text())
        values = {
            ast.unparse(n.targets[0]): n.value
            for n in source.body
            if isinstance(n, ast.Assign)
        }
        types, defects = values["TYPES"], values["DEFECTS"]
        if not isinstance(types, ast.ListComp) or len(types.generators) != 1:
            self.fail("expected a single comprehension in TYPES")
        codes = types.generators[0].iter
        if not isinstance(codes, ast.Constant) or not isinstance(codes.value, str):
            self.fail("expected a string of dtype codes in TYPES")
        if not isinstance(defects, ast.Tuple):
            self.fail("expected a tuple of DEFECTS")
        self.assertIn(f"plants {len(defects.elts)} errors", study)
        self.assertIn(f"0 to 6 dimensions, {len(codes.value)} types", study)
        patch = (ROOT / "benchmarks/scipy_ndimage/bits.patch").read_text().splitlines()
        added, removed = (
            sum(x.startswith(s) and not x.startswith(3 * s) for x in patch)
            for s in "+-"
        )
        self.assertIn(f"adds {added} lines and removes {removed}", study)

    def test_the_records_are_about_these_patches(self):
        """The study has two tables from them, which the test of all places checks."""
        source = ast.parse((ROOT / "tests/morphology_bits.py").read_text())
        values = {
            ast.unparse(n.targets[0]): n.value
            for n in source.body
            if isinstance(n, ast.Assign)
        }
        peaks = ast.literal_eval(values["PEAKS"])
        self.assertEqual([" ".join(map(str, x)) for x in peaks], [*reader.PEAKS])
        self.assertEqual(ast.literal_eval(values["MEASURED"]), reader.MEASURED)
        self.assertLessEqual({*reader.COUNTED}, {title(c) for c in cells()})

        def stamp(name):
            def change(m):
                m["stamp"] = [f"x{x}" if x.endswith(name) else x for x in m["stamp"]]

            return change

        for path, calls, runs in (
            (reader.MEMORY, reader.PEAKS, 3),
            (reader.COUNTS, reader.COUNTED, 1),
        ):
            good = json.loads(path.read_text())
            self.assertEqual([*reader.checked(good, calls, runs)], [*calls])
            for change, why in (
                *(
                    (stamp(name), f"not about this {name}")
                    for name in ("documented.patch", "bits.patch", "main.sha256")
                ),
                (lambda m: m["packages"].update(scipy="1.18.0"), "another SciPy"),
                (lambda m: m["calls"].pop(), "other calls"),
                (lambda m: m["calls"][0].update(call="x"), "other calls"),
                (lambda m: m["calls"][1]["found"]["again"].pop(), "builds or runs"),
                (lambda m: m["calls"][2]["found"].pop("main"), "builds or runs"),
            ):
                bad = copy.deepcopy(good)
                change(bad)
                with self.assertRaisesRegex(ValueError, why):
                    reader.checked(bad, calls, runs)


# A loop that GCC aligns, between two functions
SOURCE = """
int before(int x) { return x * 3 + 1; }
long loop(const int *p, long n) { long s = 0; for (long i = 0; i < n; i++) s += p[i] ^ i; return s; }
int after(int x) { return x * 5 - 2; }
"""


class Shift(unittest.TestCase):
    def test_moves_every_function(self):
        with tempfile.TemporaryDirectory() as folder:
            place = Path(folder)
            (place / "f.c").write_text(SOURCE)

            def gcc(*given):
                subprocess.run(["gcc", "-O2", "-fPIC", *given], check=True, cwd=folder)

            gcc("-c", "f.c", "-o", "old.o")
            gcc("-S", "f.c", "-o", "f.s")
            old, text = shift.offsets(place / "old.o"), (place / "f.s").read_text()
            self.assertEqual(set(old), {"before", "loop", "after"})
            (place / "moved.s").write_text(shift.moved(text, old))
            gcc("-c", "moved.s", "-o", "new.o")
            new = shift.offsets(place / "new.o")
            shift.check(old, new)
            self.assertRaises(ValueError, shift.check, old, old)
            self.assertRaises(ValueError, shift.check, old, new | {"after": 1})
            self.assertRaises(ValueError, shift.moved, text, {"missing": 0})


# Assembly, because every GCC makes the same bytes of it. LISTING is what LLVM's llvm-objdump prints for
# them, since CI's unit job has no LLVM. tests/morphology_bits.py --tool compares it with the real
# one, and has many more cases, in C. The numbers in the comments are bytes after the address.
ASSEMBLY = """
.macro function name
.type \\name, @function
\\name:
.endm
.macro return name
ret
.size \\name, .-\\name
.endm
.macro variable name, size
.type \\name, @object
.size \\name, \\size
\\name:
.endm
.globl jump
function jump
leal 1(%rdi), %edi
jmp near
.size jump, .-jump
.globl pointer
function pointer
leaq table(%rip), %rax
return pointer
.globl one
function one
cmpltsd limit(%rip), %xmm0  # 1
return one
.globl two
function two
cmpw $1000, two_bytes(%rip)  # 2
return two
.globl four
function four
cmpl $100000, four_bytes(%rip)  # 4
return four
.globl other
function other
movl others(%rip), %eax
return other
.globl thread
function thread
leaq level@tlsgd(%rip), %rdi
return thread
.skip {MOVED}, 0x90
function near
imull $7, %edi, %eax
addl ${NEAR}, %eax
return near
.section .rodata.cst8, "aM", @progbits, 8
limit: .double {LIMIT}
.section .data.rel.ro, "aw"
variable table, 8
.quad jump
.data
variable before, 8
.quad 1
variable two_bytes, 2
.word {TWO}
variable between, 6
.skip 6
variable four_bytes, 4
.long {FOUR}
.section .tdata, "awT"
variable level, 4
.long {THREAD}
"""
SECOND = """
.data
.globl others
.type others, @object
.size others, 4
others: .long {OTHER}
"""
VALUES = {
    "MOVED": 1,
    "NEAR": 3,
    "LIMIT": 1.5,
    "TWO": 2,
    "FOUR": 4,
    "THREAD": 5,
    "OTHER": 6,
}
LISTING = """
Disassembly of section .text:
0: 8d 7f 01  leal 0x1(%rdi), %edi
3: eb {jump:02x}  jmp 0x{at:x} <near>
5: 48 8d 05 00 00 00 00  leaq (%rip), %rax  # 0xc <pointer+0x7>
c: c3  retq
d: f2 0f c2 05 00 00 00 00 01  cmpltsd (%rip), %xmm0  # 0x16 <one+0x9>
16: c3  retq
17: 66 81 3d 00 00 00 00 e8 03  cmpw $0x3e8, (%rip)  # imm = 0x3E8
  # 0x20 <two+0x9>
20: c3  retq
21: 81 3d 00 00 00 00 a0 86 01 00  cmpl $0x186a0, (%rip)  # imm = 0x186A0
  # 0x2b <four+0xa>
2b: c3  retq
2c: 8b 05 00 00 00 00  movl (%rip), %eax  # 0x32 <other+0x6>
32: c3  retq
33: 48 8d 3d 00 00 00 00  leaq (%rip), %rdi  # 0x3a <thread+0x7>
3a: c3  retq
{at:x}: 6b c7 07  imull $0x7, %edi, %eax
{add:x}: 83 c0 {near:02x}  addl $0x{near:x}, %eax
{end:x}: c3  retq
"""


def assembled(place, new):
    """The objects of both files, and beside each the listing that is recorded for it."""
    place.mkdir()
    values = VALUES | new
    at = 0x3B + values["MOVED"]
    lines = LISTING.format(
        jump=at - 5, at=at, add=at + 3, end=at + 6, near=values["NEAR"]
    )
    for name, text, listed in (("f", ASSEMBLY, lines), ("others", SECOND, "")):
        (place / f"{name}.s").write_text(text.format(**values))
        subprocess.run(["gcc", "-c", f"{name}.s"], check=True, cwd=place)
        (place / f"{name}.o.txt").write_text(listed)
    return lines


def pretend(place, version):
    """An llvm-objdump that says it has this version, and prints the listing beside the object."""
    tool = place / "llvm-objdump"
    tool.write_text(
        f'#!/bin/sh\nif [ "$1" = --version ]; then echo "{version}"; else cat "$3.txt"; fi\n'
    )
    tool.chmod(0o755)
    return mock.patch.dict(os.environ, PATH=f"{place}:{os.environ['PATH']}")


class Addresses(unittest.TestCase):
    """A changed function is found behind an address too, and one that only moved is no change."""

    def test_an_incomplete_listing_cannot_match_itself(self):
        image = object.__new__(addresses.Object)
        image.data = [b"\xeb\x01\xc3\x90\xc3"]
        image.names, image.links = [".text"], {}
        image.places = [("next", addresses.FUNCTION, 0, 2, 3)]
        image.code = {".text": {0: (2, image.data[0][:2], "jmp\t0x3")}}

        def describe():
            return image.function("start", addresses.FUNCTION, 0, 0, 2)

        # The jump lands one byte inside the next function.
        self.assertEqual(describe(), (b"\xeb\x00", [(1, 1, "next", 1)]))
        image.code[".text"].clear()
        self.assertNotEqual(describe(), describe())

    def test_relocation_bytes_after_a_displacement(self):
        for prefix, width in ((b"\x80\x3d", 1), (b"\x66\x81\x3d", 2), (b"\x81\x3d", 4)):
            with self.subTest(width=width):
                raw = (
                    prefix
                    + (37).to_bytes(4, "little")
                    + (127).to_bytes(width, "little")
                )
                target = len(raw) + 37
                text = f"cmp\t$0x7f, 0x25(%rip) # {target:#x}"
                self.assertEqual(
                    addresses.distance(raw, text, len(raw)), (len(prefix), 4, target)
                )

    def test_ambiguous_names_are_rejected(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            obj = root / "a.o"
            obj.touch()
            listing = "Disassembly of section .text:\n 0: c3\tretq\n"
            (root / "a.o.txt").write_text(2 * listing)
            with (
                pretend(root, "LLVM version 23.1.5"),
                self.assertRaisesRegex(ValueError, "two sections"),
            ):
                addresses.instructions(obj)
            (root / "b.o").touch()
            first = SimpleNamespace(functions={"f": (b"x", [])}, variables=[])
            second = SimpleNamespace(functions={}, variables=[("f", 1)])
            for other, reason in (
                (first, "two functions"),
                (second, "function and a variable"),
            ):
                with (
                    mock.patch.object(addresses, "Object", side_effect=[first, other]),
                    self.assertRaisesRegex(ValueError, reason),
                ):
                    addresses.load(root)

    def test_data_dependencies_follow_the_initial_value(self):
        image = object.__new__(addresses.Object)
        image.names = [".text", ".data"]
        image.data = [b"", b"\x01"]
        image.links = {}
        image.symbols = [("counter", addresses.OF_THREAD, 1, 0, 1)]
        with (
            mock.patch.object(addresses, "instructions", return_value={}),
            mock.patch.object(unchanged.Object, "__init__", return_value=None),
        ):
            addresses.Object.__init__(image, Path("tls.o"))
        self.assertEqual(image.variables, [("counter", (1, b"\x01"))])
        self.assertEqual(
            image.goal((0, 1, 0, 0), 4, "f"), (("counter", (1, b"\x01")), 0)
        )

        def outside():
            return image.first("x", addresses.VARIABLE, 2, 0, 1)

        self.assertNotEqual(outside(), outside())
        image.symbols = [("bss", addresses.VARIABLE, 1, 0, 8)]
        image.data[1] = b""
        self.assertEqual(image.variable(1, 0)[-1], [8])
        image.names = ["", ".text"]
        image.places = [("foo", addresses.FUNCTION, 1, 0, 4)]
        image.symbols = [("label", 0, 1, 1, 0)]
        self.assertEqual(image.goal((0, 1, 0, 0), 4, "f"), ("foo", 1))
        table = SimpleNamespace(
            functions={"f": (b"x", [])}, variables=[("v", [(0, "f")])]
        )
        with (
            tempfile.TemporaryDirectory() as folder,
            mock.patch.object(addresses, "Object", return_value=table),
        ):
            root = Path(folder)
            (root / "a.o").touch()
            self.assertEqual(addresses.load(root)["v"][1], [(0, None, "f", 0)])

    def test_finds_changes_behind_addresses(self):
        methods = "four", "jump", "one", "other", "pointer", "thread", "two"
        table = "".join(f'{{"{n}", (PyCFunction){n},\n' for n in methods)
        with tempfile.TemporaryDirectory() as folder:
            place = Path(folder)
            assembled(old := place / "old", {})
            for (
                new,
                gone,
                pinned,
            ) in (  # what must count as changed, and what the pinned tool says
                ({}, set(), set()),
                ({"MOVED": 16}, set(), {"jump"}),  # it only moved
                ({"NEAR": 5}, {"jump", "pointer"}, set()),
                ({"LIMIT": 2.5}, {"one"}, set()),
                ({"TWO": 1000}, {"two"}, set()),
                ({"FOUR": 100000}, {"four"}, set()),
                ({"THREAD": 7}, {"thread"}, set()),
                ({"OTHER": 7}, {"other"}, set()),
            ):
                with self.subTest(new), pretend(place, "LLVM version 23.1.5"):
                    assembled(found := place / "-".join(["new", *new]), new)
                    one = addresses.Object(found / "f.o")
                    code = one.data[one.names.index(".text")]
                    for at, (end, raw, _) in one.code[".text"].items():
                        self.assertEqual(code[at:end], raw, "listed for other bytes")
                    self.assertEqual(
                        addresses.listed(old, found, table), sorted({*methods} - gone)
                    )
                    less = unchanged.unchanged(
                        *map(unchanged.load, (old, found)), unchanged.methods(table)
                    )
                    self.assertEqual(less, sorted({*methods} - pinned))

    def test_a_goal_that_it_cannot_read_is_an_error(self):
        call, load_ = b"\xe8\5\0\0\0", b"\x67\x8b\5\5\0\0\0"
        for raw, text, want in (
            (call, "callq\t0xa <f+0xa>", (1, 4, 10)),
            (b"\xeb\3", "jmp\t0x5", (1, 1, 5)),
            (b"\xff\xd0", "callq\t*%rax", None),
            (b"\xff\x60\x10", "jmpq\t*0x10(%rax)", None),
            (b"\x90", "nop", None),
            (load_, "movl\t0x5(%eip), %eax  # 0xc <f+0xc>", (3, 4, 12)),
        ):
            self.assertEqual(addresses.distance(raw, text, len(raw)), want, text)
        for raw, text in (
            (call, "callq\ta <f+0xa>"),  # without 0x, as another objdump writes it
            (b"\xeb\3", "jmp\t5"),
            (b"\x74\3", "je\t5 <f+0x5>"),
            (b"\xe2\3", "loop\t5"),
            (b"\xc7\xf8\5\0\0\0", "xbegin\tb"),
            (call, "callq\t0xb"),  # another goal than the bytes say
            (load_, "movl\t0x5(%eip), %eax"),
            (b"\x8b\5\5\0\0\0", "movl\t0x5(%rip), %eax"),
        ):
            with self.subTest(text), self.assertRaises(ValueError):
                addresses.distance(raw, text, len(raw))

    def test_another_objdump_is_an_error(self):
        listed = (
            "Disassembly of section .text:\n\n0000000000000000 <f>:\n 0: c3\tretq\n"
        )
        with tempfile.TemporaryDirectory() as folder:
            place = Path(folder)
            (place / "f.c").write_text("int f(int x) { return x + 1; }")
            subprocess.run(["gcc", "-c", "f.c"], check=True, cwd=place)
            with mock.patch.dict(os.environ, PATH=folder):  # there is none
                self.assertRaises(FileNotFoundError, addresses.load, place)
            llvm = "LLVM version 23.1.5"
            (place / "f.o.txt").write_text(listed)
            with pretend(place, llvm):
                self.assertEqual(list(addresses.load(place)), ["f"])
            for version, text, why in (
                ("GNU objdump (GNU Binutils) 2.44", listed, "not that of LLVM"),
                (llvm, "", "no instruction"),
            ):
                (place / "f.o.txt").write_text(text)
                with pretend(place, version), self.assertRaisesRegex(ValueError, why):
                    addresses.load(place)


class Driver(unittest.TestCase):
    def test_inputs_make_64_mib_or_are_256(self):
        for call, shape, kind, want in (
            ("erosion", (1, 1), "noise", 256),
            ("erosion", (512, 512), "blobs", 256),
            ("propagation", (512, 512), "blobs", 128),  # and as many arrays with seeds
            ("erosion", (512, 512), "blobs-f8", 32),
            ("erosion", (512, 512), "blobs-strided", 256),
            ("erosion", (3, 512, 512), "blobs", 128),  # 85.3, and then a power of two
            ("erosion", (2048, 2048), "blobs", 16),
            ("erosion", (8192, 8192), "blobs", 1),
        ):
            self.assertEqual(inputs((call, shape, kind)), want, (call, shape, kind))
        # Half a round is a whole number of inputs. One comparison repeats a single input.
        few = {k: n for k, n in reader.INPUTS.items() if n < 16}
        self.assertEqual(few, {"dilation-full-one-64x64-noise": 1})

    def test_every_input_is_checked_and_taken_in_turn(self):
        """run() with images that are numbers, and arms that only note what they get."""
        cell, arms = ("erosion", (2048, 2048), "blobs"), ("stock", "again", "pass")
        pairs = ("again", "pass"), ("stock", "pass")
        seen, wrong = [], set()

        def call(module, x, _):
            seen.append((module, x.number))
            return x.number + (
                (module, len(seen)) in wrong or (module, x.number) in wrong
            )

        def image(_cell, _seed, i=0):
            one = SimpleNamespace(number=i, size=4, tobytes=lambda: bytes([i]))
            one.ctypes = SimpleNamespace(data=0)
            return one, None

        class Session:
            def pair(self, *names, units):
                *_, whole, out, base, new, measure = names
                for reps in (1, 3, 3):
                    for arm in (base, new):
                        measure(arm, reps)
                        if bytes(out.view) != whole:
                            raise ValueError("the driver sees another output")
                return {}

        def run(some=pairs, session=None):
            seen.clear()
            with (
                mock.patch.object(driver, "given", image),
                mock.patch.object(
                    driver, "words", lambda y: digest(b"%d" % y).encode()
                ),
                mock.patch.object(driver, "allocate", lambda _: None),
                mock.patch.dict(driver.CALLS, erosion=call),
            ):
                driver.run(session, {a: a for a in arms}, 11, cell, some)

        run()
        every = [(arm, i) for arm in ("stock", "again", "pass") for i in range(16)]
        self.assertEqual(sorted(seen), sorted(every))  # each input once with each arm
        run(session=Session())
        self.assertEqual(sorted(seen[:48]), sorted(every))
        timed = {arm: [i for a, i in seen[48:] if a == arm] for arm in arms}
        self.assertEqual(timed["again"], [*range(7)])
        self.assertEqual(timed["stock"], [*range(7, 14)])  # the next pair goes on
        # Half a round ahead of the other arm, which takes the same order
        self.assertEqual(timed["pass"], [i % 16 for i in range(8, 22)])
        wrong.add(("pass", 13))  # one input of 16
        with self.assertRaisesRegex(
            ValueError, "pass seed 11 input 13: outputs differ"
        ):
            run()
        wrong.clear()
        # 48 checked calls, and blocks of 1, 1, 3, 3, 3 and 3 calls. The last one is wrong.
        wrong.add(("pass", 62))
        with self.assertRaisesRegex(ValueError, "the driver sees another output"):
            run(session=Session())
        wrong.clear()

        # Another library may differ for a few inputs. Only its own pair leaves them out.
        stats = []

        class Noting(Session):
            def pair(self, *names, units):
                stats.append(super().pair(*names, units=units))
                return stats[-1]

        def with_library():
            with (
                mock.patch.object(
                    driver, "elsewhere", lambda f, x, _: f(None, x, None)
                ),
                mock.patch.dict(driver.ELSEWHERE, {("opencv", "erosion"): call}),
                mock.patch.object(driver, "truth", lambda y: y),
            ):
                run((pairs[1], ("opencv", "pass")), Noting())

        wrong.add((None, 9))
        with_library()
        found = [(s["inputs"], s["left_out"]) for s in stats]
        self.assertEqual(found, [(16, []), (15, [9])])
        # 48 checked calls and 14 of the first pair come before those of the second one
        self.assertIn(("pass", 9), seen[48:62])
        timed = {arm: [i for a, i in seen[62:] if a == arm] for arm in (None, "pass")}
        self.assertEqual(timed[None], [7, 8, 10, 11, 12, 13, 14])
        self.assertEqual(timed["pass"], [15, 0, 1, 2, 3, 4, 5])
        wrong |= {(None, i) for i in (3, 5, 6, 7)}  # 5 of 16 are too many
        with self.assertRaisesRegex(ValueError, "opencv seed 11 input 3: outputs"):
            with_library()

    def test_controls_take_only_unchanged_functions(self):
        calls = {"a": {"x"}, "b": {"x", "y"}, "c": {"z"}}
        self.assertEqual(driver.controls(calls, {"x", "z"}), ["a", "c"])

    def test_watch_notes_the_functions(self):
        watch = driver.Watch(SimpleNamespace(f=lambda x: x + 1, g=None))
        self.assertEqual((watch.f(1), watch.names), (2, {"f"}))

    def test_watch_gives_the_module_back(self):
        compiled = SimpleNamespace(f=lambda x: x + 1, g=None)
        module = SimpleNamespace(_nd_image=compiled)
        for call, want in (
            (lambda m, x, extra: m._nd_image.f(x) + extra, (6, ["f"])),
            (lambda m, x, extra: x, (3, [])),
        ):
            with mock.patch.dict(driver.CALLS, call=call):
                self.assertEqual(driver.watched(module, "call", 3, 2), want)
            self.assertIs(module._nd_image, compiled)

    def test_seeds_must_take_the_same_functions(self):
        """A last seed with other functions stops it before the first comparison."""
        run = mock.MagicMock()

        def given(cell, seed):
            return seed, None

        def watched(module, name, seed, extra):
            result, names = functions_of(module, name, seed, extra)
            return result, names + ["x"] * (seed == odd)

        with (
            mock.patch.object(driver, "run", run),
            mock.patch.object(driver, "watched", watched),
            mock.patch.object(driver, "given", given),
            mock.patch.object(driver, "load", mock.MagicMock()),
        ):
            for odd in SEEDS:
                with self.assertRaisesRegex(ValueError, "other functions with seed"):
                    driver.drive(None, plan(0), mock.MagicMock(), SAME)
            run.assert_not_called()
            odd = None
            driver.drive(None, plan(0), mock.MagicMock(), SAME)
            self.assertEqual(run.call_count, len(SEEDS) * len(plan(0)))

    def test_stale_builds_are_refused(self):
        names = [*driver.SOURCES, *driver.MODULES, *driver.PYTHON, *driver.NOTES]
        with tempfile.TemporaryDirectory() as folder, contextlib.chdir(folder):
            for name in names:
                Path(name).parent.mkdir(parents=True, exist_ok=True)
                Path(name).write_text(name)
            stamp = Path("build/morphology/stamp")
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
