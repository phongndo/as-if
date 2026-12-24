"""The plan, the driver and the reader of the sessions with packed bits agree, and refuse what they should."""

import contextlib
import copy
import random
import re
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
    plan,
    seconds,
    title,
)
from trial import digest

sys.path.insert(0, str(Path(__file__).with_name("scipy_ndimage")))
import shift_half as shift

# The driver needs these only for the calls that the tests replace.
NEEDS = "cv2", "fill_voids", "numpy", "scipy", "scipy.ndimage", "skimage"
with mock.patch.dict(sys.modules, {n: mock.MagicMock() for n in NEEDS}):
    import morphology_bits as driver

ROOT = Path(__file__).resolve().parents[1]
CELLS = 157
CONTROL = title(CONTROLS[0])
SAME = "distance_transform_op", "rank_filter"
LISTED = "".join(f"{name}\n" for name in SAME)
ARTIFACTS = {
    **{name: "a" * 64 for name in (*driver.SOURCES, *driver.PYTHON, *driver.NOTES)},
    **{name: f"{i}" * 64 for i, name in enumerate(driver.MODULES)},
    "build/morphology/unchanged": digest(LISTED.encode()),
}


def functions(cell):
    return [SAME[0]] if cell in CONTROLS else ["binary_erosion", SAME[0]]


def session(cpu):
    """A session with the fields that the reader takes from validated parts."""
    return (
        cpu,
        [
            {
                "cpu": cpu,
                "exploratory": False,
                "revision": "abc",
                "schedstat": "thread-self",
                "artifacts": dict(ARTIFACTS),
                "packages": {"scipy": "1.18.1"},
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
                        "place": PLACES[seed],
                    }
                    for key, _, _, seed in reader.schedule(plan(i))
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
            ("x-pass-alt-vs-again", ("pass-alt", "again"), 11),
            ("x-again-vs-pass", ("again", "pass"), 12),
            ("x-again-vs-pass", ("pass", "again"), 11),
        ):
            key = f"{name}-s{seed}"
            self.assertRaises(
                ValueError, record.comparison, key, *timed(key, arms, seed)
            )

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
            *(other_words, moved, exploratory, changed_control, new_control),
            no_functions,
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

        for change, why in (
            (module, "not that of the build"),
            (listed, "not those of the build"),
        ):
            self.assertRaisesRegex(ValueError, why, reader.read, spoiled(change), "abc")

    def test_the_committed_sources_made_what_was_timed(self):
        now = {name: digest((ROOT / name).read_bytes()) for name in driver.SOURCES}
        reader.committed(ROOT, now | {"build/morphology/compiler": "0" * 64})
        for name in now:
            with self.assertRaisesRegex(ValueError, Path(name).name):
                reader.committed(ROOT, now | {name: "0" * 64})


def rows(values):
    return [{"median_speedup": x} for x in values]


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

    def test_plan_names_real_comparisons(self):
        names = {title(c) for c in cells()}
        self.assertLessEqual({*reader.PRIMARY, *map(title, CONTROLS)}, names)
        self.assertLessEqual({*reader.LEAST.values()}, names)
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
                    {"median_speedup": 99, "bootstrap_95": [limit + more, 100]}
                    for _ in range(12)
                ]
                for name, limit in reader.PRIMARY.items()
                for base in ("again", "stock")
            }

        every = [(name, base) for name in reader.PRIMARY for base in ("again", "stock")]
        self.assertEqual(reader.primaries(found(0.01))[1], [])
        self.assertEqual(reader.primaries(found(0))[1], every)
        for key in every:
            some = found(0.01)
            some[key][7]["bootstrap_95"][0] = reader.PRIMARY[key[0]]
            self.assertEqual(reader.primaries(some)[1], [key])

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
        for name, text in reader.tables(full).items():
            self.assertIn(text, done)
            self.assertIn(
                "| 1.500 to 1.500 | 0.750 to 0.750 |"
                if name == "elsewhere"
                else "| 2.00 to 3.00 |",
                text,
            )
            self.assertNotIn("…", text)
            for bad in (
                study.replace(f"<!-- {name} -->", ""),
                study.replace(f"<!-- end of {name} -->", ""),
                study + f"<!-- {name} -->\n",
                # This would cut the text after the table.
                study + f"\n<!-- end of {name} -->",
            ):
                with self.assertRaisesRegex(ValueError, f"place of {name}"):
                    reader.filled(bad, full)

    def test_the_test_holds_the_numbers_for_memory(self):
        """The study quotes them, and tests/morphology_bits.py --memory measures them."""
        source = (ROOT / "tests/morphology_bits.py").read_text()
        study = (ROOT / reader.STUDY).read_text()
        peaks = re.findall(
            r"^    \(.*\): \(([\d.]+), ([\d.]+)\),$", source, re.MULTILINE
        )
        self.assertEqual(len(peaks), 4)
        for old, new in peaks:
            self.assertIn(f"| {float(old):,g} | {new} |".replace(".0 ", " "), study)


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


class Driver(unittest.TestCase):
    def test_controls_take_only_unchanged_functions(self):
        calls = {"a": {"x"}, "b": {"x", "y"}, "c": {"z"}}
        self.assertEqual(driver.controls(calls, {"x", "z"}), ["a", "c"])

    def test_watch_notes_the_functions(self):
        watch = driver.Watch(SimpleNamespace(f=lambda x: x + 1, g=None))
        self.assertEqual((watch.f(1), watch.names), (2, {"f"}))

    def test_seeds_must_take_the_same_functions(self):
        with (
            mock.patch.object(driver, "run", lambda *a: [a[2]]),
            mock.patch.object(driver, "load", mock.MagicMock()),
        ):
            self.assertRaises(ValueError, driver.drive, None, plan(0), mock.MagicMock())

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
