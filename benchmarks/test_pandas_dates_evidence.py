"""The plan, the driver and the reader of the to_datetime sessions agree, and refuse what they should."""

import contextlib
import copy
import random
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

import pandas_dates_evidence as reader
import record
from pandas_dates_cells import (
    BASELINES,
    EXPECTED,
    FORMATS,
    PARTS,
    REFUSED,
    SEEDS,
    baseline,
    cells,
    modules,
    plan,
    title,
)
from trial import digest

# The driver needs pandas only for the calls that these tests replace.
WITHOUT = ("numpy", "pandas", "pandas.core", "pandas.core.tools")
with mock.patch.dict(sys.modules, {n: mock.MagicMock() for n in WITHOUT}):
    import pandas_dates as driver

RUNS = 720
ARTIFACTS = {
    **{name: "a" * 64 for name in (*driver.SOURCES, "build/pandas-dates/compiler")},
    **{name: f"{i}" * 64 for i, name in enumerate(driver.MODULES)},
}


def session(cpu):
    """A session with the fields that the reader takes from validated parts."""
    parts = []
    for i in range(PARTS):
        todo = plan(i)
        ((arm, _, _),) = todo
        parts.append(
            {
                "cpu": cpu,
                "exploratory": False,
                "revision": "abc",
                "schedstat": "thread-self",
                "artifacts": dict(ARTIFACTS),
                "packages": {"pandas": "3.1.2"},
                "libraries": {
                    f"build/pandas-dates/fresh/{name}-s{seed}.so": {
                        "sha256": ARTIFACTS[f"build/pandas-dates/{name}.so"]
                    }
                    for name in modules(arm)
                    for seed in SEEDS
                },
                "runs": {
                    key: {"input_sha256": "i", "output_sha256": "o"}
                    for key, _, _ in reader.schedule(todo)
                },
            }
        )
    return cpu, parts, 0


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
        "seed": seed,
        "baseline_ns_per_unit": 414.5,
        "candidate_ns_per_unit": 114.5,
        "units": 1,
        "repetitions": 1,
        "median_speedup": 4,
    }
    return stats, rows


def driven(part=None):
    """The run names of the driver's own loop."""
    names = []

    def run(_session, _arms, candidate, base, seed, cell):
        base = baseline(base, candidate)
        names.append(f"pandas-{title(cell)}-{base}-vs-{candidate}-s{seed}")

    with (
        mock.patch.object(driver, "run", run),
        mock.patch.object(driver, "load", mock.MagicMock()),
    ):
        driver.drive(None, plan(part), mock.MagicMock())
    return names


class Parts(unittest.TestCase):
    def test_parts_are_the_plan(self):
        whole = [key for key, _, _ in reader.schedule(plan())]
        self.assertEqual((len(whole), len(set(whole))), (RUNS, RUNS))
        parts = [plan(i) for i in range(PARTS)]
        self.assertTrue(all(len(p) == 1 and p[0][2] for p in parts))
        for candidate, base, want in plan():
            found = [
                c
                for p in parts
                for arm, b, part in p
                if (arm, b) == (candidate, base)
                for c in part
            ]
            self.assertEqual(found, want)

    def test_driver_runs_the_schedule(self):
        for part in (None, *range(PARTS)):
            want = [key for key, _, _ in reader.schedule(plan(part))]
            self.assertEqual(driven(part), want)

    def test_the_archive_takes_every_name(self):
        # Its bootstrap is slow and does not look at names.
        fixed = mock.patch.object(record, "summarize", lambda _: {"median_speedup": 4})
        fixed.start()
        self.addCleanup(fixed.stop)
        for key, (name, _), seed in reader.schedule(plan()):
            base, other = key[len(f"pandas-{name}-") : -len(f"-s{seed}")].split("-vs-")
            record.comparison(key, *timed(key, (base, other), seed))
            if "again_alt" in key:  # a hyphen there would be refused after the timing
                bad = key.replace("again_alt", "again-alt")
                rows = timed(bad, ("again-alt", other), seed)
                self.assertRaises(ValueError, record.comparison, bad, *rows)

    def test_cells(self):
        names = [title(c) for c in cells()]
        self.assertEqual(len(names), len(set(names)))
        self.assertLessEqual({*reader.PRIMARY}, {*names})
        self.assertLessEqual({form for form, _, _ in cells()}, {*FORMATS})
        for form, shape in REFUSED:
            self.assertIn((form, shape, 100), list(cells()))

    def test_reader_takes_whole_sessions_only(self):
        good = [session(11), session(14)]
        found = reader.read(good, "abc")
        self.assertEqual(sum(map(len, found.values())), 2 * RUNS)
        self.assertEqual(len(found), len(list(cells())) * len(BASELINES))
        self.assertEqual({len(r) for r in found.values()}, {2 * reader.LAYOUTS})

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

        def repatched(parts):
            parts[2]["artifacts"]["benchmarks/pandas/strptime.patch"] = "b" * 64

        def other_module(parts):
            next(iter(parts[0]["libraries"].values()))["sha256"] = "b" * 64

        def one_module_less(parts):
            parts[0]["libraries"].popitem()

        def other_packages(parts):
            parts[3]["packages"] = {"pandas": "3.1.3"}

        def other_words(parts):
            next(iter(parts[0]["runs"].values()))["output_sha256"] = "x"

        def exploratory(parts):
            parts[-1]["exploratory"] = True

        for spoil in (
            *(missing, twice, dropped, swapped, repatched, other_module),
            *(one_module_less, other_packages, other_words, exploratory),
        ):
            bad = copy.deepcopy(good)
            spoil(bad[1][1])
            with self.subTest(spoil=spoil.__name__):
                self.assertRaises(ValueError, reader.read, bad, "abc")

    def test_reader_ties_modules_to_the_stamp(self):
        # Every part of both sessions timed the same module, but it is not the built one.
        found = [session(11), session(14)]
        for _, parts, _ in found:
            for m in parts:
                for path, entry in m["libraries"].items():
                    if "strptime-pass-s" in path:
                        entry["sha256"] = "b" * 64
        with self.assertRaisesRegex(ValueError, "not that of the build"):
            reader.read(found, "abc")


CELL = "ampm-longer-4000", "again"


class Decisions(unittest.TestCase):
    def test_two_losses_in_one_session_block(self):
        for lost, want in (
            ((), ""),
            ((3,), "accident"),
            ((5, 6), "accident"),  # one in each session
            ((0, 5), "BLOCKS"),
            ((7, 8), "BLOCKS"),
        ):
            rows = [{"median_speedup": 0.94 if i in lost else 2} for i in range(12)]
            self.assertEqual(reader.judge(CELL, rows), want, lost)
            wheel = "slower than the wheel" if lost else ""
            self.assertEqual(reader.judge((CELL[0], "stock"), rows), wheel)
            edge = [{"median_speedup": 0.95 if i in lost else 2} for i in range(12)]
            self.assertEqual(reader.judge(CELL, edge), "")

    def test_expected_losses_have_a_floor(self):
        for shape in EXPECTED:
            cell = f"ampm-{shape}-4000", "again"
            self.assertIn(("ampm", shape, 4000), list(cells()))
            for gains, want in (
                ([1.0] * 12, ""),
                ([0.85] * 12, "expected loss"),
                ([0.95] * 11 + [0.94], "expected loss"),
                ([0.95] * 11 + [0.849], "BLOCKS"),  # one run is enough
            ):
                rows = [{"median_speedup": g} for g in gains]
                self.assertEqual(reader.judge(cell, rows), want, gains)

    def test_report_names_every_loss(self):
        fine = {"median_speedup": 1.0, reader.FIELDS[0]: 1, reader.FIELDS[1]: 1}
        runs = {
            (title(cell), base): [dict(fine) for _ in range(12)]
            for cell in cells()
            for base in BASELINES
        }
        runs["ampm-longer-4000", "again"][3]["median_speedup"] = 0.9
        for i in (1, 2):
            runs["iso-plain-1", "stock"][i]["median_speedup"] = 0.5
            runs["date-half-4000", "again"][i]["median_speedup"] = 0.94
        runs["ampm-sparse-4000", "again"][0]["median_speedup"] = 0.9
        lines, lost = reader.report(runs)
        self.assertEqual(lost["accident"], [("ampm-longer-4000", "again")])
        self.assertEqual(lost["BLOCKS"], [("date-half-4000", "again")])
        self.assertEqual(lost["expected loss"], [("ampm-sparse-4000", "again")])
        self.assertEqual(lost["slower than the wheel"], [("iso-plain-1", "stock")])
        self.assertEqual(len(lines), 6)
        self.assertIn("again: (0.9, 'ampm-longer-4000')", lines[-2])
        self.assertIn("stock: (0.5, 'iso-plain-1')", lines[-1])

    def test_what_a_user_can_do_today(self):
        def run(ns):
            return (
                f"%m, %Y plain, to_datetime: {ns}.4 ns, equal, 0 of 2 odd strings differ\n"
                "%m, %Y repeated, to_datetime: 60.0 ns, equal\n"
                "%m, %Y repeated, to_datetime with the patch: 50.0 ns, equal\n"
                "%m, %Y plain, to_datetime with the patch: 41.0 ns, equal\n"
                "%m, %Y plain, pyarrow.compute.strptime: 30.0 ns, equal\n"
                "%m, %Y, the same times as ISO text: 61.9 ns\n"
                "all columns: 9 to 5 ms, equal\n"
            )

        first, *others = reader.today(run(1000) + run(1010))
        self.assertEqual(first, "| to_datetime | 1,000 to 1,010 | 0 of 2 |")
        rows = "to_datetime, only 365 different strings | 60", "to_datetime with the patch | 41", "pyarrow.compute.strptime | 30", "the same times as ISO text | 62"  # fmt: skip
        said = [*(f"| {row} |  |" for row in rows), "30 ns a string against 41"]
        self.assertEqual(others, [*said, *2 * ["from 9 to 5 ms"]])
        for wrong in (run(1000), 2 * run(1000).replace("41.0 ns, equal", "41.0 ns, OTHER VALUES")):  # fmt: skip
            self.assertRaises(ValueError, list, reader.today(wrong))


class Driver(unittest.TestCase):
    def test_a_place_is_compared_with_the_same_place(self):
        self.assertEqual(baseline("again", "pass"), "again")
        self.assertEqual(baseline("again", "pass-alt"), "again_alt")
        self.assertEqual(baseline("stock", "pass-alt"), "stock")
        for arm in ("pass", "pass-alt"):
            for base in BASELINES:
                name = baseline(base, arm).replace("_", "-")
                self.assertIn(f"strptime-{name}", modules(arm))

    def test_stale_builds_are_refused(self):
        names = [*driver.SOURCES, *driver.MODULES, "build/pandas-dates/compiler"]
        with tempfile.TemporaryDirectory() as folder, contextlib.chdir(folder):
            for name in names:
                Path(name).parent.mkdir(parents=True, exist_ok=True)
                Path(name).write_text(name)
            stamp = Path("build/pandas-dates/stamp")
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
