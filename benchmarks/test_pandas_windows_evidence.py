"""The plan, the driver and the reader of the grouped window sessions agree, and refuse what they should."""

import copy
import random
import sys
import unittest
from unittest import mock

import pandas_windows_evidence as reader
import record
from pandas_windows_cells import ARMS, PARTS, SEEDS, cells, path, plan, title

# The driver needs pandas only for the calls that these tests replace.
WITHOUT = (
    *("numpy", "pandas", "pandas._libs", "pandas._libs.window", "pandas.api"),
    *("pandas.api.indexers", "pandas.core", "pandas.core.indexers"),
    *("pandas.core.window", "grouped_windows"),
)
fakes = {name: mock.MagicMock() for name in WITHOUT}
for module in ("objects", "rolling", "indexers", "aggregations"):
    for fake in fakes.values():
        getattr(fake, module).__name__ = module
        getattr(fake, module).__file__ = module
with mock.patch.dict(sys.modules, fakes):
    import pandas_windows as driver

RUNS = 486
COMPILED = reader.FILES["pandas._libs.window.aggregations"]


def session(cpu):
    """A session with the fields that the reader takes from validated parts."""
    parts = [
        {
            "cpu": cpu,
            "exploratory": False,
            "revision": "abc",
            "schedstat": "thread-self",
            "artifacts": dict(reader.FILES),
            "packages": {"pandas": "3.1.2"},
            "libraries": {"aggregations.so": {"sha256": COMPILED}},
            "runs": {
                key: {"input_sha256": "i", "output_sha256": "o"}
                for key, _, _ in reader.schedule(plan(i))
            },
        }
        for i in range(PARTS)
    ]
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


class Parts(unittest.TestCase):
    def test_parts_are_the_plan(self):
        whole = [key for key, _, _ in reader.schedule(plan())]
        self.assertEqual((len(whole), len(set(whole))), (RUNS, RUNS))
        parts = [plan(i) for i in range(PARTS)]
        self.assertTrue(all(len(p) == 1 and p[0][1] for p in parts))
        for arm, want in plan():
            found = [c for p in parts for name, part in p if name == arm for c in part]
            self.assertEqual(found, want)

    def test_driver_runs_the_schedule(self):
        for part in (None, *range(PARTS)):
            names = []

            def run(_session, arm, seed, cell, names=names):
                names.append(f"pandas-{title(cell)}-stock-vs-{arm}-s{seed}")

            with mock.patch.object(driver, "run", run):
                driver.drive(None, plan(part))
            self.assertEqual(names, [key for key, _, _ in reader.schedule(plan(part))])

    def test_the_archive_takes_every_name(self):
        # Its bootstrap is slow and does not look at names.
        fixed = mock.patch.object(record, "summarize", lambda _: {"median_speedup": 4})
        fixed.start()
        self.addCleanup(fixed.stop)
        for key, name, seed in reader.schedule(plan()):
            names = key[len(f"pandas-{name}-") : -len(f"-s{seed}")].split("-vs-")
            record.comparison(key, *timed(key, names, seed))

    def test_cells(self):
        names = [title(c) for c in cells()]
        self.assertEqual(len(names), len(set(names)))
        self.assertLessEqual({*reader.PRIMARY, *reader.CONTROLS}, {*names})
        self.assertFalse({*reader.PRIMARY} & reader.CONTROLS)
        self.assertEqual({path(c) for c in cells()}, {"new", "old", "none"})
        self.assertLessEqual({c[0] for c in cells()}, {*driver.CALLS})

    def test_reader_takes_whole_sessions_only(self):
        good = [session(11), session(14)]
        found = reader.read(good, "abc")
        self.assertEqual(sum(map(len, found.values())), 2 * RUNS)
        self.assertEqual({len(r) for r in found.values()}, {2 * reader.RUNS})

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

        def changed(parts):
            parts[2]["artifacts"]["benchmarks/pandas/grouped_windows.py"] = "b" * 64

        def unnamed(parts):
            for m in parts:
                m["artifacts"].pop("pandas.core.window.rolling")

        def other_kernels(parts):
            for m in parts:
                m["libraries"]["aggregations.so"]["sha256"] = "c" * 64

        def other_packages(parts):
            parts[3]["packages"] = {"pandas": "3.1.3"}

        def other_words(parts):
            next(iter(parts[0]["runs"].values()))["output_sha256"] = "x"

        def exploratory(parts):
            parts[-1]["exploratory"] = True

        def other_pandas(parts):
            for m in parts:
                m["packages"] = {"pandas": "3.2.0"}

        def other_functions(parts):
            for m in parts:
                m["artifacts"][reader.NEW] = "b" * 64

        for spoil in (
            *(missing, twice, dropped, swapped, changed, unnamed, other_pandas),
            *(other_kernels, other_packages, other_words, exploratory),
            other_functions,
        ):
            # In one session, and the same in both. Then nothing differs between them.
            for sessions in ((1,), (0, 1)):
                bad = copy.deepcopy(good)
                for i in sessions:
                    spoil(bad[i][1])
                if spoil is other_words and len(sessions) == 2:
                    continue  # only a second answer can show that the first is wrong
                with self.subTest(spoil=spoil.__name__, sessions=sessions):
                    self.assertRaises(ValueError, reader.read, bad, "abc")


class Refused(unittest.TestCase):
    """The archived sessions of the version before keep their verdict."""

    def test_the_verdict(self):
        lines = reader.refused()
        self.assertIn("80 comparisons", lines[0])
        self.assertEqual(len(lines), 2)
        self.assertRegex(lines[1], "^days-500x1260-groups .* BLOCKS$")

    def test_other_sessions_are_refused(self):
        real = reader.load_parts

        def spoiled(change):
            def load(path):
                parts, out = real(path)
                change(parts)
                return parts, out

            return mock.patch.object(reader, "load_parts", load)

        def other_functions(parts):
            for m in parts:
                m["artifacts"][reader.NEW] = reader.FILES[reader.NEW]

        def other_pandas(parts):
            for m in parts:
                m["packages"]["pandas"] = "3.2.0"

        def other_revision(parts):
            parts[1]["revision"] = "0" * 40

        def a_part_less(parts):
            parts.pop()

        def no_loss(parts):
            for m in parts:
                for key, s in m["runs"].items():
                    if "days-500x1260-groups" in key:
                        s["median_speedup"] = 1.0

        for change in (
            *(other_functions, other_pandas, other_revision, a_part_less),
            no_loss,
        ):
            with self.subTest(change=change.__name__), spoiled(change):
                self.assertRaises(ValueError, reader.refused)


class Decisions(unittest.TestCase):
    def test_two_losses_in_one_session_block(self):
        name, control = "days-1x5-groups", "alone-51x62-groups"
        self.assertIn(control, reader.CONTROLS)
        for lost, want in (
            ((), ""),
            ((3,), "accident"),
            ((5, 6), "accident"),  # one in each session
            ((0, 5), "BLOCKS"),
            ((7, 8), "BLOCKS"),
        ):
            rows = [{"median_speedup": 0.94 if i in lost else 2} for i in range(12)]
            self.assertEqual(reader.judge(name, rows), want, lost)
            self.assertEqual(reader.judge(control, rows), "control" if lost else "")
            edge = [{"median_speedup": 0.95 if i in lost else 2} for i in range(12)]
            self.assertEqual(reader.judge(name, edge), "")

    def test_report_names_losses_and_controls(self):
        fine = {"median_speedup": 1.0, reader.FIELDS[0]: 1, reader.FIELDS[1]: 1}
        runs = {title(cell): [dict(fine) for _ in range(12)] for cell in cells()}
        for i in (1, 2):
            runs["own-51x62-groups"][i]["median_speedup"] = 0.9
        lines, lost = reader.report(runs)
        self.assertEqual(dict(lost), {"BLOCKS": ["own-51x62-groups"]})
        shown = {line.split()[0] for line in lines}
        self.assertEqual(shown, reader.CONTROLS | {"own-51x62-groups"})

    def test_the_first_table_shows_the_spread(self):
        fine = {"median_speedup": 2.0, reader.FIELDS[0]: 40, reader.FIELDS[1]: 20}
        runs = {title(c): [fine | {"units": 1000}] * 12 for c in cells()}
        runs["days-500x1260-groups"] = [
            fine | {"units": 1000, "median_speedup": 1 + i / 100} for i in range(12)
        ]
        lines = reader.table(runs)
        self.assertEqual(len(lines), 2 + len(reader.SPREAD))
        # Too long to time with three columns, or with 30 days
        short = [line.split(" | ")[0] for line in lines if "–" in line]
        self.assertEqual(
            short,
            [
                "| 3,331 series of 143 weeks",
                "| 10,000 customers, about 10 rows",
                "| 10 groups of 20,000 rows",
            ],
        )
        self.assertIn(
            "| 0.04 ms | 0.02 ms | 2.00 to 2.00 | 2.00 to 2.00 | 1.00 to 1.11 |",
            lines[2],
        )


class Driver(unittest.TestCase):
    def test_a_wrong_path_is_refused(self):
        for cell in (("mean", 51, 62, "groups"), ("own", 51, 62, "groups")):
            for seen in ("new", "old", "none"):
                with (
                    mock.patch.object(driver, "taken", lambda *_, seen=seen: seen),
                    mock.patch.object(driver, "words", return_value=b"ab"),
                    self.subTest(cell=cell, seen=seen),
                ):
                    if seen == path(cell):
                        driver.run(None, ARMS[0], SEEDS[0], cell)
                    else:
                        with self.assertRaisesRegex(ValueError, "wrong path"):
                            driver.run(None, ARMS[0], SEEDS[0], cell)


if __name__ == "__main__":
    unittest.main()
