"""The plan, the driver and the reader of the pandas sessions agree, and refuse what they should."""

import contextlib
import copy
import sys
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest import mock

import pandas_corr_evidence as reader
from pandas_corr_cells import PARTS, SEEDS, cells, plan, title
from trial import digest

# The driver needs pandas only for the calls that these tests replace.
with mock.patch.dict(
    sys.modules, {n: mock.MagicMock() for n in ("numpy", "pandas", "pandas.core")}
):
    import pandas_corr as driver

RUNS = 822
CONTROL = "cov-2520x100-none"
ARTIFACTS = {
    **{name: "a" * 64 for name in (*driver.SOURCES, "build/pandas/compiler")},
    **{name: f"{i}" * 64 for i, name in enumerate(driver.MODULES)},
}


def session(cpu):
    """A session with the fields that the reader takes from validated parts."""
    parts = []
    for i in range(PARTS):
        todo = plan(i)
        names = {title(c) for _, part in todo for c in part}
        arms = (*driver.BASELINES, *(candidate for candidate, _ in todo))
        parts.append(
            {
                "cpu": cpu,
                "exploratory": False,
                "revision": "abc",
                "schedstat": "thread-self",
                "artifacts": dict(ARTIFACTS),
                "packages": {"pandas": "3.1.2"},
                "controls": [CONTROL] if CONTROL in names else [],
                "libraries": {
                    f"build/pandas/fresh/algos-{arm}-s{seed}.so": {
                        "sha256": ARTIFACTS[f"build/pandas/algos-{arm}.so"]
                    }
                    for arm in arms
                    for seed in SEEDS
                },
                "runs": {
                    key: {"input_sha256": "i", "output_sha256": "o"}
                    for key, _, _ in reader.schedule(todo)
                },
            }
        )
    return cpu, parts, 0


def driven(part=None):
    """The run names of the driver's own loop, and the controls that it finds."""
    names = []

    def run(_session, _arms, candidate, seed, cell):
        names.append(f"pandas-{title(cell)}-{cell[4]}-vs-{candidate}-s{seed}")
        return title(cell) != CONTROL

    with (
        mock.patch.object(driver, "run", run),
        mock.patch.object(driver, "load", mock.MagicMock()),
    ):
        controls = driver.drive(None, plan(part), mock.MagicMock())
    return names, controls


class Parts(unittest.TestCase):
    def test_parts_are_the_plan(self):
        whole = [key for key, _, _ in reader.schedule(plan())]
        self.assertEqual((len(whole), len(set(whole))), (RUNS, RUNS))
        parts = [plan(i) for i in range(PARTS)]
        self.assertTrue(all(len(p) == 1 and p[0][1] for p in parts))
        for candidate, want in plan():
            found = [
                c for p in parts for name, part in p if name == candidate for c in part
            ]
            self.assertEqual(found, want)

    def test_driver_runs_the_schedule(self):
        for part in (None, *range(PARTS)):
            names, controls = driven(part)
            self.assertEqual(names, [key for key, _, _ in reader.schedule(plan(part))])
            shown = any(title(c) == CONTROL for _, p in plan(part) for c in p)
            self.assertEqual(controls, [CONTROL] if shown else [])

    def test_reader_takes_whole_sessions_only(self):
        good = [session(11), session(14)]
        controls, found = reader.read(good, "abc")
        self.assertEqual(controls, reader.CONTROLS)
        self.assertEqual(sum(map(len, found.values())), 2 * RUNS)
        self.assertEqual(len(found), len(list(cells())))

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
            parts[2]["artifacts"]["benchmarks/pandas/shared_corr.pyx"] = "b" * 64

        def other_module(parts):
            next(iter(parts[0]["libraries"].values()))["sha256"] = "b" * 64

        def other_packages(parts):
            parts[3]["packages"] = {"pandas": "3.1.3"}

        def no_control(parts):
            next(p for p in parts if p["controls"])["controls"] = []

        def new_control(parts):
            parts[0]["controls"] = ["corr-2520x100-first"]

        def other_words(parts):
            next(iter(parts[0]["runs"].values()))["output_sha256"] = "x"

        def exploratory(parts):
            parts[5]["exploratory"] = True

        for spoil in (
            *(missing, twice, dropped, swapped, rebuilt, other_module),
            *(other_packages, no_control, new_control, other_words, exploratory),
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
                    if "algos-pass-s" in path:
                        entry["sha256"] = "b" * 64
        self.assertRaisesRegex(
            ValueError, "not that of the build", reader.read, found, "abc"
        )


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
            for name in ("corr-2520x100-first", "corr-100000x5-starts"):
                self.assertEqual(reader.judge(name, rows, [CONTROL]), want, lost)
            edge = [{"median_speedup": 0.95 if i in lost else 2} for i in range(12)]
            self.assertEqual(reader.judge("corr-2520x100-first", edge), "")

    def test_a_control_does_not_block(self):
        rows = [{"median_speedup": 0.5}] * 12
        self.assertEqual(reader.judge(CONTROL, rows, [CONTROL]), "control")
        self.assertEqual(reader.judge(CONTROL, rows, []), "BLOCKS")

    def test_plan_names_real_comparisons(self):
        names = {title(c) for c in cells()}
        self.assertLessEqual({*reader.PRIMARY, *reader.CONTROLS}, names)
        self.assertFalse({*reader.PRIMARY} & {*reader.CONTROLS})


class Driver(unittest.TestCase):
    def test_counter_sees_a_call(self):
        algos = SimpleNamespace(nancorr=None, nancorr_spearman=None)
        functions = {"nancorr": lambda x: x, "nancorr_spearman": lambda x: -x}
        with mock.patch.object(driver, "frame", SimpleNamespace(libalgos=algos)):
            for call, want in (
                (lambda x: algos.nancorr(x), True),
                (lambda x: algos.nancorr_spearman(x), True),
                (lambda x: x, False),
            ):
                self.assertIs(driver.reaches(functions, call, 1), want)

    def test_a_control_needs_all_seeds(self):
        with (
            mock.patch.object(driver, "run", lambda *a: a[3] != SEEDS[1]),
            mock.patch.object(driver, "load", mock.MagicMock()),
        ):
            self.assertRaises(ValueError, driver.drive, None, plan(0), mock.MagicMock())

    def test_stale_builds_are_refused(self):
        names = [*driver.SOURCES, *driver.MODULES, "build/pandas/compiler"]
        with tempfile.TemporaryDirectory() as folder, contextlib.chdir(folder):
            for name in names:
                Path(name).parent.mkdir(parents=True, exist_ok=True)
                Path(name).write_text(name)
            stamp = Path("build/pandas/stamp")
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
