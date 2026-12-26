"""The plan, the driver and the reader of the pandas sessions agree, and refuse what they should."""

import contextlib
import copy
import random
import sys
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest import mock

import pandas_corr_evidence as reader
import record
from pandas_corr_cells import (
    NEAR,
    PARTS,
    SEEDS,
    baseline,
    cells,
    modules,
    new_code,
    plan,
    title,
)
from trial import digest

# The driver needs pandas only for the calls that these tests replace.
with mock.patch.dict(
    sys.modules, {n: mock.MagicMock() for n in ("numpy", "pandas", "pandas.core")}
):
    import pandas_corr as driver

RUNS = 1164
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
        ((arm, _),) = todo
        parts.append(
            {
                "cpu": cpu,
                "exploratory": False,
                "revision": "abc",
                "schedstat": "thread-self",
                "artifacts": dict(ARTIFACTS),
                "packages": {"pandas": "3.1.2"},
                "controls": sorted(names.intersection(reader.CONTROLS)),
                "libraries": {
                    f"build/pandas/fresh/{name}-s{seed}.so": {
                        "sha256": ARTIFACTS[f"build/pandas/{name}.so"]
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
    """The run names of the driver's own loop, and the controls that it finds."""
    names = []

    def run(_session, _arms, candidate, seed, cell):
        base = baseline(cell, candidate)
        names.append(f"pandas-{title(cell)}-{base}-vs-{candidate}-s{seed}")
        return new_code(cell)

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
            shown = {title(c) for _, p in plan(part) for c in p}
            self.assertEqual(controls, sorted(shown.intersection(reader.CONTROLS)))

    def test_the_archive_takes_every_name(self):
        """record.py refused the first session for a hyphen in an arm, after its timing."""
        old = "again-alt-vs-pass-alt"
        # Its bootstrap is slow and does not look at names.
        fixed = mock.patch.object(record, "summarize", lambda _: {"median_speedup": 4})
        fixed.start()
        self.addCleanup(fixed.stop)
        for key, (name, _, _), seed in reader.schedule(plan()):
            base, other = key[len(f"pandas-{name}-") : -len(f"-s{seed}")].split("-vs-")
            record.comparison(key, *timed(key, (base, other), seed))
            if "again_alt" in key:
                key = key.replace("again_alt-vs-pass-alt", old)
                rows = timed(key, old.split("-vs-"), seed)
                self.assertRaises(ValueError, record.comparison, key, *rows)

    def test_reader_takes_whole_sessions_only(self):
        good = [session(11), session(14)]
        controls, found = reader.read(good, "abc")
        self.assertEqual(controls, reader.CONTROLS)
        self.assertEqual(sum(map(len, found.values())), 2 * RUNS)
        self.assertEqual(len(found), len(list(cells())) + len(NEAR))
        for table in NEAR:
            name = title(("corr", *table, None))
            for pair in (("stock", "pass"), ("again", "pass"), ("stock", "again")):
                self.assertEqual(len(found[name, *pair]), 2 * reader.LAYOUTS)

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
                    if "corr-pass-s" in path:
                        entry["sha256"] = "b" * 64
        self.assertRaisesRegex(
            ValueError, "not that of the build", reader.read, found, "abc"
        )

    def test_the_old_loop_is_one_file(self):
        """Tables that keep it are controls only if both arms take it from there."""
        for name in ("algos-again", "algos-again-alt"):
            path = f"build/pandas/fresh/{name}-s29.so"
            found = [session(11), session(14)]
            for _, parts, _ in found:
                for m in parts:
                    if path in m["libraries"]:  # a changed byte, in every part
                        m["libraries"][path]["sha256"] = "b" * 64
            with self.assertRaisesRegex(ValueError, "not that of the build"):
                reader.read(found, "abc")
        other = "build/pandas/fresh/algos-again-alt-s29.so"
        entry = {"sha256": ARTIFACTS["build/pandas/algos-again-alt.so"]}
        for spoil in (
            lambda libraries: libraries.update({other: entry}),
            lambda libraries: libraries.pop("build/pandas/fresh/algos-again-s29.so"),
        ):
            found = [session(11), session(14)]
            spoil(found[0][1][0]["libraries"])
            with self.assertRaisesRegex(ValueError, "modules of the part"):
                reader.read(found, "abc")

    def test_which_tables_are_controls(self):
        for cell, want in (
            (("corr", 481, 16, "first", "stock"), False),
            (("corr", 482, 16, "first", "stock"), True),
            (("corr", 100000, 15, "none", "stock"), False),
            (("cov", 2520, 100, "first", "stock"), True),
            (("cov", 2520, 100, "none", "stock"), False),
            (("spearman", 3, 3, "none", "stock"), True),
        ):
            self.assertIs(new_code(cell), want, cell)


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

    def test_every_control_is_printed(self):
        runs = {}
        for cell in cells():
            fine = {"median_speedup": 1.0, reader.FIELDS[0]: 1, reader.FIELDS[1]: 1}
            runs[title(cell), cell[4], "pass"] = [dict(fine) for _ in range(12)]
        runs["corr-10x2-none", "stock", "pass"][3]["median_speedup"] = 0.5
        runs["corr-10x2-none", "again", "pass"][4]["median_speedup"] = 0.9
        lines, lost = reader.report(runs, reader.CONTROLS)
        shown = [line.split()[0] for line in lines[:-2]]
        self.assertEqual(sorted(set(shown)), reader.CONTROLS)
        self.assertEqual({k: len(v) for k, v in lost.items()}, {"control": 2})
        self.assertIn("again: (0.9, 'corr-10x2-none')", lines[-2])
        self.assertIn("stock: (0.5, 'corr-10x2-none')", lines[-1])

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
        old = SimpleNamespace(nancorr=lambda x: x, nancorr_spearman=lambda x: -x)
        new = SimpleNamespace(nancorr_many=lambda x: x, nancorr_spearman=lambda x: -x)
        new.nancorr = lambda x: new.nancorr_many(x) if x > 1 else old.nancorr(x)
        many = new.nancorr_many
        with mock.patch.object(driver, "frame", SimpleNamespace(libalgos=algos)):
            for call, x, want in (
                (lambda x: algos.nancorr(x), 1, False),
                (lambda x: algos.nancorr(x), 2, True),
                (lambda x: algos.nancorr_spearman(x), 1, True),
                (lambda x: x, 2, False),
            ):
                self.assertIs(driver.reaches(new, call, x), want)
                self.assertIs(new.nancorr_many, many)
                self.assertIs(driver.reaches(old, call, x), False)

    def test_both_arms_share_the_old_function(self):
        def load(path, _seed):
            return SimpleNamespace(nancorr=f"nancorr of {path}")

        copies = SimpleNamespace(path=lambda name, seed: f"{name}-s{seed}")
        with mock.patch.object(driver, "load", load):
            for place in ("", "-alt"):
                found = driver.arms(copies, "pass" + place, 29)
                new, old = found["pass" + place], found["again" + place]
                self.assertEqual(old.nancorr, f"nancorr of algos-again{place}-s29")
                self.assertIs(new.nancorr_pairs, old.nancorr)

    def test_a_wrong_dispatch_is_refused(self):
        small, large = (("corr", n, 16, "first", "stock") for n in (481, 482))
        for cell, arm, used in (
            (small, "pass", True),
            (large, "pass-alt", False),
            (large, "again", True),
        ):
            with (
                mock.patch.object(driver, "reaches", lambda *_, used=used: used),
                mock.patch.object(driver, "table", mock.MagicMock()),
                self.assertRaisesRegex(ValueError, "wrong function"),
            ):
                driver.run(None, mock.MagicMock(), arm, 11, cell)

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
