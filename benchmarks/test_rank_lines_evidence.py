"""The plan, the driver and the reader of the rank-filter sessions agree, and refuse what they should."""

import contextlib
import copy
import importlib.util
import random
import re
import sys
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest import mock

import rank_lines_evidence as reader
import record
from rank_lines_cells import PARTS, SEEDS, cells, plan, title
from trial import digest

# The driver needs these only for the calls that the tests replace.
NAMES = ("numpy", "scipy", "librosa", "algotom", "algotom.prep", "algotom.prep.removal")
NAMES = (*NAMES, "scipy.ndimage")
with mock.patch.dict(sys.modules, {n: mock.MagicMock() for n in NAMES}):
    import rank_lines as driver

HERE = Path(__file__).parent
spec = importlib.util.spec_from_file_location("graft", HERE / "rank_lines/graft.py")
if spec is None or spec.loader is None:
    raise ImportError("cannot load rank_lines/graft.py")
graft = importlib.util.module_from_spec(spec)
spec.loader.exec_module(graft)

RUNS = 6 * len(list(cells()))
FIRST = next(iter(cells()))
SOURCES = {name: "a" * 64 for name in driver.SOURCES}
ARTIFACTS = {
    **SOURCES,
    **{name: f"{i}" * 64 for i, name in enumerate(driver.FILTERS + driver.COMPILED)},
}


def session(cpu):
    """A session with the fields that the reader takes from validated parts."""
    parts = []
    for i in range(PARTS):
        todo = plan(i)
        parts.append(
            {
                "cpu": cpu,
                "exploratory": False,
                "revision": "abc",
                "schedstat": "thread-self",
                "artifacts": dict(ARTIFACTS),
                "packages": {"scipy": "1.18.1"},
                "paths": {title(c): reader.path(c) for _, some in todo for c in some},
                "libraries": {
                    f"build/rank_lines/fresh/{Path(so).stem}-s{seed}.so": {
                        "sha256": ARTIFACTS[so]
                    }
                    for so in driver.COMPILED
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
    """The run names of the driver's own loop, and the paths that it finds."""
    names = []

    def run(_session, _arms, candidate, seed, cell):
        names.append(f"ndimage-{title(cell)}-stock-vs-{candidate}-s{seed}")
        return reader.path(cell)

    nothing = mock.MagicMock()
    with (
        mock.patch.object(driver, "run", run),
        mock.patch.object(driver, "load", nothing),
        mock.patch.object(driver, "load_compiled", nothing),
    ):
        return names, driver.drive(None, plan(part), nothing)


class Parts(unittest.TestCase):
    def test_parts_are_the_plan(self):
        whole = [key for key, _, _ in reader.schedule(plan())]
        self.assertEqual((len(whole), len(set(whole))), (RUNS, RUNS))
        parts = [plan(i) for i in range(PARTS)]
        self.assertTrue(all(len(p) == 1 and p[0][1] for p in parts))
        for candidate, want in plan():
            found = [
                c for p in parts for name, some in p if name == candidate for c in some
            ]
            self.assertEqual(found, want)

    def test_the_plan_names_these_numbers(self):
        text = (HERE / "rank-lines-plan.md").read_text()
        for part in (
            f"lists the {len(list(cells()))} comparisons",
            f"runs in {PARTS} [parts]",
            f"rank-lines-11 {PARTS} --",
        ):
            self.assertIn(part, text)

    def test_driver_runs_the_schedule(self):
        for part in (None, *range(PARTS)):
            names, paths = driven(part)
            self.assertEqual(names, [key for key, _, _ in reader.schedule(plan(part))])
            want = {title(c): reader.path(c) for _, some in plan(part) for c in some}
            self.assertEqual(paths, want)

    def test_every_path_is_timed(self):
        ways = [reader.path(c) for c in cells()]
        for way in ("taken", "declined", "never"):
            self.assertGreater(ways.count(way), 1)

    def test_the_limits_are_those_of_the_code(self):
        lines = (HERE / "rank_lines/lines.py.in").read_text()

        def limit(name):
            key = f"_RANK_FILTER_LINES_MIN_{name}"
            match = re.search(rf"^{key} = (\d+)$", lines, re.MULTILINE)
            if match is None:
                self.fail(f"missing limit {key}")
            return int(match[1])

        window, size = limit("WINDOW"), limit("INPUT")
        for side in (window - 1, window):
            for length in (size - 1, size):
                cell = "median", 1, length, 1, side, "f4", "none"
                inside = side >= window and length >= size
                self.assertEqual(reader.path(cell), "taken" if inside else "never")


class Reader(unittest.TestCase):
    def test_the_archive_takes_every_name(self):
        """record.py refuses an arm with a hyphen as baseline, and any other seed."""
        # Its bootstrap is slow and does not look at names.
        fixed = mock.patch.object(record, "summarize", lambda _: {"median_speedup": 4})
        fixed.start()
        self.addCleanup(fixed.stop)
        names, seeds = driven()[0], set()
        self.assertEqual(len(names), RUNS)
        for key in names:
            arms, seed = key.rsplit("-s", 1)
            other = arms.rsplit("-vs-", 1)[1]
            self.assertTrue(arms.endswith(f"-stock-vs-{other}"))
            self.assertIn(other, ("pass", "pass-alt"))
            record.comparison(key, *timed(key, ("stock", other), int(seed)))
            seeds.add(int(seed))
        self.assertEqual(seeds, {11, 29, 47})
        old = names[0].replace("-stock-vs-", "-old-stock-vs-")
        rows = timed(old, ("old-stock", "pass"), 11)
        self.assertRaises(ValueError, record.comparison, old, *rows)
        for bad in (names[0].replace("-s11", "-s12"), names[0]):
            rows = timed(bad, ("stock", "pass"), 12)
            self.assertRaises(ValueError, record.comparison, bad, *rows)

    def test_reader_takes_whole_sessions_only(self):
        good = [session(11), session(14)]
        found = reader.read(good, "abc", SOURCES)
        self.assertEqual(sum(map(len, found.values())), 2 * RUNS)
        self.assertEqual(list(found), list(cells()))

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
            parts[2]["artifacts"]["build/rank_lines/filters-pass.py"] = "b" * 64

        def other_module(parts):
            next(iter(parts[0]["libraries"].values()))["sha256"] = "b" * 64

        def fewer_copies(parts):
            parts[0]["libraries"].popitem()

        def other_packages(parts):
            parts[3]["packages"] = {"scipy": "1.18.0"}

        def other_path(parts):
            parts[0]["paths"][title(FIRST)] = "declined"

        def other_words(parts):
            next(iter(parts[0]["runs"].values()))["output_sha256"] = "x"

        def exploratory(parts):
            parts[5]["exploratory"] = True

        def other_revision(parts):
            parts[1]["revision"] = "abd"

        for spoil in (
            *(missing, twice, dropped, swapped, rebuilt, other_module, fewer_copies),
            *(other_packages, other_path, other_words, exploratory, other_revision),
        ):
            bad = copy.deepcopy(good)
            spoil(bad[1][1])
            with self.subTest(spoil=spoil.__name__):
                self.assertRaises(ValueError, reader.read, bad, "abc", SOURCES)

    def test_reader_wants_the_committed_sources(self):
        # Both sessions agree with each other and with their stamp, but the patch in this
        # tree is not the one that they timed.
        good = [session(11), session(14)]
        for name in SOURCES:
            with self.subTest(name=name):
                self.assertRaisesRegex(
                    ValueError,
                    "not the timed one",
                    reader.read,
                    good,
                    "abc",
                    {**SOURCES, name: "b" * 64},
                )
        self.assertEqual(set(reader.committed()), set(SOURCES))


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
            for way in ("taken", "declined"):
                self.assertEqual(reader.judge(rows, way), want, lost)
            self.assertEqual(reader.judge(rows, "never"), want and "control")
            edge = [{"median_speedup": 0.95 if i in lost else 2} for i in range(12)]
            self.assertEqual(reader.judge(edge, "taken"), "")

    def test_plan_names_real_comparisons(self):
        names = {title(c): reader.path(c) for c in cells()}
        self.assertTrue(all(names[name] == "taken" for name in reader.PRIMARY))


class Driver(unittest.TestCase):
    def test_the_three_paths(self):
        filters = SimpleNamespace()
        for answers, want in (
            ((), "never"),
            ((False,), "declined"),
            ((False, True), "taken"),
        ):
            module = SimpleNamespace(_rank_filter_lines=lambda x: x)
            new = module._rank_filter_lines

            def call(data, module=module):
                for answer in data:
                    module._rank_filter_lines(answer)

            module._rank_filter = call
            with mock.patch.object(driver, "_filters", filters):
                found = driver.reaches(
                    module, lambda x: filters._rank_filter(x), answers
                )
            self.assertEqual(found, want)
            self.assertIs(module._rank_filter_lines, new)

    def test_all_seeds_take_one_path(self):
        nothing = mock.MagicMock()
        with (
            mock.patch.object(
                driver, "run", lambda *a: "never" if a[3] == SEEDS[1] else "taken"
            ),
            mock.patch.object(driver, "load", nothing),
            mock.patch.object(driver, "load_compiled", nothing),
        ):
            self.assertRaises(ValueError, driver.drive, None, plan(0), nothing)

    def test_stale_builds_are_refused(self):
        names = [*driver.SOURCES, *driver.FILTERS, *driver.COMPILED]
        with tempfile.TemporaryDirectory() as folder, contextlib.chdir(folder):
            for name in names:
                Path(name).parent.mkdir(parents=True, exist_ok=True)
                Path(name).write_text(name)
            stamp = Path("build/rank_lines/stamp")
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


class Graft(unittest.TestCase):
    source = (
        f"import a\n\n\n{graft.START}input):\n    if some:\n        if one:\n            pass\n"
        f"{graft.OLD}    return output\n\n\ndef last():\n    pass\n"
    )

    def test_both_places_hold_the_same_code(self):
        first, last = graft.graft(self.source), graft.graft(self.source, end=True)
        lines = (HERE / "rank_lines/lines.py.in").read_text()
        for text in (first, last):
            self.assertEqual((text.count(lines), text.count(graft.NEW)), (1, 1))
            self.assertNotIn(graft.OLD, text)
            compile(text, "filters", "exec")
        self.assertLess(first.index(lines), first.index(graft.START))
        self.assertTrue(last.endswith(lines))

    def test_the_patch_for_main_has_the_same_code(self):
        patch = (HERE / "rank_lines/scipy-main.patch").read_text()
        code, _, tests = patch.partition("--- a/scipy/ndimage/tests/")
        added = "".join(
            line[1:] + "\n"
            for line in code.splitlines()
            if line.startswith("+") and not line.startswith("+++")
        )
        lines = (HERE / "rank_lines/lines.py.in").read_text()
        self.assertEqual(added, f"{lines}\n\n{graft.NEW.replace(graft.CALL, '')}")
        self.assertIn("+class TestRankFilterOneAxis:", tests)

    def test_another_source_is_refused(self):
        for text in (
            self.source.replace("else:", "elif two:"),
            self.source.replace("docfiller", "other"),
            self.source * 2,
        ):
            self.assertRaises(ValueError, graft.graft, text)


if __name__ == "__main__":
    unittest.main()
