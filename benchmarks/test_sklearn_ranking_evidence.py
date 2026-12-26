"""The plan, the driver and the reader of the ranking sessions agree, and refuse what they should."""

import contextlib
import copy
import random
import sys
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest import mock

import record
import sklearn_ranking_evidence as reader
from sklearn_ranking_cells import (
    ARMS,
    LOSS,
    LRAP,
    PARTS,
    SEEDS,
    cells,
    path,
    plan,
    seconds,
    title,
)
from trial import digest

# The driver needs scikit-learn only for the calls that these tests replace.
WITHOUT = (
    *("numpy", "scipy", "scipy.sparse", "sklearn", "sklearn.ensemble"),
    "sklearn.inspection",
    *("sklearn.linear_model", "sklearn.metrics", "sklearn.model_selection"),
    "sklearn.tree",
)
with mock.patch.dict(sys.modules, {name: mock.MagicMock() for name in WITHOUT}):
    import sklearn_ranking as driver

RUNS = 462
STOCK = "build/sklearn_ranking/ranking_stock.py"


def session(cpu):
    """A session with the fields that the reader takes from validated parts."""
    parts = [
        {
            "cpu": cpu,
            "exploratory": False,
            "revision": "abc",
            "schedstat": "thread-self",
            "artifacts": dict(reader.FILES),
            "packages": dict(reader.PACKAGES),
            "libraries": {"_multiarray_umath.so": {"sha256": reader.NUMPY}},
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
        for arm in ARMS:
            found = [
                cell
                for part in range(PARTS)
                for other, block in plan(part)
                for cell in block
                if other == arm
            ]
            self.assertEqual(sorted(found), sorted(cells()))
        self.assertLessEqual(PARTS, 10)
        for part in range(PARTS):
            self.assertLessEqual(sum(seconds(c) for _, b in plan(part) for c in b), 41)

    def test_driver_runs_the_schedule(self):
        for part in (None, *range(PARTS)):
            names = []

            def run(_session, _arms, arm, seed, cell, names=names):
                names.append(f"sklearn-{title(cell)}-{cell[4]}-vs-{arm}-s{seed}")

            with (
                mock.patch.object(driver, "run", run),
                mock.patch.object(driver, "load"),
            ):
                driver.drive(None, plan(part))
            self.assertEqual(names, [key for key, _, _ in reader.schedule(plan(part))])

    def test_the_archive_takes_every_name(self):
        # Its bootstrap is slow and does not look at names.
        fixed = mock.patch.object(record, "summarize", lambda _: {"median_speedup": 4})
        fixed.start()
        self.addCleanup(fixed.stop)
        for key, (name, _), seed in reader.schedule(plan()):
            names = key[len(f"sklearn-{name}-") : -len(f"-s{seed}")].split("-vs-")
            record.comparison(key, *timed(key, names, seed))

    def test_cells(self):
        names = [(title(c), c[4]) for c in cells()]
        self.assertEqual(len(names), len(set(names)))
        self.assertLessEqual({*reader.PRIMARY, *reader.CONTROLS}, {*names})
        self.assertFalse({*reader.PRIMARY} & reader.CONTROLS)
        self.assertEqual({path(c) for c in cells()}, {"new", "old", "none"})
        self.assertEqual({c[4] for c in cells()}, {"stock", "user", "draft"})

    def test_limits(self):
        for cell, want in (
            ((LRAP, 7, 10), "old"),
            ((LRAP, 8, 2047), "new"),
            ((LRAP, 8, 2048), "old"),
            ((LOSS, 8, 256), "new"),
            ((LOSS, 8, 257), "old"),
            (("dcg_score", 8, 5000), "new"),
            (("ndcg_score", 7, 10), "old"),
            (("coverage_error", 1000, 10), "none"),
        ):
            self.assertEqual(path((*cell, "ties", "stock")), want, cell)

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
            parts[2]["artifacts"]["benchmarks/sklearn_ranking/ranking.patch"] = "b" * 64

        def unnamed(parts):
            for m in parts:
                m["artifacts"].pop("build/sklearn_ranking/ranking_draft.py")

        def other_release(parts):
            for m in parts:
                m["artifacts"][STOCK] = "b" * 64

        def other_kernels(parts):
            for m in parts:
                m["libraries"]["_multiarray_umath.so"]["sha256"] = "c" * 64

        def other_packages(parts):
            parts[3]["packages"]["sklearn"] = "1.10.1"

        def oldest_packages(parts):
            for m in parts:
                m["packages"] |= {"numpy": "1.26.3", "scipy": "1.12.0"}

        def other_patch(parts):
            for m in parts:
                m["artifacts"]["benchmarks/sklearn_ranking/ranking.patch"] = "b" * 64

        def other_result(parts):
            for m in parts:
                m["artifacts"]["build/sklearn_ranking/ranking_pass.py"] = "b" * 64

        def other_draft(parts):
            for m in parts:
                m["artifacts"]["build/sklearn_ranking/ranking_draft.py"] = "b" * 64

        def other_revision(parts):
            for m in parts:
                m["revision"] = "abd"

        def other_lines(parts):
            for m in parts:
                m["artifacts"]["benchmarks/sklearn_ranking/today.py"] = "b" * 64

        def other_words(parts):
            next(iter(parts[0]["runs"].values()))["output_sha256"] = "x"

        def exploratory(parts):
            parts[-1]["exploratory"] = True

        for spoil in (
            *(missing, twice, dropped, swapped, changed, unnamed, other_release),
            *(other_kernels, other_packages, other_words, exploratory),
            *(oldest_packages, other_patch, other_lines, other_result),
            *(other_draft, other_revision),
        ):
            # In one session, and the same in both. Then nothing differs between them.
            for sessions in ((1,), (0, 1)):
                if spoil is other_words and len(sessions) == 2:
                    continue  # only a second answer can show that the first is wrong
                bad = copy.deepcopy(good)
                for i in sessions:
                    spoil(bad[i][1])
                with self.subTest(spoil=spoil.__name__, sessions=sessions):
                    self.assertRaises(ValueError, reader.read, bad, "abc")


class Decisions(unittest.TestCase):
    def test_two_losses_in_one_session_block(self):
        name, control = ("lrap-1x10-ties", "stock"), ("coverage-1000x10-ties", "stock")
        user = "ndcg-1000x10-none", "user"
        twice = "dcg-1000x10-overflow", "stock"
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
            self.assertEqual(reader.judge(user, rows), "user" if lost else "")
            self.assertEqual(reader.judge(twice, rows), "expected" if lost else "")
            edge = [{"median_speedup": 0.95 if i in lost else 2} for i in range(12)]
            self.assertEqual(reader.judge(name, edge), "")

    def test_report_names_losses_and_controls(self):
        fine = {"median_speedup": 1.0, reader.FIELDS[0]: 1, reader.FIELDS[1]: 1}
        runs = {(title(c), c[4]): [dict(fine) for _ in range(12)] for c in cells()}
        for i in (1, 2):
            runs["loss-8x100-ties", "stock"][i]["median_speedup"] = 0.9
            runs["loss-1000x100-ties", "user"][i]["median_speedup"] = 0.9
        lines, lost = reader.report(runs)
        blocks, users = ("loss-8x100-ties", "stock"), ("loss-1000x100-ties", "user")
        self.assertEqual(dict(lost), {"BLOCKS": [blocks], "user": [users]})
        shown = {tuple(line.split()[:2]) for line in lines}
        self.assertEqual(shown, reader.CONTROLS | {blocks, users})

    def test_the_first_table_shows_the_spread(self):
        runs = {(title(c), c[4]): [{"median_speedup": 2.0}] * 12 for c in cells()}
        runs["loss-20x10-ties", "stock"] = [
            {"median_speedup": 1 + i / 100} for i in range(12)
        ]
        lines = reader.table(runs)
        self.assertEqual(
            lines[2], "| importance-forest-100x10-program | 2.00 to 2.00 |"
        )
        head = 2 + len(reader.PROGRAMS) + 1
        self.assertEqual(len(lines), head + 2 + len(reader.SPREAD))
        self.assertTrue(lines[head + 4].startswith("| 20 x 10 | 2.00 to 2.00 |"))
        self.assertTrue(lines[head + 4].endswith("| 1.00 to 1.11 |"))


class Driver(unittest.TestCase):
    def test_a_wrong_path_is_refused(self):
        arms = mock.MagicMock()
        for cell in ((LRAP, 8, 10, "ties", "stock"), (LRAP, 7, 10, "ties", "stock")):
            for seen in ("new", "old"):
                with (
                    mock.patch.object(driver, "taken", lambda *_, seen=seen: seen),
                    mock.patch.object(driver, "data", return_value=()),
                    mock.patch.object(driver, "words", return_value=b"ab"),
                    self.subTest(cell=cell, seen=seen),
                ):
                    if seen == path(cell):
                        driver.run(None, arms, ARMS[0], SEEDS[0], cell)
                    else:
                        with self.assertRaisesRegex(ValueError, "wrong path"):
                            driver.run(None, arms, ARMS[0], SEEDS[0], cell)

    def test_the_counter_sees_a_call_and_restores(self):
        def ranks(scores):
            return scores

        module = SimpleNamespace(_rank_rows=ranks)
        self.assertEqual(
            driver.taken(module, lambda x: module._rank_rows(x), [[1]]), "new"
        )
        self.assertEqual(driver.taken(module, len, [[1]]), "old")
        self.assertIs(module._rank_rows, ranks)

    def test_stale_builds_are_refused(self):
        names = [*driver.SOURCES, *driver.FILES]
        self.assertEqual({*names}, {*reader.FILES})
        with tempfile.TemporaryDirectory() as folder, contextlib.chdir(folder):
            for name in names:
                Path(name).parent.mkdir(parents=True, exist_ok=True)
                Path(name).write_text(name)
            stamp = Path("build/sklearn_ranking/stamp")
            self.assertRaises(ValueError, driver.built)
            lines = [f"{digest(n.encode())}  {n}\n" for n in names]
            stamp.write_text("".join(lines))
            self.assertEqual({*driver.built()}, {*names})
            for name in names:  # any changed source or file
                Path(name).write_text("changed")
                self.assertRaises(ValueError, driver.built)
                Path(name).write_text(name)
            stamp.write_text("".join(lines[1:]))
            self.assertRaises(ValueError, driver.built)


if __name__ == "__main__":
    unittest.main()
