"""The driver of the NumPy argsort sessions, their parts, their reader and its loss rule."""

import copy
import importlib.util
import random
import shutil
import tempfile
import unittest
from pathlib import Path
from unittest import mock

import argsort
import argsort_evidence as reader
import record
from argsort import (
    CONTROLS,
    KEPT,
    LAYOUTS,
    LIBRARIES,
    MEMORY,
    NEARLY,
    NEW,
    PARTS,
    PROCESSES,
    SEEDS,
    SUITES,
    baselines,
    plan,
)
from trial import digest


def driven(todo):
    """The run names of the driver's own loops, without a build or a timing"""
    names = []

    class Session:
        exploratory = False

        def pair(self, label, seed, name, _in, _want, _out, base, new, _f, *, units):
            names.append(f"{label}-{name}-{base}-vs-{new}-s{seed}")
            return {}

        def save(self):
            pass

    arm = mock.MagicMock()
    arm.call.return_value = 1, 0, b"0" * 64
    workers = {
        (alt, seed): dict.fromkeys(PROCESSES, arm) for alt in LAYOUTS for seed in SEEDS
    }
    with mock.patch.object(argsort, "WORKER", Path(__file__)):
        argsort.drive(Session(), None, todo, workers)
    return names


def session(suite, cpu=11):
    """A session with the fields that the reader takes from validated parts"""
    parts = []
    for i in range(PARTS[suite]):
        todo = plan(suite, i)
        parts.append(
            {
                "cpu": cpu,
                "exploratory": False,
                "revision": "abc",
                "schedstat": "thread-self",
                "workers": {"elapsed_ns": 1000, "wait_ns": 10},
                "python": ["3"],
                "artifacts": {"worker.py": "w"},
                "memory": MEMORY,
                "build": {
                    f"numpy-{a}{alt}.so": a + alt for a in LIBRARIES for alt in LAYOUTS
                },
                "libraries": {
                    f"build/fresh-{i}/numpy-{a}{alt}-s{s}.so": {"sha256": a + alt}
                    for a in LIBRARIES
                    for alt, _ in todo
                    for s in SEEDS
                },
                "runs": {
                    name: {
                        "output_sha256": "o",
                        "input_sha256": "i",
                        "faults": {
                            arm: [400 * (reader.split(name)[1] in NEW)] * 30
                            for arm in (reader.split(name)[2], "radix")
                        },
                    }
                    for name in driven(todo)
                },
            }
        )
    return cpu, parts, 0


def timed(key, names, seed):
    """What the driver writes for a comparison of these arms: the statistics and the rows"""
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


class Argsort(unittest.TestCase):
    def test_parts_are_the_plan(self):
        for suite, calls in SUITES.items():
            whole = list(reader.schedule(plan(suite)))
            count = sum(len(baselines(name)) for name in calls)
            self.assertEqual(len(set(whole)), count * reader.CELLS)
            parts = []
            for i in range(PARTS[suite]):
                todo = plan(suite, i)
                self.assertEqual(len(todo), 1, "one layout")
                self.assertTrue(todo[0][1])
                want = list(reader.schedule(todo))
                self.assertEqual([reader.split(x) for x in driven(todo)], want)
                parts += want
            self.assertEqual(sorted(parts), sorted(whole))

    def test_reader_takes_whole_sessions_only(self):
        def missing(parts):
            parts.pop()

        def twice(parts):
            parts[1] = parts[0]

        def dropped(parts):
            parts[0]["runs"].popitem()

        def swapped(parts):
            first = next(iter(parts[0]["runs"]))
            parts[0]["runs"][first] = parts[0]["runs"].pop(first)

        def patched(parts):
            parts[2]["build"] = parts[2]["build"] | {"argsort.patch": "q"}

        def linked(parts):
            first = next(iter(parts[1]["libraries"]))
            parts[1]["libraries"][first] = {"sha256": "other"}

        def stale(parts):
            for m in parts:
                m["build"] = m["build"] | {"numpy-radix.so": "newer"}

        def other_bits(parts):
            next(iter(parts[0]["runs"].values()))["output_sha256"] = "x"

        def waited(parts):
            parts[1]["workers"]["wait_ns"] = 11

        def free(parts):
            parts[0]["memory"] = {}

        def faulty(parts):  # one of two results is new each time
            next(iter(parts[0]["runs"].values()))["faults"]["radix"] = [0, 400] * 15

        def kept(parts):  # a call that should have had new memory
            for m in parts:
                for name, run in m["runs"].items():
                    if reader.split(name)[1] in NEW:
                        run["faults"]["radix"] = [400] * 29 + [0]

        for suite, calls in SUITES.items():
            good = [session(suite), session(suite, 14)]
            _, cells = reader.read(suite, good, "abc")
            self.assertEqual(len(cells), sum(len(baselines(name)) for name in calls))
            self.assertEqual({len(rows) for rows in cells.values()}, {12})
            for spoil, reason in (
                (missing, "parts"),
                (twice, "comparisons or order"),
                (dropped, "comparisons or order"),
                (swapped, "comparisons or order"),
                (patched, "parts differ in build"),
                (linked, "changed"),
                (stale, "not those of the build"),
                (other_bits, "outputs"),
                (waited, "waited"),
                (free, "limits of the allocator"),
                (faulty, "too many or too few page faults"),
                *[(kept, "too many or too few page faults")] * (suite == "calls"),
            ):
                bad = copy.deepcopy(good)
                for _, parts, _ in bad:  # both, so that they still agree
                    spoil(parts)
                with (
                    self.subTest(suite=suite, spoil=spoil.__name__),
                    self.assertRaisesRegex(ValueError, reason),
                ):
                    reader.read(suite, bad, "abc")
            bad = copy.deepcopy(good)
            for m in bad[1][1]:
                m["python"] = ["4"]
            with self.assertRaisesRegex(ValueError, "sessions differ"):
                reader.read(suite, bad, "abc")

    def test_two_losses_in_one_session_block(self):
        for lost, want in (
            ((), ""),
            ((3,), "accident"),
            ((5, 6), "accident"),  # one in each session
            ((0, 5), "BLOCKS"),
            ((0, 1), "BLOCKS"),  # in one layout
            ((7, 8), "BLOCKS"),
        ):
            rows = [{"median_speedup": 0.94 if i in lost else 1} for i in range(12)]
            for name in "argsort-f8-1000000", "rows-sorted-300":
                self.assertEqual(reader.judge(name, "stock", rows), want, (name, lost))
            self.assertEqual(reader.judge("argsort-f8-1000000", "default", rows), "")

    def test_nearly_sorted_input_blocks_below_its_own_limit(self):
        for low, want in ((0.71, ""), (0.69, "BLOCKS")):
            rows = [{"median_speedup": g} for g in (low, low, *[0.8] * 10)]
            for name in NEARLY:
                self.assertEqual(reader.judge(name, "stock", rows), want)
            self.assertEqual(reader.judge("rows-ties-1000", "stock", rows), "BLOCKS")
        self.assertLess(set(NEARLY), set(KEPT))
        lost = [{"median_speedup": 0.5}] * 12
        judged = [n for n in KEPT + NEW if reader.judge(n, "stock", lost) == "BLOCKS"]
        self.assertEqual(sorted({*KEPT, *NEW} - {*judged}), CONTROLS)

    def test_page_faults_stop_the_driver(self):
        """The first worker held a result during the next call, and stock was out of step."""

        class Worker:
            def __init__(self, faults):
                self.each, self.count = faults, 0

            def call(self, *_):
                self.count += 1
                return 1, 0, b"0" * 64

            def faults(self):
                return sum(self.each[i % len(self.each)] for i in range(self.count))

        class Session:
            exploratory = True

            def pair(self, *args, units):
                *_, base, new, measure = args
                for _ in range(9):
                    measure(base, 1)
                    measure(new, 1)
                return {}

            def save(self):
                pass

        for faults, stops in (((0,), False), ((0, 0, 0, 65), False), ((0, 400), True)):
            workers = {name: Worker(faults) for name in PROCESSES}
            args = Session(), None, ["rows-tail-1000"], workers, "bench-argsort", 11
            with (
                self.subTest(faults=faults),
                mock.patch.object(argsort, "WORKER", Path(__file__)),
            ):
                if stops:
                    with self.assertRaisesRegex(ValueError, "400"):
                        argsort.compare(*args)
                else:
                    argsort.compare(*args)
        for name in NEW:
            self.assertTrue(argsort.settled(name, {"stock": [9000] * 30}))
            self.assertFalse(argsort.settled(name, {"stock": [9000] * 29 + [0]}))
            self.assertIn(name.removeprefix("new-"), SUITES["calls"])
            for low, want in ((0.86, ""), (0.84, "BLOCKS")):
                rows = [{"median_speedup": low}] * 12
                self.assertEqual(reader.judge(name, "stock", rows), want)

    def test_a_layout_sets_where_a_function_begins(self):
        path = Path(__file__).with_name("numpy_argsort") / "layout.py"
        spec = importlib.util.spec_from_file_location("layout", path)
        layout = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(layout)
        head = "\t.p2align 4\n\t.type\t_Zf, @function\n_Zf:\n"
        end = "\n\tret\n\t.size\t_Zf, .-_Zf\n"
        for offset, inner, at in (
            (48, 4, 48),
            (48, 5, 32),
            (48, 6, 0),
            (16, 4, 16),
            (16, 5, 0),
            (16, 6, 0),
        ):
            text = f"{head}\t.p2align {inner}{end}" * 2
            skip = f"\t.skip {at}, 0xcc\n" if at else ""
            want = text.replace("\t.p2align 4\n\t.type", f"\t.p2align 6\n{skip}\t.type")
            self.assertEqual(layout.place(text, offset), want, (offset, inner))

    def test_the_table_shows_one_array_and_the_worst_ratio(self):
        before, after, gain = reader.FIELDS
        cell = {before: 4e5, after: 5e5, gain: 0.8}
        results = {(name, "stock"): [cell] * 12 for name in NEARLY}
        results[NEARLY[0], "stock"] = [cell] * 11 + [cell | {gain: 0.7}]
        _, _, first, *_, last = reader.nearly_sorted(results)
        root = Path(__file__).parents[1]
        want = "| shuffled | 1,000 | 2.00 | 2.50 | 0.80 | 0.70 to 0.80 |"
        self.assertEqual(first, want)
        self.assertEqual(last, f"The worst: {NEARLY[0]}, 0.70")
        self.assertIn("SMALL = 200_000 ", (root / argsort.WORKER).read_text())

    def test_a_kept_call_must_not_lose_in_the_median(self):
        rows = [{"median_speedup": g} for g in [0.94, *[0.949, 1.2] * 5, 0.949]]
        rows = [rows[0], *sorted(rows[1:], key=lambda r: r["median_speedup"])]
        self.assertEqual(reader.judge("rows-sorted-300", "stock", rows), "BLOCKS")
        self.assertTrue(
            set(KEPT) < {name for calls in SUITES.values() for name in calls}
        )

    def test_the_archive_takes_every_name(self):
        """record.py splits the arms at hyphens and knows three seeds."""
        # Its bootstrap is slow and does not look at names.
        with mock.patch.object(record, "summarize", lambda _: {"median_speedup": 4}):
            for suite in SUITES:
                for key in driven(plan(suite)):
                    _, _, base, seed = reader.split(key)
                    self.assertTrue(record.name_ok(f"{key}.csv"), key)
                    record.comparison(key, *timed(key, (base, "radix"), seed))
            key = "bench-argsort-rows-f8-300-no-avx-vs-radix-s11"
            rows = timed(key, ("no-avx", "radix"), 11)
            self.assertRaises(ValueError, record.comparison, key, *rows)

    def test_the_committed_sources_made_what_was_timed(self):
        root = Path(__file__).parents[1]
        files = argsort.WORKER, *(argsort.FILES / f for f in argsort.SOURCES)
        good = {f: digest((root / f).read_bytes()) for f in files}
        for changed in None, *files:
            now = good | ({changed: "0" * 64} if changed else {})
            artifacts = {str(argsort.WORKER): now[argsort.WORKER]}
            stamp = {f.name: now[f] for f in files[1:]}
            with self.subTest(changed=changed):
                if changed:
                    with self.assertRaisesRegex(ValueError, str(changed)):
                        reader.committed(root, artifacts, stamp)
                else:
                    reader.committed(root, artifacts, stamp)

    def test_refuses_a_stale_build(self):
        sources = Path(__file__).parent / "numpy_argsort"
        with (
            tempfile.TemporaryDirectory() as d,
            mock.patch.object(argsort, "BUILD", Path(d) / "numpy-argsort"),
        ):
            build = argsort.BUILD
            stamp = build / "sums"

            def fresh():
                shutil.rmtree(build, ignore_errors=True)
                build.mkdir()
                for arm in LIBRARIES:
                    for alt in LAYOUTS:
                        (build / f"numpy-{arm}{alt}.so").write_text(arm + alt)
                (build / "compiler").write_text("gcc")
                for f in argsort.SOURCES:
                    shutil.copy(sources / f, build)
                sign()

            def sign():
                files = sorted(f for f in build.iterdir() if f != stamp)
                lines = [f"{digest(f.read_bytes())}  {f.name}\n" for f in files]
                stamp.write_text("".join(lines))

            def unfinished():
                stamp.unlink()

            def relinked():
                (build / "numpy-radix.so").write_text("stock")

            def short():
                (build / "numpy-radix.so").unlink()
                sign()

            def old_patch():
                (build / "argsort.patch").write_text("before")
                sign()

            def old_script():
                (build / "build.sh").write_text("before")
                sign()

            fresh()
            argsort.check_build()
            for spoil in unfinished, relinked, short, old_patch, old_script:
                fresh()
                spoil()
                with (
                    self.subTest(spoil=spoil.__name__),
                    self.assertRaises((ValueError, FileNotFoundError)),
                ):
                    argsort.check_build()


if __name__ == "__main__":
    unittest.main()
