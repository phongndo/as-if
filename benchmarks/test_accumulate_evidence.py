"""The driver of the NumPy accumulate sessions, their parts, their reader and its loss rule."""

import copy
import math
import mmap
import os
import shutil
import tempfile
import unittest
from functools import cache
from pathlib import Path
from unittest import mock

import accumulate
import accumulate_evidence as reader
from accumulate import (
    ARMS,
    FAULTS,
    FEW,
    LAYOUTS,
    MEMORY,
    PAIRS,
    PARTS,
    SEEDS,
    SUITES,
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
    arm.call.return_value = 1, 0, 1, b"0" * 64
    arms = {(alt, seed): dict.fromkeys(ARMS, arm) for alt in LAYOUTS for seed in SEEDS}
    with mock.patch.object(accumulate, "WORKER", Path(__file__)):
        accumulate.drive(Session(), None, todo, arms)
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
                "build": {
                    f"numpy-{a}{alt}.so": a + alt for a in ARMS for alt in LAYOUTS
                },
                "libraries": {
                    f"build/fresh-{i}/numpy-{a}{alt}-s{s}.so": {"sha256": a + alt}
                    for a in ARMS
                    for alt, _ in todo
                    for s in SEEDS
                },
                "memory": dict(MEMORY),
                "runs": {
                    name: {
                        "output_sha256": "o",
                        "input_sha256": "i",
                        "faults": {arm: [0] * 30 for arm in reader.split(name)[2]},
                    }
                    for name in driven(todo)
                },
            }
        )
    return cpu, parts, 0


class Accumulate(unittest.TestCase):
    def test_parts_are_the_plan(self):
        for suite, calls in SUITES.items():
            whole = list(reader.schedule(plan(suite)))
            self.assertEqual(len(whole), len(set(calls)) * len(PAIRS) * reader.CELLS)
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
            parts[2]["build"] = parts[2]["build"] | {"accumulate.patch": "q"}

        def linked(parts):
            first = next(iter(parts[1]["libraries"]))
            parts[1]["libraries"][first] = {"sha256": "other"}

        def stale(parts):
            for m in parts:
                m["build"] = m["build"] | {"numpy-both.so": "newer"}

        def other_bits(parts):
            next(iter(parts[0]["runs"].values()))["output_sha256"] = "x"

        def waited(parts):
            parts[1]["workers"]["wait_ns"] = 11

        def defaults(parts):
            del parts[0]["memory"]

        def other_limits(parts):
            parts[0]["memory"] = MEMORY | {"MALLOC_TRIM_THRESHOLD_": "131072"}

        def first(parts):
            return next(iter(parts[0]["runs"].values()))["faults"]

        def uncounted(parts):
            first(parts)["lanes"].pop()

        def one_arm(parts):
            del first(parts)["stock"]

        def moving_heap(parts):
            first(parts)["lanes"][::2] = [7596] * 15

        for suite, calls in SUITES.items():
            good = [session(suite), session(suite, 14)]
            _, cells = reader.read(suite, good, "abc")
            self.assertEqual(len(cells), len(calls) * len(PAIRS))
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
                (defaults, "limits of the allocator"),
                (other_limits, "limits of the allocator"),
                (uncounted, "page faults of each block"),
                (one_arm, "page faults of each block"),
                (moving_heap, "too many page faults"),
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

    def test_sessions_with_the_defaults_hold_no_faults(self):
        old = session("programs")
        for m in old[1]:
            del m["memory"]
            for s in m["runs"].values():
                del s["faults"]
        reader.read("programs", [old], "abc", defaults=True)
        with self.assertRaisesRegex(ValueError, "limits of the allocator"):
            reader.read("programs", [session("programs")], "abc", defaults=True)

    def test_arms_must_keep_their_memory(self):
        still, moving = [0] * 30, [7596, 0, 9265] * 10
        for one, other, want in (
            (still, still, True),
            ([FAULTS] * 30, still, True),
            ([7596] * FEW + [0] * (30 - FEW), still, True),
            ([FAULTS + 1] * (FEW + 1) + [0] * (29 - FEW), still, False),
            (moving, still, False),
            (still, moving, False),
            (moving, moving, False),  # no difference, but the cost of a fault varies
        ):
            faults = {"stock": one, "lanes": other}
            self.assertEqual(accumulate.settled("sauvola-720p", faults), want)
        new = {"stock": [5860] * 30, "lanes": [5860] * 30}
        self.assertTrue(accumulate.settled(accumulate.NEW_PAGES, new))
        self.assertIn(accumulate.NEW_PAGES, SUITES["calls"])

    def test_the_driver_counts_the_faults_of_the_blocks(self):
        class Arm:
            """A worker whose calls fault by turns, after more in the calls that warm up"""

            def __init__(self, faults):
                self.now, self.all, self.turn = 0, faults, 0

            def faults(self):
                return self.now

            def call(self, *_):
                self.now += (
                    self.all[self.turn % len(self.all)] if self.turn > 3 else 9000
                )
                self.turn += 1
                return 1, 0, 1, b"0" * 64

        class Session:
            exploratory, saved = False, 0

            def pair(self, *args, units):
                *_, base, new, measure = args
                for _ in range(4 + 30):
                    for arm in base, new:
                        measure(arm, 1)
                self.stats = {}
                return self.stats

            def save(self):
                self.saved += 1

        for lanes, refused in (([2], False), ([7596, 0], True)):
            arms = {a: Arm(lanes if a == "lanes" else [1]) for a in ARMS}
            arms["stock"].turn = 1  # its first call makes the expected result
            s = Session()
            with (
                self.subTest(lanes=lanes),
                mock.patch.object(accumulate, "WORKER", Path(__file__)),
                mock.patch.object(accumulate, "PAIRS", PAIRS[:1]),
            ):
                call = s, None, ["sauvola-720p"], arms, "x", 11
                if refused:
                    with self.assertRaisesRegex(ValueError, "7596"):
                        accumulate.compare(*call)
                else:
                    accumulate.compare(*call)
                want = {"stock": [1] * 30, "lanes": (lanes * 30)[:30]}
                self.assertEqual(s.stats["faults"], want)
                self.assertEqual(s.saved, 1)

    def test_faults_come_from_the_kernel(self):
        worker = accumulate.Worker.__new__(accumulate.Worker)
        worker.process = mock.MagicMock(pid=os.getpid())
        before = worker.faults()
        with mmap.mmap(-1, 64 * mmap.PAGESIZE) as pages:
            for i in range(64):
                pages[i * mmap.PAGESIZE] = 1
        self.assertGreaterEqual(worker.faults() - before, 4)

    def test_every_worker_gets_the_limits(self):
        self.assertEqual(
            accumulate.environment(Path()) | MEMORY, accumulate.environment(Path())
        )

    def test_the_first_program_sessions_blocked(self):
        rows = [
            {"median_speedup": x, "seed": s, "bootstrap_95": [x, x]}
            for x, s in zip([1.3, 1.1, 0.6, 1.3, 1.3, 0.9] * 2, SEEDS * 4, strict=True)
        ]
        good = [r | {"median_speedup": 1.2} for r in rows]
        cells = {(n, p): good for n in SUITES["programs"] for p in PAIRS}
        lost = cells | {("sauvola-720p", PAIRS[0]): rows}
        for found, why in (
            (lost, None),
            (cells, "blocking"),
            (dict.fromkeys(cells, rows), "blocking"),
        ):
            with (
                mock.patch.object(reader, "sessions", lambda _: []),
                mock.patch.object(
                    reader, "read", lambda *_, found=found, **__: ("built", found)
                ),
                mock.patch.object(reader, "print", create=True) as shown,
            ):
                if why:
                    self.assertRaisesRegex(
                        ValueError, why, reader.blocked, "first-programs"
                    )
                    continue
                self.assertEqual(reader.blocked("first-programs"), "built")
                self.assertIn("seed 47 0.60-0.90", str(shown.mock_calls))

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
            for name in "cumsum-1000x100", "kept-small-3x3":
                self.assertEqual(reader.judge(name, rows), want, (name, lost))

    def test_a_kept_call_must_not_lose_a_little_everywhere(self):
        for gain, want in ((0.975, ""), (0.965, "BLOCKS")):
            rows = [{"median_speedup": gain}] * 12
            for name in "kept-small-3x3", "frame-cumsum-narrow":
                self.assertEqual(reader.judge(name, rows), want)
            self.assertEqual(reader.judge("cumsum-1000x100", rows), "")

    def test_chance_rarely_keeps_the_halves_apart(self):
        @cache
        def ways(n, m, against):
            """The orders of n and m blocks in which so many pairs go one way."""
            if not n or not m or against < 0:
                return int(against == 0)
            return ways(n - 1, m, against - m) + ways(n, m - 1, against)

        for limit, rare in ((reader.MIXED, True), (reader.MIXED + 1, False)):
            both_ways = 2 * sum(ways(15, 15, u) for u in range(limit))
            self.assertEqual(1000 * both_ways <= math.comb(30, 15), rare)

    def test_which_builds_alternate(self):
        still, turns = [100, 101] * 15, [100, 103] * 15
        self.assertEqual(reader.halves(still), ())  # less than 2% apart
        self.assertEqual(reader.halves(turns), ([100] * 15, [103] * 15))
        self.assertEqual(reader.halves(turns[1:] + [100]), ([100] * 15, [103] * 15))
        # 90 of the 225 pairs go against the medians, as often happens by chance
        self.assertEqual(reader.halves([100, 104] * 9 + [104, 100] * 6), ())
        run = {"blocks": [[300, 200] * 15, [100, 150] * 15]}
        found = reader.alternating({"a": [run, {"blocks": [still, still]}]})
        self.assertIn("In 1 of their 2 comparisons", found)
        self.assertIn("up to 1.50 times", found)
        self.assertEqual(reader.in_fast_blocks(run), 2)
        with self.assertRaisesRegex(ValueError, "does not say: In 1 of"):
            reader.says(reader.PAGE, [found])

    def test_the_calls_with_two_times(self):
        old, new, _ = reader.FIELDS
        slow, *fast = (
            {old: a, new: b} for a, b in ((2.5, 0.5), (2.4, 0.352), (2, 0.4))
        )
        names = [(f"{f}-1000x1000", p) for f in ("cumsum", "cumprod") for p in PAIRS]
        found = reader.states(dict.fromkeys(names, [slow, *fast] * 4))
        self.assertIn(
            "In 16 of their 48 runs the patched build takes 0.50 to 0.50", found
        )
        self.assertIn("in the others 0.35 to 0.40", found)
        with self.assertRaisesRegex(ValueError, "same runs"):
            reader.states({n: [slow | {old: 2.4}, *fast] for n in names})

    def test_the_committed_sources_made_what_was_timed(self):
        root = Path(__file__).parents[1]
        files = accumulate.WORKER, *(accumulate.FILES / f for f in accumulate.SOURCES)
        good = {f: digest((root / f).read_bytes()) for f in files}
        for changed in None, *files:
            now = good | ({changed: "0" * 64} if changed else {})
            artifacts = {str(accumulate.WORKER): now[accumulate.WORKER]}
            stamp = {f.name: now[f] for f in files[1:]}
            with self.subTest(changed=changed):
                if changed:
                    with self.assertRaisesRegex(ValueError, str(changed)):
                        reader.committed(root, artifacts, stamp)
                else:
                    reader.committed(root, artifacts, stamp)

    def test_refuses_a_stale_build(self):
        sources = Path(__file__).parent / "numpy_accumulate"
        with (
            tempfile.TemporaryDirectory() as d,
            mock.patch.object(accumulate, "BUILD", Path(d) / "numpy"),
        ):
            build = accumulate.BUILD
            stamp = build / "sums"

            def fresh():
                shutil.rmtree(build, ignore_errors=True)
                build.mkdir()
                for arm in ARMS:
                    for alt in LAYOUTS:
                        (build / f"numpy-{arm}{alt}.so").write_text(arm + alt)
                (build / "register.patch").write_text("register")
                for f in "accumulate.patch", "build.sh":
                    shutil.copy(sources / f, build)
                sign()

            def sign():
                files = sorted(f for f in build.iterdir() if f != stamp)
                lines = [f"{digest(f.read_bytes())}  {f.name}\n" for f in files]
                stamp.write_text("".join(lines))

            def unfinished():
                stamp.unlink()

            def relinked():
                (build / "numpy-both.so").write_text("stock")

            def short():
                (build / "numpy-both.so").unlink()
                sign()

            def old_patch():
                (build / "accumulate.patch").write_text("before")
                sign()

            def old_script():
                (build / "build.sh").write_text("before")
                sign()

            fresh()
            accumulate.check_build()
            for spoil in unfinished, relinked, short, old_patch, old_script:
                fresh()
                spoil()
                with (
                    self.subTest(spoil=spoil.__name__),
                    self.assertRaises((ValueError, FileNotFoundError)),
                ):
                    accumulate.check_build()


if __name__ == "__main__":
    unittest.main()
