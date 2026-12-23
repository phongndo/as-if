"""The driver of the NumPy accumulate sessions, their parts, their reader and its loss rule."""

import copy
import shutil
import tempfile
import unittest
from pathlib import Path
from unittest import mock

import accumulate
import accumulate_evidence as reader
from accumulate import ARMS, LAYOUTS, PAIRS, PARTS, SEEDS, SUITES, plan
from trial import digest


def driven(todo):
    """The run names of the driver's own loops, without a build or a timing"""
    names = []

    class Session:
        def pair(self, label, seed, name, _in, _want, _out, base, new, _f, *, units):
            names.append(f"{label}-{name}-{base}-vs-{new}-s{seed}")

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
                "runs": {
                    name: {"output_sha256": "o", "input_sha256": "i"}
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
            for name in "cumsum-1000x100", "kept-small-3x3":
                self.assertEqual(reader.judge(name, rows), want, (name, lost))

    def test_a_kept_call_must_not_lose_a_little_everywhere(self):
        for gain, want in ((0.975, ""), (0.965, "BLOCKS")):
            rows = [{"median_speedup": gain}] * 12
            for name in "kept-small-3x3", "frame-cumsum-narrow":
                self.assertEqual(reader.judge(name, rows), want)
            self.assertEqual(reader.judge("cumsum-1000x100", rows), "")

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
