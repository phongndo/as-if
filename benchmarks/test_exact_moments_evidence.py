"""The build stamp, the parts of the sessions, the driver and the reader of exact-moments-plan.md."""

import contextlib
import copy
import tempfile
import unittest
from pathlib import Path
from unittest import mock

import exact_moments as driver
import exact_moments_evidence as reader
from exact_moments import ARMS, LAYOUTS, PARTS, SEEDS, SOURCES, library, plan
from trial import digest

RUNS = {"calls": 414, "program": 36}


def driven(suite, part=None):
    """The run names of the driver's own loops, without a build or a timing"""
    names, session = [], mock.MagicMock()

    def pair(label, seed, key, _source, _want, _out, base, new, _measure, units):
        assert units
        names.append(f"{label}-{key}-{base}-vs-{new}-s{seed}")

    session.pair = pair
    with (
        tempfile.TemporaryDirectory() as folder,
        mock.patch.object(driver, "version", mock.MagicMock()),
        mock.patch.object(driver, "word", lambda _: bytes(40)),
        mock.patch.object(driver, "digest", lambda _: "0" * 64),
        mock.patch.object(driver, "run", lambda *_, **__: (b"", 0)),
        mock.patch.object(driver.os, "link"),
    ):
        driver.drive(session, suite, plan(suite, part), mock.MagicMock(), Path(folder))
    return names


def record():
    """The stamp of a build from the sources in this tree"""
    root = reader.HERE.parent
    files = {name: digest((root / name).read_bytes()) for name in SOURCES}
    return files | {str(library(a, alt)): a + alt for a in ARMS for alt in LAYOUTS}


def session(suite, cpu=11):
    """A session with the fields that the reader takes from validated parts"""
    parts = []
    for i in range(PARTS[suite]):
        todo = plan(suite, i)
        runs = {
            name: {"output_sha256": "o", "input_sha256": "i"}
            for name in reader.schedule(suite, todo)
        }
        copies = {
            f"build/cpython/fresh/{library(a, alt).stem}-s{seed}.so": {
                "sha256": a + alt
            }
            for alt, _ in todo
            for a in ARMS
            for seed in SEEDS
        }
        m = {
            "cpu": cpu,
            "exploratory": False,
            "revision": "abc",
            "schedstat": "thread-self",
            "artifacts": record(),
            "libraries": copies,
            "runs": runs,
        }
        if suite == "program":
            m |= {"controller_cpu": 6, "waits": {name: [1000, 10] for name in runs}}
        parts.append((m, todo))
    return cpu, parts, 0


class Parts(unittest.TestCase):
    def test_parts_are_the_plan(self):
        for suite, count in RUNS.items():
            whole = list(reader.schedule(suite, plan(suite)))
            self.assertEqual((len(whole), len(set(whole))), (count, count))
            parts = []
            for i in range(PARTS[suite]):
                todo = plan(suite, i)
                self.assertEqual(len(todo), 1, "one layout")
                self.assertTrue(todo[0][1])
                parts += reader.schedule(suite, todo)
            self.assertEqual(sorted(parts), sorted(whole))

    def test_driver_runs_the_schedule(self):
        for suite in RUNS:
            for part in (None, *range(PARTS[suite])):
                want = list(reader.schedule(suite, plan(suite, part)))
                self.assertEqual(driven(suite, part), want)

    def test_reader_takes_whole_sessions_only(self):
        def missing(parts):
            parts.pop()

        def twice(parts):
            parts[1] = parts[0]

        def dropped(parts):
            parts[0][0]["runs"].popitem()

        def swapped(parts):
            runs = parts[0][0]["runs"]
            first = next(iter(runs))
            runs[first] = runs.pop(first)

        def rebuilt(parts):
            parts[1][0]["artifacts"]["build/cpython/tree/python"] = "q"

        def other_bits(parts):
            next(iter(parts[0][0]["runs"].values()))["output_sha256"] = "x"

        for suite, count in RUNS.items():
            good = [session(suite), session(suite, 14)]
            files, cells = reader.read(suite, good, "abc")
            self.assertEqual(files, record())
            self.assertEqual(sum(map(len, cells.values())), 2 * count)
            for spoil in (missing, twice, dropped, swapped, rebuilt, other_bits):
                bad = copy.deepcopy(good)
                spoil(bad[0][1])
                with self.subTest(suite=suite, spoil=spoil.__name__):
                    self.assertRaises(ValueError, reader.read, suite, bad, "abc")

    def test_waits(self):
        def shared(m):
            del m["controller_cpu"]
            m["cpu"] = 6

        def elsewhere(m):
            m["controller_cpu"] = 7

        def long(m):
            m["waits"][next(iter(m["waits"]))][1] = 11

        def unknown(m):
            m["waits"].popitem()

        def never(m):
            m["waits"][next(iter(m["waits"]))] = [0, 0]

        for spoil in (shared, elsewhere, long, unknown, never):
            (_, parts, _) = session("program")
            reader.waits("program", parts[0][0])
            spoil(parts[0][0])
            with self.subTest(spoil.__name__):
                self.assertRaises(
                    (KeyError, ValueError), reader.waits, "program", parts[0][0]
                )
        self.assertRaises(
            ValueError, reader.waits, "calls", session("program")[1][0][0]
        )

    def test_program_reports_its_wait(self):
        with tempfile.TemporaryDirectory() as folder:
            lines = Path(folder) / "lines"
            lines.write_bytes(b"3\n4\n")
            code = "import os, sys; print(sys.stdin.read().split(), os.sched_getaffinity(0))"
            cpu = min(driver.os.sched_getaffinity(0))
            answer, wait = driver.run({}, lines, cpu, code)
            self.assertEqual(answer.decode(), f"['3', '4'] {{{cpu}}}\n")
            self.assertGreaterEqual(wait, 0)
            with self.assertRaisesRegex(ValueError, "SystemExit|bad input|Error"):
                driver.run({}, code="raise ValueError('bad input')")

    def test_reader_refuses_another_build(self):
        # The same change in every part of both sessions, so that only the sources tell.
        for name in (*SOURCES, *(str(library(a, "")) for a in ARMS)):
            both = [session("calls"), session("calls", 14)]
            for _, parts, _ in both:
                for m, _ in parts:
                    m["artifacts"][name] = "0" * 64
            with self.subTest(name), self.assertRaisesRegex(ValueError, "build|built"):
                reader.read("calls", both, "abc")

    def test_losses(self):
        for lost, want in (
            ((), ""),
            ((3,), "accident"),  # one
            ((0, 5), "BLOCKS"),  # two in the first session
            ((7, 8), "BLOCKS"),  # two in the second
            ((5, 6), "accident"),  # one in each
            ((0, 7, 11), "BLOCKS"),
        ):
            rows = [{"median_speedup": 0.94 if i in lost else 2} for i in range(12)]
            for name in ("mean-floats-10", "stdev-mixed-1000", "program-ints-10"):
                self.assertEqual(reader.judge(name, rows), want, (name, lost))
            # Here only the helper's reading can cost time, so there is no accident.
            for name in ("mean-late-10", "stdev-decimals-3", "mean-queue-1000"):
                got = reader.judge(name, rows)
                self.assertEqual(got, "BLOCKS" if lost else "", (name, lost))
        rows = [{"median_speedup": 0.95}] * 12
        self.assertEqual(reader.judge("mean-late-10", rows), "")


class Stamp(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.enterContext(contextlib.chdir(folder.name))
        self.loaded = "build/cpython/tree/build/lib.x/math.so"
        self.files = [
            *SOURCES,
            str(driver.PYTHON),
            *(str(driver.BUILD / a / "statistics.py") for a in ARMS),
            *(str(library(a, alt)) for a in ARMS for alt in LAYOUTS),
            self.loaded,
        ]
        for name in self.files:
            Path(name).parent.mkdir(parents=True, exist_ok=True)
            Path(name).write_text(f"the bytes of {name}")
        self.enterContext(
            mock.patch.object(driver, "extensions", lambda: [self.loaded])
        )
        self.write(self.files)

    def write(self, files):
        lines = [f"{digest(Path(f).read_bytes())}  {f}\n" for f in files]
        (driver.BUILD / "stamp").write_text("".join(lines))

    def test_whole_build(self):
        self.assertEqual(sorted(driver.stamp()), sorted(self.files))
        # Named here again, as build.sh hashes them, so that none is forgotten.
        names = "build.sh", "SHA256SUMS", "exact_sums.h", "statistics.patch"
        self.assertEqual(SOURCES, [f"benchmarks/cpython/{name}" for name in names])
        script = (reader.HERE / "cpython/build.sh").read_text()
        self.assertIn(f"sha256sum benchmarks/cpython/{{{','.join(names)}}}", script)

    def test_one_byte_in_any_file(self):
        for name in self.files:
            good = Path(name).read_bytes()
            Path(name).write_bytes(good[:-1] + bytes([good[-1] ^ 1]))
            with self.subTest(name), self.assertRaisesRegex(ValueError, "changed"):
                driver.stamp()
            Path(name).write_bytes(good)
        driver.stamp()

    def test_missing(self):
        for name in self.files:
            self.write([f for f in self.files if f != name])
            with self.subTest(name), self.assertRaisesRegex(ValueError, "not from"):
                driver.stamp()
        self.write(self.files)
        Path(self.loaded).unlink()
        self.assertRaisesRegex(ValueError, "changed", driver.stamp)
        (driver.BUILD / "stamp").unlink()
        self.assertRaisesRegex(ValueError, "no build", driver.stamp)


if __name__ == "__main__":
    unittest.main()
