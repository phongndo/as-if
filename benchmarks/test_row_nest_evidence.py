"""The parts of the RowNest sessions, their driver and their reader agree on every run."""

import copy
import unittest
from unittest import mock

import row_nest
import row_nest_evidence as reader
from row_nest import PARTS, SEEDS, plan

RUNS = {"kernels": 3474, "programs": 504}


def driven(suite, part=None):
    """The run names of the driver's own loops, without a build or a timing"""
    names = []

    def compare(_session, label, seed, cell, _source, _size, _call, base, _units):
        names.append(f"{label}-{row_nest.title(cell)}-{base}-vs-pass-s{seed}")

    lib = mock.MagicMock()
    lib.nest_open.return_value = 1
    with (
        mock.patch.object(row_nest, "compare", compare),
        mock.patch.object(row_nest, "Buffer", mock.MagicMock()),
        mock.patch.object(row_nest, "digest", lambda _: "0" * 64),
        mock.patch.object(row_nest, "source_digest", lambda _: "0" * 64),
        mock.patch.object(row_nest.ct, "CDLL", lambda _: lib),
    ):
        row_nest.drive(None, suite, plan(suite, part), mock.MagicMock(), SEEDS)
    return names


def session(suite, cpu=11):
    """A session with the fields that the reader takes from validated parts"""
    parts = []
    for i in range(PARTS[suite]):
        todo = plan(suite, i)
        runs = {
            name: {"output_sha256": "o", "input_sha256": "i"}
            for name in reader.schedule(suite, todo)
        }
        libs = [f.stem for f in row_nest.libraries(suite, todo)]
        parts.append(
            (
                {
                    "cpu": cpu,
                    "exploratory": False,
                    "revision": "abc",
                    "schedstat": "thread-self",
                    "artifacts": {"RowNest.so": "p"},
                    "controls": ["fnv-v1"],
                    "libraries": {f"{f}-s{s}.so": f for f in libs for s in SEEDS},
                    "runs": runs,
                },
                todo,
            )
        )
    return cpu, parts, 0


class Parts(unittest.TestCase):
    def test_parts_are_the_plan(self):
        for suite, count in RUNS.items():
            whole = list(reader.schedule(suite, plan(suite)))
            self.assertEqual(len(whole), count)
            self.assertEqual(len(set(whole)), count)
            parts, cells = [], {"": [], "-alt": []}
            for i in range(PARTS[suite]):
                todo = plan(suite, i)
                self.assertEqual(len(todo), 1, "one link order")
                self.assertTrue(todo[0][1])
                cells[todo[0][0]] += todo[0][1]
                parts += reader.schedule(suite, todo)
            self.assertEqual(sorted(parts), sorted(whole))
            self.assertEqual([*cells.items()], plan(suite))

    def test_driver_runs_the_schedule(self):
        for suite in RUNS:
            for part in (None, *range(PARTS[suite])):
                want = list(reader.schedule(suite, plan(suite, part)))
                self.assertEqual(driven(suite, part), want)

    def test_reader_takes_whole_sessions_only(self):
        for suite, count in RUNS.items():
            good = [session(suite), session(suite, 14)]
            built, controls, cells = reader.read(suite, good, "abc")
            self.assertEqual(controls, ["fnv-v1"])
            self.assertEqual((built, sum(map(len, cells.values()))), ("p", 2 * count))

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
                parts[2][0]["artifacts"] = {"RowNest.so": "q"}

            def recompiled(parts):
                parts[1][0]["controls"] = []

            def other_bits(parts):
                next(iter(parts[0][0]["runs"].values()))["output_sha256"] = "x"

            for spoil in (
                *(missing, twice, dropped, swapped, rebuilt, recompiled, other_bits),
            ):
                bad = copy.deepcopy(good)
                spoil(bad[0][1])
                with self.subTest(suite=suite, spoil=spoil.__name__):
                    self.assertRaises(ValueError, reader.read, suite, bad, "abc")

    def test_verdicts(self):
        far = (64, 64, 64)
        for suite, cell, want in (
            ("programs", ("llama2", "stories15M.bin", "v3", "gcc"), "BLOCKS"),
            ("programs", ("darknet", "rnn.cfg", "v5", "ofast"), "context"),
            ("programs", ("kmeans", (20000, 2, 3), "v3", "stock"), "expected"),
            ("programs", ("kmeans", (20000, 2, 3), "v3", "gcc"), "unexpected"),
            ("programs", ("kmeans", (10000, 16, 32), "v1", "stock"), "BLOCKS"),
            ("programs", ("kmeans", (20000, 8, 16), "v1", "stock"), "unexpected"),
            ("kernels", ("bias", "v3", far, "stock"), "BLOCKS"),
            ("kernels", ("bias", "v3", far, "gcc"), "unexpected"),
            ("kernels", ("bias", "v3", (3, 256, 256), "gcc"), "expected"),
            ("kernels", ("bias", "v3", (3, 256, 256), "stock"), "unexpected"),
            ("kernels", ("gemvd", "v5", (64, 8, 8), "ordered"), "expected"),
            ("kernels", ("bias", "v5", (64, 8, 8), "ordered"), "unexpected"),
            ("kernels", ("pearson", "v1", far, "gcc"), "expected"),
            ("kernels", ("pearson", "v3", far, "gcc"), "unexpected"),
        ):
            self.assertEqual(reader.verdict(suite, cell), want, (suite, cell))

    def test_losses_in_one_session_block(self):
        cell = ("bias", "v3", (64, 64, 64), "stock")
        few = ("bias", "v3", (3, 256, 256), "gcc")
        for lost, want in (
            ((), ("", "")),
            ((3,), ("accident", "expected")),
            ((5, 6), ("accident", "expected")),
            ((0, 5), ("BLOCKS", "expected")),
            ((7, 8), ("BLOCKS", "expected")),
        ):
            rows = [{"median_speedup": 0.94 if i in lost else 2} for i in range(12)]
            found = tuple(reader.judge("kernels", c, rows) for c in (cell, few))
            self.assertEqual(found, want, lost)
        lost = [{"median_speedup": 0.5}] * 12
        for controls, want in ((["bias-v3"], "control"), (["bias-v5"], "BLOCKS")):
            self.assertEqual(reader.judge("kernels", cell, lost, controls), want)
        # Against another compiler the code is never the same.
        other = ("bias", "v3", (64, 64, 64), "gcc")
        self.assertEqual(
            reader.judge("kernels", other, lost, ["bias-v3"]), "unexpected"
        )


if __name__ == "__main__":
    unittest.main()
