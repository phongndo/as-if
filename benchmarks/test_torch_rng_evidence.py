"""The driver and the reader of the random fills agree, and both refuse a stale build."""

import copy
import tempfile
import unittest
from pathlib import Path
from unittest import mock

import torch_rng
import torch_rng_evidence as reader
from torch_rng import FILES, LAYOUTS, PARTS, SEEDS, plan
from trial import digest

WORKLOADS = 70
STAMP = {
    **{f: digest((torch_rng.SOURCES / f).read_bytes()) for f in FILES},
    **{f"{x}.so": digest(x.encode()) for x in LAYOUTS},
}


def session(cpu):
    """A session with the fields that the reader takes from validated parts"""
    parts = []
    for i in range(PARTS):
        order = list(reader.schedule(plan(i)))
        parts.append(
            {
                "cpu": cpu,
                "exploratory": False,
                "revision": "abc",
                "wheel": "w",
                "build": {"compiler": "g++", "sha256": dict(STAMP)},
                "controls": sorted({n for _, n, _ in order} & {"avx2-none"}),
                "libraries": {
                    f"fresh/{x}-s{s}.so": {"sha256": STAMP[f"{x}.so"]}
                    for x, _ in plan(i)
                    for s in SEEDS
                },
                "runs": {
                    key: {"input_sha256": name, "output_sha256": f"{name} {seed}"}
                    for key, name, seed in order
                },
            }
        )
    return parts, []


class Parts(unittest.TestCase):
    def test_parts_are_the_plan(self):
        whole = [r[0] for r in reader.schedule(plan())]
        self.assertEqual(len(set(whole)), WORKLOADS * len(LAYOUTS) * len(SEEDS))
        parts = []
        for i in range(PARTS):
            self.assertEqual(len(plan(i)), 1, "one link order")
            self.assertTrue(plan(i)[0][1])
            parts += [r[0] for r in reader.schedule(plan(i))]
        self.assertEqual(sorted(parts), sorted(whole))

    def test_driver_runs_the_schedule(self):
        def pair(_session, label, seed, name, *_):
            names.append(f"{label}-{name}-stock-vs-block-s{seed}")

        module = mock.MagicMock()
        module.avx512.return_value = False
        with (
            mock.patch.object(torch_rng, "load", lambda _: module),
            mock.patch.object(torch_rng, "fill", lambda *_: (0, 0, 0)),
            mock.patch.object(torch_rng, "program", lambda *_: (0, 0, 0)),
            mock.patch.object(torch_rng, "pair", pair),
        ):
            for i in (None, *range(PARTS)):
                names = []
                torch_rng.drive(None, plan(i), mock.MagicMock())
                self.assertEqual(names, [r[0] for r in reader.schedule(plan(i))])

    def test_reader_takes_whole_sessions_only(self):
        good = [session(11), session(14)]
        _, cells = reader.read(good, "abc")
        self.assertEqual({len(rows) for rows in cells.values()}, {12})
        self.assertEqual(len(cells), WORKLOADS)

        def missing(parts):
            parts.pop()

        def twice(parts):
            parts[1] = parts[0]

        def dropped(parts):
            parts[0]["runs"].popitem()

        def swapped(parts):
            runs = parts[0]["runs"]
            first = next(iter(runs))
            runs[first] = runs.pop(first)

        def other_bits(parts):
            next(iter(parts[0]["runs"].values()))["output_sha256"] = "x"

        def other_wheel(parts):
            parts[3]["wheel"] = "v"

        def other_module(parts):
            parts[2]["build"]["sha256"]["rng.so"] = "x"

        def stale_source(parts):
            for m in parts:
                m["build"]["sha256"]["BlockRandom.h"] = "x"

        def stale_copy(parts):
            next(iter(parts[2]["libraries"].values()))["sha256"] = "x"

        def reached(parts):
            for m in parts:
                m["controls"] = []

        def another_control(parts):
            parts[4]["controls"] = ["avx2-llama"]

        for spoil in (
            *(missing, twice, dropped, swapped, other_bits, other_wheel, other_module),
            *(stale_source, stale_copy, reached, another_control),
        ):
            bad = copy.deepcopy(good)
            spoil(bad[0][0])
            with self.subTest(spoil=spoil.__name__):
                self.assertRaises(ValueError, reader.read, bad, "abc")
        both = copy.deepcopy(good)
        for parts, _ in both:
            stale_source(parts)
        self.assertRaises(ValueError, reader.read, both, "abc")
        self.assertRaises(ValueError, reader.read, good, "abd")

    def test_two_losses_in_one_session_block(self):
        for lost, want in (
            ((), ""),
            ((3,), "accident"),
            ((5, 6), "accident"),
            ((0, 5), "BLOCKS"),
            ((7, 8), "BLOCKS"),
            ((0, 6, 11), "BLOCKS"),
        ):
            rows = [{"median_speedup": 0.94 if i in lost else 2} for i in range(12)]
            self.assertEqual(reader.judge("avx2-llama", rows), want, lost)
            control = "control" if lost else ""
            self.assertEqual(
                reader.judge("avx2-none", rows, reader.CONTROLS), control, lost
            )


class Build(unittest.TestCase):
    def test_driver_refuses_a_stale_build(self):
        with tempfile.TemporaryDirectory() as t:
            build, sources = Path(t, "build"), Path(t, "pytorch")
            build.mkdir()
            sources.mkdir()
            files = [sources / f for f in FILES] + [build / f"{x}.so" for x in LAYOUTS]
            for f in files:
                f.write_text(f.name)
            stamp = "".join(f"{digest(f.read_bytes())}  {f.name}\n" for f in files)
            with (
                mock.patch.object(torch_rng, "BUILD", build),
                mock.patch.object(torch_rng, "SOURCES", sources),
            ):
                self.assertRaises(ValueError, torch_rng.built)
                (build / "rng.sha256").write_text(f"# g++ 14\n{stamp}")
                found = torch_rng.built()
                self.assertEqual(found["compiler"], "g++ 14")
                self.assertEqual({*found["sha256"]}, {f.name for f in files})
                for f in files:
                    f.write_text("changed")
                    with self.subTest(file=f.name):
                        self.assertRaises(ValueError, torch_rng.built)
                    f.write_text(f.name)
                torch_rng.built()
                short = "\n".join(stamp.splitlines()[1:])
                (build / "rng.sha256").write_text(f"# g++ 14\n{short}\n")
                self.assertRaises(ValueError, torch_rng.built)


if __name__ == "__main__":
    unittest.main()
