"""The driver and the reader of the random fills agree, and both refuse a stale build."""

import contextlib
import copy
import io
import json
import random
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

import record
import torch_rng
import torch_rng_evidence as reader
from torch_rng import BASELINES, FILES, LAYOUTS, PARTS, SEEDS, fills, plan
from trial import digest

WORKLOADS = 70


def session(cpu, version=2, revision="abc"):
    """A session with the fields that the reader takes from validated parts"""
    parts = []
    stamp = reader.build(version)["sha256"]
    hour = {11: "10", 14: "11"}[cpu]
    for todo in plan(reader.AGAINST[version]):
        order = list(reader.schedule([todo]))
        work = {name: (kind, shape) for name, _, kind, *shape in todo[2]}
        parts.append(
            {
                "cpu": cpu,
                "exploratory": False,
                "revision": revision,
                "utc_start": f"2026-12-25T{hour}:00:00Z",
                "utc_end": f"2026-12-25T{hour}:00:20Z",
                "wheel": {"libtorch_cpu": reader.WHEEL, "python": "3"},
                "build": copy.deepcopy(reader.build(version)),
                "controls": sorted({n for _, n, *_ in order} & {"avx2-none"}),
                "libraries": {
                    f"fresh/{x}-s{s}.so": {"sha256": stamp[f"{x}.so"]}
                    for x in todo[:1]
                    for s in SEEDS
                },
                "runs": {
                    key: {
                        **dict(
                            zip(
                                ("input_sha256", "units"),
                                torch_rng.identity(*work[name], seed),
                                strict=True,
                            )
                        ),
                        "output_sha256": f"{name} {seed}",
                        "baseline_ns_per_unit": 2.0,
                        "candidate_ns_per_unit": 1.0,
                        "median_speedup": 2.0,
                        "bootstrap_95": [1.9, 2.1],
                    }
                    for key, name, _, seed in order
                },
            }
        )
    return parts, []


class Parts(unittest.TestCase):
    def test_parts_are_the_plan(self):
        for version, count in ((1, 18), (2, PARTS)):
            todo = plan(reader.AGAINST[version])
            self.assertEqual(len(todo), count)
            self.assertTrue(all(work for *_, work in todo))
            runs = [r[0] for r in reader.schedule(todo)]
            each = WORKLOADS * len(LAYOUTS) * len(SEEDS)
            self.assertEqual(len(runs), each * len(reader.AGAINST[version]))
            self.assertEqual(len(set(runs)), len(runs))

    def test_archive_takes_every_run_name(self):
        for key, _, baseline, seed in reader.schedule(plan()):
            r, rows = random.Random(f"{seed}:{key}"), []
            for block in range(30):
                order = [baseline, "block"]
                r.shuffle(order)
                rows.append(
                    {
                        "block": str(block),
                        "baseline_ns": str(400 + block),
                        "candidate_ns": str(100 + block),
                        "baseline_hash": "0" * 64,
                        "candidate_hash": "0" * 64,
                        "first": order[0],
                        "repetitions": "1",
                    }
                )
            stats = {
                "input_sha256": "1" * 64,
                "output_sha256": "0" * 64,
                "baseline_ns_per_unit": 414.5,
                "candidate_ns_per_unit": 114.5,
                "units": 1,
                "repetitions": 1,
                "seed": seed,
                **record.summarize(rows),
            }
            record.comparison(key, stats, rows)
            other = [r | {"first": "block"} for r in rows]
            self.assertRaises(ValueError, record.comparison, key, stats, other)

    def test_driver_runs_the_schedule(self):
        def pair(_session, label, seed, name, _source, baseline, *_):
            names.append(f"{label}-{name}-{baseline}-vs-block-s{seed}")

        module = mock.MagicMock()
        module.avx512.return_value = False
        with (
            mock.patch.object(torch_rng, "load", lambda _: module),
            mock.patch.object(torch_rng, "fill", lambda *_: (0, 0, 0)),
            mock.patch.object(torch_rng, "program", lambda *_: (0, 0, 0)),
            mock.patch.object(torch_rng, "pair", pair),
        ):
            for todo in (plan(), *([part] for part in plan())):
                names = []
                torch_rng.drive(None, todo, mock.MagicMock())
                self.assertEqual(names, [r[0] for r in reader.schedule(todo)])

    def test_reader_takes_whole_sessions_only(self):
        for version in (1, 2):
            with self.subTest(version=version):
                self.whole_sessions_only(version)

    def whole_sessions_only(self, version):
        good = [session(11, version), session(14, version)]
        _, cells = reader.read(good, version, "abc")
        self.assertEqual({len(rows) for rows in cells.values()}, {12})
        self.assertEqual(len(cells), WORKLOADS * len(reader.AGAINST[version]))
        self.assertRaises(ValueError, reader.read, good, 3 - version, "abc")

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
            parts[3]["wheel"]["python"] = "4"

        def other_module(parts):
            parts[2]["build"]["sha256"]["rng.so"] = "x"

        def stale_source(parts):
            for m in parts:
                m["build"]["sha256"]["BlockRandom.h"] = "x"

        def another_source(parts):
            for m in parts:
                m["build"]["sha256"]["more.h"] = "x"

        def missing_source(parts):
            for m in parts:
                del m["build"]["sha256"]["rng_module.cpp"]

        def stale_copy(parts):
            next(iter(parts[2]["libraries"].values()))["sha256"] = "x"

        def reached(parts):
            for m in parts:
                m["controls"] = []

        def another_control(parts):
            parts[4]["controls"] = ["avx2-llama"]

        for spoil in (
            *(missing, twice, dropped, swapped, other_bits, other_wheel, other_module),
            *(stale_source, another_source, missing_source, stale_copy),
            *(reached, another_control),
        ):
            bad = copy.deepcopy(good)
            spoil(bad[0][0])
            with self.subTest(spoil=spoil.__name__):
                self.assertRaises(ValueError, reader.read, bad, version, "abc")
        both = copy.deepcopy(good)
        for parts, _ in both:
            stale_source(parts)
        self.assertRaises(ValueError, reader.read, both, version, "abc")
        for revision in ("abd", "ab", ""):  # another one, and a prefix
            self.assertRaises(ValueError, reader.read, good, version, revision)

    def test_reader_takes_only_what_the_plan_names(self):
        """Faults that are alike in every part, so that no comparison of parts can show them."""

        def compiler(m):
            m["build"]["compiler"] = "g++ (GCC) 14.0.0"

        def module(m):
            m["build"]["sha256"]["rng-alt.so"] = "x"
            for path, entry in m["libraries"].items():
                if "rng-alt" in path:
                    entry["sha256"] = "x"

        def wheel(m):
            m["wheel"]["libtorch_cpu"] = "x"

        def units(m):
            for run in m["runs"].values():
                run["units"] *= 2

        def inputs(m):
            for run in m["runs"].values():
                run["input_sha256"] = "x"

        def times(sessions, ended, began):
            for m in sessions[0][0]:
                m["utc_end"] = ended
            for m in sessions[1][0]:
                m["utc_start"] = began

        for version in (1, 2):
            good = [session(11, version), session(14, version)]
            for spoil in (compiler, module, wheel, units, inputs):
                bad = copy.deepcopy(good)
                for parts, _ in bad:
                    for m in parts:
                        spoil(m)
                with self.subTest(version=version, spoil=spoil.__name__):
                    self.assertRaises(ValueError, reader.read, bad, version, "abc")
            for began, taken in (
                ("10:30:00", False),
                ("10:59:58", False),
                ("10:59:59", True),
                ("11:00:00", True),
            ):
                bad = copy.deepcopy(good)
                times(bad, "2026-12-25T10:59:59Z", f"2026-12-25T{began}Z")
                with self.subTest(version=version, began=began):
                    if taken:
                        reader.read(bad, version, "abc")
                    else:
                        self.assertRaises(ValueError, reader.read, bad, version, "abc")
            for tries, taken in (
                ([(0, 0), (0, 1), (3, 0)], True),
                ([(0, 1)], False),
                ([(0, 0), (0, 2)], False),
                ([(0, 0), (3, 1)], False),
                ([(0, 0), (0, 0)], False),
            ):
                for which in (0, 1):
                    bad = copy.deepcopy(good)
                    bad[which][1].extend({"part": p, "try": n} for p, n in tries)
                    with self.subTest(version=version, tries=tries, session=which):
                        if taken:
                            reader.read(bad, version, "abc")
                        else:
                            self.assertRaises(
                                ValueError, reader.read, bad, version, "abc"
                            )

    def test_plan_names_what_is_timed(self):
        text = Path(reader.__file__).with_name("torch-rng-plan.md").read_text()
        for name in (*reader.TIMED[2], reader.WHEEL):
            self.assertIn(f"`{name}`", text)

    def run_main(self, sessions, *options, versions=None):
        """The reader's own main() on made-up archives. SESSIONS is by the name of the archive."""

        def load_parts(path):
            return copy.deepcopy(sessions[Path(path).name.removesuffix(".tar.gz")])

        out = io.StringIO()
        with (
            mock.patch.object(reader, "load_parts", load_parts),
            mock.patch.object(reader, "VERSIONS", versions or reader.VERSIONS),
            mock.patch.object(sys, "argv", ["torch_rng_evidence.py", *options]),
            contextlib.redirect_stdout(out),
        ):
            reader.main()
        return out.getvalue()

    def test_main_checks_both_versions(self):
        both = (
            reader.Version(1, "torch-rng", "abc"),
            reader.Version(2, "torch-rng2", "abd"),
        )
        good = {
            **{f"torch-rng-{cpu}": session(cpu, 1, "abc") for cpu in (11, 14)},
            **{f"torch-rng2-{cpu}": session(cpu, 2, "abd") for cpu in (11, 14)},
        }
        text = self.run_main(good, versions=both)
        for runs in (840, 1680):
            line = f"\n{runs} runs of 30 paired blocks, 70 workloads"
            self.assertEqual(text.count(line), 1)
        self.assertEqual(text.count("primary avx2-llama against stock: 2.000"), 2)
        self.assertEqual(text.count("primary avx2-llama against unpatched: 2.000"), 1)
        two = ("torch-rng2-11.tar.gz", "torch-rng2-14.tar.gz")
        text = self.run_main(good, "--show", "--revision", "abd", *two)
        self.assertEqual(text.count("-uniform-f32-1000000 "), 3 * len(BASELINES))
        self.assertEqual(text.count(" chose a limit\n"), 14 * len(BASELINES))
        self.assertLessEqual(reader.CHOSE, {name for name, *_ in fills()})
        text = self.run_main(good, "--show", versions=both[:1])
        self.assertNotIn("chose a limit", text)

        def slow(runs, baseline):
            for key in [k for k in runs if f"-avx2-uniform-f32-8-{baseline}-" in k][:2]:
                runs[key]["median_speedup"] = 0.94

        def primary(runs, baseline):
            for key in [k for k in runs if f"-avx2-llama-{baseline}-" in k][:1]:
                runs[key]["bootstrap_95"] = [1.4, 2.1]

        for name, baseline in (
            ("torch-rng-14", "stock"),
            ("torch-rng2-11", "stock"),
            ("torch-rng2-14", "unpatched"),
        ):
            for spoil in (slow, primary):
                bad = copy.deepcopy(good)
                for part in bad[name][0]:
                    spoil(part["runs"], baseline)
                with self.subTest(archive=name, against=baseline, spoil=spoil.__name__):
                    self.assertRaises(ValueError, self.run_main, bad, versions=both)
        swapped = {**good, "torch-rng2-11": good["torch-rng-11"]}
        self.assertRaises(ValueError, self.run_main, swapped, versions=both)

    def test_headline_is_the_smaller_gain(self):
        found = {f"torch-rng2-{cpu}": session(cpu, 2, "abd") for cpu in (11, 14)}
        lower = ["avx2-encoder", "stock"], ["avx2-llama", "unpatched"]
        for parts, _ in found.values():
            for key, run in ((k, r) for part in parts for k, r in part["runs"].items()):
                if any(f"-{name}-{baseline}-" in key for name, baseline in lower):
                    run["median_speedup"] = 1.9
        text = self.run_main(
            found,
            *("--show", "--revision", "abd"),
            *("torch-rng2-11.tar.gz", "torch-rng2-14.tar.gz"),
        )
        lines = [x for x in text.splitlines() if " headline" in x]
        rows = [x.split()[:2] for x in lines if not x.startswith("primary")]
        self.assertEqual(len(rows), WORKLOADS)
        for row in lower:
            self.assertIn(row, rows)
        first = [x for x in lines if x.startswith("primary")]
        self.assertEqual(len(first), 1)
        self.assertIn("against unpatched: 1.900-1.900,", first[0])

    def test_plan_has_the_numbers_of_the_exploratory_run(self):
        record = json.loads(reader.LIMITS.read_text())
        self.assertTrue(record["what"].startswith("EXPLORATORY, no evidence"))
        plan_text = Path(reader.__file__).with_name("torch-rng-plan.md").read_text()
        cells = reader.limit_cells(record)
        self.assertIn(f"The {len(cells)} cells were", plan_text)
        self.assertEqual(reader.smallest(cells, True), 16)
        self.assertEqual(reader.smallest(cells, False), 1)

        def missing(r):
            return [x for x in reader.limit_lines(r) if x not in plan_text]

        self.assertEqual(missing(record), [])
        rows = [x for x in plan_text.splitlines() if x.startswith("| `") and "_(" in x]
        self.assertEqual(rows, [x for x in reader.limit_lines(record) if x[0] == "|"])
        for i in (3, 100, 227):  # another time in one cell shows
            bad = copy.deepcopy(record)
            for ns in bad["cells"][i][4:]:
                ns[record["arms"].index("blocks")] *= 3
            with self.subTest(cell=bad["cells"][i][:4]):
                self.assertTrue(missing(bad))
        bad = copy.deepcopy(record)
        for ns in next(c for c in bad["cells"] if c[3] == 64)[4:]:
            ns[record["arms"].index("blocks")] *= 1.3
        self.assertRaises(ValueError, reader.smallest, reader.limit_cells(bad), True)

    def test_archives_without_a_revision_are_refused(self):
        with tempfile.TemporaryDirectory() as t:
            versions = (reader.Version(2, "torch-rng2", "pending"),)
            with mock.patch.object(reader, "ROOT", Path(t)):
                text = self.run_main({}, versions=versions)
                self.assertEqual(text, "version 2: no session yet\n")
                Path(t, "torch-rng2-14.tar.gz").touch()
                self.assertRaises(ValueError, self.run_main, {}, versions=versions)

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
