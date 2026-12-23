"""The parts of the dist() sessions, their driver and their reader agree on every run."""

import contextlib
import copy
import io
import random
import tempfile
import unittest
from pathlib import Path
from unittest import mock

import r_dist
import r_dist_evidence as reader
import record
from r_dist import ALTS, CASES, DECLINED, PARTS, SEEDS, TARGETS, plan

RUNS = len(TARGETS) * len(ALTS) * len(SEEDS) * len(CASES)


def driven(part=None):
    """The run names of the driver's own loops, without R or a timing."""
    names = []

    def pair(label, seed, workload, _source, _want, _out, old, new, _call, *, units):
        names.append(f"{label}-{workload}-{old}-vs-{new}-s{seed}")

    session = mock.MagicMock()
    session.pair = pair
    with (
        mock.patch.object(r_dist, "load"),
        mock.patch.object(r_dist, "Buffer"),
        mock.patch.object(r_dist, "digest"),
    ):
        r_dist.drive(session, mock.MagicMock(), mock.MagicMock(), plan(part))
    return names


def session(cpu):
    """A session with the fields that the reader takes from validated parts."""
    parts = []
    for i in range(PARTS):
        target = plan(i)[0][0]
        runs = {
            key: {
                "input_sha256": f"i{name}{seed}",
                "output_sha256": f"o{name}{seed}",
                "baseline_ns_per_unit": 4e6,
                "candidate_ns_per_unit": 1e6,
                "median_speedup": 1.0 if name.split("-", 1)[1] in DECLINED else 4.0,
                "bootstrap_95": [3.9, 4.1],
            }
            for name, seed, key in reader.schedule(i)
        }
        parts.append(
            {
                "cpu": cpu,
                "exploratory": False,
                "revision": reader.REVISION,
                "schedstat": "thread-self",
                "artifacts": {"dist.patch": "p"},
                "controls": sorted(f"{target}-{c}" for c in DECLINED),
                "libraries": {
                    f"build/fresh-{i}/{f.stem}-s{s}.so": f"{f.stem}"
                    for f in r_dist.libraries(plan(i))
                    for s in SEEDS
                },
                "runs": runs,
            }
        )
    return parts


def replay(found):
    """The reader's verdict on two sessions."""
    sessions = {
        reader.ROOT / f"r-dist-{cpu}.tar.gz": parts for cpu, parts in found.items()
    }
    out = io.StringIO()
    with (
        mock.patch.object(reader, "load_parts", lambda path: (sessions[path], [])),
        mock.patch("sys.argv", ["reader"]),
        contextlib.redirect_stdout(out),
    ):
        reader.main()
    return out.getvalue()


class Parts(unittest.TestCase):
    def test_parts_are_the_plan(self):
        parts = [key for i in range(PARTS) for _, _, key in reader.schedule(i)]
        self.assertEqual(len(parts), RUNS)
        self.assertEqual(len(set(parts)), RUNS)
        self.assertEqual([x for i in range(PARTS) for x in plan(i)], plan())
        self.assertLessEqual(DECLINED.keys(), {name for name, _, _ in CASES})

    def test_driver_runs_the_schedule(self):
        for part in (None, *range(PARTS)):
            want = [key for _, _, key in reader.schedule(part)]
            self.assertEqual(driven(part), want)

    def test_the_archive_takes_the_names_and_seeds(self):
        """The first sessions had seeds that record.py refuses, found only after the timing."""
        for _, seed, key in reader.schedule(0):
            arms = key.rsplit("-s", 1)[0].rsplit("-vs-", 1)
            arms[0] = arms[0].rsplit("-", 1)[1]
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
                        "first": arms[order[0]],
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
            with self.assertRaises(ValueError):
                old = key.rsplit("-s", 1)[0] + "-s1"
                record.comparison(old, stats | {"seed": 1}, rows)
        self.assertEqual(set(SEEDS), {11, 29, 47})

    def test_reader_takes_whole_sessions_only(self):
        good = {cpu: session(cpu) for cpu in reader.CPUS}
        self.assertIn(f"{2 * RUNS} runs", replay(good))

        def run(parts, i=0):
            return next(iter(parts[i]["runs"].values()))

        for name, spoil in {
            "missing": lambda s: s.pop(),
            "twice": lambda s: s.__setitem__(1, s[0]),
            "reversed": lambda s: s.reverse(),
            "dropped": lambda s: s[3]["runs"].popitem(),
            "other bits": lambda s: run(s).update(output_sha256="x"),
            "other data": lambda s: run(s).update(input_sha256="x"),
            "rebuilt": lambda s: s[2].update(artifacts={"dist.patch": "q"}),
            "relinked": lambda s: s[2]["libraries"].update(
                dict.fromkeys(s[2]["libraries"], "q")
            ),
            "other loops": lambda s: s[1].update(controls=[]),
            "exploratory": lambda s: s[9].update(exploratory=True),
            "wrong CPU": lambda s: s[9].update(cpu=3),
            "low primary": lambda s: run(s).update(bootstrap_95=[2.4, 4.0]),
        }.items():
            bad = copy.deepcopy(good)
            spoil(bad[14])
            with self.subTest(name):
                self.assertRaises(ValueError, replay, bad)

    def test_two_losses_in_one_session_block(self):
        for lost, want in (
            ((), ""),
            ((3,), "accident"),
            ((5, 6), "accident"),
            ((0, 5), "BLOCKS"),
            ((7, 8), "BLOCKS"),
        ):
            rows = [{"median_speedup": 0.94 if i in lost else 1.0} for i in range(12)]
            for name in ("v1-dist", "v3-d10x5", "v1-canberra"):
                self.assertEqual(reader.judge(name, rows), want, (name, lost))
        rows = [{"median_speedup": 1.06 if i in (1, 2) else 1.0} for i in range(12)]
        self.assertEqual(reader.judge("v1-canberra", rows), "HARNESS")
        self.assertEqual(reader.judge("v1-dist", rows), "")

    def test_planted_losses_reach_the_verdict(self):
        good = {cpu: session(cpu) for cpu in reader.CPUS}
        names = [
            (i, key)
            for i in range(PARTS)
            for name, _, key in reader.schedule(i)
            if name == "v1-iris"
        ]
        for cells, stops in (
            (((11, 0),), False),
            (((11, 0), (14, 0)), False),
            (((14, 1), (14, 4)), True),
        ):
            bad = copy.deepcopy(good)
            for cpu, cell in cells:
                part, key = names[cell]
                bad[cpu][part]["runs"][key]["median_speedup"] = 0.9
            with self.subTest(cells=cells):
                if stops:
                    self.assertRaisesRegex(ValueError, "blocking", replay, bad)
                else:
                    self.assertIn("accidents: ['v1-iris']", replay(bad))


class Build(unittest.TestCase):
    def test_stale_builds_are_refused(self):
        with tempfile.TemporaryDirectory() as t:
            build, source = Path(t) / "build", Path(t) / "source"
            build.mkdir()
            source.mkdir()
            files = {
                source / "build.sh": "a",
                source / "dist.patch": "b",
                build / "x.so": "c",
            }
            for path, text in files.items():
                path.write_text(text)
            stamp = {f.name: r_dist.digest(f.read_bytes()) for f in files}
            lines = "".join(f"{h}  {n}\n" for n, h in stamp.items())
            with (
                mock.patch.object(r_dist, "BUILD", build),
                mock.patch.object(r_dist, "SOURCE", source),
            ):
                self.assertRaises(FileNotFoundError, r_dist.built)
                (build / "SHA256SUMS").write_text(lines)
                self.assertEqual(r_dist.built(), stamp)
                for path, text in files.items():
                    path.write_text("changed")
                    with self.subTest(path.name):
                        self.assertRaises(ValueError, r_dist.built)
                    path.write_text(text)
                (build / "SHA256SUMS").write_text(lines.splitlines()[2] + "\n")
                self.assertRaises(ValueError, r_dist.built)


if __name__ == "__main__":
    unittest.main()
