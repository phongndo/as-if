"""Unit tests for tools/zlock.py, tools/lean_build.py, tools/replay_shards.py, and tools/worker.py."""

from __future__ import annotations

import argparse
import hashlib
import io
import json
import os
import sys
import tempfile
import threading
import time
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from unittest.mock import patch

from fresh import FreshLibraries, fresh_libraries
from trial import digest

with patch.object(sys, "path", [str(Path(__file__).resolve().parents[1]), *sys.path]):
    from tools import lean_build, replay_shards, worker, zlock


def _close_all(fds: list[int]) -> None:
    for fd in fds:
        try:
            os.close(fd)
        except OSError:
            pass


class ZLockTests(unittest.TestCase):
    def test_build_slots_and_heavy_exclusivity(self):
        with (
            tempfile.TemporaryDirectory() as tmp,
            patch.object(zlock, "available_gib", return_value=24.0),
            patch.object(zlock, "load_1m", return_value=0.1),
        ):
            lock_dir = Path(tmp)
            h1, name1 = zlock.acquire(lock_dir, "heavy", slots=2, wait=0)
            self.assertTrue(h1)
            self.assertEqual(name1, "slot-0")
            try:
                # Second heavy job is blocked, while one light build still fits.
                h2, reason = zlock.acquire(lock_dir, "heavy", slots=2, wait=0)
                self.assertFalse(h2)
                self.assertIn("heavy", reason)

                b1, bname = zlock.acquire(lock_dir, "build", slots=2, wait=0)
                self.assertTrue(b1)
                self.assertEqual(bname, "slot-1")
                try:
                    # Third job exceeds 2 slots.
                    b2, breason = zlock.acquire(lock_dir, "build", slots=2, wait=0)
                    self.assertFalse(b2)
                    self.assertIn("busy", breason)

                    status = zlock.probe_status(lock_dir, slots=2)
                    self.assertEqual(set(status["held"]), {"heavy", "slot-0", "slot-1"})
                finally:
                    _close_all(b1)
            finally:
                _close_all(h1)
            self.assertEqual(zlock.probe_status(lock_dir, slots=2)["held"], {})

    def test_quiet_drains_and_blocks_new_arrivals(self):
        with (
            tempfile.TemporaryDirectory() as tmp,
            patch.object(zlock, "available_gib", return_value=24.0),
            patch.object(zlock, "load_1m", return_value=0.2),
        ):
            lock_dir = Path(tmp)
            b1, _ = zlock.acquire(lock_dir, "build", slots=2, wait=0)
            self.assertTrue(b1)
            acquired = threading.Event()
            done = threading.Event()
            result: dict[str, object] = {}

            def take_quiet():
                fds, info = zlock.acquire(
                    lock_dir, "quiet", slots=2, wait=5.0, poll=0.02
                )
                result["fds"] = fds
                result["info"] = info
                acquired.set()
                done.wait(timeout=5.0)
                _close_all(fds)

            thread = threading.Thread(target=take_quiet)
            thread.start()
            try:
                # Wait until quiet has claimed the admission gate while b1 holds slot-0.
                deadline = time.monotonic() + 2.0
                while "gate" not in zlock.probe_status(lock_dir, slots=2)["held"]:
                    self.assertLess(time.monotonic(), deadline)
                    time.sleep(0.01)
                # New build arrival must be blocked at the gate instead of taking slot-1.
                b2, reason = zlock.acquire(lock_dir, "build", slots=2, wait=0)
                self.assertFalse(b2)
                self.assertIn("gate", reason)
                self.assertFalse(acquired.is_set())

                # Releasing b1 lets quiet finish draining immediately.
                _close_all(b1)
                self.assertTrue(acquired.wait(timeout=2.0))
                self.assertEqual(result["info"], "quiet")
                self.assertTrue(result["fds"])
            finally:
                done.set()
                thread.join(timeout=2.0)

    def test_ram_and_load_guards(self):
        with tempfile.TemporaryDirectory() as tmp:
            lock_dir = Path(tmp)
            with (
                patch.object(zlock, "available_gib", return_value=4.5),
                patch.object(zlock, "load_1m", return_value=0.1),
            ):
                fds, reason = zlock.acquire(lock_dir, "build", min_free_gib=8.0, wait=0)
                self.assertFalse(fds)
                self.assertIn("4.5 GiB", reason)
            with (
                patch.object(zlock, "available_gib", return_value=24.0),
                patch.object(zlock, "load_1m", return_value=2.5),
            ):
                fds, reason = zlock.acquire(lock_dir, "quiet", max_load=0.7, wait=0)
                self.assertFalse(fds)
                self.assertIn("load", reason)


class LeanBuildTests(unittest.TestCase):
    def test_choose_threads_respects_memory_and_overrides(self):
        # 30 GiB host z: 2 when idle, 1 when memory is tight.
        self.assertEqual(lean_build.choose_threads(30.0, 24.0, 32), 2)
        self.assertEqual(lean_build.choose_threads(30.0, 12.0, 32), 1)
        self.assertEqual(lean_build.choose_threads(30.0, 8.0, 32), 1)
        # 16 GiB CI runner.
        self.assertEqual(lean_build.choose_threads(16.0, 14.5, 4), 2)
        self.assertEqual(lean_build.choose_threads(16.0, 9.5, 4), 1)
        # Larger-RAM Mac (64 GiB).
        self.assertEqual(lean_build.choose_threads(64.0, 48.0, 16), 4)
        self.assertEqual(lean_build.choose_threads(64.0, 25.0, 16), 2)
        # Lower requested LEAN_NUM_THREADS is preserved; higher is capped.
        self.assertEqual(lean_build.choose_threads(30.0, 24.0, 32, requested=1), 1)
        self.assertEqual(lean_build.choose_threads(30.0, 24.0, 32, requested=8), 2)
        # Explicit LEAN_BUILD_THREADS override wins.
        self.assertEqual(lean_build.choose_threads(30.0, 8.0, 32, override=3), 3)
        with self.assertRaises(ValueError):
            lean_build.choose_threads(30.0, 24.0, 32, override=0)


class WorkerPolicyTests(unittest.TestCase):
    def test_policy_blocks_shared_files_and_out_of_scope_edits(self):
        self.assertEqual(
            worker.check_policy(
                ["AsIf/MathCore/Exp.lean", "tests/oracle/exp.py"],
                allow=["AsIf/MathCore", "tests/oracle"],
            ),
            [],
        )
        for shared in (
            "Makefile",
            "AsIf.lean",
            "docs/claim-register.md",
            "tools/ci.py",
            "tools/ci_receipts.py",
            "tools/claims.sha256",
            "docs/claim-coverage.md",
            "tools/ci-targets.txt",
            "benchmarks/suites.txt",
            "benchmarks/tests.txt",
        ):
            violations = worker.check_policy([shared])
            self.assertTrue(violations, f"expected violation for {shared}")
        outside = worker.check_policy(
            ["AsIf/MathCore/Exp.lean", "llvm/FRem.cpp"], allow=["AsIf/MathCore"]
        )
        self.assertEqual(len(outside), 1)
        self.assertIn("llvm/FRem.cpp", outside[0])

    def test_refuses_nesting_inside_worker_dir_only(self):
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp) / "workers"
            lead = Path(tmp) / "as-if-discover"
            nested = work / "sub-a"
            lead.mkdir(parents=True)
            nested.mkdir(parents=True)
            worker.ensure_not_worker(lead, work)
            with self.assertRaises(SystemExit):
                worker.ensure_not_worker(nested, work)
            with self.assertRaises(argparse.ArgumentTypeError):
                worker.normalize_prefix("../escape")


class FreshLibrariesTests(unittest.TestCase):
    def test_stages_distinct_inodes_per_seed_and_cleans_up(self):
        with tempfile.TemporaryDirectory(dir="build") as tmp:
            root = Path(tmp)
            a = root / "bench-a.so"
            b = root / "bench-b.so"
            a.write_bytes(b"\x7fELF-a-payload")
            b.write_bytes(b"\x7fELF-b-payload")
            with fresh_libraries([a, b], (11, 29, 47)) as staged:
                self.assertIsInstance(staged, FreshLibraries)
                self.assertEqual(len(staged.paths), 6)
                inodes = {p.stat().st_ino for p in staged.paths}
                self.assertEqual(len(inodes), 6)
                self.assertNotIn(a.stat().st_ino, inodes)
                self.assertEqual(staged.path(a, 11).read_bytes(), a.read_bytes())
                self.assertEqual(
                    staged.path("bench-b", 47).read_bytes(), b.read_bytes()
                )
                self.assertEqual(staged.digests["bench-a"], digest(a.read_bytes()))
                stage_dir = staged.directory
                self.assertTrue(stage_dir.is_dir())
            self.assertFalse(stage_dir.exists())

    def test_rejects_bad_inputs_and_corrupt_copy(self):
        with tempfile.TemporaryDirectory(dir="build") as tmp:
            root = Path(tmp)
            a = root / "lib.so"
            a.write_bytes(b"payload")
            dup = root / "sub" / "lib.so"
            dup.parent.mkdir()
            dup.write_bytes(b"other")
            for args in (
                ([], (1,)),
                ([a], ()),
                ([a], (1, 1)),
                ([root / "missing.so"], (1,)),
                ([a, dup], (1,)),
            ):
                with self.assertRaises(ValueError):
                    fresh_libraries(*args)
            with (
                patch("fresh.digest", side_effect=["good", "bad"]),
                self.assertRaisesRegex(ValueError, "corrupted"),
            ):
                fresh_libraries([a], (11,))


class ReplayShardsTests(unittest.TestCase):
    def test_discover_and_shard_partition(self):
        files = {
            "AsIf": "import AsIf.All\nimport AsIf.Sub.Other\n",
            "AsIf.Base": "import Lean\n",
            "AsIf.Sweep1": "import AsIf.Base\n",
            "AsIf.Sweep2": "import AsIf.Sweep1\n",
            "AsIf.Points1": "import AsIf.Base\n",
            "AsIf.Points2": "import AsIf.Base\n",
            "AsIf.All": "import AsIf.Sweep2\nimport AsIf.Points1\nimport AsIf.Points2\n",
            "AsIf.Sub.Other": "import AsIf.Base\n",
        }
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "AsIf" / "Sub").mkdir(parents=True)
            for name, text in files.items():
                path = root / (name.replace(".", "/") + ".lean")
                path.write_text(text, encoding="utf-8")
            mods = replay_shards.discover_modules(root)
            self.assertEqual(mods, sorted(files))
            closures = replay_shards.read_closures(mods, root)
        self.assertEqual(
            closures["AsIf.Sweep2"], {"AsIf.Sweep2", "AsIf.Sweep1", "AsIf.Base"}
        )
        self.assertEqual(replay_shards.select_shard(closures, "all"), mods)
        for total in range(1, 9):
            parts = [
                replay_shards.select_shard(closures, choice)
                for choice in ("rest", *(f"{i}/{total}" for i in range(1, total + 1)))
            ]
            self.assertEqual(sorted(m for p in parts for m in p), mods)
            self.assertEqual(parts[0], ["AsIf", "AsIf.All"])
            for part in parts[1:]:
                needs = set().union(*(closures[m] for m in part))
                self.assertFalse(needs & {"AsIf", "AsIf.All"})
        # A chain of heavy modules stays in one shard.
        for i in (1, 2, 3):
            part = replay_shards.select_shard(closures, f"{i}/3")
            self.assertEqual("AsIf.Sweep1" in part, "AsIf.Sweep2" in part)

    def test_every_series_of_modules_is_known(self):
        # A new name for generated modules must be entered in SERIES.
        mods = [f"AsIf.FooSweep{i}" for i in range(9)] + [
            f"AsIf.Log{i}" for i in (1, 2)
        ]
        self.assertEqual(replay_shards.unknown_series(mods), [])
        mods += [f"AsIf.FooBlob{i}" for i in range(4)]
        self.assertEqual(replay_shards.unknown_series(mods), ["AsIf.FooBlob"])
        mods += [f"AsIf.FooBlot1{c}" for c in "ABCD"]
        self.assertEqual(
            replay_shards.unknown_series(mods), ["AsIf.FooBlob", "AsIf.FooBlot"]
        )
        mods = replay_shards.discover_modules()
        self.assertGreater(len(mods), 1000)
        self.assertEqual(replay_shards.unknown_series(mods), [])
        replay_shards.require_root(replay_shards.read_closures(mods), "AsIf")

    def test_a_name_above_other_modules_holds_only_imports(self):
        # leanchecker takes such a name for all modules below it.
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "AsIf" / "Sub").mkdir(parents=True)
            (root / "AsIf.lean").write_text("import AsIf.Sub\n")
            (root / "AsIf" / "Sub" / "Other.lean").write_text("def a := 1\n")
            above = root / "AsIf" / "Sub.lean"
            above.write_text("import AsIf.Sub.Other\n")
            mods = replay_shards.discover_modules(root)
            kept = replay_shards.drop_import_lists(mods, mods, root)
            self.assertEqual(kept, ["AsIf.Sub.Other"])
            above.write_text("import AsIf.Sub.Other\ndef b := 2\n")
            with self.assertRaisesRegex(ValueError, "AsIf.Sub is a prefix"):
                replay_shards.drop_import_lists(mods, mods, root)
        mods = replay_shards.discover_modules()
        self.assertTrue(replay_shards.drop_import_lists(mods, mods))

    def test_import_lists_are_not_replayed(self):
        # leanchecker would take these names for everything below them.
        mods = ["AsIf", "AsIf.A", "AsIf.A.B", "AsIf.AB"]
        good = {
            "AsIf": "import AsIf.A\nimport AsIf.AB\n",
            "AsIf.A": "import AsIf.A.B\n",
        }
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "AsIf").mkdir()

            def drop(texts):
                for name, text in texts.items():
                    path = root / (name.replace(".", "/") + ".lean")
                    path.write_text(text, encoding="utf-8")
                return replay_shards.drop_import_lists(mods, mods, root)

            self.assertEqual(drop(good), ["AsIf.A.B", "AsIf.AB"])
            for name, text in good.items():
                for more in ("theorem t : False := x\n", "-- no\n", "import Lean\n"):
                    with self.assertRaises(ValueError):
                        drop({**good, name: text + more})
                with self.assertRaises(ValueError):
                    drop({**good, name: ""})

    def test_checker_must_report_exact_names(self):
        names = ["AsIf.A", "AsIf.B"]
        good = "replaying AsIf.B\nreplaying AsIf.A\n"
        with patch.object(replay_shards.subprocess, "run") as runner:
            runner.return_value.returncode = 0
            for text in (
                good,
                "",
                good.splitlines()[0],
                good + "replaying AsIf.A\n",
                good.replace("AsIf.A", "AsIf.A.Sub"),
                good.replace("AsIf.B", "AsIf.A"),
            ):
                runner.return_value.stdout = text
                code, _ = replay_shards.replay_batch("checker", names, Path.cwd(), {})
                self.assertEqual(code == 0, text == good)
                self.assertIn("--verbose", runner.call_args.args[0])
            runner.return_value.returncode = 1
            runner.return_value.stdout = good
            code, _ = replay_shards.replay_batch("checker", names, Path.cwd(), {})
            self.assertEqual(code, 1)

    def test_real_replay_discovery(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "AsIfReal/Sub").mkdir(parents=True)
            (root / "AsIfReal.lean").write_text("import AsIfReal.Sub\n")
            group = root / "AsIfReal/Sub.lean"
            group.write_text("import AsIfReal.Sub.A\n")
            (root / "AsIfReal/Sub/A.lean").write_text("def a := 1\n")
            self.assertEqual(replay_shards.real_modules(root), ["AsIfReal.Sub.A"])
            (root / "AsIfReal/Sub/B.lean").write_text("def b := 2\n")
            with self.assertRaisesRegex(ValueError, "does not import AsIfReal.Sub.B"):
                replay_shards.real_modules(root)
            group.write_text("import AsIfReal.Sub.A\nimport AsIfReal.Sub.B\n")
            self.assertEqual(
                replay_shards.real_modules(root), ["AsIfReal.Sub.A", "AsIfReal.Sub.B"]
            )
            group.write_text(group.read_text() + "def c := 3\n")
            with self.assertRaisesRegex(ValueError, "is a prefix"):
                replay_shards.real_modules(root)

    def test_build_and_replay_use_the_same_override(self):
        # One regular shard and its import-only parent are enough to run
        # both launch paths. The full partition has a separate check.
        closures = {"AsIf": {"AsIf", "AsIf.Cells"}, "AsIf.Cells": {"AsIf.Cells"}}

        def threads(env, before=13.7, after=13.7):
            with (
                patch.object(
                    replay_shards, "discover_modules", return_value=list(closures)
                ),
                patch.object(replay_shards, "read_closures", return_value=closures),
                patch.dict(os.environ, {"GITHUB_ACTIONS": "false", **env}),
                patch.object(
                    lean_build,
                    "host_memory_gib",
                    side_effect=[(15.3, before), (15.3, after)],
                ),
                patch.object(
                    lean_build.os,
                    "sched_getaffinity",
                    return_value=set(range(4)),
                    create=True,
                ),
                patch.object(lean_build.os, "cpu_count", return_value=4),
                patch.object(lean_build.subprocess, "run") as build,
                patch.object(replay_shards.subprocess, "check_output", return_value=""),
                patch.object(
                    replay_shards,
                    "_replay_one",
                    side_effect=lambda checker, module, cwd: (module, 0, ""),
                ),
                patch.object(
                    replay_shards,
                    "ThreadPoolExecutor",
                    wraps=replay_shards.ThreadPoolExecutor,
                ) as pool,
                patch("builtins.print"),
            ):
                for key in {"LEAN_BUILD_THREADS", "LEAN_NUM_THREADS"} - set(env):
                    os.environ.pop(key, None)
                build.return_value.returncode = 0
                self.assertEqual(replay_shards.main(["--shard", "1/1"]), 0)
                return (
                    build.call_args.kwargs["env"]["LEAN_NUM_THREADS"],
                    pool.call_args.kwargs["max_workers"],
                )

        self.assertEqual(threads({}), ("1", 1))
        self.assertEqual(threads({"LEAN_BUILD_THREADS": "3"}), ("3", 3))
        hosted = {"GITHUB_ACTIONS": "true", "LEAN_BUILD_THREADS": "3"}
        self.assertEqual(threads(hosted, 14, 9), ("3", 2))
        self.assertEqual(threads(hosted, 8, 8), ("1", 1))
        with self.assertRaisesRegex(ValueError, "Lean runner resources"):
            threads(hosted, 14, 7)

    def test_memory_before_each_real_batch(self):
        names = [f"AsIfReal.F{i}" for i in range(129)]
        with (
            patch.object(replay_shards, "real_modules", return_value=names),
            patch.object(replay_shards, "checker_path", return_value="checker"),
            patch.object(replay_shards, "replay_batch", return_value=(0, "")) as run,
            patch.dict(os.environ, {"LEAN_NUM_THREADS": "4", "GITHUB_ACTIONS": "true"}),
            patch.object(
                lean_build, "host_memory_gib", side_effect=[(16, 14), (16, 9), (16, 7)]
            ),
            patch.object(
                os, "sched_getaffinity", return_value=set(range(4)), create=True
            ),
            redirect_stdout(io.StringIO()) as out,
            self.assertRaisesRegex(ValueError, "Lean runner resources"),
        ):
            replay_shards.replay_real(Path.cwd())
        self.assertEqual(
            [call.args[3]["LEAN_NUM_THREADS"] for call in run.call_args_list],
            ["3", "2"],
        )
        self.assertEqual([len(call.args[1]) for call in run.call_args_list], [64, 64])
        self.assertNotIn("replayed ", out.getvalue())

    def test_rejects_bad_shards(self):
        with tempfile.TemporaryDirectory() as tmp, self.assertRaises(ValueError):
            replay_shards.discover_modules(Path(tmp))
        closures = {m: {m} for m in ("AsIf", "AsIf.A", "AsIf.B")}
        for bad in ("0/3", "4/3", "1/4", "1", "a/b", "", "Rest"):
            with self.assertRaises(ValueError):
                replay_shards.select_shard(closures, bad)


class ObservationReplayTests(unittest.TestCase):
    def setUp(self):
        self.names = ["AsIf.Base", "AsIf.Observations", "AsIf.Part.Leaf"]
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        (root / "AsIf/Part").mkdir(parents=True)
        (root / "AsIf.lean").write_text("import AsIf.Observations\nimport AsIf.Other\n")
        (root / "AsIf/Other.lean").write_text("def y := 2\n")
        (root / "AsIf/Base.lean").write_text("def x := 1\n")
        (root / "AsIf/Part/Leaf.lean").write_text("import AsIf.Base\ndef z := x\n")
        (root / "AsIf/Part.lean").write_text("import AsIf.Part.Leaf\n")
        self.entry = root / "AsIf/Observations.lean"
        self.entry.write_text("import  AsIf.Part\n")
        self.build = root / ".lake/build/ir/AsIf"
        self.enterContext(patch.object(replay_shards, "ROOT", root))
        # The mocked runner never launches a checker. Test hosted resource
        # decisions separately with explicit memory and affinity readings.
        self.enterContext(
            patch.dict(
                os.environ,
                ASIF_REPLAY_STAGE="",
                GITHUB_ACTIONS="false",
                LEAN_NUM_THREADS="1",
            )
        )
        self.enterContext(
            patch.object(replay_shards, "checker_path", return_value="checker")
        )
        self.runner = self.enterContext(patch.object(replay_shards.subprocess, "run"))

    def setup_file(self, module, *imports):
        # An assembled build keeps the producing runner's absolute paths.
        base = "/builder/.lake/build/lib/lean/AsIf"
        arts = {
            f"AsIf.{dep}": [[f"{base}/{dep.replace('.', '/')}.olean"]]
            for dep in imports
        }
        setup = {"name": f"AsIf.{module}", "isModule": False, "importArts": arts}
        path = self.build / (module.replace(".", "/") + ".setup.json")
        path.parent.mkdir(exist_ok=True, parents=True)
        path.write_text(json.dumps(setup))

    def setup_closure(self):
        self.setup_file("Base")
        self.setup_file("Part.Leaf", "Base")
        self.setup_file("Part", "Part.Leaf", "Base")
        self.setup_file("Observations", "Part", "Part.Leaf", "Base")

    def test_source_plan_excludes_unrelated_modules_and_import_lists(self):
        with redirect_stdout(io.StringIO()) as listing:
            self.assertEqual(replay_shards.main(["--observations", "--list"]), 0)
        self.assertEqual(listing.getvalue().splitlines(), self.names)
        self.entry.write_text("")
        with self.assertRaisesRegex(ValueError, "empty project imports"):
            replay_shards.main(["--observations", "--list"])
        self.runner.assert_not_called()

    def test_missing_lake_import_stops_before_replay(self):
        self.setup_closure()
        self.setup_file("Observations", "Part", "Part.Leaf")
        with self.assertRaisesRegex(ValueError, "Lake imports differ.*AsIf.Base"):
            replay_shards.main(["--observations"])
        self.runner.assert_not_called()

    def test_observation_budget_at_launch(self):
        self.setup_closure()
        self.runner.return_value.returncode = 0
        self.runner.return_value.stdout = "".join(
            f"replaying {name}\n" for name in self.names
        )
        with (
            patch.dict(os.environ, {"LEAN_NUM_THREADS": "3", "GITHUB_ACTIONS": "true"}),
            patch.object(lean_build, "host_memory_gib", side_effect=[(16, 9), (16, 7)]),
            patch.object(
                os, "sched_getaffinity", return_value=set(range(4)), create=True
            ),
            redirect_stdout(io.StringIO()),
        ):
            self.assertEqual(replay_shards.main(["--observations"]), 0)
            self.assertEqual(
                self.runner.call_args.kwargs["env"]["LEAN_NUM_THREADS"], "2"
            )
            with self.assertRaisesRegex(ValueError, "Lean runner resources"):
                replay_shards.main(["--observations"])
        self.runner.assert_called_once()

    def test_only_exact_verbose_replay_earns_the_receipt(self):
        self.setup_closure()
        manifest = (
            b"replay AsIf.Base\nreplay AsIf.Observations\n"
            b"imports AsIf.Part\nreplay AsIf.Part.Leaf\n"
        )
        receipt = (
            "replayed 3/4 modules of AsIf.Observations sha256="
            + hashlib.sha256(manifest).hexdigest()
        )
        self.runner.return_value.returncode = 0
        good = "".join(f"replaying {name}\n" for name in reversed(self.names))
        for text in (
            good,
            "",
            good.removesuffix("replaying AsIf.Base\n"),
            good.replace("Base", "Other"),
        ):
            with (
                self.subTest(output=text),
                redirect_stdout(io.StringIO()) as out,
                redirect_stderr(io.StringIO()) as err,
            ):
                self.runner.return_value.stdout = text
                code = replay_shards.main(["--observations"])
                self.assertEqual(
                    self.runner.call_args.args[0],
                    ["lake", "env", "checker", "--verbose", *self.names],
                )
                self.assertEqual(code == 0, text == good)
                self.assertEqual(out.getvalue(), receipt + "\n" if text == good else "")
                if text != good:
                    self.assertIn("unexpected Lean replay, missing", err.getvalue())


if __name__ == "__main__":
    unittest.main()
