"""Round-trip the shard handoff with a diamond and a shared rest dependency."""

import io
import json
import os
import shutil
import sys
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from unittest.mock import patch

with patch.object(sys, "path", [str(Path(__file__).resolve().parents[1]), *sys.path]):
    from tools import lean_artifacts as lib

SOURCES = {
    "lean-toolchain": "test",
    "lakefile.toml": "test",
    "AsIf.lean": "import AsIf.Outcome\n",
    # Unlike Shared, this rest module first appears in the assembly.
    "AsIf/Outcome.lean": "import AsIf.LeftCases1\nimport AsIf.RightCases1\n",
    "AsIf/Common.lean": "def x := 0\n",
    "AsIf/DataPoints1.lean": "import AsIf.Common\n",
    # This light file imports a heavy one, so it is replayed in rest.
    # Both numbered builds need it, but only one should publish it.
    "AsIf/Shared.lean": "import AsIf.DataPoints1\n",
    "AsIf/LeftCases1.lean": "import AsIf.Shared\n",
    # Lean accepts extra whitespace here. Missing this edge would let
    # the right-hand replay silently use a different copy of Shared.
    "AsIf/RightCases1.lean": "import  AsIf.Shared\n",
}

# Record transitive imports independently of the source scanner.
COMMON = "AsIf.Common"
DATA = "AsIf.DataPoints1"
SHARED = "AsIf.Shared"
LEFT = "AsIf.LeftCases1"
RIGHT = "AsIf.RightCases1"
OUTCOME = "AsIf.Outcome"
LATE = (OUTCOME, "AsIf")
IMPORTS = {
    COMMON: (),
    DATA: (COMMON,),
    SHARED: (COMMON, DATA),
    LEFT: (COMMON, DATA, SHARED),
    RIGHT: (COMMON, DATA, SHARED),
    OUTCOME: (COMMON, DATA, SHARED, LEFT, RIGHT),
    "AsIf": (COMMON, DATA, SHARED, LEFT, RIGHT, OUTCOME),
}


def create(root):
    for name, text in SOURCES.items():
        p = root / name
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text)


def build(root, modules):
    for name in lib.paths(modules):
        p = root / lib.BUILD / name
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text("built " + name)
    for module in modules:
        setup = root / lib.BUILD / "ir" / (module.replace(".", "/") + ".setup.json")
        arts = {
            name: [[str(root.resolve() / lib.BUILD / lib.object_name(name))]]
            for name in IMPORTS[module]
        }
        arts["Lean"] = [["/toolchain/Lean.olean"]]
        setup.write_text(
            json.dumps({"name": module, "isModule": False, "importArts": arts})
        )


class Handoff(unittest.TestCase):
    def setUp(self):
        folder = self.enterContext(tempfile.TemporaryDirectory())
        self.enterContext(redirect_stdout(io.StringIO()))
        self.worker = Path(folder) / "worker"
        self.root = Path(folder) / "assembler"
        create(self.root)
        create(self.worker)
        self.plan = lib.distribution(self.worker, 2)
        self.files = self.root / lib.BUILD
        build(self.worker, self.plan.modules)
        self.first = self.root / lib.INCOMING / "lean-1"
        self.second = self.root / lib.INCOMING / "lean-2"
        for i, folder in enumerate((self.first, self.second)):
            before = lib.objects(self.worker / lib.BUILD, self.plan.built[i])
            lib.stage(
                self.worker,
                f"{i + 1}/2",
                folder,
                self.plan.checked[i],
                before,
                before_sources=self.plan.sources,
            )

    def first_object(self):
        return lib.object_name(self.plan.checked[0][0])

    def manifest(self):
        return json.loads((self.first / lib.MANIFEST).read_bytes())

    def change(self, m):
        (self.first / lib.MANIFEST).write_text(json.dumps(m))

    def test_round_trip(self):
        left, right = map(set, self.plan.owned)
        self.assertFalse(left & right)
        self.assertEqual(left | right, set(self.plan.modules) - set(LATE))
        self.assertEqual(left | right, set().union(*self.plan.built))
        self.assertIn("AsIf.Shared", left)
        self.assertEqual(self.plan.rest, [OUTCOME, SHARED])
        self.assertEqual(
            set().union(*self.plan.checked, self.plan.rest),
            set(self.plan.modules) - {"AsIf"},
        )
        lib.install(self.root, 2)
        self.assertFalse((self.files / lib.object_name("AsIf")).exists())
        with self.assertRaisesRegex(ValueError, "missing project artifacts"):
            lib.check(self.root, 2, seal=True)
        build(self.root, LATE)
        lib.check(self.root, 2, seal=True)
        lib.check(self.root, 2)
        lib.check(self.root, 2, after_use=True)
        (self.files / lib.object_name("AsIf")).write_text("new")
        with self.assertRaisesRegex(ValueError, "library changed"):
            lib.check(self.root, 2)

    def test_native_products_only_after_use(self):
        lib.install(self.root, 2)
        build(self.root, LATE)
        products = [
            "ir/AsIf/Shared.c.o.export",
            "ir/AsIf/Shared.c.o.export.trace",
            "ir/AsIf/Shared.c.o.export.hash",
            "bin/core-run",
            "bin/core64-run.trace",
            "lib/lean/tests/oracle/Core64Run.olean",
            "ir/tests/oracle/CoreRun.setup.json",
        ]
        for seal in (True, False):
            if not seal:
                lib.check(self.root, 2, seal=True)
            for name in products:
                path = self.files / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text("native output")
                with self.subTest(name=name, seal=seal):
                    with self.assertRaisesRegex(ValueError, "wrong files"):
                        lib.check(self.root, 2, seal=seal)
                    if seal:
                        self.assertFalse((self.files / lib.SEAL).exists())
                    else:
                        lib.check(self.root, 2, after_use=True)
                path.unlink()
                directory = path.parent
                while not any(directory.iterdir()):
                    directory.rmdir()
                    directory = directory.parent
        (self.files / "ir/AsIf/Unknown.c.o.export").write_text("not from this assembly")
        with self.assertRaisesRegex(ValueError, "unexpected project artifact"):
            lib.check(self.root, 2, after_use=True)

    def test_independent_inventory_digest(self):
        lib.install(self.root, 2)
        build(self.root, LATE)
        lib.check(self.root, 2, seal=True)
        inventory = self.files / lib.SEAL
        expected = lib.digest(inventory)
        lib.check(self.root, 2, seal_digest=expected)
        for bad in ("", "0" * 64):
            with self.assertRaisesRegex(ValueError, "different assembly inventory"):
                lib.check(self.root, 2, seal_digest=bad)
        # A second self-consistent tree passes a check that only sees its
        # own manifest. The assembly job must distinguish the two downloads.
        name = min(lib.paths([OUTCOME]))
        target = self.files / name
        target.write_bytes(target.read_bytes() + b" ")
        serial = json.loads(inventory.read_bytes())
        serial[name] = lib.digest(target)
        inventory.write_text(json.dumps(serial, sort_keys=True))
        lib.check(self.root, 2)
        with self.assertRaisesRegex(ValueError, "different assembly inventory"):
            lib.check(self.root, 2, seal_digest=expected, after_use=True)

    def test_deferred_inventory(self):
        with (
            patch.object(lib.replay, "select_shard", return_value=["AsIf.Wrong"]),
            self.assertRaisesRegex(ValueError, "differ from the replay consumer"),
        ):
            lib.distribution(self.root, 2)

    def test_seal_binds_all_facets_and_manifest(self):
        lib.install(self.root, 2)
        build(self.root, LATE)
        lib.check(self.root, 2, seal=True)
        seal = json.loads((self.files / lib.SEAL).read_bytes())
        self.assertEqual(set(seal), lib.paths(self.plan.modules) | {lib.MANIFEST})
        # Appending whitespace keeps setup and replay JSON semantically valid.
        # Check an owned module as well as a module first built in assembly.
        for name in sorted(lib.paths([SHARED, OUTCOME]) | {lib.MANIFEST}):
            path = self.files / name
            clean = path.read_bytes()
            path.write_bytes(clean + b" ")
            for after in (False, True):
                with (
                    self.subTest(name=name, after=after),
                    self.assertRaisesRegex(ValueError, "changed"),
                ):
                    lib.check(self.root, 2, after_use=after)
            path.write_bytes(clean)

    def test_refuses_extra_shard_and_worker_files(self):
        (self.first / "ir/AsIf/Shared.c.o.export").write_bytes(b"native")
        with self.assertRaisesRegex(ValueError, "wrong files"):
            lib.install(self.root, 2)
        self.assertFalse(self.files.exists())
        # A side effect at publication must be caught before upload as well.
        write = lib.write

        def extra(folder, manifest):
            write(folder, manifest)
            (folder / ".extra").write_bytes(b"stale")

        before = lib.objects(self.worker / lib.BUILD, self.plan.built[0])
        with (
            patch.object(lib, "write", side_effect=extra),
            self.assertRaisesRegex(ValueError, "wrong files"),
        ):
            lib.stage(
                self.worker,
                "1/2",
                self.worker / "out",
                self.plan.checked[0],
                before,
                before_sources=self.plan.sources,
            )

    def test_rejects_parent_and_manifest_links(self):
        staging = self.worker / "build"
        staging.symlink_to(self.root)
        before = lib.objects(self.worker / lib.BUILD, self.plan.built[0])
        with self.assertRaisesRegex(ValueError, "unexpected symlink"):
            lib.stage(
                self.worker,
                "1/2",
                staging / "out",
                self.plan.checked[0],
                before,
                before_sources=self.plan.sources,
            )
        self.assertFalse((self.root / "out").exists())
        lib.install(self.root, 2)
        build(self.root, LATE)
        lib.check(self.root, 2, seal=True)
        for name in ("ir", lib.MANIFEST, lib.SEAL):
            path = self.files / name
            moved = self.root / name
            path.rename(moved)
            path.symlink_to(moved)
            for after in (False, True):
                with (
                    self.subTest(name=name, after=after),
                    self.assertRaisesRegex(ValueError, "unexpected symlink"),
                ):
                    lib.check(self.root, 2, after_use=after)
            path.unlink()
            moved.rename(path)
        fake = self.root / "other"
        self.files.rename(fake)
        self.files.symlink_to(fake)
        with self.assertRaisesRegex(ValueError, "unexpected symlink"):
            lib.check(self.root, 2)

    @unittest.skipUnless(hasattr(os, "mkfifo"), "requires POSIX pipes")
    def test_special_manifest_rejected_before_read(self):
        def challenge(path, action):
            old = path.read_bytes()
            path.unlink()
            os.mkfifo(path)
            with (
                patch.object(
                    Path, "read_bytes", side_effect=AssertionError("reader ran")
                ),
                self.assertRaisesRegex(ValueError, "expected regular file"),
            ):
                action()
            path.unlink()
            path.write_bytes(old)

        challenge(self.first / lib.MANIFEST, lambda: lib.install(self.root, 2))
        lib.install(self.root, 2)
        build(self.root, LATE)
        challenge(self.files / lib.MANIFEST, lambda: lib.check(self.root, 2, seal=True))
        lib.check(self.root, 2, seal=True)
        challenge(self.files / lib.SEAL, lambda: lib.check(self.root, 2))

    def test_exit_mode_is_explicit_and_consumer_only(self):
        lib.install(self.root, 2)
        build(self.root, LATE)
        with (
            patch.object(lib.replay, "ROOT", self.root),
            redirect_stderr(io.StringIO()),
        ):
            for action in ("install", "seal"):
                with (
                    patch.object(
                        sys, "argv", ["lean_artifacts", action, "2", "--after-use"]
                    ),
                    self.assertRaises(SystemExit),
                ):
                    lib.main()
            lib.check(self.root, 2, seal=True)
            (self.files / "ir/AsIf/Shared.c.o.export").touch()
            with patch.object(sys, "argv", ["lean_artifacts", "check", "2"]):
                with self.assertRaisesRegex(ValueError, "wrong files"):
                    lib.main()
                sys.argv.append("--after-use")
                lib.main()

    def test_stage_must_replay_the_assigned_objects(self):
        data = lib.objects(self.worker / lib.BUILD, self.plan.built[0])
        for fault in ({}, dict.fromkeys(data, "a" * 64)):
            with self.assertRaisesRegex(
                ValueError, "replay list|changed during replay"
            ):
                lib.stage(
                    self.worker,
                    "1/2",
                    self.worker / "unused",
                    self.plan.checked[0],
                    fault,
                    before_sources=self.plan.sources,
                )
        with self.assertRaisesRegex(ValueError, "wrong replay list"):
            lib.stage(
                self.worker,
                "1/2",
                self.worker / "unused",
                [],
                data,
                before_sources=self.plan.sources,
            )

    def test_rejects_changed_dependency_during_replay(self):
        data = lib.objects(self.worker / lib.BUILD, self.plan.built[1])
        data["AsIf.Shared"] = "a" * 64
        with self.assertRaisesRegex(ValueError, "changed during replay"):
            lib.stage(
                self.worker,
                "2/2",
                self.worker / "unused",
                self.plan.checked[1],
                data,
                before_sources=self.plan.sources,
            )

    def test_rejects_disagreement_about_shared_import(self):
        path = self.second / lib.MANIFEST
        m = json.loads(path.read_bytes())
        self.assertNotIn("AsIf.Shared", self.plan.owned[1])
        self.assertIn("AsIf.Shared", self.plan.built[1])
        m["objects"]["AsIf.Shared"] = "a" * 64
        path.write_text(json.dumps(m))
        with self.assertRaisesRegex(
            ValueError, "different copies of Lean module AsIf.Shared"
        ):
            lib.install(self.root, 2)
        self.assertFalse(self.files.exists())

    def test_shard_checks_each_lake_closure(self):
        # One extra or missing dependency is wrong even if another module
        # in this shard also uses it, leaving the aggregate file set intact.
        build = self.worker / lib.BUILD
        path = build / "ir/AsIf/RightCases1.setup.json"
        data = lib.objects(build, self.plan.built[1])
        original = json.loads(path.read_bytes())
        arts = original["importArts"]
        for wrong in (
            {"name": LEFT},
            {"isModule": True},
            {"importArts": None},
            {"importArts": {k: v for k, v in arts.items() if k != SHARED}},
            {"importArts": arts | {"AsIf.Stale": arts[COMMON]}},
            {"importArts": arts | {SHARED: arts[COMMON]}},
            {
                "importArts": arts
                | {SHARED: [["/other/.lake/build/lib/lean/AsIf/Shared.olean"]]}
            },
            {"importArts": arts | {SHARED: [*arts[SHARED], *arts[SHARED]]}},
        ):
            path.write_text(json.dumps(original | wrong))
            with self.assertRaisesRegex(ValueError, "Lake .*RightCases1"):
                lib.stage(
                    self.worker,
                    "2/2",
                    self.worker / "unused",
                    self.plan.checked[1],
                    data,
                    before_sources=self.plan.sources,
                )

    def test_rejects_unplanned_import_before_install(self):
        name = "ir/AsIf/LeftCases1.setup.json"
        path = self.first / name
        setup = json.loads(path.read_bytes())
        del setup["importArts"][DATA]
        path.write_text(json.dumps(setup))
        m = self.manifest()
        m["files"][name] = lib.digest(path)
        self.change(m)
        with self.assertRaisesRegex(ValueError, "Lake imports differ.*DataPoints1"):
            lib.install(self.root, 2)
        self.assertFalse(self.files.exists())

    def test_assembly_checks_project_membership(self):
        lib.install(self.root, 2)
        build(self.root, LATE)
        lib.check(self.root, 2, seal=True)
        # Executable targets may build additional modules outside AsIf.
        test = self.files / "lib/lean/tests/oracle/CoreRun.olean"
        test.parent.mkdir(parents=True)
        test.write_text("test driver")
        lib.check(self.root, 2, after_use=True)
        for name, error in (
            ("lib/lean/AsIf/Stale.olean", "unexpected project artifact"),
            ("lib/lean/AsIf/Stale.olean.private", "unexpected Lean part"),
            ("ir/AsIf/Stale.setup.json", "unexpected project artifact"),
        ):
            path = self.files / name
            path.write_text("stale")
            with self.assertRaisesRegex(ValueError, error):
                lib.check(self.root, 2, after_use=True)
            path.unlink()
        (self.files / "lib/lean/AsIf.olean.hash").unlink()
        with self.assertRaisesRegex(ValueError, "missing project artifacts"):
            lib.check(self.root, 2, after_use=True)

    def test_consumer_checks_lake_closure(self):
        lib.install(self.root, 2)
        build(self.root, LATE)
        lib.check(self.root, 2, seal=True)
        path = self.files / "ir/AsIf.setup.json"
        setup = json.loads(path.read_bytes())
        setup["importArts"]["AsIf.Stale"] = [["/stale.olean"]]
        path.write_text(json.dumps(setup))
        with self.assertRaisesRegex(ValueError, "Lake imports differ.*Stale"):
            lib.check(self.root, 2)

    def test_replay_rejects_contradictory_success(self):
        replay = lib.replay
        with patch.object(replay.subprocess, "run") as run:
            run.return_value.returncode = 0
            for message in ("skipped AsIf.Shared", "error: failed", "unknown output"):
                run.return_value.stdout = f"replaying AsIf.Shared\n{message}\n"
                code, text = replay.replay_batch("checker", [SHARED], self.worker, {})
                self.assertNotEqual(code, 0)
                self.assertIn(message, text)

    def test_rejects_missing_shard(self):
        self.second.rename(self.second.with_name("lean-3"))
        with self.assertRaisesRegex(ValueError, "missing or extra"):
            lib.install(self.root, 2)

    def test_rejects_duplicate_owner(self):
        obj = self.first_object()
        other = self.second / obj
        other.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(self.first / obj, other)
        with self.assertRaisesRegex(ValueError, "wrong files"):
            lib.install(self.root, 2)
        self.assertFalse(self.files.exists())

    def test_rejects_missing_hash(self):
        (self.first / (self.first_object() + ".hash")).unlink()
        with self.assertRaisesRegex(ValueError, "wrong files"):
            lib.install(self.root, 2)

    def test_rejects_wrong_inputs(self):
        (self.root / "AsIf/Common.lean").write_text("def x := 1\n")
        with self.assertRaisesRegex(ValueError, "invalid replay manifest"):
            lib.install(self.root, 2)

    def test_rejects_wrong_replay(self):
        m = self.manifest()
        m["checked"][0] = "AsIf.Shared"
        self.change(m)
        with self.assertRaisesRegex(ValueError, "invalid replay manifest"):
            lib.install(self.root, 2)

    def test_rejects_stale_build(self):
        build(self.root, LATE)
        with self.assertRaisesRegex(ValueError, "empty Lake build"):
            lib.install(self.root, 2)

    def test_rejects_changed_object(self):
        obj = self.first_object()
        (self.first / obj).write_text("modified after replay")
        with self.assertRaisesRegex(ValueError, "changed Lake file"):
            lib.install(self.root, 2)
        m = self.manifest()
        m["files"][obj] = lib.digest(self.first / obj)
        self.change(m)
        with self.assertRaisesRegex(ValueError, "invalid replay manifest"):
            lib.install(self.root, 2)

    def test_rejects_rebuilt_object(self):
        lib.install(self.root, 2)
        build(self.root, LATE)
        (self.files / self.first_object()).write_text("rebuilt")
        with self.assertRaisesRegex(ValueError, "replayed object changed"):
            lib.check(self.root, 2, seal=True)

    def test_rejects_alias(self):
        p = self.first / self.first_object()
        p.unlink()
        p.symlink_to(self.first / lib.MANIFEST)
        with self.assertRaisesRegex(ValueError, "unexpected symlink"):
            lib.install(self.root, 2)

    def test_rejects_extra_object_parts(self):
        lib.install(self.root, 2)
        build(self.root, LATE)
        for suffix in (".server", ".private"):
            part = self.files / (self.first_object() + suffix)
            part.write_bytes(b"unchecked")
            with self.assertRaisesRegex(ValueError, "unexpected Lean part"):
                lib.check(self.root, 2, seal=True)
            part.unlink()

    def test_rejects_changed_native_source(self):
        lib.install(self.root, 2)
        build(self.root, LATE)
        for name in ("ir/AsIf/Shared.c", "ir/AsIf/Shared.c.hash"):
            source = self.files / name
            clean = source.read_bytes()
            source.write_bytes(b"changed before seal")
            with self.assertRaisesRegex(ValueError, "generated C changed"):
                lib.check(self.root, 2, seal=True)
            source.write_bytes(clean)
        lib.check(self.root, 2, seal=True)
        (self.files / "ir/AsIf.c").write_bytes(b"changed after seal")
        with self.assertRaisesRegex(ValueError, "library changed"):
            lib.check(self.root, 2)

    def test_rejects_duplicate_manifest_key(self):
        p = self.first / lib.MANIFEST
        p.write_text('{"sources":"bad",' + p.read_text()[1:])
        with self.assertRaisesRegex(ValueError, "duplicate Lean manifest key"):
            lib.install(self.root, 2)
