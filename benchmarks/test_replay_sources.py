"""Exercise the staged replay driver with fixed objects and changing inputs."""

import json
import os
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

with patch.object(sys, "path", [str(Path(__file__).resolve().parent), *sys.path]):
    from test_lean_artifacts import SOURCES, build, create, lib


class StagedReplay(unittest.TestCase):
    def exercise(self, phase=None, source="AsIf/Common.lean"):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            create(root)
            plan = lib.distribution(root, 2)
            out = root / "stage"

            def change(when):
                # Preserve all imports and the assigned replay list.
                if phase == when:
                    (root / source).write_text(SOURCES[source] + "\n")

            def lake(_targets):
                build(root, plan.built[0])
                change("build")
                return 0

            def checker(_checker, name, _cwd):
                change("replay")
                return name, 0, ""

            replay = lib.replay
            env = {"ASIF_REPLAY_STAGE": str(out), "GITHUB_ACTIONS": "false"}
            with (
                patch.dict(os.environ, env),
                patch.object(replay, "ROOT", root),
                patch.object(replay.lean_build, "main", side_effect=lake),
                patch.object(replay, "checker_path", return_value="checker"),
                patch.object(replay, "_replay_one", side_effect=checker),
                patch("builtins.print"),
            ):
                args = ["--shard", "1/2", "--jobs", "1"]
                if phase is not None:
                    with self.assertRaisesRegex(ValueError, "Lean sources changed"):
                        replay.main(args)
                    self.assertFalse(out.exists())
                    return
                self.assertEqual(replay.main(args), 0)
                record = json.loads((out / lib.MANIFEST).read_text())
                self.assertEqual(record["sources"], plan.sources)
                self.assertEqual(record["checked"], plan.checked[0])

    def test_unchanged_sources(self):
        self.exercise()

    def test_source_change_before_checker(self):
        self.exercise("build")

    def test_input_change_during_checker(self):
        # Outcome is deferred to assembly, outside the numbered shard's inputs.
        for source in ("AsIf/Outcome.lean", "lakefile.toml", "lean-toolchain"):
            with self.subTest(source=source):
                self.exercise("replay", source)
