"""Unit tests for tools/beam.py. They need neither lean-beam, nor rex, nor a network."""

from __future__ import annotations

import base64
import contextlib
import fcntl
import io
import json
import os
import re
import shutil
import signal
import sys
import tempfile
import threading
import time
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

with patch.object(sys, "path", [str(Path(__file__).resolve().parents[1]), *sys.path]):
    from tools import beam, lean_build

# Stands in for `lean-beam serve`: it leaves a file when it is asked to end, then ends.
OWNER = """
import pathlib, signal, sys, time
def end(*_):
    pathlib.Path(sys.argv[1]).write_text("clean")
    sys.exit(0)
signal.signal(signal.SIGTERM, end)
pathlib.Path(sys.argv[2]).write_text("up")
time.sleep(60)
"""

# Stands in for lean-beam-mcp, which ends when its input does.
READER = """
import pathlib, sys
pathlib.Path(sys.argv[2]).write_text("up")
sys.stdin.read()
pathlib.Path(sys.argv[1]).write_text("clean")
"""

DEAF = """
import pathlib, signal, sys, time
signal.signal(signal.SIGTERM, signal.SIG_IGN)
pathlib.Path(sys.argv[2]).write_text("up")
time.sleep(60)
"""

# What `lean-beam stop` and then `lean-beam status` answer.
STATES = ("stopping", "running", "running", "absent")


def touch(path: Path) -> Path:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("x")
    return path


class BeamTests(unittest.TestCase):
    def setUp(self):
        keep = tempfile.TemporaryDirectory()
        self.addCleanup(keep.cleanup)
        self.root = Path(keep.name).resolve()
        cache = self.root / "cache"
        for name, value in {
            "CACHE": cache,
            "HOLD": cache / "hold",
            "OWNERS": cache / "owners",
        }.items():
            change = patch.object(beam, name, value)
            change.start()
            self.addCleanup(change.stop)

    def test_a_path_selects_its_lake_project(self):
        touch(self.root / "AsIf/Foo.lean")
        touch(self.root / "real/AsIfReal/Bar.lean")

        def at(name, cwd):
            return beam.locate(name, self.root / cwd, self.root)

        self.assertEqual(at("AsIf/Foo.lean", "."), (self.root, "AsIf/Foo.lean"))
        self.assertEqual(at("Foo.lean", "AsIf"), (self.root, "AsIf/Foo.lean"))
        real = (self.root / "real", "AsIfReal/Bar.lean")
        self.assertEqual(at("real/AsIfReal/Bar.lean", "."), real)
        self.assertEqual(at("AsIfReal/Bar.lean", "real"), real)
        # A path from the root also works from a folder inside the checkout.
        self.assertEqual(at("real/AsIfReal/Bar.lean", "AsIf"), real)
        for bad in ("../Foo.lean", "/etc/hosts", "AsIf/Foo.txt"):
            with self.assertRaises(SystemExit):
                at(bad, ".")

    def test_the_benchmark_host_has_a_schedule(self):
        hold = self.root / "none"
        for minute in (0, 12, 39, 56, 59):
            self.assertIn("quiet", beam.refusal("z", minute, hold) or "", minute)
        for minute in (40, 48, 55):
            self.assertIsNone(beam.refusal("z", minute, hold), minute)
        self.assertIsNone(beam.refusal("y", 0, hold))
        # A session there ends at :56, whatever life was asked for.
        self.assertEqual(beam.seconds_left("z", 41, 30, 480), 14 * 60 + 30)
        self.assertEqual(beam.seconds_left("z", 41, 30, 5), 300)
        self.assertEqual(beam.seconds_left("y", 41, 30, 480), 480 * 60)

    def test_a_pause_refuses_every_host(self):
        touch(beam.HOLD).write_text("Arm timing until 23:45\n")
        self.assertIn("Arm timing until 23:45", beam.refusal("y", 0) or "")
        self.assertIn("Arm timing until 23:45", beam.refusal("z", 45) or "")

    def test_a_build_drops_exactly_what_was_saved(self):
        lib, ir = (self.root / ".lake/build" / kind for kind in ("lib/lean", "ir"))
        saved = [
            touch(lib / "AsIf/Exp.olean"),
            touch(lib / "AsIf/Exp.olean.hash"),
            touch(lib / "AsIf/Exp.trace"),
            touch(ir / "AsIf/Exp.c"),
        ]
        others = [
            touch(lib / "AsIf/Exp2.olean"),
            touch(lib / "AsIf/Exp/Table.olean"),
            touch(self.root / "real/.lake/build/lib/lean/AsIf/Exp.olean"),
        ]
        with beam.building(self.root) as dropped:
            self.assertEqual(dropped, 0)
        beam.note_save(self.root, "AsIf/Exp.lean")
        beam.note_save(self.root, "AsIf/Exp.lean")
        with beam.building(self.root) as dropped:
            self.assertEqual(dropped, 1)
            self.assertFalse(any(path.exists() for path in saved))
            self.assertTrue(all(path.exists() for path in others))
        with beam.building(self.root) as dropped:
            self.assertEqual(dropped, 0)

    def test_saves_at_the_same_time_are_all_noted(self):
        names = [f"AsIf/M{i}.lean" for i in range(40)]
        threads = [
            threading.Thread(target=beam.note_save, args=(self.root, name))
            for name in names
        ]
        for thread in threads:
            thread.start()
        for thread in threads:
            thread.join()
        self.assertEqual(sorted(beam.saved(self.root)), sorted(names))

    def test_a_copy_of_the_modules_brings_the_list(self):
        for part, module in (("", "AsIf/Foo"), ("real", "AsIfReal/Bar")):
            project = self.root / "main" / part
            touch(project / f".lake/build/lib/lean/{module}.olean")
            beam.note_save(project, f"{module}.lean")
        for part in (".lake", "real/.lake"):
            shutil.copytree(self.root / "main" / part, self.root / "copy" / part)
        with beam.building(self.root / "copy") as dropped:
            self.assertEqual(dropped, 2)
        self.assertEqual(list((self.root / "copy").rglob("*.olean")), [])
        self.assertEqual(len(list((self.root / "main").rglob("*.olean"))), 2)

    def test_a_build_and_a_session_exclude_each_other(self):
        beam.OWNERS.mkdir(parents=True)
        command = [sys.executable, "-c", "raise SystemExit(0)"]
        for project in (self.root, self.root / "real"):
            project.mkdir(exist_ok=True)
            with (
                beam.building(self.root),
                beam.building(self.root),  # two builds may share the checkout
                patch.object(beam, "hostname", return_value="y"),
                self.handlers(),
                self.assertRaisesRegex(SystemExit, "a build runs there"),
            ):
                beam.supervise(project, command, 1)
            with beam.owner_file(project).open("w") as session:
                fcntl.flock(session, fcntl.LOCK_EX)
                with (
                    self.assertRaisesRegex(SystemExit, "stop the lean-beam session"),
                    beam.building(self.root),
                ):
                    self.fail("the build began")

    def test_a_build_drops_all_that_an_mcp_server_may_have_saved(self):
        lib = self.root / "real/.lake/build/lib/lean/AsIfReal"
        old, new = touch(lib / "Old.olean"), touch(lib / "New.olean")
        now = time.time()
        os.utime(old, (now - 100, now - 100))
        beam.note_save(self.root / "real", f"since {now - 50}")
        with beam.building(self.root):
            pass
        self.assertTrue(old.exists())
        self.assertFalse(new.exists())

    def test_the_proof_build_forgets_first(self):
        order = []

        @contextlib.contextmanager
        def building():
            order.append("forget")
            yield 0
            order.append("sessions may start")

        with (
            patch.object(beam, "building", building),
            patch.object(
                lean_build.subprocess,
                "run",
                side_effect=lambda *_a, **_k: (
                    order.append("build") or SimpleNamespace(returncode=0)
                ),
            ),
            patch.object(lean_build, "host_memory_gib", return_value=(64.0, 48.0)),
            contextlib.redirect_stdout(io.StringIO()),
        ):
            self.assertEqual(lean_build.main([]), 0)
        self.assertEqual(order, ["forget", "build", "sessions may start"])

    def test_no_other_recipe_calls_lake_build(self):
        # Such a call would accept what lean-beam saved. Do not match
        # adjacent directory names (the hidden Lake cache and build).
        command = re.compile(r"""(?<![\w.])lake["',\s]+build\b""")
        exe = "lake"
        self.assertRegex(f"/bin/{exe} build", command)
        self.assertRegex(repr([exe, "build"]), command)
        self.assertNotRegex(repr(["." + exe, "build"]), command)
        found = []
        for folder, below, names in Path(beam.ROOT).walk():
            below[:] = [
                name
                for name in below
                if name == ".github" or not name.startswith((".", "build", "__"))
            ]
            for name in names:
                path = folder / name
                if name == "Makefile" or path.suffix in {".mk", ".py", ".sh", ".yml"}:
                    text = path.read_text(errors="replace")
                    if command.search(text):
                        found.append(path.relative_to(beam.ROOT).as_posix())
        self.assertEqual(found, ["tools/lean_build.py"])

    @contextlib.contextmanager
    def handlers(self):
        """Put back the signal handlers that a supervisor sets."""
        signals = (signal.SIGINT, signal.SIGTERM, signal.SIGHUP)
        before = [signal.getsignal(number) for number in signals]
        try:
            yield
        finally:
            for number, handler in zip(signals, before, strict=True):
                signal.signal(number, handler)

    def supervised(self, minutes, act, program=OWNER, code=0, **options):
        """Run a stand-in under the supervisor, and `act` once it is up."""
        project, up, end = (self.root / name for name in ("project", "up", "end"))
        project.mkdir()
        # What a killed installer left behind is longer than the new record.
        stale = {"root": "x" * 4096, "pid": 1, "command": ["install"]}
        touch(beam.owner_file(project)).write_text(json.dumps(stale))
        seen, late = [], []

        def when_up():
            limit, live = time.monotonic() + 10, {}
            while time.monotonic() < limit and not (up.exists() and "child" in live):
                time.sleep(0.05)
                live = beam.owner(project) or {}
            seen.append(live.get("pid"))
            act()
            # A supervisor that misses the act must fail the test, not hang it.
            if not done.wait(8):
                late.append("the act was missed")
                os.kill(os.getpid(), signal.SIGTERM)
            if not done.wait(8):
                late.append("the child was not ended")
                os.killpg(live["child"], signal.SIGKILL)

        done = threading.Event()
        thread = threading.Thread(target=when_up)
        thread.start()
        command = [sys.executable, "-c", program, str(end), str(up)]
        with (
            patch.object(beam, "hostname", return_value="y"),
            contextlib.redirect_stderr(io.StringIO()) as said,
            self.handlers(),
        ):
            try:
                ended = beam.supervise(project, command, minutes, **options)
            finally:
                done.set()
                thread.join()
        self.assertEqual(late, [])
        self.assertEqual(ended, code)
        self.assertEqual(seen, [os.getpid()])
        self.assertIsNone(beam.owner(project))
        self.assertEqual(beam.records(), [])
        if not code:
            self.assertEqual(end.read_text(), "clean")
        return said.getvalue()

    def test_a_pause_ends_a_session_cleanly(self):
        said = self.supervised(60, lambda: touch(beam.HOLD))
        self.assertIn("paused", said)

    def test_a_session_ends_when_its_time_is_up(self):
        self.assertIn("time is up", self.supervised(3 / 60, lambda: None))

    def test_an_mcp_server_ends_by_end_of_input(self):
        # It ends by itself, so a signal would leave no "clean".
        source, sink = os.pipe()
        with patch.object(beam, "STDIN", source):
            said = self.supervised(
                60, lambda: touch(beam.HOLD), program=READER, end="eof"
            )
        os.close(sink)
        os.close(source)
        self.assertIn("paused", said)

    def test_a_deaf_child_is_killed(self):
        with patch.object(beam, "GRACE", 1):
            said = self.supervised(
                60, lambda: touch(beam.HOLD), program=DEAF, code=-signal.SIGKILL
            )
        self.assertIn("killing", said)

    def test_an_mcp_server_that_reads_no_more_is_killed(self):
        def feed():
            with contextlib.suppress(OSError):
                while True:
                    os.write(sink, b"x" * (1 << 16))

        source, sink = os.pipe()
        feeder = threading.Thread(target=feed, daemon=True)
        feeder.start()
        try:
            with patch.object(beam, "GRACE", 1), patch.object(beam, "STDIN", source):
                said = self.supervised(
                    60,
                    lambda: touch(beam.HOLD),
                    program=DEAF,
                    code=-signal.SIGKILL,
                    end="eof",
                )
        finally:
            os.close(source)  # ends the feeder, also after a failure
            feeder.join(20)
            os.close(sink)
        self.assertIn("killing", said)

    def test_a_pause_during_a_start_is_seen(self):
        # The pause comes after the first check and before Lean would run.
        def late_pause():
            touch(beam.HOLD)
            return self.root

        with (
            patch.object(beam, "hostname", return_value="y"),
            patch.object(beam.zlock, "default_lock_dir", side_effect=late_pause),
            patch.object(beam.subprocess, "Popen") as started,
            self.handlers(),
            self.assertRaisesRegex(SystemExit, "paused"),
        ):
            beam.supervise(self.root, ["never"], 1)
        started.assert_not_called()
        self.assertEqual(beam.records(), [])

    def test_a_session_without_its_supervisor_is_stopped_too(self):
        project = self.root / "project"
        project.mkdir()
        stale = json.dumps({"root": str(project), "pid": 1, "command": ["serve"]})
        touch(beam.owner_file(project)).write_text(stale)
        self.assertEqual(beam.owners(), [])
        replies = [SimpleNamespace(stdout=f'{{"state":"{s}"}}') for s in STATES]
        with (
            patch.object(beam, "client", side_effect=replies) as client,
            patch.object(beam.os, "kill") as kill,
            patch.object(beam.time, "sleep"),
            contextlib.redirect_stdout(io.StringIO()) as said,
        ):
            self.assertEqual(beam.stop([project]), 0)
        # It waits for the end, and never signals the number in the old record.
        self.assertEqual(client.call_count, len(STATES))
        kill.assert_not_called()
        self.assertEqual(json.loads(said.getvalue()), {"stopped": [str(project)]})
        self.assertEqual(beam.records(), [])

        beam.owner_file(project).write_text(stale)
        with (
            patch.object(beam, "settle", side_effect=SystemExit("does not stop")),
            contextlib.redirect_stdout(io.StringIO()) as said,
            self.assertRaisesRegex(SystemExit, "does not stop"),
        ):
            beam.stop([project])
        self.assertEqual(json.loads(said.getvalue()), {"stopped": []})
        self.assertEqual(len(beam.records()), 1)

    def test_the_reply_of_a_host_survives_a_terminal(self):
        out, err = b'{"ok":true}\n' * 40, "goal \u22a2 a\u2264b\n".encode()
        lines = []
        for part in (out, err):
            text = base64.b64encode(part).decode()
            lines += [beam.MARK, *(text[i : i + 76] for i in range(0, len(text), 76))]
        screen = "\r\n".join(["noise", *lines, beam.MARK, ""])
        self.assertEqual(beam.remote_reply(screen), (out, err))
        with self.assertRaisesRegex(SystemExit, "no reply"):
            beam.remote_reply("connection lost")

    def test_a_remote_command_keeps_its_arguments(self):
        script = beam.remote_script("w", ["run-at", "A.lean", "a'b $HOME `x`"], b"in")
        self.assertIn("""run-at A.lean 'a'"'"'b $HOME `x`' <"$t/in\"""", script)
        self.assertIn(base64.b64encode(b"in").decode(), script)
        with patch.object(beam, "hostname", return_value="y"):
            with self.assertRaisesRegex(SystemExit, "this is y"):
                beam.remote("y", "w", ["status"])
            with self.assertRaisesRegex(SystemExit, "bad workspace"):
                beam.remote("a", "w; rm -r x", ["status"])


if __name__ == "__main__":
    unittest.main()
