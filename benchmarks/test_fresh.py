"""A benchmark never times a library that is older than its objects."""

import os
import subprocess
import sys
import tempfile
import unittest
from contextlib import chdir
from pathlib import Path

from fresh import load_module, up_to_date

MAKE = "lib.so: a.o\n\tcp a.o lib.so\na.o: a.c\n\tcp a.c a.o\n"


class FreshTests(unittest.TestCase):
    def test_private_modules_keep_their_origin(self):
        with tempfile.TemporaryDirectory() as d:
            name = "as_if_test_arm"
            paths = [Path(d) / f"{i}.py" for i in range(2)]
            for i, path in enumerate(paths):
                path.write_text(f"answer = {i}\n")
            modules = [load_module(name, path) for path in paths]
            self.assertEqual([vars(m)["answer"] for m in modules], [0, 1])
            self.assertNotIn(name, sys.modules)
            bad = Path(d) / "bad.py"
            bad.write_text(f"__file__ = {str(paths[1])!r}\n")
            with self.assertRaisesRegex(ImportError, "came from"):
                load_module(name, bad)
            unknown = Path(d) / "arm.unknown"
            unknown.touch()
            with self.assertRaisesRegex(ImportError, "no loader"):
                load_module(name, unknown)

    def test_links_again_after_a_change(self):
        with tempfile.TemporaryDirectory() as d, chdir(d):
            Path("Makefile").write_text(MAKE)
            Path("a.c").write_text("old")
            self.assertEqual(up_to_date(["lib.so"]), ["lib.so"])
            now = Path("lib.so").stat().st_mtime
            for changed in ("", "a.o", "a.c"):
                for f in ("a.c", "a.o", "lib.so"):
                    os.utime(f, (now - 100, now - 100))
                if changed:
                    Path(changed).write_text(changed)
                    os.utime(changed, (now - 50, now - 50))
                up_to_date(["lib.so"])
                self.assertEqual(Path("lib.so").read_text(), changed or "old")
                linked = Path("lib.so").stat().st_mtime > now - 100
                self.assertEqual(linked, bool(changed))

    def test_a_failed_build_stops(self):
        with tempfile.TemporaryDirectory() as d, chdir(d):
            Path("Makefile").write_text("lib.so:\n\tfalse\n")
            with self.assertRaises(subprocess.CalledProcessError):
                up_to_date(["lib.so"])


if __name__ == "__main__":
    unittest.main()
