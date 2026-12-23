"""A benchmark never times a library that is older than its objects."""

import os
import subprocess
import tempfile
import unittest
from contextlib import chdir
from pathlib import Path

from fresh import up_to_date

MAKE = "lib.so: a.o\n\tcp a.o lib.so\na.o: a.c\n\tcp a.c a.o\n"


class FreshTests(unittest.TestCase):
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
