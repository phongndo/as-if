"""Driver loading must preserve discovery order and the intended reference."""

import subprocess
import sys
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent


def isolated(source, *args):
    return subprocess.run(
        [sys.executable, "-BO", "-c", source, *args],
        cwd=HERE,
        text=True,
        capture_output=True,
        check=False,
    )


class DriverImports(unittest.TestCase):
    def test_discovery_order(self):
        # At 4628ebc9 nv_q8 gave a same-named recorder test in a private
        # model study precedence over benchmarks/test_record.py.
        for name in (
            "nv_q8",
            "pin_edges",
            "columns",
            "force_cuda",
            "test_ci",
            "test_discover",
        ):
            with self.subTest(driver=name):
                result = isolated(
                    """
import importlib, importlib.util, pathlib, sys
before = sys.path.copy()
importlib.import_module(sys.argv[1])
for name in ("record","test_record"):
    if pathlib.Path(importlib.util.find_spec(name).origin) != pathlib.Path.cwd()/(name+".py"):
        raise RuntimeError("shadowed "+name)
if sys.path != before:
    raise RuntimeError("search path leaked")
if {"state", "project", "pin", "schedules", "replay", "direct_finish", "direct_seeds", "midpoint_strips"} & sys.modules.keys():
    raise RuntimeError("reference cache leaked")
print("ok")
""",
                    name,
                )
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout, "ok\n")

    def test_cached_reference(self):
        # A module already in sys.modules defeats sys.path precedence.
        # Even if it exposes matching functions, it has the wrong origin.
        result = isolated("""
import sys, types
before = sys.path.copy()
fake = types.ModuleType("project")
fake.__file__ = "other/project.py"
fake.binary = fake.nearest = lambda x: 0
sys.modules["project"] = fake
try:
    import nv_q8
except ImportError as exc:
    if "project" not in str(exc) or sys.path != before:
        raise
    print("rejected")
else:
    raise RuntimeError("accepted unrelated project module")
""")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, "rejected\n")

    def test_cached_force_reference(self):
        result = isolated("""
import sys, types
before = sys.path.copy()
fake = types.ModuleType("direct_finish")
fake.__file__ = "other/direct_finish.py"
fake.hard_pairs = lambda: []
sys.modules["direct_finish"] = fake
try:
    import force_cuda
except ImportError as exc:
    if "direct_finish" not in str(exc) or sys.path != before:
        raise
    print("rejected")
else:
    raise RuntimeError("accepted unrelated hard-pair oracle")
""")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, "rejected\n")

    def test_failed_import(self):
        result = isolated("""
import sys
from reference_import import references
before = sys.path.copy()
try:
    with references("inference/inkling", "project", "state"):
        import project
        raise RuntimeError("interrupt discovery")
except RuntimeError as exc:
    if str(exc) != "interrupt discovery":
        raise
if sys.path != before or {"state", "project"} & sys.modules.keys():
    raise RuntimeError("failed import not rolled back")
print("restored")
""")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, "restored\n")


if __name__ == "__main__":
    unittest.main()
