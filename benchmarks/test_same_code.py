"""Only equal instructions make a control."""

import subprocess
import tempfile
import unittest
from pathlib import Path

from same_code import controls

SOURCE = """
int F(same)(const int *a, long n) { int s = 0; for (long i = 0; i < n; i++) s = s * 3 + a[i]; return s; }
int F(step)(const int *a, long n) { int s = 0; for (long i = 0; i < n; i += STEP) s = s * 3 + a[i]; return s; }
int F(jump)(int n) { if (n > 5) return n * BY; return n; }
double F(constant)(double x) { return x + ADD; }
int CALLED(int);
int F(call)(int x) { return CALLED(x) + 1; }
"""
NAMES = ("same", "step", "jump", "constant", "call")


class SameCodeTests(unittest.TestCase):
    def build(self, folder, arm, *flags):
        source, target = folder / "f.c", folder / f"{arm}.o"
        source.write_text(SOURCE)
        # A function of another size in front moves all others.
        pad = "-DPAD" if arm == "new" else "-UPAD"
        front = "#ifdef PAD\nint before(int x) { return x * x + 7; }\n#endif\n"
        source.write_text(front + SOURCE)
        subprocess.run(
            ["clang", "-O2", "-c", f"-DF(x)=x##_{arm}", pad, *flags]
            + [str(source), "-o", str(target)],
            check=True,
        )
        return target

    def test_controls(self):
        names = {k: (f"{k}_old", f"{k}_new") for k in NAMES}
        base = "-DSTEP=1", "-DBY=3", "-DADD=1.5", "-DCALLED=f"
        with tempfile.TemporaryDirectory() as d:
            old = self.build(Path(d), "old", *base)
            for flags, want in (
                (base, ["call", "jump", "same", "step"]),
                (("-DSTEP=2", *base[1:]), ["call", "jump", "same"]),
                ((base[0], "-DBY=5", *base[2:]), ["call", "same", "step"]),
                ((*base[:2], "-DADD=2.5", base[3]), ["call", "jump", "same", "step"]),
                ((*base[:3], "-DCALLED=g"), ["jump", "same", "step"]),
            ):
                new = self.build(Path(d), "new", *flags)
                self.assertEqual(controls(old, new, names), want, flags)
            with self.assertRaises(KeyError):
                controls(old, new, {"x": ("missing", "same_new")})


if __name__ == "__main__":
    unittest.main()
