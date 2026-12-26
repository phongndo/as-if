import gzip
import json
import shutil
import sys
import tarfile
import tempfile
import unittest
from pathlib import Path

from parts import load_parts, rejected, run, save
from record import load

# Excludes part 1 as often as FAIL says, for the reason in WHY.
DRIVER = """
import json, sys
from pathlib import Path
part, out = sys.argv[-3], Path(sys.argv[-1])
log = out.parent / "calls"
calls = log.read_text() if log.exists() else ""
log.write_text(calls + part)
out.mkdir()
bad = part == "1" and calls.count("1") < FAIL
m = {"status": "excluded", "reason": WHY} if bad else {"status": "complete", "runs": {}}
(out / "manifest.json").write_text(json.dumps(m))
sys.exit(bad)
"""
BUSY = "competing CPU activity in window: {}"


class PartsTests(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.out = Path(folder.name) / "out"

    def drive(self, fail, why=BUSY, tries=5):
        code = DRIVER.replace("FAIL", str(fail)).replace("WHY", repr(why))
        return run(self.out, 3, tries, 60, [sys.executable, "-c", code])

    def test_repeats_only_the_excluded_part(self):
        self.assertTrue(self.drive(2))
        self.assertEqual((self.out / "calls").read_text(), "01112")
        self.assertEqual(
            [(r["part"], r["try"], r["reason"]) for r in rejected(self.out)],
            [(1, 0, BUSY), (1, 1, BUSY)],
        )
        # A second run finds nothing to do.
        self.assertTrue(self.drive(9))
        self.assertEqual((self.out / "calls").read_text(), "01112")

    def test_preserve_preflight_failure(self):
        for manifest in ("", "not JSON", '{"status":"excluded","status":"complete"}'):
            code = (
                "import sys; from pathlib import Path; "
                "p=Path(sys.argv[-1]); p.mkdir(); "
                f"data={manifest!r}; data and (p/'manifest.json').write_text(data); "
                "sys.exit('wrong extension')"
            )
            with (
                self.subTest(manifest=manifest),
                self.assertRaisesRegex(
                    ValueError,
                    r"(?s)part 0 failed without a valid manifest .*wrong extension",
                ),
            ):
                run(self.out, 1, 2, 60, [sys.executable, "-c", code])
            self.assertFalse(rejected(self.out))
            shutil.rmtree(self.out)

    def test_interrupted_part_is_not_a_completed_part(self):
        (self.out / "0").mkdir(parents=True)
        with self.assertRaisesRegex(ValueError, "part 0 has no manifest"):
            self.drive(0)
        self.assertFalse((self.out / "calls").exists())

    def test_stops_after_its_tries(self):
        self.assertFalse(self.drive(9, tries=2))
        self.assertFalse(self.drive(9, tries=2))
        self.assertEqual((self.out / "calls").read_text(), "011")

    def test_does_not_repeat_another_failure(self):
        # A changed output or a slow result must never lead to a second try.
        with self.assertRaisesRegex(ValueError, "part 1 failed"):
            self.drive(1, why="lost CPU pin")
        with self.assertRaisesRegex(ValueError, "part 1 is excluded"):
            self.drive(0)

    def fill(self):
        """Two parts with a real record each, and one excluded try."""
        files = load(Path(__file__).with_name("evidence") / "smol.tar.gz")
        for part in ("0", "1"):
            (self.out / part).mkdir(parents=True)
            for name, data in files.items():
                if name.endswith(".csv"):
                    name, data = f"{name}.gz", gzip.compress(data)
                (self.out / part / name).write_bytes(data)
        self.exclude(BUSY)

    def exclude(self, why):
        folder = self.out / "rejected" / "1-0"
        shutil.rmtree(folder, ignore_errors=True)
        folder.mkdir(parents=True)
        m = {"status": "excluded", "reason": why}
        (folder / "manifest.json").write_text(json.dumps(m))

    def test_archive(self):
        self.fill()
        path = self.out / "all.tar.gz"
        save(self.out, 2, path)
        manifests, excluded = load_parts(path)
        self.assertEqual(manifests[0], manifests[1])
        self.assertEqual(excluded, [{"part": 1, "try": 0, "reason": BUSY}])
        files = {}
        with tarfile.open(path) as tar:
            for item in tar:
                member = tar.extractfile(item)
                if member is None:
                    self.fail(f"unreadable part {item.name}")
                with member:
                    files[item.name] = member.read()
        name = next(n for n in files if n.startswith("1/") and n.endswith(".csv"))
        for reason, drop, change in (
            ("a part is missing", "0/", {}),
            ("excluded parts", "rejected.json", {}),
            ("do not match", name, {}),
            ("unexpected", "", {"01/manifest.json": b"{}"}),
            ("", "", {name: files[name].replace(b"1", b"2", 40)}),
        ):
            bad = {n: d for n, d in files.items() if not drop or not n.startswith(drop)}
            other = self.out / "bad.tar.gz"
            with tarfile.open(other, "w:gz") as tar:
                for n, data in (bad | change).items():
                    file = self.out / "one"
                    file.write_bytes(data)
                    tar.add(file, n)
            with self.subTest(reason), self.assertRaisesRegex(ValueError, reason):
                load_parts(other)

    def test_archive_names_no_other_reason(self):
        self.fill()
        self.exclude("the pass was slow")
        path = self.out / "all.tar.gz"
        save(self.out, 2, path)
        with self.assertRaisesRegex(ValueError, "excluded parts"):
            load_parts(path)


if __name__ == "__main__":
    unittest.main()
