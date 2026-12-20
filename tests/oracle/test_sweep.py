"""Coverage accounting fixtures. No FLINT or candidate build required."""

import gzip
import json
import tempfile
import unittest
from pathlib import Path

from sweep import digest, inspect, line, ranges, shard

GOOD = "checked=4 wrong=0 unresolved=0 refined=2 signaling_outputs=0\n"


def row(start, log=GOOD):
    return {
        "command": ["not-executed", "softplusf", f"{start:x}", f"{start + 4:x}"],
        "log": log,
        "schema": 1,
        "sha256": "a" * 64,
        "log_sha256": digest(log.encode()),
    }


class Coverage(unittest.TestCase):
    def archive(self, rows):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp, "test.gz")
            path.write_bytes(gzip.compress(b"".join(map(line, rows))))
            return inspect(path, "softplusf", 0, 8, 2)

    def test_complete(self):
        binary, summary = self.archive([row(0), row(4)])
        self.assertEqual(binary, "a" * 64)
        self.assertIn("refined=4 signaling_outputs=0", summary)
        self.assertEqual(list(ranges(3, 10, 2)), [(3, 7), (7, 10)])
        self.assertEqual(list(ranges(0, 1 << 32, 32)), [(0, 1 << 32)])

    def test_identity_and_bounds(self):
        for bad in [
            [],
            [row(0)],
            [row(0), row(0)],
            [row(4), row(0)],
            [row(0), row(4), row(8)],
            [row(0), row(4) | {"sha256": "b" * 64}],
            [row(0), row(4) | {"log_sha256": "a" * 64}],
        ]:
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                self.archive(bad)

    def test_damaged_results(self):
        for log in (
            "wrong output\n" + GOOD,
            GOOD.replace("checked=4", "checked=3"),
            GOOD.replace("wrong=0", "wrong=1"),
            GOOD.replace("unresolved=0", "unresolved=1"),
            GOOD.replace("refined=2", "refined=5"),
            GOOD.replace("signaling_outputs=0", "signaling_outputs=5"),
        ):
            with self.subTest(log=log), self.assertRaises(ValueError):
                self.archive([row(0), row(4, log)])

    def test_stale_cache(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp, "record.json")
            with self.assertRaises(FileNotFoundError):
                shard(path, row(0)["command"], "a" * 64, 4, True)
            path.write_text(json.dumps(row(0)))
            with self.assertRaises(ValueError):
                shard(path, row(0)["command"], "b" * 64, 4, False)


if __name__ == "__main__":
    unittest.main()
