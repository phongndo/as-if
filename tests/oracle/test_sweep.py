"""Coverage accounting fixtures. No FLINT or candidate build required."""

import contextlib
import gzip
import io
import json
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import crosscheck as cross
import ledgers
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
    def test_cross_shards(self):
        first, second = list(cross.tasks())[:2]
        name, rev, binary, lo, hi = first

        def record(task):
            start, end = task[-2:]
            log = (
                f"{name} [{start:x},{end:x}) equal={end - start} sum=0000000000000002\n"
            )
            return {
                "command": cross.arguments(task),
                "schema": 1,
                "revision": rev,
                "sha256": binary,
                "stdout": log,
                "stdout_sha256": digest(log.encode()),
            }

        a, b = record(first), record(second)
        data = line(a) + line(b)
        with patch.object(cross, "tasks", return_value=[first, second]):
            self.assertEqual(
                cross.inspect(io.BytesIO(data)),
                f"raw comparisons={2 * (hi - lo)} ledger={digest(data)}",
            )
            for broken in (line(b), line(a), line(a) * 2, data + line(b), data + b"\n"):
                with self.assertRaises(ValueError):
                    cross.inspect(io.BytesIO(broken))
        for field, value in (
            ("schema", True),
            ("sha256", "0" * 64),
            ("revision", "0" * 40),
            ("command", b["command"]),
            ("stdout_sha256", "0" * 64),
        ):
            with self.assertRaises(ValueError):
                cross.validate(first, line(a | {field: value}))
        for bad in (
            a["stdout"].replace("0000000000000002", "ffffffffffffffff"),
            a["stdout"].replace(f"equal={hi - lo}", "equal=0"),
            b["stdout"],
            a["stdout"] * 2,
            "",
        ):
            with self.assertRaises(ValueError):
                cross.validate(
                    first,
                    line(a | {"stdout": bad, "stdout_sha256": digest(bad.encode())}),
                )

    def test_cross_archive(self):
        # A different output sum can satisfy every local structural check.
        # Even with a fresh per-report checksum it must fail the ledger pin.
        old = cross.PLAN.with_name("results.gz")
        with gzip.open(old, "rb") as src:
            record = json.loads(src.readline())
            rest = src.read()
        log = record["stdout"].split("sum=")[0] + "sum=0000000000000001\n"
        self.assertNotEqual(log, record["stdout"])
        record.update(stdout=log, stdout_sha256=digest(log.encode()))
        cross.validate(next(cross.tasks()), line(record))
        with tempfile.TemporaryDirectory() as temp:
            changed = Path(temp) / "changed.gz"
            changed.write_bytes(gzip.compress(line(record) + rest))
            with self.assertRaisesRegex(ValueError, "unreviewed raw comparison"):
                cross.archived(changed)

    def test_cross_execution(self):
        task = next(cross.tasks())
        argv = cross.arguments(task)
        with (
            tempfile.TemporaryDirectory() as tmp,
            patch.object(cross, "check_binary") as check,
            patch.object(cross.subprocess, "run") as execute,
        ):
            directory = Path(tmp)
            with self.assertRaises(FileNotFoundError):
                cross.run(directory, task, True)
            execute.assert_not_called()
            name, _, _, lo, hi = task
            data = f"{name} [{lo:x},{hi:x}) equal={hi - lo} sum=0000000000000000\n".encode()
            for code, out, err in (
                (1, data, b""),
                (0, b"", b""),
                (0, data, b"warning"),
            ):
                execute.return_value = subprocess.CompletedProcess(argv, code, out, err)
                with self.assertRaises(ValueError):
                    cross.run(directory, task, False)
                self.assertEqual(list(directory.iterdir()), [])
            execute.return_value = subprocess.CompletedProcess(argv, 0, data, b"")
            check.reset_mock()
            check.side_effect = [None, ValueError("changed during run")]
            with self.assertRaises(ValueError):
                cross.run(directory, task, False)
            check.side_effect = None
            self.assertEqual(list(directory.iterdir()), [])
            raw = cross.run(directory, task, False)
            execute.reset_mock()
            self.assertEqual(cross.run(directory, task, True), raw)
            next(directory.iterdir()).write_bytes(
                raw.replace(b'"schema": 1', b'"schema": 2')
            )
            with self.assertRaises(ValueError):
                cross.run(directory, task, False)
            execute.assert_not_called()

    def test_archive_census(self):
        with tempfile.TemporaryDirectory() as tmp:
            dest = Path(tmp, "full")
            shutil.copytree(ledgers.HERE, dest)
            index = dest / "index.tsv"
            rows = index.read_text().splitlines(keepends=True)
            name, rev, binary, _ = rows[1].split("\t")
            with (
                patch.object(ledgers, "HERE", dest),
                contextlib.redirect_stdout(io.StringIO()),
            ):
                ledgers.verify()
                for label, field in (("revision", rev), ("binary", binary)):
                    index.write_text("".join(rows).replace(field, "0" * len(field), 1))
                    with self.subTest(label=label), self.assertRaises(ValueError):
                        ledgers.verify()
                index.write_text(rows[0] + "".join(rows[2:]))
                (dest / f"{name}.gz").unlink()
                with self.subTest(label="omit"), self.assertRaises(ValueError):
                    ledgers.verify()

    def test_canonical_records(self):
        with tempfile.TemporaryDirectory() as tmp:
            packed = Path(tmp, "test.gz")
            cache = Path(tmp, "test.json")
            for mutation in (
                line(row(0) | {"schema": True}),
                line(row(0) | {"schema": 1.0}),
                line(row(0)).replace(b"{", b'{"schema": 0, '),
                line(row(0, GOOD.replace("refined=2", "refined=02"))),
                line(row(0, GOOD.replace("wrong=0", "wrong=٠"))),
                line(row(0, GOOD.rstrip())),
                line(row(0)).rstrip(),
            ):
                packed.write_bytes(gzip.compress(mutation))
                cache.write_bytes(mutation)
                with self.subTest(packed=mutation), self.assertRaises(ValueError):
                    inspect(packed, "softplusf", 0, 4, 2)
                with self.subTest(cache=mutation), self.assertRaises(ValueError):
                    shard(cache, row(0)["command"], "a" * 64, 4, True)

    def test_program_identity(self):
        with tempfile.TemporaryDirectory() as tmp:
            packed = Path(tmp, "test.gz")
            binary = Path(tmp, "executable")
            binary.write_bytes(b"same")
            first = row(0) | {"sha256": digest(binary.read_bytes())}
            packed.write_bytes(gzip.compress(line(first)))
            cmd = [
                sys.executable,
                "-BO",
                Path(__file__).with_name("sweep.py"),
                "softplusf",
                packed,
                "--verify",
                "--bits",
                "2",
                "--end",
                "4",
            ]
            subprocess.run(cmd, capture_output=True, check=True)
            subprocess.run([*cmd, "--binary", binary], capture_output=True, check=True)
            binary.write_bytes(b"different")
            res = subprocess.run(
                [*cmd, "--binary", binary], capture_output=True, check=False
            )
            self.assertNotEqual(res.returncode, 0)
            self.assertNotIn(b"checked=", res.stdout)

    def test_boundaries(self):
        with tempfile.TemporaryDirectory() as tmp:
            packed = Path(tmp, "test.gz")
            packed.write_bytes(gzip.compress(line(row(0))))
            with self.assertRaises(ValueError):
                inspect(packed, "softplusf", 0, 0, 2)

    def test_process_output(self):
        with tempfile.TemporaryDirectory() as tmp:
            for label, out, err in (
                ("error", GOOD, "failed"),
                ("crlf", GOOD.replace("\n", "\r\n"), ""),
            ):
                cmd = [
                    sys.executable,
                    "-c",
                    f"import sys; sys.stdout.write({out!r}); sys.stderr.write({err!r})",
                ]
                cache = Path(tmp, label)
                with self.subTest(case=label):
                    # The enclosing Make transcript must contain only real
                    # diagnostics. Check the simulated child output here.
                    captured = io.StringIO()
                    reason = (
                        "failed shard" if err else "missing or malformed oracle summary"
                    )
                    with (
                        contextlib.redirect_stdout(captured),
                        self.assertRaisesRegex(ValueError, reason),
                    ):
                        shard(
                            cache,
                            cmd,
                            digest(Path(sys.executable).read_bytes()),
                            4,
                            False,
                        )
                    self.assertEqual(
                        captured.getvalue(), f"{err}\n{out}" if err else ""
                    )
                    self.assertFalse(cache.exists())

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
