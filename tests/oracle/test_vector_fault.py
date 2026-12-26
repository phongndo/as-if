"""Check the packet geometry and challenge the transcript reader without AVX-512."""

import unittest
from pathlib import Path
from unittest.mock import patch

import vector_fault as fault


class CoefficientFault(unittest.TestCase):
    def test_packets(self):
        hits = fault.witnesses()
        rows = fault.packets(hits).splitlines()
        self.assertEqual(rows.pop(), b"end 252")
        self.assertEqual(len(rows), 252)
        words = [int(row.split()[1], 16) for row in rows if row.startswith(b"atanhf ")]
        self.assertEqual(words.pop(), 0x3F000000)
        self.assertEqual(len(words), 64)
        for i, x in enumerate((0x3E68AE50, 0x3E6F8D79, 0xBE68AE50, 0xBE6F8D79)):
            start = x & ~15
            self.assertEqual(
                words[16 * i : 16 * i + 16], list(range(start, start + 16))
            )
            self.assertEqual(hits[x], (fault.atanh(x) + 1, fault.atanh(x)))

    def test_only_one_edit(self):
        for data in (b"", fault.OLD * 2, fault.OLD + fault.NEW):
            with self.assertRaisesRegex(ValueError, "ambiguous"):
                fault.change(data)

    def test_diagnostic(self):
        clean = fault.sample_result(252, {})
        with (
            patch.object(fault, "execute", return_value=clean),
            self.assertRaisesRegex(ValueError, "missed changed answer"),
        ):
            fault.check_driver(Path("driver"))
        bad = fault.sample_result(252, fault.witnesses())
        with (
            patch.object(fault, "execute", return_value=bad),
            self.assertRaisesRegex(SystemExit, "^AVX-512 atanhf coefficient fault"),
        ):
            fault.check_driver(Path("driver"))
        for other in (bad | {"status": 0}, bad | {"stderr": "unrelated failure"}):
            with (
                patch.object(fault, "execute", return_value=other),
                self.assertRaisesRegex(ValueError, "unexpected packet result"),
            ):
                fault.check_driver(Path("driver"))

    def test_record(self):
        # Simulated outputs, including an arbitrary thread completion order.
        flags = ["-lflint"]
        record = fault.expected(6, flags, fault.witnesses())
        record["host"] = {
            "cpu": "test",
            "platform": "Linux x86_64",
            "compiler": "clang version 23.1.5",
            "threads": 6,
            "flint": "3.6.0",
            "flint_flags": flags,
            "date": "2026-12-26",
            "revision": "a" * 40,
        }
        record["binaries"] = {b: fault.digest(b.encode()) for b in fault.BINARIES}
        arm = record["edited"]
        sweep = arm["sweep"]
        messages = sweep["stderr"].splitlines(keepends=True)
        sweep["stderr"] = "".join(reversed(messages))
        fault.verify(record)
        for table, field, bad in (
            (record["host"], "threads", 4),
            (record["sources"], str(fault.HEADER), record["edit"][-1]),
            (record["commands"], "sweep", ["./vector-sweep", "6"]),
            (arm, "historical", arm["sample"]),
            (arm, "packets", record["clean"]["packets"]),
            (sweep, "status", True),
            (sweep, "stdout", sweep["stdout"].replace("4294967296", "4294967295")),
            (sweep, "stderr", messages[0] * 4),
            (sweep, "stderr", "".join(messages[1:])),
            (sweep, "stderr", sweep["stderr"].replace("3e6cd07a", "3e6cd079")),
        ):
            with (
                self.subTest(field=field),
                patch.dict(table, {field: bad}),
                self.assertRaises(ValueError),
            ):
                fault.verify(record)


if __name__ == "__main__":
    unittest.main()
