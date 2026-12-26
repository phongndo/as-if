"""Replay the Metal packet capture without relying on its archive hash."""

import unittest

import packet_record as record


class PacketRecords(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.row = record.read(record.RECORD.read_bytes())

    def reject(self, **edits):
        with self.subTest(edits=edits), self.assertRaises(ValueError):
            record.read(record.capture.canonical(self.row | edits))

    def test_identity(self):
        self.reject(schema=True)
        self.reject(revision=self.row["revision"][:-1])
        self.reject(cpu="")
        self.reject(compiler=False)
        self.reject(commands=self.row["commands"][1:])
        self.reject(
            sources=self.row["sources"] | {"tests/oracle/nan_packet.h": "0" * 64}
        )
        self.reject(binaries={"scalar.o": "a" * 64, "packets": "a" * 64})
        self.reject(binaries={"scalar.o": "a" * 64, "packets": []})
        self.reject(start=self.row["sweep"])
        self.reject(end=self.row["start"])
        self.reject(end=self.row["end"].replace("+00:00", ""))

    def test_transcript(self):
        out = self.row["stdout"]
        self.assertIn("drop-positive=0 drop-negative=32 truncate=2", out)
        self.reject(stdout=out.replace("complete\n", ""))
        self.reject(stdout=out + out)
        self.reject(cpu="Apple M2" if self.row["cpu"] == "Apple M1" else "Apple M1")
        self.reject(
            stdout=f"device {self.row['cpu']}\n{record.prediction(sine=True)}\ncomplete\n"
        )
        # Counts and predicted failures are independently significant.
        row = out.splitlines()[1]
        fields = row.split()
        self.assertEqual(fields[:2], ["packets", "metal-log"])
        self.assertEqual(len(fields), 10)
        for field in fields[2:]:
            name, value = field.split("=")
            changed = f"{name}={int(value) + 1}"
            self.reject(stdout=out.replace(field, changed))

    def test_envelope(self):
        data = record.RECORD.read_bytes()
        for bad in (
            data[:-1],
            data.replace(b'{"binaries"', b'{"schema":1,"binaries"'),
            record.capture.canonical([]),
        ):
            with self.assertRaises(ValueError):
                record.read(bad)
