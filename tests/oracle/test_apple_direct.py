"""Offline checks on the Apple acquisition protocol. No device or compiler."""

import gzip
import json
import unittest
from unittest.mock import Mock

import apple_direct as direct
import apple_domain as domain


class AppleRecords(unittest.TestCase):
    def test_slots(self):
        # Each low 12-bit value selects one high byte in every batch.
        # Count individual encodings around a boundary, without the interval formula.
        for high, low in (
            (0, 0),
            (58, 1),
            (127, 0x800000),
            (190, 0xBC5AB2),
            (255, 0xFFFFF0),
        ):
            for b in range(256):
                prior = high * 65536 + (low // 4096) * 16
                within = sum((i >> 4) ^ b == high for i in range(low % 4096))
                self.assertEqual(domain.before(b, (high << 24) + low), prior + within)
        self.assertEqual(domain.before(0, 1 << 32), domain.BATCH)

    def test_quiet_counts(self):
        def total(name):
            return sum(domain.quiet(name, i) for i in range(256))

        nans = 2 * ((1 << 23) - 1)
        self.assertEqual(total("exp2f"), nans)
        self.assertEqual(total("sinf"), nans + 2)
        self.assertEqual(total("logf"), nans + 0x7F800000)
        self.assertEqual(total("erfcinvf"), nans + 0x7F800000 + 0x3F800000)
        self.assertEqual(total("lambert_w0f"), nans + 0xFF800001 - 0xBEBC5AB2)
        # Integers 1..2^23-1 followed by all encodings from 2^23 to infinity.
        poles = ((1 << 23) - 1) + (0x7F800001 - 0x4B000000)
        for name in ("tgammaf", "digammaf"):
            self.assertEqual(total(name), nans + poles)
        self.assertEqual(sum(map(total, direct.FUNCTIONS)), 72_012_244_117)

    def test_batch(self):
        # Only this batch contains 0x7fc00000. The positive infinity
        # slot removes one NaN, and one NaN's scalar result already agrees.
        row = (
            "clean exp2f 7f000000 16777216 0 0 65535 1234567890abcdef"
            + " 16777216/0/0" * 4
            + " 16777216/0/65534 65535/65535 16777216/0"
        )
        self.assertEqual(
            direct.batch(row, "exp2f", 127, True), (0x1234567890ABCDEF, 65534)
        )
        for i, value in enumerate(row.split(" ")):
            fields = row.split(" ")
            fields[i] = "1" if value == "0" else "0"
            with self.subTest(column=i), self.assertRaises(ValueError):
                direct.batch(" ".join(fields), "exp2f", 127, True)
        with self.assertRaises(ValueError):
            direct.batch(row.replace("65534", "65535"), "exp2f", 127, True)
        with self.assertRaises(ValueError):
            direct.batch(row.rsplit(" ", 1)[0] + " 16777216/1", "exp2f", 127, True)
        self.assertEqual(sum(1 for _ in direct.controls(False)), 13)
        self.assertEqual(sum(1 for _ in direct.controls(True)), 21)
        clean, common, cpu, device = list(direct.controls(True))[-4:]
        self.assertEqual(clean.split()[1:-1], common.split()[1:-1])
        self.assertEqual(
            [line.split()[-1] for line in (clean, common, cpu, device)],
            ["2064/0/0", "2064/1/1", "2064/1/0", "2064/0/1"],
        )

    def test_chronology(self):
        t = "2026-12-26T02:13:00.100000+00:00"
        self.assertLess(direct.utc(t), direct.utc(t.replace("100000", "100001")))
        for bad in (
            t.replace("T", " "),
            t.replace("+00:00", "Z"),
            t.replace("+00:00", "+01:00"),
            t.removesuffix("+00:00"),
            t.replace("100000", "1"),
        ):
            with self.assertRaises(ValueError):
                direct.utc(bad)

    def test_transcript(self):
        data = gzip.decompress(direct.SECOND.read_bytes())
        sources = direct.capture.sources()
        ports = json.loads(direct.ports_record.RECORD.read_bytes())
        scalar = direct.ports_record.digests("x86-64", ports["x86-64"]["results"])

        def read(buf):
            return direct.transcript(
                buf, sources, scalar, raw=True, revision=direct.REVISIONS[1]
            )

        _, sums, changed = read(data)
        self.assertEqual(len(sums), 25600)
        self.assertEqual(changed, 90 * ((1 << 24) - 3))
        # A changed executable hash is still a valid identifier and leaves
        # all comparison rows intact. The independent record pin must catch it.
        header, body = data.split(b"\n", 1)
        replaced = {**json.loads(header), "binary": "0" * 64}
        changed_data = direct.capture.canonical(replaced) + body
        file = Mock()
        file.read_bytes.return_value = gzip.compress(changed_data, compresslevel=1)
        with self.assertRaisesRegex(ValueError, "changed Apple archive"):
            direct.verify(file, scalar, revision=direct.REVISIONS[1])
        lines = data.splitlines(keepends=True)
        start = 3 + len(list(direct.controls(True)))
        for i in (1, 2, start - 2, start - 1, start, len(lines) - 1):
            with self.subTest(row=i), self.assertRaises(ValueError):
                read(b"".join(lines[:i] + lines[i + 1 :]))
        for a, b in (
            (b"no-sign ", b"no-low "),
            (b"clean ", b"repeat "),
            (b"device ", b"gpu "),
        ):
            self.assertIn(a, data)
            with self.assertRaises(ValueError):
                read(data.replace(a, b, 1))
        with self.assertRaisesRegex(ValueError, "trailing"):
            read(data + lines[-1])
        first = lines[start].split()[7]
        altered = b"%016x" % (int(first, 16) ^ 1)
        lines[start] = lines[start].replace(first, altered)
        with self.assertRaisesRegex(ValueError, "vs x86 scalar sum"):
            read(b"".join(lines))
        sources.pop(next(iter(sources)))
        with self.assertRaisesRegex(ValueError, "Apple sources"):
            read(data)
