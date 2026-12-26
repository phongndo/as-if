"""Negative controls for the lossless readout evidence codec and arithmetic checks."""

import lzma
import struct
import unittest

from greedy import STRIDE
from matrix import greedy
from readout import read, verify_records
from readout_evidence import (
    BODY,
    DIRECTORY,
    EDITS,
    OTHER,
    decode,
    distinct_score_rows,
    edits,
    verify,
)


class ReadoutEvidenceTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.files = {name: (DIRECTORY / name).read_bytes() for name in (EDITS, BODY)}
        cls.trace, cls.plain = decode(cls.files)

    def test_valid_roundtrip_and_arithmetic(self):
        rows = distinct_score_rows(self.files)
        self.assertEqual(len(rows), 64 + OTHER)
        self.assertEqual(len(set(rows)), 64 + OTHER)
        records = read(self.trace, True)
        plain = read(self.plain, False)
        distinct = verify_records(records, plain, weights=None, verbose=False)
        self.assertEqual(distinct, 106)

    def test_reject_corrupt_hashes_and_sizes(self):
        bad_trace = bytearray(self.trace)
        bad_trace[100] ^= 1
        with self.assertRaisesRegex(ValueError, "wrong readout stream hash"):
            verify(bytes(bad_trace), self.plain)
        with self.assertRaisesRegex(ValueError, "wrong stream lengths"):
            verify(self.trace[:-1], self.plain)
        bad_plain = bytearray(self.plain)
        bad_plain[20] ^= 1
        with self.assertRaisesRegex(ValueError, "wrong readout stream hash"):
            verify(self.trace, bytes(bad_plain))

    def test_reject_corrupt_codec_streams(self):
        # Trailing unconsumed byte in body
        raw_body = lzma.decompress(self.files[BODY]) + b"\x00"
        with self.assertRaisesRegex(ValueError, "unconsumed readout data"):
            decode({EDITS: self.files[EDITS], BODY: lzma.compress(raw_body)})
        # Out-of-range score table index / wrong subset table length
        with self.assertRaisesRegex(ValueError, "wrong subset table length"):
            edits(b"\x00" * (63 * STRIDE), False)
        # Flipped bit in edits table changes uncompressed stream SHA-256
        raw_edits = bytearray(lzma.decompress(self.files[EDITS]))
        raw_edits[0] ^= 1
        with self.assertRaisesRegex(ValueError, "wrong readout stream hash"):
            decode({EDITS: lzma.compress(bytes(raw_edits)), BODY: self.files[BODY]})

    def test_certificate_rows_require_verified_streams(self):
        # The table remains distinct and finite after changing the winner of
        # row 64. Certifying that row would prove a fact about the wrong trace.
        body = bytearray(lzma.decompress(self.files[BODY]))
        self.assertEqual(next(greedy(body[:STRIDE])), 198)
        struct.pack_into("<f", body, 0, 2**60)
        self.assertEqual(next(greedy(body[:STRIDE])), 0)
        with self.assertRaisesRegex(ValueError, "wrong readout stream hash"):
            distinct_score_rows({**self.files, BODY: lzma.compress(body, preset=0)})

        # A table alone also cannot establish that the trace used these rows.
        body = bytearray(lzma.decompress(self.files[BODY]))
        body[OTHER * STRIDE] ^= 1
        with self.assertRaisesRegex(ValueError, "wrong readout stream hash"):
            distinct_score_rows({**self.files, BODY: lzma.compress(body, preset=0)})

    def test_reject_tampered_records(self):
        records = read(self.trace, True)
        plain = read(self.plain, False)
        # Flip one SwiGLU activation bit -> caught by independent integer SwiGLU replay
        k0 = ("[xd", 3, 0, 0)
        r0 = records[k0]
        bad_act = bytearray(r0.act)
        bad_act[0] ^= 1
        bad_records = dict(records)
        bad_records[k0] = type(r0)(
            r0.scores, r0.kv, r0.b, r0.c, bytes(bad_act), r0.norms
        )
        with self.assertRaisesRegex(ValueError, "SwiGLU mismatch"):
            verify_records(bad_records, plain)
        # Flip one plain score bit -> caught by interposition equality check
        pk = ("[xd", 2, 0, 0)
        p0 = plain[pk]
        bad_scores = bytearray(p0.scores)
        bad_scores[0] ^= 1
        bad_plain = dict(plain)
        bad_plain[pk] = type(p0)(bytes(bad_scores), p0.kv, p0.b, p0.c, p0.act, p0.norms)
        with self.assertRaisesRegex(ValueError, "interposition changed results"):
            verify_records(records, bad_plain)
