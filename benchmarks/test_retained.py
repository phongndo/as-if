"""Replay the FP16 substitution record without loading a model."""

import contextlib
import io
import lzma
import struct
import unittest
from pathlib import Path

from retained import state_size, swaps


class Records(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = lzma.decompress(
            (Path(__file__).parent / "evidence/retained.xz").read_bytes()
        )
        cls.start = 2 * state_size(2)

    def reject(self, raw, message):
        with (
            self.assertRaisesRegex(ValueError, message),
            contextlib.redirect_stdout(io.StringIO()),
        ):
            swaps(raw)

    def test_fields(self):
        with contextlib.redirect_stdout(io.StringIO()):
            swaps(self.raw)
        self.reject(self.raw[:-1], "stream size")
        self.reject(self.raw + b"\0" * 28, "stream size")
        for field in (0, 4, 8, 12, 16):
            raw = bytearray(self.raw)
            raw[self.start + field] ^= 1
            self.reject(raw, "swap order" if field < 16 else "maximum")
        for field in (20, 24):
            raw = bytearray(self.raw)
            struct.pack_into("<f", raw, self.start + field, float("nan"))
            self.reject(raw, "maximum")

    def test_state_and_order(self):
        raw = bytearray(self.raw)
        raw[state_size(2) + 16] ^= 1
        self.reject(raw, "position or sequence")
        raw = bytearray(self.raw)
        raw[5476] ^= 1
        self.reject(raw, "swap prefix")
        first = self.start
        last = first + 16510 * 28
        self.reject(
            self.raw[:first] + self.raw[last:] + self.raw[first:last], "swap order"
        )

    def test_unchanged_choice_different_score(self):
        raw = bytearray(self.raw)
        raw[self.start + 20] ^= 1
        self.reject(raw, "scores or decisions changed")
