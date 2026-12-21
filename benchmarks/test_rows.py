"""Boundary tests for the GGML signed reduction experiments."""

import unittest
from decimal import Decimal

import rows_reference as ref


class Rows(unittest.TestCase):
    def test_log_one(self):
        # Outward decimal neighbours of zero round to opposite signed
        # zeros. log(1) has a known sign and must not exhaust refinement.
        self.assertEqual(ref.transcendental(Decimal.ln, 0x3F800000), 0)
        loss, *counts = ref.answer(
            "cross_entropy_loss",
            [(2, 1)],
            ref.packed([0, 0xC1880000]),
            ref.packed([0x3F800000, 0]),
        )
        self.assertEqual((loss, counts), (ref.packed([0x80000000]), [0, 0, 0]))

    def test_mean_order(self):
        for n, a, early, late in (
            (3, 0x3F800002, 0x3EAAAAAD, 0x3EAAAAAE),
            (33, 0x3F800001, 0x3CF83E13, 0x3CF83E12),
            (2304, 0x3F800000, 0x39E38E39, 0x39E38E3A),
        ):
            row = [a, 0x33800000] + [0] * (n - 2)
            out = ref.answer("mean", [(n, 1)], ref.packed(row), b"")[0]
            self.assertEqual(out, ref.packed([early]))
            x = sum(map(ref.integer, row))
            self.assertEqual(ref.fp.mean(ref.dot.dword(x << 925), n), late)
            self.assertNotEqual(early, late)
