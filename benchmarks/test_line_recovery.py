"""A complete small table and targeted failures of two row decoders."""

import unittest

import line_recovery as recovery


class RecoveryTests(unittest.TestCase):
    def test_one_plane(self):
        # Input labels 0,1,0,1. Row zero occupies the low bit.
        words = (10, 8, 14, 8, 2, 0, 14, 0)
        self.assertEqual(recovery.review(4, [words]), (5, 1, 2))
        self.assertEqual(recovery.review(4, []), (1, 3, 3))
        with self.assertRaisesRegex(ValueError, "incorrect pulse recovery"):
            recovery.review(4, [(2, *words[1:])])
        with self.assertRaisesRegex(ValueError, "partial table"):
            recovery.review(4, [words[:-1]])

    def test_two_compatible_plans(self):
        # The first cut is forced, the second is hidden and the last
        # row is fresh. A single parity of the last two positions settles it.
        self.assertEqual(recovery.partial([0, 0, 0, 1], 2), (1, 2))
        self.assertEqual(recovery.windows(4, 2), (6,))
        self.assertEqual(recovery.recover(1, 2, [6], [0]), 1)
        self.assertEqual(recovery.recover(1, 2, [6], [1]), 3)

    def test_high_digit_first_needs_more_information(self):
        low = (10, 8, 14, 8, 2, 0, 14, 0)
        high = (12, 12, 8, 8, 12, 12, 0, 0)
        self.assertEqual(recovery.continuations([low, high]), ([0, 2, 8], 7))
        # Both orders identify all eight profiles in two images. Only one
        # reaches the optimum after a single image.
        self.assertEqual(len(set(zip(high, low, strict=True))), 8)
        with self.assertRaisesRegex(ValueError, "wrong continuation"):
            recovery.continuations([high, low])
        with self.assertRaisesRegex(ValueError, "missing combination"):
            recovery.ambiguity([1, 2], 4)

    def test_invalid_replies(self):
        with self.assertRaisesRegex(ValueError, "first row"):
            recovery.partial([1, 1], 2)
        with self.assertRaisesRegex(ValueError, "inconsistent"):
            recovery.partial([0, 0, 1], 2)
        with self.assertRaisesRegex(ValueError, "two hidden"):
            recovery.recover(0, 6, [6], [0])
        with self.assertRaisesRegex(ValueError, "uncovered"):
            recovery.recover(0, 1, [6], [0])
        with self.assertRaisesRegex(ValueError, "parity conflict"):
            recovery.recover(0, 0, [6], [1])
