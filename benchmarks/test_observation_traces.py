"""A matching winner can hide a changed lane, probe, payment or message."""

import sys
import unittest
from pathlib import Path
from unittest.mock import patch

with patch.object(sys, "path", [str(Path(__file__).resolve().parents[1]), *sys.path]):
    from tests.observations import (
        counterexamples,
        trace_bf16,
        trace_lines,
        trace_queries,
        trace_softmax,
    )


class NextRecord(Exception):
    """The checker accepted the whole prefix and asked for another record."""


def prefix(lines):
    yield from lines
    raise NextRecord


class Observations(unittest.TestCase):
    def test_arithmetic_review(self):
        page = counterexamples.REVIEW.read_text()
        rows = counterexamples.check(page)
        self.assertEqual(len(rows), 16)
        (collision,) = (row for row in rows if "norm-cells.md" in row)
        # Neither input nor either target can be inferred from the common cast.
        for original in ("39b505b3", "3d13c842", "Both cast to", "and `3f800110`"):
            with self.subTest(original=original):
                self.assertIn(original, collision)
                damaged = collision.replace(original, "?")
                with self.assertRaisesRegex(ValueError, "norm-cells"):
                    counterexamples.check(page.replace(collision, damaged))

    def challenge(self, check, tag, row, *fields, before=(), stream=False):
        """Replay a Lean row, then alter each named field with the rest fixed."""

        def consume(values):
            line = " ".join(map(str, [tag, *values]))
            check(prefix([*before, line]) if stream else iter([line]))

        if stream:
            with self.assertRaises(NextRecord):
                consume(row)
        else:
            consume(row)
        for field in fields:
            changed = list(row)
            changed[field] ^= 1
            with (
                self.subTest(tag=tag, field=field),
                self.assertRaisesRegex(ValueError, f"{tag} got"),
            ):
                consume(changed)
        with self.assertRaisesRegex(ValueError, f"{tag} got"):
            consume(row[:-1])

    def test_partition_with_unchanged_decoder(self):
        before = ("partition 0 1 0 0 0 0 0 0", "partition 1 1 0 0 0 0 1 0")
        row = (8, 3, 2, 0, 170, 170, 255, 2, 2775, 2775, 6183, 6183)
        self.challenge(
            trace_lines.rows,
            "partition",
            row,
            *range(len(row)),
            before=before,
            stream=True,
        )
        self.assertEqual(
            trace_lines.test(16, 2, 4, 16384),
            (
                16,
                2,
                4,
                16384,
                43690,
                10922,
                32767,
                4,
                43690,
                10922,
                52428,
                52428,
                61680,
                61680,
                65280,
                65280,
            ),
        )

    def test_mask_with_unchanged_winner(self):
        unit = 0x3F800000
        first = "mask " + " ".join(map(str, [unit] * 4 + [0, 0] + [1] * 6))
        # The last weight is one step below the others. A spurious tie
        # changes the mask while leaving the first maximum at zero.
        row = [unit, unit, unit, unit - 1, 0, 0, 1, 1, 0, 1, 1, 0]
        self.challenge(
            trace_softmax.masks, "mask", row, 4, 5, 8, 11, before=(first,), stream=True
        )

    def test_tiled_probabilities(self):
        words = [0] * 48
        words[0] = words[24] = 1051372204
        words[36] = 1051372199
        header = [0x80000000, 0, 0xB5000000, 2, 0, 0x80000000, 1077936126, 0, 0, 0]
        self.challenge(
            trace_softmax.online,
            "online",
            header + words * 2,
            3,
            5,
            6,
            7,
            8,
            9,
            34,
            46,
            94,
            105,
            stream=True,
        )

    def test_all_preview_widths(self):
        answer = 2328
        row = [2208, 16372, 0, 0x7FC00000, 152600576, 0, 152600576, answer, answer, 0]
        row += [0, 0, answer] * 54
        self.challenge(
            lambda lines: trace_bf16.exchange(lines, 2208, 16372, 0),
            "preview",
            row,
            4,
            5,
            6,
            7,
            9,
            10,
            11,
            12,
            91,
            170,
            171,
        )

    def test_weighted_five_row_orders(self):
        # Row 4 is strong. Even its position in a low-mass order matters.
        row = [
            5, 17, 4662, 92120, 1918, 0, 1, 0, 196, 0, 5, 1, 2, 3, 4, 0,
            392, 0, 4, 2, 3, 4, 0, 588, 0, 3, 3, 4, 0, 1568, 0, 2, 4, 0,
            548, 56, 112, 168, 448,
        ]  # fmt: skip
        self.challenge(
            lambda lines: trace_queries.weighted(
                lines, (0,) * 5, (1, 0, 0, 0, 1), (1,) * 5, 17, (14, 1, 2, 3, 8)
            ),
            "weighted",
            row,
            2,
            3,
            4,
            10,
            14,
            23,
            27,
            34,
            38,
        )

    def test_zero_mass_does_not_hide_an_incorrect_trace(self):
        row = [3, 222, 75, 375, 75, 0, 3, 0, 1, 2, 0, 0, 2, 1, 2, 0, 0, 2, 2, 1, 100, 2, 8]  # fmt: skip
        self.challenge(
            lambda lines: trace_queries.weighted(
                lines, (-1,) * 3, (-1,) * 3, (1,) * 3, 222, (0, 1, 2), (2, 1, 4)
            ),
            "price-range",
            row,
            2,
            3,
            10,
            13,
            15,
            18,
            21,
            22,
        )
