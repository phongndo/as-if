"""Independent checks for prompt lookup, acceptance and the returned state."""

import struct
import unittest
from dataclasses import replace

from greedy import (
    STRIDE,
    VOCAB,
    Response,
    check_state,
    coverage,
    propose,
    schedule,
    state_size,
    words,
)
from greedy_inputs import ARMS


def state(n):
    header = words([0xAF143CD8, 0, 1, n])
    positions = b"".join(words([i, 1, 0]) for i in range(n))
    tensors = (struct.pack("<IQ", 1, 384) + bytes(n * 384)) * 60
    return header + positions + words([0, 30, 0, 0]) + tensors


def row(winner):
    result = bytearray(STRIDE)
    struct.pack_into("<f", result, 4 * winner, 1.0)
    if winner < VOCAB - 1:
        struct.pack_into("<f", result, 4 * (winner + 1), 1.0)
    return result


class GreedyChecks(unittest.TestCase):
    def test_lookup(self):
        self.assertEqual(propose((6, 7, 6, 7), "L", 5), (6, 7, 6, 7, 6))
        self.assertEqual(propose((6, 7, 6, 7), "A", 5), (6, 7))
        # Prefer a 4-token match even when the pair repeats later.
        h = (9, 8, 7, 6, 18, 7, 6, 19, 9, 8, 7, 6)
        self.assertEqual(propose(h, "A", 11), (18, 7, 6, 19, 9))
        self.assertEqual(propose(h, "I", 4), (18, 7, 6, 19))
        self.assertEqual(propose(h, "n", 5), (19, 9, 8, 7))
        # New guesses may be lookup keys but never new dictionary entries.
        self.assertEqual(
            propose((8, 9, 10, 11, 8, 9), "I", 9), (10, 11, 8, 9, 10, 11, 8, 9, 10)
        )
        self.assertEqual(propose((9, 8, 7, 6, 9, 8), "N", 48), ())
        self.assertEqual(propose((5, 6, 7, 5, 6, 2), "B", 5), ())

    def test_cuts(self):
        arm = ("U", "F", 4)
        self.assertEqual(
            schedule((8,), (7, 6, 9, 4), arm, 9, (6, 0, 4)),
            (((7, 6, 0, 4), 2), ((9,), 1), ((4,), 1)),
        )
        self.assertEqual(
            schedule((8,), (7, 6, 2), arm, 9, (6, 2, 8)), (((7, 6, 2, 8), 3),)
        )
        self.assertEqual(schedule((8,), (4,), arm, 9, (7, 6, 5)), (((4, 7, 6, 5), 1),))
        self.assertEqual(schedule((8,), (7, 6), arm, 2, (6, 7, 8)), (((7, 6), 2),))
        self.assertEqual(schedule((8,), (), arm, 0), ())
        for invalid in ((2, 5), (4, 2), (7,), (), (7, 5, 6), (VOCAB, 4)):
            with self.subTest(invalid=invalid), self.assertRaises(ValueError):
                schedule((8,), invalid, arm, 2, (6, 7, 8))

    def test_cache_structure(self):
        for n in (1, 127, 256):
            raw = state(n)
            check_state(raw, n)
            self.assertEqual(len(raw), state_size(n))
            for offset in [
                0,
                4,
                8,
                12,
                16,
                20,
                24,
                16 + n * 12,
                16 + n * 12 + 12,
                32 + n * 12,
                36 + n * 12,
                len(raw) - 384 * n - 1,
            ]:
                bad = bytearray(raw)
                bad[offset] ^= 1
                with self.subTest(offset=offset), self.assertRaises(ValueError):
                    check_state(bad, n)
            for bad in (raw[:-1], raw + b"\x00"):
                with self.assertRaises(ValueError):
                    check_state(bad, n)

    def test_trace(self):
        trace = (((3, 3, 3), 1), ((4,), 1))
        check = coverage(1, "U", trace)
        self.assertEqual(check, (5, sum(map(state_size, [1, 4, 2, 2, 3])), 5, 1))
        body = words([12, 3, 4]) + row(3) + row(4) + row(9) + state(3) + b"ok"
        r = Response(90, 60, 29, 0, check, trace, (12,), (3, 4), 1, bytes(body))
        args = ((2, (12,)), ARMS["repeat"], 3, True, ())
        r.check(*args, None)
        r.check(*args, r)
        for change in (
            {"stopped": 0},
            {"trace": trace[:-1]},
            {"checks": (0,) * 4},
            {"request_ns": 88},
            {"prefix": (13,)},
            {"generated": (3, 5)},
        ):
            with self.subTest(change=change), self.assertRaises(ValueError):
                replace(r, **change).check(*args, r)
        for offset in (12 + 4 * 3, 12 + STRIDE + 4 * 4, 12 + STRIDE * 3 + 100, -1):
            bad = bytearray(body)
            bad[offset] ^= 1
            with self.subTest(offset=offset), self.assertRaises(ValueError):
                replace(r, payload=bytes(bad)).check(*args, r)
