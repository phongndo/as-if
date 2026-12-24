"""The replay of the rejected rounds must see an arm that was slower there."""

import random
import unittest
from itertools import pairwise

import llama_batch_rejected as replay
from llama_batch_time import NEW

GROUP, BASE, _ = replay.STUDY
BLOCKS = ["0.0", "0.1", "0.2", "0.3", "0.4"]
# Seconds, about those of the 1.5B model
USUAL = {
    (arm, cell): t
    for arm, times in ((BASE, (0.06, 0.56, 0.62, 2.5)), (NEW, (0.03, 0.31, 0.61, 1.4)))
    for cell, t in zip(("p40", "p512", "decode", "p2048"), times, strict=True)
}


def windows(slower, seed, end=None):
    """What a session writes: a window closes with the first request after half a second."""
    rng, found, length = random.Random(seed), [], 0.4
    for arm, cell in replay.requests(GROUP, BASE, BLOCKS):
        length += USUAL[arm, cell] * slower.get(arm, 1) * rng.uniform(0.99, 1.01)
        if length >= 0.5:
            found.append(length)
            length = 0.0
    return found[:end]


def seen(slower, end=None):
    asked = replay.requests(GROUP, BASE, BLOCKS)
    return [
        replay.relative(windows(slower, seed, end), asked, USUAL, BASE)
        for seed in range(20)
    ]


class Rejected(unittest.TestCase):
    def test_equal_speed_gives_one(self):
        for ratio in seen({}):
            self.assertAlmostEqual(ratio, 1, delta=0.01)

    def test_a_slower_arm_is_seen(self):
        for arm, want in ((NEW, 1 / 1.05), (BASE, 1.05)):
            for ratio in seen({arm: 1.05}):
                self.assertAlmostEqual(ratio, want, delta=0.012)

    def test_a_short_try_gives_nothing(self):
        self.assertEqual(set(seen({}, end=3)), {None})

    def test_windows_follow_each_other(self):
        asked = replay.requests(GROUP, BASE, BLOCKS)
        cuts = replay.lay(windows({}, 1), asked, USUAL)
        self.assertTrue(all(b == c for (_, b), (c, _) in pairwise(cuts)))
        self.assertEqual(cuts[-1][1], len(asked))


if __name__ == "__main__":
    unittest.main()
