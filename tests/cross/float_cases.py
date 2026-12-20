"""Word triples for independent arithmetic checks, including cancellation."""

import itertools
import random

import binary32 as ref


def triples():
    edge = [
        0,
        1,
        2,
        0x7FFFFF,
        0x800000,
        0x800001,
        0x20000001,
        0x2B000001,
        0x3EAAAAAB,
        0x3EFFFFFF,
        0x3F000000,
        0x3F7FFFFF,
        ref.ONE,
        ref.ONE + 1,
        0x40000000,
        0x7F7FFFFF,
        ref.INF,
        ref.INF + 1,
        ref.QNAN + 1,
    ]
    both = edge + [x | ref.SIGN for x in edge]
    # Include cancellation of rounded products and nonfinite triples.
    for a, b in itertools.product(both, repeat=2):
        p = ref.mul(a, b)
        for c in (0, ref.SIGN, ref.ONE, p ^ ref.SIGN, ref.INF, ref.QNAN):
            yield a, b, c
    rng = random.Random(0x35AB)
    for i in range(32768):
        a, b, c = (rng.getrandbits(32) for _ in range(3))
        if i % 2:
            c = ref.mul(a, b) ^ ref.SIGN
        yield a, b, c
    for _ in range(16384):
        a, b, c = (rng.randrange(0x3F000000, 0x40000000) for _ in range(3))
        yield a, b, c | ref.SIGN
