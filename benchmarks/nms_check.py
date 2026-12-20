"""Check registered NMS kernels and fallbacks against the unmodified CPU operator."""

import itertools
import math
import random
import struct
from collections import Counter
from dataclasses import replace
from pathlib import Path

from nms import (
    IMAGES,
    LAYOUTS,
    ORIGINAL,
    STOCK,
    VARIANTS,
    Batch,
    Request,
    captured,
    load,
    operator,
)


def f(x):
    return struct.unpack("<f", struct.pack("<I", x))[0]


def d(x):
    return struct.unpack("<d", struct.pack("<Q", x))[0]


def rn(x):
    try:
        return struct.unpack("<f", struct.pack("<f", x))[0]
    except OverflowError:
        return math.copysign(math.inf, x)


def request(boxes, t, scores=None, width=4):
    if scores is None:
        scores = list(range(len(boxes), 0, -1))
    kind = "f" if width == 4 else "d"
    return Request(
        b"".join(struct.pack("<4" + kind, *b) for b in boxes),
        struct.pack(f"<{len(scores)}{kind}", *scores),
        t,
        width,
    )


def indices(*ids):
    return struct.pack(f"<{1 + len(ids)}q", len(ids), *ids)


def controls():
    unit = (0, 0, 1, 1)
    yield request([], 0.7), indices()
    yield request([unit], 0.5), indices(0)
    yield request([(x, 0, x + 3, 1) for x in range(3)], 0.3), indices(0, 2)
    yield request([(x, 0, x + 3, 1) for x in range(3)], 0.5), indices(0, 1, 2)
    yield request([unit, (2, 0, 3, 1)], -0.5), indices(0)
    yield request([(0, 0, f(0x7F7FFFFF), 1)] * 2, 0.5), indices(0, 1)
    yield request([unit, unit, (2, 0, 3, 1)], 0.7, [1, 1, 2]), indices(2, 0)
    for w in (4, 8):
        for t in (0.3, rn(0.3)):
            expected = indices(0) if w == 4 and t == 0.3 else indices(0, 1)
            yield request([(0, 0, 10, 1), (0, 0, 3, 1)], t, width=w), expected
    # The first three follow the checked common-corner counterexamples.
    for a, b, h, t, hit in [
        (0x3F800003, 0x3F800003, 0x3FFFFFFF, 0.5, True),
        (0x3FC00026, 0x3FC00025, 0x3FB6DB6D, 0.7, True),
        (0x3F800001, 0x3F800001, 0x3FB6DB6E, 0.7, False),
        (0x3F800001, 0x3F800001, 0x40800000, 0.25, False),
        (0x3F400002, 0x3F400002, 0x3FAAAAAA, 0.75, False),
    ]:
        boxes = [(0, 0, f(a), 1), (0, 0, f(b), f(h))]
        yield request(boxes, t), indices(0) if hit else indices(0, 1)
    for t in [
        -math.inf,
        -0.0,
        0.0,
        1.0,
        2.0,
        math.inf,
        math.nan,
        2**-127,
        2**-126,
        2**-103,
        2**-102,
        2**24,
        2**25,
        2**128,
        math.nextafter(0.5, 0),
        math.nextafter(0.5, 1),
        0.5 + 2**-24,
    ]:
        yield request([unit, unit], t), indices(0) if 1 > t else indices(0, 1)
    for t in [0.5, 0.7, 0.3]:
        for w in (
            0.0,
            -0.0,
            f(1),
            f(0xCFFFFFF),
            f(0xD000000),
            f(0xD000001),
            math.inf,
            -math.inf,
            math.nan,
        ):
            yield request([unit, (0, 0, w, 1)], t), None
        yield request([unit, (1, 1, 0, 0), (0, 1, 1, 0)], t), None
        yield request([unit, (1, 1, 0, 0)], t), None
        yield (
            request(
                [unit] * 17, t, [0, -0.0, math.nan, -math.inf, math.inf] * 3 + [0, 0]
            ),
            None,
        )
    # Score ties and NaNs, exceptional coordinates (including signaling
    # NaNs), tail masks, and threshold/setup boundaries on both sides.
    rand = random.Random(257)
    for n in [*range(1, 67), 79, 80, 81, 127, 128, 129, 255, 256, 257, 511]:
        boxes = [(j % 13, j % 17, j % 13 + 5, j % 17 + 7) for j in range(n)]
        scores = [rand.randrange(4) for _ in boxes]
        for t in (0.5, 0.7):
            yield request(boxes, t, scores), None
        x = bytearray(request(boxes, 0.5).boxes)
        for i in range(0, n, 5):
            struct.pack_into(
                "<I",
                x,
                16 * i + 4 * rand.randrange(4),
                rand.choice((0x7F800001, 0xFFC00001, 0x80000000, 1, 0x7F800000)),
            )
        yield Request(bytes(x), rand.randbytes(n * 4), d(rand.getrandbits(64))), None
        yield Request(bytes(x), rand.randbytes(n * 4), 0.7), None
    for field in range(24, 153):
        c = (field << 23) | rand.randrange(1 << 23)
        (u,) = struct.unpack("<Q", struct.pack("<d", f(c)))
        t = d(u + rand.randrange(1 << 29))
        bound = (152 - field) << 23
        for w in [bound, max(0, bound - 1)]:
            yield request([(0, 0, f(w), 1), unit], t), None
    for n in (15, 16, 17, 32, 33, 1023, 1024, 1025):
        scores = [math.inf, *([0.0, -0.0] * n)[: n - 2], -math.inf]
        yield request([unit] * n, 0.7, scores), indices(0)
        scores[-1] = math.inf
        yield request([unit] * n, 0.7, scores), indices(0)
        scores[-1] = math.nan
        yield request([unit] * n, 0.7, scores), indices(n - 1)
        yield request([unit] * n, 0.7, [*range(n, 1, -1), n + 1]), indices(n - 1)


def threshold_rule(r, name):
    if not len(r) or r.width != 4:
        return 0
    if name.endswith("_stock"):
        return 1
    t = r.threshold
    if not 2**-126 <= t < 2**128:
        return 0
    if name.endswith("_floor"):
        return 2
    if not 2**-102 <= t < 2**25:
        return 0
    if not 0.5 <= t < 0.5 + 2**-24:
        return 5
    return 3 if name.endswith("_twice") else 4


def expected_rule(r, name):
    rule = threshold_rule(r, name)
    if rule < 3:
        return rule
    limit = 0 if rule != 5 else 2.0 ** (25 - math.frexp(r.threshold)[1] - 126)
    for x, y, z, w in struct.iter_unpack("<4f", r.boxes):
        area = rn(rn(z - x) * rn(w - y))
        if not (math.isfinite(area) and math.copysign(1.0, area) > 0 and area >= limit):
            return 0
    return rule


def expected_order(r, name):
    if not threshold_rule(r, name) or name.startswith("scalar_"):
        return 0
    if name.startswith("sorted_") and len(r) <= 1024 and (not r.strided or len(r) == 1):
        s = struct.unpack(f"<{len(r)}f", r.scores)
        if all(a >= b for a, b in itertools.pairwise(s)):
            return 2
    return 1


def verify(lib, layout, r, expected, counts, orders):
    with Batch(lib, [r]) as batch:
        want = batch.check(STOCK, expected)
        for name in VARIANTS:
            batch.check(operator(layout, name), want)
            if layout == "trace":
                path = lib.nms_path()
                pred = expected_rule(r, name)
                if path != pred:
                    raise ValueError(
                        f"{name}, n={len(r)}, t={r.threshold}: rule {path} != {pred}"
                    )
                counts[path] += 1
                order = lib.nms_order()
                if order != expected_order(r, name):
                    raise ValueError(f"{name}, n={len(r)}: unexpected order {order}")
                orders[order] += 1
        batch.check(STOCK, want)
        return want


def main():
    original = load(ORIGINAL)  # hold the registration throughout this process
    cases = list(controls())
    for layout in ("trace", *LAYOUTS):
        lib = load(Path(f"build/nms-{layout}.so"))
        counts, orders = Counter(), Counter()
        for stride in (False, True):
            for i, (r, want) in enumerate(cases):
                try:
                    verify(
                        lib, layout, replace(r, strided=stride), want, counts, orders
                    )
                except ValueError as exc:
                    raise ValueError(f"{layout} stride={stride} case {i}") from exc
            for image in IMAGES.values():
                calls, expected = captured(image, stride)
                actual = b"".join(
                    verify(lib, layout, r, None, counts, orders) for r in calls
                )
                if actual != expected:
                    raise ValueError(f"{layout} {image}: captured indices")
        if layout == "trace":
            if set(counts) != set(range(6)) or set(orders) != set(range(3)):
                raise ValueError("missing path")
            probe = request([(0, 0, 10, 1), (0, 0, 3, 1)], 0.3)
            with Batch(lib, [probe]) as batch:
                for mode in range(1, 16):
                    for v in VARIANTS:
                        if (
                            not lib.nms_control(
                                operator(layout, v).encode(), batch.args[0], mode
                            )
                            or lib.nms_path() != 0
                            or lib.nms_order() != 0
                        ):
                            raise ValueError(f"{v}: MXCSR fallback, mode={mode}")
            print(
                f"nms: trace counts {dict(sorted(counts.items()))}, 15 MXCSR fallback controls"
            )
            print(f"nms: trace order counts {dict(sorted(orders.items()))}")
        print(
            f"nms: {layout}, {len(cases)} controls + 18 captured calls, {len(VARIANTS)} variants,"
            " contiguous and strided"
        )
    del original


if __name__ == "__main__":
    main()
