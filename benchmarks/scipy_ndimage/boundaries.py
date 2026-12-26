"""Adversarial finite-input cases for the linked uniform filter.

Use an independent binary64 recurrence with symmetric padding. The
short-window reduction used for the timing fixtures is not a reference
when exponent differences can change the history of the rounded sum.
This module is imported only for the native, untimed preflight.
"""

from collections import Counter
from hashlib import sha256
from importlib import import_module
from math import prod

from record import require

from scipy_ndimage import visits
from scipy_ndimage.bindings import filters

np = import_module("numpy")
ndi = import_module("scipy.ndimage")
EXTREMES = np.array(
    [
        0x80000000,
        0,
        1,
        0x80000001,
        0x007FFFFF,
        0x807FFFFF,
        0x00800000,
        0x80800000,
        0x3F800000,
        0xBF800000,
        0x3F800001,
        0xBF800001,
        0x7F7FFFFF,
        0xFF7FFFFF,
        0x3E000000,
        0xBE000000,
    ],
    dtype=np.uint32,
)


def reference(a, size, axis, mode="reflect", origin=0, *, dtype=None, cval=0.0):
    # Preserve the binary64 sum's history. A fresh reduction at each pixel
    # can disagree for mixed exponents even when every source pixel is finite.
    if np.iscomplexobj(a):
        out = np.empty(a.shape, a.dtype)
        for src, dst in ((a.real, out.real), (a.imag, out.imag)):
            dst[:] = reference(src, size, axis, mode, origin)
        return out
    dtype = a.dtype if dtype is None else np.dtype(dtype)
    padding = {
        "reflect": "symmetric",
        "grid-mirror": "symmetric",
        "grid-wrap": "wrap",
        "wrap": "wrap",
        "nearest": "edge",
        "mirror": "reflect",
        "constant": "constant",
        "grid-constant": "constant",
    }[mode]
    params = {"constant_values": cval} if padding == "constant" else {}
    lead = size // 2 + origin
    x = np.moveaxis(a, axis, -1).astype(np.float64)
    pads = [(0, 0)] * (x.ndim - 1) + [(lead, size - lead - 1)]
    p = np.pad(x, pads, mode=padding, **params)
    # np.add.accumulate includes the explicit +0 start and rounded deltas.
    delta = np.concatenate(
        [np.zeros_like(p[..., :1]), p[..., :size], p[..., size:] - p[..., :-size]],
        axis=-1,
    )
    y = np.add.accumulate(delta, axis=-1)[..., size:] / size
    if dtype == np.bool_:
        y = y.astype(np.uint8)
    return np.moveaxis(y.astype(dtype), -1, axis)


def plan(shape, axis, size, *, allow=True, inplace=False, mode="reflect", origin=0):
    # Derive each native call from blocking, independently of visits.predict.
    axis %= len(shape)
    length, total = shape[axis], prod(shape) // shape[axis]
    raw = 32000 // (length + size - 1)
    group = (
        allow
        and len(shape) in (2, 3)
        and size in (3, 5, 7)
        and mode in ("reflect", "grid-mirror")
        and origin == 0
        and length >= size
        and raw > 0
    )
    limit = min(total, raw + (-raw % 16) if group else max(1, raw))
    rows = []
    pos = 0
    while pos < total:
        count = min(limit, total - pos)
        rows.append(
            visits.Visit(
                axis,
                length,
                size,
                total,
                limit,
                pos,
                count,
                int(group),
                count // 16 * 16 if group else 0,
                int(inplace),
            )
        )
        pos += count
    return tuple(rows)


class Suite:
    def __init__(self, arms):
        self.arms = arms
        self.rng = np.random.default_rng(419)
        self.total = Counter()
        self.tests = Counter()
        self.output = sha256()

    def compare(self, category, tag, expected, rows, call):
        raw = expected.tobytes()
        for arm, binding in self.arms.items():
            binding.select()
            trace = visits.Trace(binding.lib, rows) if binding.checked else None
            if trace:
                trace.reset()
            try:
                result = call()
                binding.check()
                if trace:
                    self.total.update(trace.finish(1)._asdict())
                require(
                    result.dtype == expected.dtype and result.shape == expected.shape,
                    f"expected {expected.dtype} {expected.shape}, got {result.dtype} {result.shape}",
                )
                actual = result.tobytes()
                if actual != raw:
                    i = next(
                        i
                        for i, (a, b) in enumerate(zip(actual, raw, strict=True))
                        if a != b
                    )
                    raise ValueError(f"byte {i} expected {raw[i]} observed {actual[i]}")
            except Exception as error:
                raise ValueError(f"{category} {tag} {arm}: {error}") from error
        self.output.update(raw)
        self.total["elements"] += expected.size
        self.total["bytes"] += len(raw)
        self.total["grouped" if any(v.grouped for v in rows) else "scalar"] += 1
        self.tests[category] += 1

    def finite(self, shape):
        b = self.rng.integers(2**32, size=shape, dtype=np.uint32)
        b[b & 0x7F800000 == 0x7F800000] ^= np.uint32(0x00800000)
        k = min(b.size, len(EXTREMES))
        b.ravel()[:k] = self.rng.permutation(EXTREMES)[:k]
        x = b.view(np.float32)
        require(np.isfinite(x).all(), "nonfinite input")
        return x

    def apply_line(
        self,
        category,
        x,
        axis,
        size,
        mode="reflect",
        origin=0,
        route="fresh",
        *,
        allow=True,
        dtype=None,
    ):
        source = x.tobytes()
        typ = x.dtype if dtype is None else np.dtype(dtype)
        inplace = route in ("same", "identical-view")
        allowed = allow and route not in (
            "external",
            "steps",
            "reverse",
            "column-major",
        )
        rows = plan(
            x.shape,
            axis,
            size,
            allow=allowed,
            inplace=inplace,
            mode=mode,
            origin=origin,
        )
        if np.iscomplexobj(x):
            rows *= 2
        expected = reference(x, size, axis, mode, origin, dtype=typ)

        def call():
            src = x.copy() if inplace else x
            target, pad = None, None
            if route == "same":
                target = src
            elif route == "identical-view":
                target = src.view()
            elif route == "owned":
                target = np.empty(x.shape, typ)
            elif route == "external":
                pad = np.full(x.size + 4, 7, typ)
                target = pad[2:-2].reshape(x.shape)
            elif route == "steps":
                pad = np.full(2 * x.size, 7, typ)
                target = pad[::2].reshape(x.shape)
            elif route == "reverse":
                target = np.empty(x.shape, typ)[::-1]
            elif route == "column-major":
                target = np.empty(x.shape, typ, order="F")
            elif route == "unaligned":
                pad = np.full(expected.nbytes + 2, 97, np.uint8)
                target = np.ndarray(x.shape, typ, buffer=pad, offset=1)
            elif route != "fresh":
                raise ValueError(route)
            if target is not None and not inplace:
                # Differ at every byte, so omitting an output cannot pass.
                poison = (~np.frombuffer(expected.tobytes(), np.uint8)).view(typ)
                target[:] = poison.reshape(x.shape)
            out = ndi.uniform_filter1d(
                src, size, axis, output=target, mode=mode, origin=origin
            )
            require(target is None or out is target, "output identity")
            require(x.tobytes() == source, "input changed")
            if pad is None:
                require(
                    route not in ("external", "steps", "unaligned"), "missing sentinels"
                )
                return out
            if route == "external":
                require((pad[:2] == 7).all() and (pad[-2:] == 7).all(), "out of bounds")
            if route == "steps":
                require((pad[1::2] == 7).all(), "gaps changed")
            if route == "unaligned":
                require(pad[0] == 97 and pad[-1] == 97, "sentinel changed")
            return out

        self.compare(
            category,
            (x.shape, x.strides, axis, size, mode, origin, route, typ),
            expected,
            rows,
            call,
        )

    def boundaries(self):
        for s in (3, 5, 7):
            for length in (1, s - 1, s, s + 1, 15, 16, 17, 31, 32, 33):
                for n in (1, 2, 7, 14, 15, 16, 17, 18, 30, 31, 32, 33, 47, 48, 49):
                    for axis in (0, 1):
                        shape = (length, n) if axis == 0 else (n, length)
                        route = ("fresh", "owned", "same")[(n + axis + s) % 3]
                        self.apply_line(
                            "lanes", self.finite(shape), axis, s, route=route
                        )
            # Vary the axis length around changes in the stock capacity. One
            # pixel can move a whole block to another path or alter its size.
            for k in (1, 2, 14, 15, 16, 17, 30, 31, 32, 33, 47, 48, 49, 63, 64, 65):
                for off in (-1, 0, 1):
                    length = 32000 // k + 1 - s + off
                    n = 16 * ((k + 15) // 16) + 1
                    for axis, shape in enumerate(((length, n), (n, length))):
                        self.apply_line(
                            "capacity",
                            self.finite(shape),
                            axis,
                            s,
                            route="same" if off == 0 else "fresh",
                        )
            # Include tiles crossing slices and visits starting mid-slice.
            for inner in (
                1,
                2,
                3,
                4,
                5,
                7,
                8,
                9,
                13,
                14,
                15,
                16,
                17,
                18,
                19,
                31,
                32,
                33,
            ):
                for outer, length in ((1, s), (3, 17), (16, 31), (17, 32), (41, 100)):
                    self.apply_line(
                        "slice",
                        self.finite((outer, length, inner)),
                        1,
                        s,
                        route="same" if outer in (3, 41) else "owned",
                    )
            for shape in ((16, 17, 1), (1, 31, 17), (33, 2, 3), (17, 1, 33)):
                for axis in (0, -1):
                    self.apply_line("axis", self.finite(shape), axis, s)
            for rank in ((100,), (17, 3, 16, 9)):
                self.apply_line("rank", self.finite(rank), -1, s)

        # Cancellation near the edge of binary32, across both full groups and tails.
        for sign in (1, -1):
            words = np.array([0x65300000, 0x65D80000, *([0x7F7FFFFF] * 3)], np.uint32)
            edge = np.tile(words.view(np.float32) * sign, (17, 1))
            for axis, x in enumerate((edge.T.copy(), edge)):
                self.apply_line("excess", x, axis, 5)
            for word in (0, 1, 2, 3, 0x007FFFFF, 0x00800000, 0x7F7FFFFF):
                x = np.full((33, 13), word | (0x80000000 if sign < 0 else 0), np.uint32)
                x[::2, 1::2] ^= np.uint32(0x80000000)
                self.apply_line("extreme", x.view(np.float32), 1, 7)

    def layouts(self):
        x = self.finite((33, 37))
        for axis in (0, 1):
            for route in (
                "identical-view",
                "external",
                "steps",
                "reverse",
                "column-major",
                "unaligned",
            ):
                # NumPy supplies an aligned, native-endian WRITEBACKIFCOPY array.
                self.apply_line("dst", x, axis, 5, route=route)
            self.apply_line("swapped-out", x, axis, 5, route="owned", dtype=">f4")
            for view in (
                x[::-1],
                x[:, ::-1],
                x[::2],
                x[:, ::2],
                x.T,
                np.broadcast_to(x[0], x.shape),
            ):
                self.apply_line("src", view, axis, 7, allow=False)
            self.apply_line(
                "swapped-in", x.astype(">f4"), axis, 5, route="owned", dtype=np.float32
            )
            offset = np.ndarray(
                x.shape, np.float32, buffer=bytearray(x.nbytes + 1), offset=1
            )
            offset[:] = x
            self.apply_line("src-copy", offset, axis, 7)
            y = x.view()
            y.flags.writeable = False
            self.apply_line("readonly", y, axis, 3)
        for view, axis in ((x[None, :, :], 1), (x[:, None, :], 2), (x[:, :, None], 0)):
            require(
                view.flags.c_contiguous and 0 in view.strides,
                "expected relaxed strides",
            )
            self.apply_line("singleton", view, axis, 5)
        for axis in (0, 1):
            for mode in (
                "reflect",
                "grid-mirror",
                "mirror",
                "nearest",
                "wrap",
                "grid-wrap",
                "constant",
                "grid-constant",
            ):
                for size in (1, 2, 3, 4, 5, 6, 7, 8, 9):
                    for origin in sorted({-(size // 2), 0, size - 1 - size // 2}):
                        self.apply_line("parameters", x, axis, size, mode, origin)
        for dtype in (np.uint8, np.int16, np.float64, np.complex64, np.bool_):
            upper = 2 if dtype is np.bool_ else 120
            y = self.rng.integers(upper, size=x.shape).astype(dtype)
            if dtype is np.complex64:
                y.imag[:] = y.real[::-1] - 23
            for axis in (0, 1):
                self.apply_line("dtype", y, axis, 3, allow=False)
        self.apply_line("dtype", x, 1, 3, allow=False, route="owned", dtype=np.float64)
        self.apply_line(
            "dtype",
            x.astype(np.float64),
            1,
            3,
            allow=False,
            route="owned",
            dtype=np.float32,
        )

    def overlap(self):
        for shape, axis in (
            ((16, 2000), 1),
            ((2000, 16), 0),
            ((401, 100), 1),
            ((100, 401), 0),
        ):
            count = prod(shape)
            for distance in (1, 4, shape[-1], count - 1, count):
                for sign in (-1, 1):
                    self.partial(shape, axis, distance, sign)

    def partial(self, shape, axis, distance, sign):
        count = prod(shape)
        visits_expected = plan(shape, axis, 5, allow=False)
        backing = self.finite((count + distance + 6,))

        def views(base):
            x = base[3 : 3 + count].reshape(shape)
            y = base[3 + distance : 3 + distance + count].reshape(shape)
            return (x, y) if sign > 0 else (y, x)

        # Simulate the original non-overlap-aware source one stock
        # block at a time. Compare padding and untouched source too.
        expected = backing.copy()
        x, y = views(expected)
        for v in visits_expected:
            span = slice(v.position, v.position + v.lines)
            src = np.moveaxis(x, axis, -1)[span]
            dst = np.moveaxis(y, axis, -1)[span]
            dst[:] = reference(src, 5, 1)

        def call():
            base = backing.copy()
            a, b = views(base)
            require(
                ndi.uniform_filter1d(a, 5, axis, output=b) is b,
                "alias output",
            )
            return base

        self.compare(
            "overlap",
            (shape, axis, distance * sign),
            expected,
            visits_expected,
            call,
        )


def check(links, names, seed):
    previous = filters()._nd_image
    try:
        suite = Suite({name: links[f"{name}-s{seed}"] for name in names})
        suite.boundaries()
        suite.layouts()
        suite.overlap()
        return {
            "totals": dict(suite.total),
            "cases": dict(suite.tests),
            "output_sha256": suite.output.hexdigest(),
            "arms": names,
            "seed": seed,
        }
    finally:
        filters()._nd_image = previous
