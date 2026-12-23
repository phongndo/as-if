"""Cells for two_builds.py: NumPy's accumulate with and without accumulate.patch. The names
that begin with "kept" stay on the old path."""

import numpy as np

SHAPES = (10, 100), (100, 32), (1000, 32), (1000, 100), (1000, 1000), (1500, 2000)


def call(function, x, axis=0):
    out = np.empty_like(x)
    return lambda: function(x, axis=axis, out=out)


def cells(seed):
    r = np.random.default_rng(seed)
    found = {
        f"cumsum-{n}x{k}": call(np.cumsum, r.standard_normal((n, k))) for n, k in SHAPES
    }
    x = r.standard_normal((1000, 1000))
    image = r.random((512, 512))
    return {
        **found,
        "cumsum-f4-1000x1000": call(np.cumsum, x.astype("f4")),
        "cumsum-i8-1000x1000": call(np.cumsum, r.integers(0, 99, x.shape)),
        "cumprod-1000x1000": call(np.cumprod, 1 + x / 1000),
        "cummax-1000x1000": call(np.maximum.accumulate, x),
        "nancumsum-1000x1000": lambda: np.nancumsum(x, axis=0),
        "integral-512": lambda: image.cumsum(0).cumsum(1),
        "kept-1000x3": call(np.cumsum, r.standard_normal((1000, 3))),
        "kept-100000x3": call(np.cumsum, r.standard_normal((100000, 3))),
        "kept-1000x31": call(np.cumsum, r.standard_normal((1000, 31))),
        "kept-last-1000x1000": call(np.cumsum, x, axis=1),
        "kept-one-100000": call(np.cumsum, r.standard_normal(100000)),
    }
