"""Live controls for the linked uniform filter. No measured data here."""

import mmap
from importlib import import_module
from tempfile import TemporaryFile

from record import require

from scipy_ndimage import plan
from scipy_ndimage.bindings import entries, filters
from scipy_ndimage.scenes import Scene
from scipy_ndimage.visits import Trace, predict


def reject(check, text):
    try:
        check()
    except ValueError as error:
        if text in str(error):
            return
        raise
    raise ValueError(f"control escaped, expected {text}")


def alias(np, fn, separate):
    """Two mappings of one file can alias even when their addresses do not."""
    n = 17 * 2000 * 4
    with TemporaryFile() as backing:
        backing.truncate(n)
        with (
            mmap.mmap(backing.fileno(), n) as a,
            mmap.mmap(backing.fileno(), n) as b,
        ):
            x = np.ndarray((16, 2000), np.float32, a)
            y = np.ndarray(x.shape, x.dtype, b if separate else a, offset=x.strides[0])
            x[:] = np.arange(16)[:, None]
            require(
                np.shares_memory(x, y) != separate and np.array_equal(x[1:], y[:-1]),
                "overlap setup",
            )
            out = fn(x, 5, axis=1, mode="reflect", output=y)
            # Stock capacity is 15. Its first visit overwrites the last
            # input row with row 14, read again at the second visit.
            want = np.minimum(np.arange(16), 14)[:, None]
            require(out is y, "lost output identity for mapped storage")
            if separate and (out == np.arange(16)[:, None]).all():
                raise ValueError("changed overlap iteration order")
            require((out == want).all(), "wrong mapped output")
            del out, x, y


def check(binding, other):
    np = import_module("numpy")
    fn = import_module("scipy.ndimage").uniform_filter1d
    wheel = import_module("scipy.ndimage._nd_image")
    old = filters()._nd_image
    require(
        binding.checked and other.checked and binding is not other,
        "checked control pair",
    )
    passed = []
    try:
        reject(
            lambda: entries(binding.path, binding.lib, other.module, binding.symbols),
            "foreign Python method",
        )
        passed.append("foreign-binding")
        scene = Scene((15, 100), (1,), 5, 1, "line")
        x = np.arange(scene.units, dtype=np.float32).reshape(scene.shape)
        visits = predict(scene)
        [one] = visits
        binding.select()
        wrong = Trace(binding.lib, (one._replace(position=1),))
        wrong.reset()
        fn(x, 5)
        reject(lambda: wrong.finish(1), "native visit mismatch")
        passed.append("wrong-position")

        trace = Trace(binding.lib, visits)
        trace.reset()
        other.select()
        fn(x, 5)
        reject(lambda: trace.finish(1), "native visit mismatch")
        passed.append("skipped-trace")

        def compare(image, *, scalar=False):
            filters()._nd_image = wheel
            want = fn(image, 5)
            binding.select()
            trace = Trace(
                binding.lib,
                predict(Scene(image.shape, (1,), 5, 1, "line"), scalar=scalar),
            )
            trace.reset()
            got = fn(image, 5)
            binding.check()
            trace.finish(1)
            require(got.tobytes() == want.tobytes(), "wrong filter control output")
            return got

        compare(x)
        passed.append("short-group")
        compare(
            np.asfortranarray(np.arange(17 * 100, dtype=np.float32).reshape(17, 100)),
            scalar=True,
        )
        passed.append("fortran")
        for separate in (False, True):
            filters()._nd_image = wheel
            alias(np, fn, separate)
            binding.select()
            trace = Trace(
                binding.lib, predict(Scene((16, 2000), (1,), 5, 1, "line"), scalar=True)
            )
            trace.reset()
            alias(np, fn, separate)
            trace.finish(1)
            passed.append("double-mapping" if separate else "overlap")

        maximum = 0x7F7FFFFF
        row = np.array(
            [0x65300000, 0x65D80000, maximum, maximum, maximum], dtype=np.uint32
        )
        for sign in (0, 0x80000000):
            pixels = np.tile((row ^ sign).view(np.float32), (17, 1))
            out = compare(pixels)
            require(
                (out.view(np.uint32)[:, -1] == (maximum ^ sign)).all(),
                "overflow midpoint",
            )
            passed.append("negative-overflow" if sign else "positive-overflow")
    finally:
        filters()._nd_image = old
    require(tuple(passed) == plan.CONTROLS, "control inventory")
    return passed


def exercise(links):
    ready = {k: v for k, v in links.items() if v.checked}
    return {
        k: check(b, next(v for v in ready.values() if v is not b))
        for k, b in ready.items()
    }
