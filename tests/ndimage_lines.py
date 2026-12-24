"""Compare scipy.ndimage, built with benchmarks/scipy_ndimage/lines.patch, with the wheel, byte by byte.

Run with build/ndimage/venv/bin/python after benchmarks/scipy_ndimage/build.sh. Without a mode it
compares every build with its baseline: random calls, every small line with every
boundary, and outputs that overlap the input. --defects plants an error at a time in the
C code, and each must be found. --own runs SciPy's own tests of ndimage on the patched module.

Where two different NaNs meet, the compiler decides which one is kept, and the unpatched
source built here already keeps others than the wheel. Such results are counted and do not fail
the test. All other bits must be equal.
"""

import argparse
import importlib.machinery
import importlib.util
import itertools
import os
import shutil
import subprocess
import sys
import tempfile
import warnings
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

os.environ["OPENBLAS_NUM_THREADS"] = "1"

import numpy as np
from scipy import ndimage
from scipy.ndimage import _filters, _interpolation, _nd_image

ROOT = Path(__file__).resolve().parents[1]
BUILD = ROOT / "build/ndimage"
TYPES = "?BHILQbhilqfd"
MODES = "reflect", "constant", "nearest", "mirror", "wrap"
SPLINE_MODES = (*MODES, "grid-constant", "grid-mirror", "grid-wrap")
SIZES = (1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 18, 23, 31, 32, 33, 40, 47, 48, 49, 64, 65)
LONG = (2047, 2048, 2049, 4100)
GUARD = 32
GROUPS = "scipy.ndimage._nd_image"

# name, check that finds it, file, old text, new text
FILTERS, SUPPORT = "ni_filters.c", "ni_support.c"
SPLINES, INTERPOLATION = "ni_splines.c", "ni_interpolation.c"
DEFECTS = (
    ("order", "random", FILTERS, "for (jj = _first; jj < _count; jj++) {  ", "for (jj = _count - 1; jj >= _first; jj--) {"),
    ("single", "random", FILTERS, "double sum[GROUP_RESULTS];", "float sum[GROUP_RESULTS];"),
    ("middle", "random", FILTERS, "first = symmetric ? 0 : size2;", "first = 0;"),
    ("sign", "random", FILTERS, "iline[step + kk] - iline[kk - step]", "iline[kk - step] - iline[step + kk]"),
    ("rest", "random", FILTERS, "for(; ii < lines; ii++) {", "for(; ii + 1 < lines; ii++) {"),
    ("window", "random", FILTERS, "iline + filter_size * NI_LINE_GROUP;", "iline + (filter_size - 1) * NI_LINE_GROUP;"),
    ("quotient", "random", FILTERS, "            oline[kk] = tmp[kk] / filter_size;", "            oline[kk] = tmp[kk] * (1.0 / filter_size);"),
    ("reflect", "edges", SUPPORT, "- (mode == NI_EXTEND_REFLECT);", "- (mode == NI_EXTEND_MIRROR);"),
    ("mirror", "edges", SUPPORT, "2 * length - 2 : 1;", "2 * length - 1 : 1;"),
    ("nearest", "edges", SUPPORT, "return ii < 0 ? 0 : length - 1;", "return 0;"),
    ("constant", "edges", SUPPORT, "extended[kk] = element < 0 ? extend_value :", "extended[kk] = element < 0 ? 0.0 :"),
    ("neighbors", "random", SUPPORT, "    for (kk = 1; kk < NI_LINE_GROUP; ++kk) {\n        if (lines[kk] !=", "    for (kk = 1; kk < 2; ++kk) {\n        if (lines[kk] !="),
    ("tile", "random", SUPPORT, "Py_MIN(_jj + NI_LINE_GROUP, length);", "Py_MIN(_jj + NI_LINE_GROUP - 1, length);"),
    ("integers", "random", SUPPORT, "CASE_COPY_GROUP_TO_DATA(NPY_UINT, npy_uint);", "CASE_COPY_GROUP_TO_REAL_DATA(NPY_UINT, npy_uint);"),
    ("count", "random", SUPPORT, "*number_of_lines += lines;", ""),
    ("fewer", "overlap", SUPPORT, "    lines += NI_LINE_GROUP - 1;\n    return lines - lines % NI_LINE_GROUP;", "    return lines > NI_LINE_GROUP ? NI_LINE_GROUP : lines;"),
    ("gain", "random", SPLINES, "_apply_filter_gain(coefficients, len * width, ", "_apply_filter_gain(coefficients, len * width - (width > 1), "),
    ("underflow", "random", SPLINES, "    for (i = 1; i < n - 1; ++i) {", "    for (i = 1; i < n - 1 && z_i != 0; ++i) {"),
    ("quotients", "random", SPLINES, "+ last[k]) * z / (z * z - 1);", "+ last[k]) * (z / (z * z - 1));"),
    ("step", "random", SPLINES, "c[i] += z * c[i - width];", "c[i] += z * c[i - (width > 1 ? width - 1 : 1)];"),
    ("last", "random", INTERPOLATION, "width = kk + NI_LINE_GROUP <= lines ?", "width = kk + NI_LINE_GROUP < lines ?"),
)  # fmt: skip


def load(path):
    if path == "stock":
        return _nd_image
    loader = importlib.machinery.ExtensionFileLoader(GROUPS, str(path))
    spec = importlib.util.spec_from_file_location(GROUPS, path, loader=loader)
    module = importlib.util.module_from_spec(spec)
    loader.exec_module(module)
    return module


def use(module):
    _filters._nd_image = _interpolation._nd_image = module


def one_nan(x):
    """The bytes of an output, with one NaN for all."""
    if x.dtype.kind in "fc" and x.size:
        x = x.copy()
        parts = x.reshape(-1).view(x.real.dtype)
        parts[np.isnan(parts)] = np.nan
    return x.tobytes()


def values(r, shape, dtype):
    """Plain numbers, wide ranges or special values, and whole ranges of integers."""
    dtype = dtype.newbyteorder("=")
    if dtype.kind == "b":
        return r.random(shape) < 0.5
    if dtype.kind in "iu":
        i = np.iinfo(dtype)
        small = r.random() < 0.25
        low, high = (0, min(200, i.max)) if small else (i.min, i.max)
        return r.integers(low, high, shape, dtype, endpoint=True)
    f, kind = np.finfo(dtype), r.integers(4)
    x = np.asarray(r.standard_normal(shape))
    if kind == 1:
        x = x * 10.0 ** r.integers(f.minexp // 4, f.maxexp // 4, shape)
    x = x.astype(dtype)
    if kind > 1:
        word = np.dtype(f"u{dtype.itemsize}")
        special = np.array([np.inf, 0.0, f.tiny, f.max, f.smallest_subnormal], dtype)
        if kind == 3:  # two NaNs, and all of them with both signs
            nan = np.array([np.nan], dtype).view(word) | np.array([0, 5], word)
            special = np.concatenate([special, nan.view(dtype)])
        special = np.concatenate([special, -special])
        at = r.random(shape) < r.choice([0.02, 0.3])
        x[at] = special[r.integers(len(special), size=at.sum())]
    return x


def layout(r, shape, dtype, plain=0.5):
    """A view with a random order of axes, steps, offset and byte order, and all bytes around it."""
    axes, steps, offset = np.arange(len(shape)), np.ones(len(shape), int), 0
    if r.random() > plain:
        kind = r.integers(4)
        if kind == 0:
            axes = r.permutation(len(shape))
        elif kind == 1:
            steps = r.choice([1, 2, 3, -1, -2], len(shape))
        elif kind == 2:
            offset = 1
        else:
            dtype = dtype.newbyteorder()
    whole = [max(n * abs(s), 1) for n, s in zip(shape, steps, strict=True)]
    size = int(np.prod(whole)) * dtype.itemsize
    raw = np.full(size + 2 * GUARD + 1, 0xA5, np.uint8)
    a = raw[GUARD + offset : GUARD + offset + size].view(dtype)
    a = a.reshape([whole[k] for k in axes]).transpose(np.argsort(axes))
    a = a[tuple(slice(None, None, s) for s in steps)]
    return a[tuple(slice(n) for n in shape)], raw


def kernel(r):
    half, kind = r.standard_normal(r.integers(0, 9)), r.random()
    if kind < 0.35:
        w = np.r_[half, r.standard_normal(1), half[::-1]]
    elif kind < 0.6:
        w = np.r_[half, r.choice([0.0, 1.5]), -half[::-1]]
    else:
        w = r.standard_normal(r.integers(1, 19))
    kind = r.random()
    if kind < 0.1:  # symmetric within the tolerance only
        w = w + 1e-16 * r.standard_normal(len(w))
    elif kind < 0.15:
        w[r.integers(len(w))] = r.choice([np.nan, np.inf, 0.0, -0.0, 5e-324])
    return w


def function(r, shape, axis, long):
    """A public function with random arguments: its name, and a call of input and output."""
    mode, wide = str(r.choice(MODES)), str(r.choice(SPLINE_MODES))
    cval = float(r.choice([0.0, -0.0, 1.5, np.nan, np.inf, -3e300]))
    order, size = int(r.integers(2, 6)), int(r.choice([1, 2, 3, 4, 5, 8, 11, 40]))
    origin = int(r.integers(-(size // 2), size - size // 2)) if r.random() < 0.4 else 0
    names = ["correlate1d"] * 5 + ["uniform_filter1d"] * 4 + ["spline_filter1d"] * 4
    if not long:
        names += ["minimum_filter1d", "generic_filter1d", "gaussian_filter", "complex"]
        names += ["uniform_filter", "spline_filter", "sobel"]
        if max(shape) < 18 and min(shape) > 0:
            names += ["zoom", "map_coordinates"]
    name = str(r.choice(names))
    if name == "correlate1d":
        w = kernel(r)
        far = len(w) // 2
        at = int(r.integers(-far, len(w) - far)) if r.random() < 0.4 else 0
        return name, lambda x, out: ndimage.correlate1d(x, w, axis, out, mode, cval, at)
    if name == "complex":
        w = kernel(r) * (1 + 0.5j)
        return name, lambda x, _: ndimage.correlate1d(x * (1 + 2j), w, axis)
    if name in ("uniform_filter1d", "minimum_filter1d"):
        call = getattr(ndimage, name)
        return name, lambda x, out: call(x, size, axis, out, mode, cval, origin)
    if name == "generic_filter1d":

        def ends(line, out):
            out[:] = line[: len(out)] + 2 * line[len(line) - len(out) :]

        return name, lambda x, out: ndimage.generic_filter1d(
            x, ends, size, axis, out, mode, cval, origin
        )
    if name == "spline_filter1d":
        return name, lambda x, out: ndimage.spline_filter1d(
            x, order, axis, np.float64 if out is None else out, wide
        )
    if name == "spline_filter":
        return name, lambda x, out: ndimage.spline_filter(
            x, order, np.float64 if out is None else out, wide
        )
    if name == "gaussian_filter":
        sigma, kind = float(r.choice([0.4, 1, 2])), int(r.integers(3))
        return name, lambda x, out: ndimage.gaussian_filter(
            x, sigma, kind, out, mode, cval
        )
    if name == "uniform_filter":
        return name, lambda x, out: ndimage.uniform_filter(x, 3, out, mode, cval)
    if name == "sobel":
        return name, lambda x, out: ndimage.sobel(x, axis, out, mode, cval)
    if name == "zoom":
        return name, lambda x, _: ndimage.zoom(x, 1.7, None, order, wide, 1.0)
    places = np.stack([np.linspace(-2, n + 1, 9) for n in shape])
    return name, lambda x, _: ndimage.map_coordinates(x, places, None, order, wide)


def random_shape(r):
    kind, ndim = r.random(), int(r.integers(1, 5))
    if kind < 0.04:
        return [int(n) for n in r.permutation([r.choice(LONG), r.choice(SIZES)])], False
    if (
        kind < 0.1
    ):  # special values far from the ends, where powers of the pole are zero
        lines = r.choice([1, 3, 16, 19])
        return [int(n) for n in r.permutation([r.integers(500, 2500), lines])], True
    most = (65, 65, 33, 17)[ndim - 1]
    shape = [min(int(n), most) for n in r.choice(SIZES, ndim)]
    if kind < 0.11:
        shape[r.integers(ndim)] = 0
    return shape, False


def draw(r):
    """A random call: its text, the bytes that it may read and write, and a function to run."""
    shape, long = random_shape(r)
    axis = int(np.argmax(shape)) if long else int(r.integers(len(shape)))
    letter = r.choice(list("fd")) if long or r.random() < 0.4 else r.choice(list(TYPES))
    x, raw = layout(r, shape, np.dtype(str(letter)))
    x[...] = r.standard_normal(shape) if long else values(r, shape, x.dtype)
    if long:
        for _ in range(r.integers(1, 3)):
            x[tuple(r.integers(shape))] = r.choice([np.nan, np.inf, -np.inf])
    elif r.random() < 0.03 and min(shape) > 0:
        one = tuple(slice(1) if r.random() < 0.5 else slice(None) for _ in shape)
        x = np.broadcast_to(x[one], shape)
    kind = str(r.choice(["none", "type", "new", "input"]))
    other = np.dtype(str(r.choice(list(TYPES[1:]))))
    out, around = None, raw
    if kind == "type":
        out = other
    elif kind == "new":
        out, around = layout(r, shape, other)
    elif kind == "input" and x.flags.writeable:
        out = x
    name, call = function(r, shape, axis, long)
    text = f"{name} {x.dtype.str} {shape} axis {axis} out {kind} {other.str}"
    return text, x, raw, out, around, call


def run(call, x, out):
    try:
        return np.array(call(x, out)), None
    except (RuntimeError, TypeError, ValueError) as error:
        return np.zeros(0), f"{type(error).__name__} {error}"


def random_calls(old, new, seed, count):
    for i in range(count):
        r = np.random.default_rng([seed, i])
        text, x, raw, out, around, call = draw(r)
        before, clean = raw.copy(), around.copy()
        found = []
        for module in (old, new):
            raw[:], around[:] = before, clean
            use(module)
            answer, error = run(call, x, out)
            if isinstance(out, np.ndarray):
                out[...] = 0  # what is left are the bytes around it
            found.append((error, answer, around.tobytes(), raw.tobytes()))
        (e0, a0, *b0), (e1, a1, *b1) = found
        same = (e0, a0.dtype, a0.shape, b0) == (e1, a1.dtype, a1.shape, b1)
        same = same and one_nan(a0) == one_nan(a1)
        yield text, same, a0.tobytes() == a1.tobytes()


def edges(old, new, seed, _count):
    """Every short line with every boundary, size and origin, 17 lines at a time."""
    r = np.random.default_rng(seed)

    def both(call, *args, **given):
        found = []
        for module in (old, new):
            use(module)
            found.append(call(*args, **given).tobytes())
        same = found[0] == found[1]
        return f"{call.__name__} {args[0].shape} {args[1:]} {given}", same, same

    for length, size in itertools.product(range(1, 10), range(1, 15)):
        x, w = r.standard_normal((17, length)), r.standard_normal(size)
        origins = range(-(size // 2), size - size // 2)
        for mode, origin in itertools.product(MODES, origins):
            for axis, y in ((1, x), (0, x.T)):
                given = {"axis": axis, "mode": mode, "cval": 1.5, "origin": origin}
                yield both(ndimage.correlate1d, y, w, **given)
                yield both(ndimage.uniform_filter1d, y, size, **given)
    for length in range(1, 41):
        x = r.standard_normal((17, length))
        for order, mode in itertools.product(range(2, 6), SPLINE_MODES):
            yield both(ndimage.spline_filter1d, x, order, mode=mode)


def one_axis(r, axis):
    size = int(r.integers(1, 8))
    w = r.standard_normal(size)
    return (
        lambda x, y: ndimage.correlate1d(x, w, axis, y),
        lambda x, y: ndimage.uniform_filter1d(x, size, axis, y),
        lambda x, y: ndimage.spline_filter1d(x, 3, axis, y),
        lambda x, y: ndimage.minimum_filter1d(x, size, axis, y),
    )[r.integers(4)]


def overlap(old, new, seed, count):
    """The output overlaps the input. Where the old code gives what it gives for a copy of the input,
    the new one must do so too."""
    for i in range(count):
        r = np.random.default_rng([seed, i])
        ndim = int(r.integers(1, 4))
        shape = [int(n) for n in r.integers(1, (400, 90, 30)[ndim - 1], ndim)]
        if r.random() < 0.15:
            shape = [int(r.integers(600, 1500)), int(r.integers(30, 300))]
            shape, ndim = [int(n) for n in r.permutation(shape)], 2
        shift = [int(r.integers(0, 1 + min(n, 20))) for n in shape]
        whole = r.standard_normal([n + s for n, s in zip(shape, shift, strict=True)])
        whole = (50 * whole).astype(str(r.choice(["f4", "f8", "u1", "i4"])))
        views = [
            tuple(slice(n) for n in shape),
            tuple(slice(s, s + n) for n, s in zip(shape, shift, strict=True)),
        ]
        if r.random() < 0.5:
            views.reverse()
        axis = int(r.integers(ndim))
        call = one_axis(r, axis)

        def result(module, copy, whole=whole, views=views, call=call):
            use(module)
            a = whole.copy()
            call(a[views[0]].copy() if copy else a[views[0]], a[views[1]])
            return a.tobytes()

        want = result(old, True)
        if result(old, False) == want:
            same = result(new, False) == want
            yield f"{shape} shift {shift} axis {axis}", same, same


CHECKS = {"random": random_calls, "edges": edges, "overlap": overlap}


def compare(check, old, new, seed, count):
    """The number of calls, the first ones that differ, and how many differ in the bits of NaN only."""
    warnings.filterwarnings("ignore")
    np.seterr(all="ignore")
    calls = nans = 0
    bad = []
    for text, same, exact in CHECKS[check](load(old), load(new), seed, count):
        calls += 1
        nans += same and not exact
        if not same:
            bad.append(text)
    return calls, len(bad), bad[:3], nans


def plant(folder, defect):
    """The patched module with one error in its source."""
    name, _, file, old, new = defect
    source, objects = folder / f"src-{name}", folder / f"obj-{name}"
    shutil.copytree(BUILD / "src-pass", source)
    shutil.copytree(BUILD / "obj-pass", objects)
    text = (source / file).read_text()
    if text.count(old) != 1:
        raise ValueError(f"{name}: {text.count(old)} times {old!r}")
    (source / file).write_text(text.replace(old, new))
    cc = os.environ.get("CC", "gcc")
    flags = (BUILD / "flags").read_text().split()
    target = objects / Path(file).with_suffix(".o")
    subprocess.run(
        [cc, *flags, f"-I{source}", "-w", "-c", source / file, "-o", target], check=True
    )
    library = folder / f"{name}.so"
    parts = sorted(objects.glob("*.o"))
    subprocess.run([cc, "-shared", *parts, "-lm", "-o", library], check=True)
    return library


def defects(pool, count):
    missed = 0
    with tempfile.TemporaryDirectory(dir=BUILD) as folder:
        built = list(pool.map(plant, [Path(folder)] * len(DEFECTS), DEFECTS))
        jobs = [
            pool.submit(compare, d[1], "stock", library, 7, count)
            for d, library in zip(DEFECTS, built, strict=True)
        ]
        for d, job in zip(DEFECTS, jobs, strict=True):
            calls, bad, _, _ = job.result()
            missed += not bad
            word = "found" if bad else "MISSED"
            print(f"{d[0]}: {word}, {bad} of {calls} calls differ ({d[1]})", flush=True)
    return missed


def equality(pool, count, seeds):
    pairs = [("stock", x) for x in ("again", "pass", "pass-alt")]
    if (BUILD / "nd_image-main-pass.so").exists():
        pairs.append(("main", "main-pass"))
    bad, jobs = 0, []
    for old, new in pairs:
        paths = [x if x == "stock" else BUILD / f"nd_image-{x}.so" for x in (old, new)]
        for check in CHECKS:
            for seed in range(1 if check == "edges" else seeds):
                job = pool.submit(compare, check, *paths, seed, count)
                jobs.append((f"{new} against {old}, {check}", job))
    for name, found in itertools.groupby(jobs, lambda j: j[0]):
        calls, differ, first, nans = zip(*(j.result() for _, j in found), strict=True)
        print(
            f"{name}: {sum(calls)} calls, {sum(differ)} differ, "
            f"{sum(nans)} keep another NaN",
            *itertools.chain(*first),
            flush=True,
        )
        bad += sum(differ)
    return bad


def own(module):
    """SciPy's own tests on the patched module."""
    import pytest

    use(load(module))
    sys.modules[GROUPS] = ndimage._nd_image = _filters._nd_image
    code = pytest.main(["-q", "-p", "no:cacheprovider", "--pyargs", "scipy.ndimage"])
    if ndimage._filters._nd_image.__file__ != str(module):
        raise ValueError("the tests ran another module")
    return int(code)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--defects", action="store_true")
    p.add_argument("--own", action="store_true")
    p.add_argument("--calls", type=int, default=4000, help="random ones for each seed")
    p.add_argument("--seeds", type=int, default=6)
    p.add_argument("--jobs", type=int, default=2)
    a = p.parse_args()
    if a.own:
        sys.exit(own(BUILD / "nd_image-pass.so"))
    with ProcessPoolExecutor(a.jobs) as pool:
        bad = defects(pool, 1500) if a.defects else equality(pool, a.calls, a.seeds)
    sys.exit(bad > 0)


if __name__ == "__main__":
    main()
