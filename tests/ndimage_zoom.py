"""Compare zoom, shift, rotate, affine_transform and map_coordinates of scipy.ndimage, built with
benchmarks/scipy_zoom/lanes.patch, with the same source without the patch, byte by byte.

Run with build/ndimage-zoom/venv/bin/python after benchmarks/scipy_zoom/build.sh. Without a mode it
compares both patched builds with the unpatched one: random calls, others with the pages next to
the arrays closed, every small size with every boundary, outputs that share memory, and numbers that
an output type cannot hold. The last are compared with the wheel as well. A call that falls back to
the old loop has the right bytes, so another check counts the ordinary calls that take the new one.
--pair OLD NEW does that for any two builds.
--defects plants an error at a time in the C code, and each must be found. --own runs SciPy's own
tests of these functions on the patched module.
--fused builds both sources with the Clang that CC names, plain and with -mfma, and compares them.
With -mfma it also plants a product and a sum in one expression, which Clang fuses. That must differ.
--sanitize builds both sources with GCC's sanitizer of undefined behaviour. The checks must run
without a report. An axis of length 1 may have any stride. SciPy computes with that of the input, and
so does the patch in other places, which KNOWN lists. In a call with such a stride every report must
be one that SciPy has in the same call, of the same kind and from the same line, or be in KNOWN. And
each of KNOWN must turn up. Five errors are planted, and each must be noticed.

Two results may differ, and both are counted. Where two different NaNs meet, the compiler decides
which one is kept. And C does not say what a double of 2**63 or more becomes in a signed 64-bit
integer. SciPy's wheel stores the largest one, the source built here with GCC 14 the smallest. The
patched code stores the largest. Such a call passes only if every other element is equal, and if
both builds have the same double of 2**63 or more in each element that differs.

SciPy itself reads outside of an input without elements, in all modes but constant and grid-constant.
Only these two are tested for such an input.
"""

import argparse
import ctypes
import itertools
import mmap
import os
import platform
import re
import shutil
import subprocess
import sys
import tempfile
import warnings
from collections import Counter
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor
from functools import partial
from pathlib import Path

os.environ["OPENBLAS_NUM_THREADS"] = "1"

import numpy as np
from ndimage_lines import GROUPS, layout, load, one_nan, values
from numpy.lib.array_utils import byte_bounds
from numpy.lib.stride_tricks import as_strided
from scipy import ndimage
from scipy.ndimage import _interpolation

ROOT = Path(__file__).resolve().parents[1]
BUILD = ROOT / "build/ndimage-zoom"
SOURCE = "scipy/ndimage/src"
TYPES = "?BHILQbhilqfd"
MODES = "constant", "nearest", "wrap", "reflect", "mirror"
MODES += "grid-wrap", "grid-constant", "grid-mirror"
LOWEST, HIGHEST = np.iinfo(np.int64).min, np.iinfo(np.int64).max
FAR = 1e18, -1e18, 1e300, -1e300, -1e-16, -0.0, 2.0**31, -(2.0**31)
# How a result can compare
EQUAL, OTHER_NAN, CAST, DIFFERENT = "equal", "another NaN", "above 2**63", "different"


# name, old text in ni_interpolation_lanes.c, new text
DEFECTS = (
    ("rounding of signed output", "t = t > 0 ? t + 0.5 : t - 0.5;                           \\", "t = t > 0 ? t + 0.4999999 : t - 0.5;                     \\"),
    ("rounding of unsigned output", "t = t > 0 ? t + 0.5 : 0; ", "t = t > 0 ? t : 0; "),
    ("shared memory not seen", "return low[0] < high[1] && low[1] < high[0];", "return 0;"),
    ("weights multiplied in another order", "to[0] = c0 * a0 * b0; ", "to[0] = c0 * b0 * a0; "),
    ("two terms of order 1 swapped", "CASE_ADD(1, TERM(0) TERM(1))", "CASE_ADD(1, TERM(1) TERM(0))"),
    ("two terms of order 4 swapped", "TERM(0) TERM(1) TERM(2) TERM(3) TERM(4))", "TERM(0) TERM(1) TERM(2) TERM(4) TERM(3))"),
    ("elements shared although one is missing", "step >= 0 && step <= order + 1)", "step >= 0 && step <= order + 2)"),
    ("elements shared at an edge", "if (known && !edge && !outside", "if (known && !outside"),
    ("elements shared at an edge of grid-constant", "if (known && !edge && !outside", "if (known && !edge"),
    ("elements shared over two blocks", "            first = count;\n            step = -1;", "            first = count;"),
    ("constant columns get 0", "plan.places[ii] < 0 ? cval : 0.0;", "0.0;"),
    ("constant lines get 0", "store_line(po, stride, otype, &cval, 0, length);", "{ double none = 0; store_line(po, stride, otype, &none, 0, length); }"),
    ("outside lines of grid-constant read", "constant[mm * LANES + lanes] = outside;", "constant[mm * LANES + lanes] = 0;"),
    ("outside columns of grid-constant read", "if (outside && outside[hh]) {", "if (0) {"),
    ("cval without weights", "value *= ww[hh * step + kk];", ";"),
    ("third axis without weight", "for (hh = 2; hh < weight_count; hh++)", "for (hh = 3; hh < weight_count; hh++)"),
    ("fifth and later axes without weight", "for (hh = 2; hh < weight_count; hh++)", "for (hh = 2; hh < weight_count && hh < 3; hh++)"),
    ("buffer of a line too small", "if (count + order + 1 - first > ENTRIES) {", "if (count + order + 1 - first > 4 * ENTRIES) {"),
    ("step back at the end of an axis", "po -= PyArray_DIM(output, hh) * used_stride(output, hh);", "po -= (PyArray_DIM(output, hh) - 1) * used_stride(output, hh);"),
    ("one point too many counted inside", "high = (double)len - order + order / 2;", "high = (double)len + 1 - order + order / 2;"),
    ("points just outside not constant", "| (cc[ii] > end);", "| (cc[ii] > end + 1);"),
    ("edges get the constant", "edges += !(in | gone);", "edges += 0;"),
    ("last weight of order 3 summed in another order", "1.0 - w0 - w1 - w2;)\n        CASE_WEIGHTS(4", "1.0 - (w0 + w1 + w2);)\n        CASE_WEIGHTS(4"),
    ("division of order 5 replaced", "z * zz * zz / 120.0", "z * zz * zz * (1 / 120.0)"),
    ("order 2 rounds a half down", "CASE_WEIGHTS(2, 0.5,", "CASE_WEIGHTS(2, 0.49999999999,"),
    ("padding of the prefilter forgotten", "cc[ii] += nprepad;", ";"),
    ("coordinates that are not finite accepted", "all &= cc[ii] - cc[ii] == 0.0;", "all &= 1;"),
    ("nothing stored before the error", "            count = ii;\n        }\n", "            count = 0;\n        }\n"),
    ("no error after a bad coordinate", "return bad ? -1 : 1;", "return 1;"),
    ("affine coordinate summed in another order", "to[ii] = tmp + (first + (int)ii) * step;", "to[ii] = (tmp + first * step) + (int)ii * step;"),
    ("coordinates of the next line", "pc += used_stride(coordinates, ll) -", "pc += 0 * used_stride(coordinates, ll) -"),
    ("second weight of small integers", "to[kk] = c * wa[kk] * wb[kk];", "to[kk] = c * wa[kk];"),
    ("zoom: shared input not seen", "may_overlap(input, output) || !own_memory(output))", "!own_memory(output))"),
    ("zoom: input without elements read", "PyArray_SIZE(input) == 0 || PyArray_SIZE(output) == 0 ||", "PyArray_SIZE(output) == 0 ||"),
    ("zoom: output that shares memory with itself not seen", "may_overlap(input, output) || !own_memory(output))", "may_overlap(input, output))"),
    ("only neighbours of the output compared", "if (least < reach)", "if (least < PyArray_ITEMSIZE(array))"),
    ("axes of the output in the given order", "(next < 0 || step < least)", "(next < 0)"),
    ("columns outside of grid-constant read and not used", "plan->offsets[count] = 0;", "plan->offsets[count] = offset + hh * stride;"),
    ("lines outside of grid-constant read and not used", "outside ? pi : from;", "from;"),
    ("zoom: always the old loop", "if (count < LANES / 2 || count * length < 4 * LANES)", "if (count > 0)"),
    ("always the old loop in the others", "if (irank < 1 || irank > MAX_AXES", "if (irank > 0 || irank > MAX_AXES"),
    ("old loop for uint16", "    _CASE(NPY_USHORT, npy_ushort)      \\\n", ""),
    ("shared input not seen", "PyArray_SIZE(input) == 0 || may_overlap(input, output) ||", "PyArray_SIZE(input) == 0 ||"),
    ("matrix in the output not seen", "(matrix && may_overlap(matrix_ar, output))", "0"),
    ("coordinates that share memory not seen", "may_overlap(coordinates, output)))", "0))"),
    ("edges of grid-constant get 0", "(double)*(const _type *)bases[ii] : cval; \\", "(double)*(const _type *)bases[ii] : 0; \\"),
    ("only the last axis decides about cval", "constant |= points->outside", "constant = points->outside"),
    ("products of free coordinates in another order", "p = values[ii] * v[ii] * w[ii];", "p = values[ii] * (v[ii] * w[ii]);"),
    ("output of the next line", "po += used_stride(output, ll - 1) -", "po += 0 * used_stride(output, ll - 1) -"),
    ("no lower bound for nearest", "const double at_least = cc[ii] < least ? least : cc[ii];", "const double at_least = cc[ii];"),
    ("no upper bound for nearest", "cc[ii] = at_least > most ? most : at_least;", "cc[ii] = at_least;"),
    ("bound one element too narrow", "const double least = -order - 1.0,", "const double least = -order / 2 - 0.5,"),
    ("negative coordinates cut, not floored", "cut - ((double)cut > y0);", "cut;"),
    ("edges mapped with the mode of the coordinate", "NI_MapCoordinate(idx, len, spline_mode);", "NI_MapCoordinate(idx, len, mode);"),
    ("far coordinates not mapped", "if (cc[ii] < 0.0 || cc[ii] > end)", "if (cc[ii] < 0.0)"),
    ("elements outside of grid-constant mapped", "if (constant && mode == NI_EXTEND_GRID_CONSTANT)", "if (0)"),
    ("chunks of the filter overlap", "hh < filter_size; hh += CHUNK) {\n                const int part = filter_size - hh < CHUNK ? filter_size - hh : CHUNK;\n                gather_points", "hh < filter_size; hh += CHUNK - 1) {\n                const int part = filter_size - hh < CHUNK ? filter_size - hh : CHUNK;\n                gather_points"),
    ("product and sum in single precision", "const double p = r[_n * LANES + kk] * w[_n];", "const float p = r[_n * LANES + kk] * w[_n];"),
    ("the largest 64-bit integer not stored", "t > (double)NPY_MAX_##_TYPE ? NPY_MAX_##_TYPE :", "t > (double)NPY_MAX_##_TYPE ? NPY_MIN_##_TYPE :"),
)  # fmt: skip

# For --fused: the product of zoom and shift, and the same in one expression
TWO_STATEMENTS = (
    "const double p = r[_n * LANES + kk] * w[_n];     \\\n                s += p; "
)
ONE_EXPRESSION = "s += r[_n * LANES + kk] * w[_n]; "


# For --sanitize. Where the patch computes with the stride of an axis of length 1 of the input: what
# GCC calls the overflow, and the line of the source. SciPy adds integers and makes one pointer of
# the sum. The patch adds some of them to a pointer one by one, so there are calls where only the
# patch overflows. Nothing is read there. An entry that no call reaches any more is an error too.
KNOWN = {
    ("pointer index", "from += ff[hh] * PyArray_STRIDE(input, hh);"),
    ("pointer index", "from += points->offsets[ll][ff[ll]][ii];"),
    ("pointer index", "from += tables->edge_offsets[hh][cc][ff[hh]];"),
    ("pointer index", "start += tables->offsets[hh][coordinates[hh]];"),
    ("signed integer", "from += ff[hh] * PyArray_STRIDE(input, hh);"),
    ("signed integer", "points->offsets[hh][ll][ii] = stride * idx;"),
    (
        "signed integer",
        "plan->offsets[count] = offset + (edge ? edge[hh] : hh * stride);",
    ),
    (
        "signed integer",
        "foffsets[hh] += rest % (order + 1) * PyArray_STRIDE(input, ll);",
    ),
}

# For --sanitize. name, old, new. All but the last compute with the stride of an axis of length 1.
SANITIZED = (
    (
        "stride negated before the length is known",
        """            if (seen[jj] || PyArray_DIM(array, jj) <= 1)
                continue;
            step = Py_ABS(PyArray_STRIDE(array, jj));
""",
        """            step = Py_ABS(PyArray_STRIDE(array, jj));
            if (seen[jj] || PyArray_DIM(array, jj) <= 1)
                continue;
""",
    ),
    (
        "strides of one element used",
        "return PyArray_DIM(array, axis) > 1 ? PyArray_STRIDE(array, axis) : 0;",
        "return PyArray_STRIDE(array, axis);",
    ),
    (  # in calls where SciPy has a report as well
        "another overflow with the stride of the input",
        "            foffsets[hh] += rest % (order + 1) * PyArray_STRIDE(input, ll);\n",
        (
            "            foffsets[hh] += rest % (order + 1) * PyArray_STRIDE(input, ll);\n"
            "            { volatile npy_intp far = 4 * PyArray_STRIDE(input, ll); (void)far; }\n"
        ),
    ),
    (
        "an overflow of KNOWN that is gone",
        "foffsets[hh] += rest % (order + 1) * PyArray_STRIDE(input, ll);",
        "foffsets[hh] += rest % (order + 1) * used_stride(input, ll);",
    ),
    (
        "an overflow in every call",
        "    points = PyMem_RawMalloc(sizeof(NI_Points));\n",
        (
            "    points = PyMem_RawMalloc(sizeof(NI_Points));\n"
            "    { volatile int big = 2147483647; big = big + 1; }\n"
        ),
    ),
)


class Fence:
    """Memory between two closed pages. An array in it begins right after the first one or ends
    right before the second, so a read or write outside of it on that side ends the process."""

    def __init__(self, size=1 << 26):
        page = mmap.PAGESIZE
        self.memory = mmap.mmap(-1, size + 2 * page)
        self.first, self.end = page, page + size
        start = ctypes.addressof(ctypes.c_char.from_buffer(self.memory))
        protect = ctypes.CDLL(None, use_errno=True).mprotect
        for at in 0, self.end:
            if protect(ctypes.c_void_p(start + at), ctypes.c_size_t(page), 0):
                raise OSError(ctypes.get_errno(), "mprotect")

    def move(self, x, last):
        """The same array in here, and all bytes from its first element to its last."""
        low, high = byte_bounds(x) if x.size else (x.ctypes.data, x.ctypes.data)
        at = self.end - (high - low) if last else self.first
        if at < self.first:
            raise ValueError(f"no room for {high - low} bytes")
        raw = np.frombuffer(self.memory, np.uint8, high - low, at)
        raw[:] = np.frombuffer(ctypes.string_at(low, high - low), np.uint8)
        start = at + x.ctypes.data - low
        return np.ndarray(x.shape, x.dtype, self.memory, start, x.strides), raw

    def put(self, x, last):
        return self.move(x, last)[0]


def use(module):
    _interpolation._nd_image = module


def draw_shape(r, ndim):
    if ndim == 2 and r.random() < 0.1:  # longer than a block of the patch
        return [
            int(n) for n in r.permutation([r.integers(1, 20), r.integers(300, 1500)])
        ]
    most = (400, 70, 18, 7, 5, 4, 3)[ndim - 1]
    return [int(r.integers(1, most if r.random() < 0.8 else 9)) for _ in range(ndim)]


def draw_input(r, shape):
    letter = str(r.choice([*TYPES, *"dddffFD"]))
    dtype = np.dtype(letter)
    x, raw = layout(r, shape, dtype)
    if dtype.kind == "c":
        part = x.real.dtype
        x[...] = values(r, shape, part) + 1j * values(r, shape, part)
    elif letter == "d" and r.random() < 0.5:
        x[...] = r.standard_normal(shape)
    else:
        x[...] = values(r, shape, dtype)
    if r.random() < 0.05:
        x = np.broadcast_to(x[:1], shape)
    return x, raw


def draw_places(r, shape, count):
    """Coordinates inside, near the ends, on halves, and far outside."""
    kind, ends = r.random(), np.array(shape)[:, None]
    size = len(shape), count
    if kind < 0.5:
        c = r.random(size) * (ends + 6) - 3
    elif kind < 0.7:
        c = r.random(size) * (ends - 1)
    elif kind < 0.85:
        c = r.integers(-6, 7, size) * 0.5 + (r.random(size) < 0.5) * (ends - 1)
    else:
        c = (r.random(size) - 0.5) * ends * 7
    if r.random() < 0.15:
        c[r.random(size) < 0.02] = r.choice(FAR)
    if r.random() < 0.06:
        c[r.random(size) < r.choice([0.002, 0.02])] = r.choice(
            [np.nan, np.inf, -np.inf]
        )
    return c


def function(r, shape, given, keep):
    """A public function with random arguments: its name, the shape of its output (or None),
    and a call of input and output. keep moves an array of coordinates to another place."""
    names = ["zoom"] * 3 + ["shift", "affine", "scale"] * 2 + ["map"] * 3 + ["mapping"]
    if len(shape) > 1:
        names += ["rotate"] * 2
    name = str(r.choice(names))
    if name == "zoom":
        most = 3 if len(shape) < 5 else 1.5
        some = [1, 1, 2, 0.5, 3, 1.37, 0.31, 2.9, 0.22]
        factors = [
            min(most, r.choice(some) if r.random() < 0.7 else 0.05 + 3 * r.random())
            for _ in shape
        ]
        out = tuple(round(n * z) for n, z in zip(shape, factors, strict=True))
        grid = bool(r.random() < 0.4)
        return (
            name,
            out,
            lambda x, y: ndimage.zoom(x, factors, y, grid_mode=grid, **given),
        )
    if name == "shift":
        some = [0, 1, -1, 0.5, 2.25, -3.7, 100, 1e17, -0.0]
        by = [
            float(r.choice(some) if r.random() < 0.7 else 5 * r.standard_normal())
            for _ in shape
        ]
        if r.random() < 0.02:
            by[0] = float(r.choice([np.nan, np.inf]))
        return name, tuple(shape), lambda x, y: ndimage.shift(x, by, y, **given)
    if name == "rotate":
        axes = tuple(int(i) for i in r.permutation(len(shape))[:2])
        angle = float(r.choice([30, 45, 90, -12.5, 180, 0, 360 * r.random()]))
        reshape = bool(r.random() < 0.5)
        return (
            name,
            None if reshape else tuple(shape),
            lambda x, y: ndimage.rotate(x, angle, axes, reshape, y, **given),
        )
    if name in ("affine", "scale"):
        out = shape if r.random() < 0.4 else draw_shape(r, len(shape))
        if name == "scale":
            matrix = r.choice([1, 2, 0.5, -1, 0.3], len(shape))
        else:
            if r.random() < 0.4:
                out = draw_shape(r, int(r.integers(1, 3)))
            size = len(shape), len(out)
            matrix = r.standard_normal(size) * r.choice([1, 0.3])
            matrix += np.eye(*size) * (r.random() < 0.7)
            if r.random() < 0.02:
                matrix[0, 0] = r.choice([np.nan, np.inf, 1e300])
        offset = 4 * r.standard_normal(len(shape))
        offset += np.array(shape) / 2 * (r.random() < 0.5)
        out = tuple(out)
        return (
            name,
            out,
            lambda x, y: ndimage.affine_transform(x, matrix, offset, out, y, **given),
        )
    if name == "map":
        out = tuple(draw_shape(r, int(r.choice([1, 1, 2, 3]))))
        c = draw_places(r, shape, int(np.prod(out))).reshape(len(shape), *out)
        if r.random() < 0.25 and np.isfinite(c).all():
            c = c.clip(0, 120).astype(str(r.choice(list("BhilIfb"))))
        elif r.random() < 0.2:
            c = np.asfortranarray(c)
        c = keep(c)
        return name, out, lambda x, y: ndimage.map_coordinates(x, c, y, **given)
    k, out = 0.3 + r.random(len(shape)), tuple(min(n, 12) for n in shape)

    def mapping(at):
        return tuple(i * j for i, j in zip(at, k, strict=True))

    return (
        name,
        out,
        lambda x, y: ndimage.geometric_transform(x, mapping, out, y, **given),
    )


def draw(r, keep=lambda c: c):
    """A random call: its text, the input and output with the bytes around them, and the call."""
    ndim, order = int(r.choice([1, 2, 2, 2, 2, 3, 3, 4])), int(r.integers(6))
    if r.random() < 0.08:  # 16 to 64 input lines for a line of zoom or shift
        ndim, order = int(r.choice([5, 6, 7])), int(r.choice([0, 1, 1, 1]))
    shape = draw_shape(r, min(ndim, 3) if order > 3 else ndim)
    empty = bool(r.random() < 0.04)
    if empty:
        shape[r.integers(len(shape))] = 0
    x, raw = draw_input(r, shape)
    given = {
        "order": order,
        "mode": str(r.choice(("constant", "grid-constant") if empty else MODES)),
        "cval": float(r.choice([0, 0, 1.5, -7.25, np.nan, np.inf, -0.0, 1e300, 255])),
        "prefilter": bool(r.random() < 0.35),
    }
    if x.dtype.kind == "c" and r.random() < 0.3:
        given["cval"] = 1.5 - 2j
    name, size, call = function(r, shape, given, keep)
    complex_input = x.dtype.kind == "c"
    other = np.dtype(str(r.choice(list("FD" if complex_input else TYPES))))
    kind, out, around = str(r.choice(["none", "type", "type", "new"])), None, raw
    if kind == "new" and size is not None:
        out, around = layout(r, size, other)
        out[...] = 7
    elif kind != "none":
        kind, out = "type", other
    if (
        size == x.shape
        and x.flags.writeable
        and not complex_input
        and r.random() < 0.06
    ):
        kind, out, around = "input", x, raw
    text = f"{name} {x.dtype.str} {shape} {given} out {kind} {other.str} {size}"
    return text, x, raw, out, around, call


def run(call, x, out):
    try:
        return np.array(call(x, out)), None
    except (OverflowError, RuntimeError, TypeError, ValueError) as error:
        return np.zeros(0), f"{type(error).__name__} {error}"


def judge(a, b, doubles):
    """How two results compare. doubles() gives the values of both before the last cast."""
    if (a.dtype, a.shape) != (b.dtype, b.shape):
        return DIFFERENT
    if a.tobytes() == b.tobytes():
        return EQUAL
    if a.dtype.kind in "fc":
        return OTHER_NAN if one_nan(a) == one_nan(b) else DIFFERENT
    if a.dtype.kind != "i" or a.dtype.itemsize != 8:
        return DIFFERENT
    at = a != b
    if (a[at] != LOWEST).any() or (b[at] != HIGHEST).any():
        return DIFFERENT
    y, z = doubles()
    same = y.shape == z.shape == a.shape and one_nan(y) == one_nan(z)
    return CAST if same and (y[at] >= 2.0**63).all() else DIFFERENT


def worst(found):
    return max(found, key=(EQUAL, OTHER_NAN, CAST, DIFFERENT).index)


def random_calls(old, new, seed, count, fences=None):
    for i in range(count):
        r = np.random.default_rng([seed, i])
        if fences:
            last = np.random.default_rng([i, seed]).random(3) < 0.5
            text, given, _, out, _, call = draw(r, partial(fences[2].put, last=last[2]))
            x, raw = fences[0].move(given, last[0])
            around = raw
            if out is given:
                out = x
            elif isinstance(out, np.ndarray):
                out, around = fences[1].move(out, last[1])
        else:
            text, x, raw, out, around, call = draw(r)
        before, clean = raw.copy(), around.copy()
        given = isinstance(out, np.ndarray)
        found = []
        for module in (old, new):
            raw[:], around[:] = before, clean
            use(module)
            answer, error = run(call, x, out)
            written = np.array(out) if given else answer  # also after an error
            if given:
                out[...] = 0  # what is left are the bytes around it
            found.append((answer, written, error, around.tobytes(), raw.tobytes()))

        def doubles(call=call, x=x, raw=raw, before=before, out=out, given=given):
            wide = []
            for module in (old, new):
                raw[:] = before
                use(module)
                # After an error only an array of our own has what was written before it.
                y = np.full(out.shape, 7.0) if given else np.dtype(np.float64)
                answer, _ = run(call, x, y)
                wide.append(y if given else answer)
            return wide

        (a0, w0, *b0), (a1, w1, *b1) = found
        if b0 != b1:
            yield text, DIFFERENT
        else:
            yield text, worst([judge(a0, a1, doubles), judge(w0, w1, doubles)])


def empty(old, new, _seed, _count):
    """Inputs without elements that end where a closed page begins, or begin where one ends. NumPy
    gives np.empty((0, 8)) some memory, so a read of it shows only at such a place."""
    fence = Fence(1 << 20)
    shapes = (0, 8), (8, 0), (0, 0), (0, 8, 8), (8, 0, 8), (8, 8, 0)
    modes, orders = ("constant", "grid-constant"), range(6)
    for shape, mode, order, last in itertools.product(shapes, modes, orders, (0, 1)):
        x, ndim = fence.put(np.empty(shape), last), len(shape)
        given = {"mode": mode, "order": order, "cval": 9.0, "prefilter": False}
        out = (9,) * ndim
        places = np.indices(out) - 2.5
        matrices = {"scale": np.full(ndim, 0.7), "affine": np.eye(ndim) + 0.1}
        for name, matrix in matrices.items():
            found = []
            for module in (old, new):
                use(module)
                found.append(ndimage.affine_transform(x, matrix, -2.0, out, **given))
            text = f"{name} from {shape} {given} last {last}"
            yield text, judge(*found, lambda found=found: found)
        found = []
        for module in (old, new):
            use(module)
            found.append(ndimage.map_coordinates(x, places, **given))
        text = f"map from {shape} {given} last {last}"
        yield text, judge(*found, lambda found=found: found)


def closed(old, new, seed, count):
    """Random calls where the input, the output and the coordinates each lie next to a closed page."""
    yield from random_calls(old, new, seed + 1000, count, [Fence() for _ in range(3)])


def edges(old, new, seed, _count):
    """Every short line with every order and boundary, in both directions, into every small size and
    those next to the limits of the patch."""
    r = np.random.default_rng(seed)

    def both(call, *args, **given):
        found = []
        for module in (old, new):
            use(module)
            found.append(call(*args, **given))
        text = f"{call.__name__} {args[0].shape} {np.shape(args[1])} {given}"
        return text, judge(*found, lambda: found)

    sizes = *range(1, 10), 31, 32, 33, 127, 128, 129
    for length, order, mode in itertools.product(range(1, 9), range(6), MODES):
        x = r.standard_normal((5, length))
        given = {"order": order, "mode": mode, "cval": 1.5, "prefilter": False}
        for size, grid in itertools.product(sizes, (False, True)):
            factors = 9 / 5, size / length
            yield both(ndimage.zoom, x, factors, grid_mode=grid, **given)
            yield both(ndimage.zoom, x.T, factors[::-1], grid_mode=grid, **given)
        steps = np.arange(-12, 2 * length + 12) / 2
        places = np.array(np.meshgrid(np.arange(-3, 13) / 2, steps, indexing="ij"))
        for c in (places, places + 1e-3 * r.standard_normal(places.shape)):
            yield both(ndimage.map_coordinates, x, c, **given)
        for by in (0, 1, -1, 0.5, -1.25):
            yield both(ndimage.shift, x, by, **given)
    # Four or five new input elements for each output, so that the buffer for them is full, to
    # the last place or nearly so, before 128 outputs are done
    x = r.standard_normal((4, 3000))
    for order, factor in itertools.product((4, 5), np.linspace(0.2, 0.25, 51)):
        given = {"order": order, "mode": "mirror", "prefilter": False}
        yield both(ndimage.zoom, x, (1, factor), **given)


def overlap(old, new, seed, _count):
    """The output shares memory with the coordinates, the input or the matrix. SciPy reads them
    element by element while it writes, and the patch must give the same."""
    r = np.random.default_rng(seed)
    x = r.standard_normal((30, 40))
    given = {"cval": 1.5, "prefilter": False}
    for order, mode, row, step in itertools.product(range(6), MODES, (0, 1), (1, -1)):
        places = r.random((2, 500)) * [[30], [40]]
        found = []
        for module in (old, new):
            use(module)
            c = places.copy()
            ndimage.map_coordinates(x, c, c[row, ::step], order, mode, **given)
            found.append(c)
        text = f"map_coordinates over row {row}, step {step}, order {order}, {mode}"
        yield text, judge(*found, lambda found=found: found)
    calls = {
        "shift": lambda x, y, _m, **given: ndimage.shift(x, (0.5, -1.25), y, **given),
        "zoom": lambda x, y, _m, **given: ndimage.zoom(x, 1.0, y, **given),
        "affine": lambda x, y, m, **given: ndimage.affine_transform(
            x, m, 0.3, None, y, **given
        ),
    }
    for i, (name, order, mode) in enumerate(itertools.product(calls, range(4), MODES)):
        shape = r.integers(8, 60, 2)
        steps, starts = r.choice([1, 1, 2, 3, -1], (2, 2)), r.integers(0, 12, (2, 2))
        whole = r.standard_normal(3 * shape + 20)
        found = []
        for module in (old, new):
            use(module)
            a = whole.copy()
            views = [
                a[
                    tuple(
                        slice(s, s + n * abs(k), abs(k))
                        for n, k, s in zip(shape, ks, ss)
                    )
                ]
                for ks, ss in zip(steps, starts, strict=True)
            ]
            x, y = (
                v[tuple(slice(None, None, np.sign(k)) for k in ks)]
                for v, ks in zip(views, steps)
            )
            matrix = np.array([[1.1, 0.2], [-0.1, 0.9]])
            calls[name](x, y, matrix, order=order, mode=mode, **given)
            if name == "affine":  # and with a matrix that is a part of the output
                b = whole[: shape[0], : shape[1]].copy()
                start = int(i * 7 % (b.size - 4))
                inside = b.reshape(-1)[start : start + 4].reshape(2, 2)
                inside[...] = matrix
                calls[name](
                    whole[20:, 20:].copy(), b, inside, order=order, mode=mode, **given
                )
                a = np.concatenate([a.ravel(), b.ravel()])
            found.append(a)
        text = f"{name} {shape} steps {steps.tolist()} starts {starts.tolist()} order {order} {mode}"
        yield text, judge(*found, lambda found=found: found)


def into(r, shape):
    """A call that writes into an output of this shape: its name, its arguments, and the call."""
    given = {"order": int(r.integers(4)), "mode": str(r.choice(MODES)), "cval": 9.0}
    given["prefilter"] = False
    x = 50 * r.standard_normal([int(k) for k in r.integers(2, 30, len(shape))])
    same, factors = 50 * r.standard_normal(shape), np.array(shape) / x.shape
    places = r.random((len(shape), *shape)) * 30 - 3
    scale, matrix = np.full(len(shape), 0.4), np.eye(len(shape)) + 0.1
    affine = ndimage.affine_transform
    calls = {
        "zoom": lambda y: ndimage.zoom(x, factors, y, **given),
        "shift": lambda y: ndimage.shift(same, 0.5, y, **given),
        "scale": lambda y: affine(x, scale, -1.5, None, y, **given),
        "affine": lambda y: affine(x, matrix, 0.3, None, y, **given),
        "map": lambda y: ndimage.map_coordinates(x, places, y, **given),
    }
    name = str(r.choice(["zoom", *calls]))
    return name, given, calls[name]


def shared(old, new, seed, count):
    """Elements of the output share memory with others of the output, so the order in which they
    are written decides what stays. In some calls they only look so, or do not share any."""
    for i in range(count // 5):
        r = np.random.default_rng([seed, i])
        shape = [int(n) for n in r.integers(1, 12, r.integers(1, 3))]
        shape.append(int(r.choice([3, 20, 130, 300])))
        dtype = np.dtype(str(r.choice(list("ddfiBh?"))))
        n, some = shape[-1], [0, 1, 1, 2, 3]
        steps = [int(r.choice([*some, n // 2, n - 1, n, n + 1, 2 * n])) for _ in shape]
        if r.random() < 0.6:
            steps[-1] = int(r.choice([1, 1, 2, shape[0]]))
        steps = np.array(steps) * r.choice([1, 1, 1, -1], len(shape))
        ends = (np.array(shape) - 1) * steps
        raw = np.zeros(int(abs(ends).sum() + 1), dtype)
        start = int(-ends[ends < 0].sum()) * dtype.itemsize
        y = np.ndarray(shape, dtype, raw, start, steps * dtype.itemsize)
        name, given, call = into(r, shape)
        found = []
        for module in (old, new):
            use(module)
            raw[...] = 0
            call(y)
            found.append(raw.copy())
        text = f"{name} {shape} {dtype.str} steps {steps.tolist()} {given}"
        yield text, judge(*found, lambda found=found: found)


def one_stride(x, axis, step):
    """The same array, whose axis of length 1 gets this stride, or that of a slice."""
    if step == "slice":  # an ordinary slice: 8 * 2**60 becomes -(2**63)
        wide = np.zeros([3 if i == axis else n for i, n in enumerate(x.shape)])
        y = wide[
            tuple(slice(None, None, 2**60 if i == axis else 1) for i in range(x.ndim))
        ]
        y[...] = x
        return y
    steps = list(x.strides)
    steps[axis] = step
    return as_strided(x, x.shape, steps)


def strides_of_one():
    """Calls where an axis of length 1 of the input, the output or the coordinates has an extreme
    stride. NumPy allows any, because nothing is read or written with it."""

    def call(name, shape, given, where, axis, step):
        r = np.random.default_rng(axis)
        x, y, c = (
            r.standard_normal(shape),
            np.zeros(shape),
            0.9 * np.indices(shape) + 0.1,
        )
        if name == "line":  # coordinates for a single axis
            x, c = r.standard_normal(40), 40 * r.random((1, *shape))
        if where == "input":
            x = one_stride(x, axis, step)
        elif where == "output":
            y = one_stride(y, axis, step)
        else:
            c = one_stride(c, 0 if name == "line" else axis + 1, step)
        if name == "shift":
            ndimage.shift(x, 0.3, y, **given)
        elif name in ("map", "line"):
            ndimage.map_coordinates(x, c, y, **given)
        else:
            matrix = np.full(3, 0.8) if name == "scale" else 0.9 * np.eye(3) + 0.01
            ndimage.affine_transform(x, matrix, 0.1, None, y, **given)
        return y

    steps = int(LOWEST), int(HIGHEST), 2**62, 7 * 2**59, "slice"
    modes = "constant", "reflect", "grid-constant"
    names: dict[str, tuple[str, ...]] = {
        name: ("input", "output") for name in ("shift", "scale", "affine")
    }
    names |= {"map": ("input", "output", "coordinates"), "line": ("coordinates",)}
    pairs = [(name, where) for name, some in names.items() for where in some]
    todo = itertools.product(range(3), steps, range(4), modes, pairs)
    for axis, step, order, mode, (name, where) in todo:
        shape = [9, 9, 40]
        shape[axis] = 1
        given = {"order": order, "mode": mode, "prefilter": False}
        text = f"{name} {shape} {given}, stride {step} in the {where}"
        yield text, partial(call, name, shape, given, where, axis, step)


def strides(old, new, _seed, _count):
    for text, call in strides_of_one():
        found = []
        for module in (old, new):
            use(module)
            found.append(call())
        yield text, judge(*found, lambda found=found: found)


def loops(old, new, _seed, _count):
    """Whether ordinary calls take the new loop. A call that falls back to the old one has the right
    result, but on x86-64 the old loop stores the smallest int64 for 2**63 or more and the new one the
    largest. So cval is 1e300, and in each call some points lie outside of the input."""
    big = {"order": 1, "mode": "constant", "cval": 1e300, "prefilter": False}
    grid = {"mode": "grid-constant", "grid_mode": True}
    calls = {  # for the shape of the input, the shape of the output and the call
        "zoom": lambda n: ([2 * k for k in n], partial(ndimage.zoom, zoom=2, **grid)),
        "shift": lambda n: (n, partial(ndimage.shift, shift=1.5)),
        "scale": lambda n: (
            n,
            partial(ndimage.affine_transform, matrix=[1.5] * len(n)),
        ),
        "affine": lambda n: (
            n,
            partial(ndimage.affine_transform, matrix=np.eye(len(n)) + 0.4),
        ),
        "rotate": lambda n: (n, partial(ndimage.rotate, angle=30, reshape=False)),
        "map": lambda n: (
            n,
            partial(ndimage.map_coordinates, coordinates=1.3 * np.indices(n) + 0.2),
        ),
    }
    views = {
        "C": lambda n: np.zeros(n, np.int64),
        "F": lambda n: np.zeros(n, np.int64, order="F"),
        "gaps": lambda n: np.zeros([2 * k for k in n], np.int64)[
            (slice(None, None, 2),) * len(n)
        ],
        "backwards": lambda n: np.zeros(n, np.int64)[(slice(None, None, -1),) * len(n)],
    }
    todo = itertools.product(calls, TYPES, views, ((9, 20), (5, 6, 7)))
    for i, (name, letter, view, shape) in enumerate(todo):
        size, call = calls[name](shape)
        order = 1 + i // 2 % 5 if name == "zoom" else i // 2 % 6
        x = (np.arange(np.prod(shape)) % 5).reshape(shape).astype(letter)
        found = []
        for module in (old, new):
            use(module)
            y = views[view](size)
            call(x, output=y, **{**big, **call.keywords, "order": order})
            found.append(y)
        a, b = found
        at = a == LOWEST
        text = f"{name} of {letter} {shape}, order {order}, output {view}"
        if not at.any():
            raise ValueError(f"{text}: this does not show which loop ran")
        yield text, EQUAL if (b[at] == HIGHEST).all() else DIFFERENT


def casts(old, new, _seed, _count):
    """Numbers that the output type cannot hold, or only just, into rows with several steps."""
    big = [1e300, np.inf, *(2.0**k for k in (64, 63, 53, 40, 32, 31, 16, 15, 8, 7))]
    near = [2.0**64 - 2048, 2.0**64 + 4096, 2.0**63 - 1024, 2.0**63 + 2048, 2.0**40 + 3]
    near += [2.0**32 + 5, 2.0**32 - 0.5, 2.0**31 - 0.5, 300.7, 255.5, 255.4, 127.5, 1.5]
    line = np.array([*big, *near, *(-x for x in big + near), np.nan, -0.5, 0.5, 0.0])
    x = np.repeat(line[:, None], 37, 1)
    places = np.mgrid[: len(line), :37].astype(float)
    calls = {
        "shift": lambda y: ndimage.shift(x, 0, y, 0),
        "map_coordinates": lambda y: ndimage.map_coordinates(x, places, y, 0),
    }
    for (name, call), letter, step in itertools.product(
        calls.items(), TYPES, (1, 2, -1)
    ):
        found = []
        for module, dtype in itertools.product((old, new), (letter, "d")):
            use(module)
            y = np.zeros((len(line), 37 * abs(step)), dtype)[:, ::step]
            call(y)
            found.append(y)
        a, y, b, z = found
        yield f"{name} into {letter}, step {step}", judge(a, b, lambda y=y, z=z: (y, z))


CHECKS = {
    "random": random_calls,
    "empty": empty,
    "closed": closed,
    "edges": edges,
    "overlap": overlap,
    "shared": shared,
    "strides": strides,
    "loops": loops,
    "casts": casts,
}
if platform.machine() not in ("x86_64", "AMD64"):
    del CHECKS["loops"]


def compare(check, old, new, seed, count):
    """How many calls compare in which way, and the first ones that differ."""
    warnings.filterwarnings("ignore")
    np.seterr(all="ignore")
    found, bad = Counter(), []
    for text, verdict in CHECKS[check](load(old), load(new), seed, count):
        found[verdict] += 1
        if verdict == DIFFERENT and len(bad) < 3:
            bad.append(text)
    return found, bad


def equality(pool, pairs, count, seeds, wheel=True, leave=()):
    wrong, jobs = 0, []
    if "loops" not in CHECKS:
        print("loops: NOT RUN, only x86-64 shows which loop a call took")
    # Main's coordinates differ from those of the wheel only far outside, and casts has none.
    todo = [(*pair, tuple(c for c in CHECKS if c not in leave)) for pair in pairs]
    if wheel:
        todo += [("stock", new, ("casts",)) for _, new in pairs]
    for old, new, checks in todo:
        for check in checks:
            for seed in range(seeds if check in ("random", "closed") else 1):
                job = pool.submit(compare, check, old, new, seed, count)
                jobs.append((f"{new.name} against {Path(old).name}, {check}", job))
    for name, group in itertools.groupby(jobs, lambda j: j[0]):
        found, first = Counter(), []
        for _, job in group:
            counted, bad = job.result()
            found += counted
            first += bad
        print(
            f"{name}: {found.total()} calls, {found[DIFFERENT]} differ, "
            f"{found[OTHER_NAN]} keep another NaN, "
            f"{found[CAST]} differ only where 2**63 or more becomes int64",
            *first[:3],
            sep="\n    ",
            flush=True,
        )
        wrong += found[DIFFERENT]
    return wrong


def plant(folder, number):
    """The patched module with one error in its source."""
    name, old, new = DEFECTS[number]
    source = folder / f"src-{number}"
    shutil.copytree(BUILD / "tree-pass" / SOURCE, source)
    file = source / "ni_interpolation_lanes.c"
    text = file.read_text()
    if text.count(old) != 1:
        raise ValueError(f"{name}: {text.count(old)} times {old!r}")
    file.write_text(text.replace(old, new))
    cc = os.environ.get("CC", "gcc")
    flags = (BUILD / "flags").read_text().split()
    target = folder / f"{number}.o"
    subprocess.run(
        [cc, *flags, f"-I{source}", "-w", "-c", file, "-o", target], check=True
    )
    parts = sorted((BUILD / "obj-pass").glob("*.o"))
    parts = [target if p.name == "ni_interpolation_lanes.o" else p for p in parts]
    library = folder / f"{number}.so"
    subprocess.run([cc, "-shared", *parts, "-lm", "-o", library], check=True)
    return library


def defects(threads, count):
    """Each error runs in a process of its own, because some of them read outside of the arrays."""
    base = BUILD / "nd_image-main.so"

    def run_one(number):
        library = plant(Path(folder), number)
        options = "--calls", str(count), "--seeds", "1", "--jobs", "1"
        return subprocess.run(
            [sys.executable, "-B", __file__, "--pair", base, library, *options],
            capture_output=True,
            text=True,
            check=False,
        )

    missed = 0
    with (
        tempfile.TemporaryDirectory(dir=BUILD) as folder,
        ThreadPoolExecutor(threads) as pool,
    ):
        results = pool.map(run_one, range(len(DEFECTS)))
        for (name, _, _), done in zip(DEFECTS, results, strict=True):
            found = re.findall(r", (\w+): (\d+) calls, ([1-9]\d*) differ", done.stdout)
            how = ", ".join(f"{n} of {calls} {check}" for check, calls, n in found)
            if "BrokenProcessPool" in done.stderr:
                # The checks run and report in their order, so it was the first without a line.
                checks = [*CHECKS, "casts with the wheel"]
                how = f"crash in {checks[done.stdout.count(' calls, ')]}"
            missed += not how
            print(f"{name}: {'found, ' + how if how else 'MISSED'}", flush=True)
    print(f"{len(DEFECTS)} errors planted, {missed} missed")
    return missed


def compiled(folder, source, name, *options, link=()):
    """A module from all files of a source folder, built with the compiler that CC names."""
    cc, objects = os.environ["CC"], folder / name
    flags = [*(BUILD / "flags").read_text().split(), *options, "-w"]
    objects.mkdir()
    for file in sorted(source.glob("*.c")):
        target = objects / f"{file.stem}.o"
        subprocess.run(
            [cc, *flags, f"-I{source}", "-c", file, "-o", target], check=True
        )
    library = folder / f"nd_image-{name}.so"
    parts = sorted(objects.glob("*.o"))
    subprocess.run([cc, "-shared", *parts, "-lm", *link, "-o", library], check=True)
    return library


def reported(module, source):
    """The undefined behaviour in each call with an extreme stride: its kind and the line of the
    source. The sanitizer reports a place once in a process, so each call has a process of its own.
    """
    files = {p.name: p.read_text().splitlines() for p in source.glob("*.[ch]")}
    use(load(module))
    found = {}
    for text, call in strides_of_one():
        with tempfile.TemporaryFile("w+") as log:
            child = os.fork()
            if not child:
                code = 1
                try:
                    os.dup2(log.fileno(), 2)
                    call()
                    code = 0
                finally:
                    os._exit(code)
            if os.waitpid(child, 0)[1]:
                raise ValueError(f"{module.name} stopped: {text}")
            log.seek(0)
            reports = re.findall(
                r"([^/\s]+):(\d+):\d+: runtime error: (\w+ \w+)", log.read()
            )
            found[text] = {
                (kind, files[name][int(line) - 1].strip())
                for name, line, kind in reports
            }
    return found


def unexpected(found, usual):
    """What speaks against a build, from its reports and those of SciPy for the same calls. Also how
    often each of KNOWN was reported, and the calls where only this build has a report."""
    seen, bad = Counter(), {}
    for text, places in found.items():
        new = places - usual[text]
        fine = new & KNOWN if text.endswith("in the input") else set()
        seen.update(fine)
        for place in new - fine:
            bad.setdefault(place, []).append(text)
    wrong = [
        f"{len(some)} calls, {kind}: {line}, first {some[0]}"
        for (kind, line), some in sorted(bad.items())
    ]
    wrong += [f"not reported any more: {line}" for _, line in sorted(KNOWN - {*seen})]
    alone = [text for text, places in found.items() if places and not usual[text]]
    if not alone:
        wrong.append("no call any more where only the patch overflows")
    return wrong, seen, alone


def sanitized(threads, count):
    """What GCC's sanitizer reports: nothing in the checks of the patch, and for a call with an
    extreme stride only what SciPy has too or KNOWN names. The planted errors must be noticed."""
    # With -O1 GCC can fold a negation away before the sanitizer sees that it overflows.
    options = "-O0", "-g", "-fsanitize=undefined", "-fno-sanitize=alignment"
    link = "-fsanitize=undefined", "-static-libubsan", "-lpthread", "-ldl"
    with tempfile.TemporaryDirectory(dir=BUILD) as folder:
        folder = Path(folder)
        sources = {arm: BUILD / f"tree-{arm}" / SOURCE for arm in ("main", "pass")}
        for i, (name, old, new) in enumerate(SANITIZED):
            sources[name] = folder / f"src-{i}"
            shutil.copytree(sources["pass"], sources[name])
            file = sources[name] / "ni_interpolation_lanes.c"
            text = file.read_text()
            if text.count(old) != 1:
                raise ValueError(f"no place for: {name}")
            file.write_text(text.replace(old, new))
        with ThreadPoolExecutor(threads) as builds:
            jobs = {
                name: builds.submit(
                    compiled, folder, source, f"arm{i}", *options, link=link
                )
                for i, (name, source) in enumerate(sources.items())
            }
            made = {name: job.result() for name, job in jobs.items()}
        # The sanitizer reads this where a process begins, so it holds for all workers and not here.
        os.environ["UBSAN_OPTIONS"] = f"log_path={folder}/log"

        def checked(name, count, leave):
            """Calls that differ in the checks, and the reports by place."""
            with ProcessPoolExecutor(threads) as pool:
                pair = [(made["main"], made[name])]
                differ = equality(pool, pair, count, 1, wheel=False, leave=leave)
            files = list(folder.glob("log.*"))
            logs = "".join(p.read_text() for p in files)
            for file in files:
                file.unlink()
            return differ, Counter(
                re.findall(r"(ni_\w+\.c:\d+):\d+: runtime err", logs)
            )

        differ, places = checked("pass", count, ("strides",))
        print(f"the patch in the checks: {places.total()} reports {dict(places)}")
        usual = reported(made["main"], sources["main"])
        print(f"SciPy with extreme strides: {sum(map(bool, usual.values()))} calls")
        failed = differ + places.total()
        for name in ["pass", *(name for name, _, _ in SANITIZED[:-1])]:
            found = reported(made[name], sources[name])
            wrong, seen, alone = unexpected(found, usual)
            print(
                f"{name} with extreme strides: {sum(map(bool, found.values()))} of "
                f"{len(found)} calls, {len(alone)} where SciPy has none, "
                f"{len(wrong)} things that must not be",
                *wrong,
                sep="\n    ",
            )
            if name == "pass":
                for (kind, line), n in sorted(seen.items()):
                    print(f"    known, {n} calls, {kind}: {line}")
            failed += len(wrong) if name == "pass" else not wrong
        name = SANITIZED[-1][0]
        _, places = checked(name, 200, tuple(c for c in CHECKS if c != "random"))
        print(f"{name}: {places.total()} reports {dict(places)}")
    return failed + (not places)


def fused(pool, threads, count, seeds):
    """The two sources built with Clang, which may fuse a product and a sum in one expression."""
    if b"clang" not in subprocess.check_output([os.environ["CC"], "--version"]):
        raise ValueError("CC must name a Clang")
    with (
        tempfile.TemporaryDirectory(dir=BUILD) as folder,
        ThreadPoolExecutor(threads) as builds,
    ):
        folder = Path(folder)
        sources = {arm: BUILD / f"tree-{arm}" / SOURCE for arm in ("main", "pass")}
        sources["planted"] = folder / "src"
        shutil.copytree(sources["pass"], sources["planted"])
        file = sources["planted"] / "ni_interpolation_lanes.c"
        text = file.read_text()
        if text.count(TWO_STATEMENTS) != 1:
            raise ValueError("no place for the planted error")
        file.write_text(text.replace(TWO_STATEMENTS, ONE_EXPRESSION))
        jobs = {
            name: builds.submit(compiled, folder, sources[name.split("-")[0]], *options)
            for name, *options in (
                ("main", "main-clang"),
                ("pass", "pass-clang"),
                ("main-fma", "main-clang-fma", "-mfma"),
                ("pass-fma", "pass-clang-fma", "-mfma"),
                ("planted-fma", "planted-clang-fma", "-mfma"),
            )
        }
        made = {name: job.result() for name, job in jobs.items()}
        pairs = (made["main"], made["pass"]), (made["main-fma"], made["pass-fma"])
        wrong = equality(pool, pairs, count, seeds, wheel=False)
        planted = made["main-fma"], made["planted-fma"]
        found = equality(pool, [planted], count, 1, wheel=False)
        print(f"product and sum in one expression: {'found' if found else 'MISSED'}")
    return wrong + (not found)


def own(module):
    """SciPy's own tests of these functions on the patched module."""
    import pytest

    use(load(module))
    sys.modules[GROUPS] = ndimage._nd_image = _interpolation._nd_image
    tests = "scipy.ndimage.tests.test_interpolation"
    code = pytest.main(["-q", "-p", "no:cacheprovider", "--pyargs", tests])
    if ndimage._interpolation._nd_image.__file__ != str(module):
        raise ValueError("the tests ran another module")
    return int(code)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--defects", action="store_true")
    p.add_argument("--own", action="store_true")
    p.add_argument("--fused", action="store_true")
    p.add_argument("--sanitize", action="store_true")
    p.add_argument("--pair", nargs=2, type=Path, metavar=("OLD", "NEW"))
    p.add_argument("--calls", type=int, default=5000, help="random ones for each seed")
    p.add_argument("--seeds", type=int, default=6)
    p.add_argument("--jobs", type=int, default=2)
    a = p.parse_args()
    if a.own:
        sys.exit(own(BUILD / "nd_image-pass.so"))
    pairs = (
        [a.pair]
        if a.pair
        else [
            (BUILD / "nd_image-main.so", BUILD / f"nd_image-{x}.so")
            for x in ("pass", "pass-alt")
        ]
    )
    if a.sanitize:
        sys.exit(sanitized(a.jobs, a.calls) > 0)
    if a.defects:
        sys.exit(defects(a.jobs, a.calls) > 0)
    with ProcessPoolExecutor(a.jobs) as pool:
        if a.fused:
            bad = fused(pool, a.jobs, a.calls, a.seeds)
        else:
            bad = equality(pool, pairs, a.calls, a.seeds)
    sys.exit(bad > 0)


if __name__ == "__main__":
    main()
