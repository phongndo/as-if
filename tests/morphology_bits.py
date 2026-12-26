"""Compare the binary functions of scipy.ndimage, built with images packed into bits, with SciPy's own code.

Run with build/ndimage/venv/bin/python after benchmarks/scipy_ndimage/morphology.sh. Without a mode it
compares results, errors and every byte of all arguments: in random calls, in lines of 65 to 130
elements as structures, and in calls with a wrong argument. Small calls are also compared with a slow
reference that is written from SciPy's documentation. --defects plants an error at a time, and each must
be found. --own runs SciPy's own tests of ndimage on the patched code. --memory measures the
peak and --count the instructions of some calls. Both compare them with the records of the study.
--sanitize runs the patched C code under the address and undefined behavior sanitizers. --tool checks
unchanged_addresses.py, which finds the controls of the benchmark, with the real llvm-objdump.

documented.patch changes answers on purpose. A comparison with SciPy itself (main, or the wheel as stock)
leaves out the calls that it may change, and counts them.
"""

import argparse
import ctypes
import hashlib
import importlib.abc
import importlib.machinery
import importlib.util
import itertools
import json
import math
import os
import platform
import re
import resource
import shutil
import struct
import subprocess
import sys
import tempfile
import time
import types
import warnings
from collections import Counter
from collections.abc import Mapping, Sequence
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor
from concurrent.futures.process import BrokenProcessPool
from contextlib import contextmanager
from functools import partial
from pathlib import Path
from statistics import median
from typing import TYPE_CHECKING

os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["NIX_HARDENING_ENABLE"] = ""  # compile as morphology.sh does

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
BUILD = ROOT / "build/morphology"
PACKAGE = "scipy.ndimage"
# The Python file of each arm. "pass" packs images from FEWEST elements on, "bits" images of any
# size, and "bytes" does that with the loops that big-endian machines take.
ARMS = {"stock": "stock", "main": "stock", "again": "again"}
ARMS |= dict.fromkeys(("pass", "pass-alt", "bits", "bytes"), "pass")
TYPES = [np.dtype(t) for t in "?BHILQbhilqfd"]
OTHER_TYPES = [np.dtype(t) for t in "egF"]  # half, long double and complex are refused
SIZES = (*(1, 1, 2, 2, 3, 3, 4, 5, 5, 7, 8, 9, 12, 16, 17, 21, 31, 32, 33, 40, 61, 62, 63, 64, 65, 66, 67),
         *(100, 126, 127, 128, 129, 130, 191, 192, 193, 200, 300))  # fmt: skip
LINES = (5, 33, 63, 64, 65, 66, 127, 128, 129, 131, 200, 257)
FUNCTIONS = (*["erosion"] * 5, *["dilation"] * 5, *["fill_holes"] * 2, "opening", "closing", "propagation", "hit_or_miss")  # fmt: skip

C, PYTHON = "ni_morphology.c", "_morphology.py"
LOAD = "NI_Load##_name(char *pa, npy_intp stride, char *truth, int size)"
PATIENCE = (
    60  # seconds for the calls with one planted error; without one they take about 15
)
# name, check that finds it, file, old text, new text
DEFECTS = (
    ("border", "random", C, "!bdr_value == !invert ? 0", "!bdr_value ? 0"),
    ("padding", "random", C, "npy_intp pad = ndim ? reach[axis] : 0;", "npy_intp pad = ndim ? reach[axis] - (reach[axis] > 2) : 0;"),
    ("start of the string", "random", C, "image->start = 64 * (margin / 64 + 3);", "image->start = 64 * (margin / 64);"),
    ("length of the string", "random", C, "((image->start + end + margin) / 64 + 4);", "((image->start + end + margin) / 64);"),
    ("last word", "random", C, "image->last = (npy_intp)((image->start + end) / 64);", "image->last = (npy_intp)((image->start + end - 1) / 64);"),
    ("run of 66", "lines", C, "run->length < 64 &&", "run->length < 66 &&"),
    ("end of line", "random", C, "xx = (xx ^ flip ^ fill) & ~(npy_uint64)0 >> (64 - size);", "xx = xx ^ flip ^ fill;"),
    ("second word", "random", C, "bits[word + 1] ^= xx >> 1 >> (63 - shift);", ""),
    ("shift", "random", C, "result[word] &= NI_BITS_AT(from, word + offset, shift);", "result[word] &= from[word + offset] >> shift;"),
    ("fill over gaps", "random", C, "open &= open >> step;", ""),
    ("carry out", "random", C, "xx |= ((live + xx) ^ live) & live;", "xx |= (live + xx) ^ live;"),
    ("carry always", "random", C, "up |= distance <= -1 && -1 < distance + runs[jj].length;", "up = 1;"),
    ("fill always", "random", C, "down |= distance <= 1 && 1 < distance + runs[jj].length;", "down = 1;"),
    ("one round more", "random", C, "for (round = 1; size > 0", "for (round = 0; size > 0"),
    ("lowest part", "random", C, "for (part = 0; part < 3; part++, word++) {", "for (part = 1, word++; part < 3; part++, word++) {"),
    ("changes lost", "random", C, "next_changes[word] |= xx;", "next_changes[word] = xx;"),
    ("outside", "random", C, "if (outside && !border) {", "if (0) {"),
    ("never changed", "random", C, "*changed = any != 0;", "*changed = 0;"),
    ("origin", "random", C, "index[ii] = -(PyArray_DIMS(strct)[ii] / 2 + origins[ii]);", "index[ii] = -(PyArray_DIMS(strct)[ii] / 2 - origins[ii]);"),
    ("mask later", "random", C, "live = bits[word] & mask[word];", "live = bits[word];"),
    ("mask first", "random", C, "result[word] = (result[word] ^ bits[word]) & msk[word];", "result[word] = result[word] ^ bits[word];"),
    ("types", "random", C, "PyArray_TYPE(output) < 0 || PyArray_TYPE(output) > NPY_DOUBLE", "PyArray_TYPE(output) < 0 || PyArray_TYPE(output) > NPY_LONGDOUBLE"),
    ("runs unsorted", "random", C, "    NI_SortBitRuns(*runs, *run_count);\n", ""),
    ("spread", "random", C, "                    low |= low >> step | high << (64 - step);\n                    high |= high >> step;\n", "                    high |= high >> step;\n                    low |= low >> step | high << (64 - step);\n"),
    ("step", "random", C, "            step = step < length ? step : length;\n            for", "            step = step < 2 * length ? step : 2 * length;\n            for"),
    ("list", "random", C, "if (!next_changes[word])\n                        next_list[next_size++] = word;", "if (!next_changes[word] && xx != 1)\n                        next_list[next_size++] = word;"),
    ("negative", "random", C, "truth[ii] = ((_type *)pa)[ii] != 0;", "truth[ii] = ((_type *)pa)[ii] > 0; "),
    ("as byte", "random", C, "truth[ii] = *(_type *)(pa + ii * stride) != 0;", "truth[ii] = (npy_ubyte)*(_type *)(pa + ii * stride) != 0;"),
    ("mirrored", "random", C, "        truth[ii] = *(_type *)(pa + ii * stride) != 0; ", "        truth[ii] = *(_type *)(pa + ii * NI_ABS(stride)) != 0; "),
    ("true is one", "random", C, "xx = (((xx & low) + low) | xx) & ~low;", "xx = xx << 7 & ~low;"),
    ("high bit", "random", C, "xx = (((xx & low) + low) | xx) & ~low;", "xx = ((xx & low) + low) & ~low;"),
    ("short load", "random", C, "memcpy(truth, pp, size);", "memcpy(truth, pp, size - 1);"),
    ("long store", "random", C, "memcpy(pp, truth, size);", "memcpy(pp, truth, 64);"),
    ("short store", "random", C, "memcpy(pp, truth, size);", "memcpy(pp, truth, size - 1);"),
    ("stride", "random", C, "if (stride != 1 || (type", "if (stride > 2 || (type"),
    ("transposition", "random", C, "0x0000cccc0000ccccu", "0x0000cccc0000cc8cu"),
    ("line axis", "random", C, "        image->axes[kk] = image->axes[kk + 1];\n    image->axes[kk] = ii;", "        image->axes[kk] = image->axes[kk + 1];"),
    ("reflection", "random", C, "reflect ? -distance : distance", "distance"),
    ("bytes to bits", "bytes", C, "bits |= (npy_uint64)(bytes[ii] != 0) << ii;", "bits |= (npy_uint64)(bytes[ii] & 1) << ii;"),
    ("bits to bytes", "bytes", C, "bytes[ii] = (char)(bits >> ii & 1);", "bytes[ii] = (char)(bits >> (63 - ii) & 1);"),
    ("border at the limit", "sizes", C, "border = !bdr_value == !invert ? 0", "border = (!bdr_value == !invert) != (PyArray_SIZE(input) == NI_FEWEST_ELEMENTS) ? 0"),
    ("last element below the limit", "sizes", C, "for(jj = 0; jj < size; jj++) {\n        int pchange", "for(jj = 0; jj < size - (size > 60); jj++) {\n        int pchange"),
    ("reflection of few", "small", C, "reflected[jj] = ps[ssize - 1 - jj];", "reflected[jj] = ps[jj];"),
    ("origin of few", "small", C, "-origins[kk] - !(PyArray_DIM(strct, kk) & 1);", "-origins[kk];"),
    ("center of few", "small", C, "center = center * dim + dim / 2 + origins[kk];", "center = center * dim + dim / 2;"),
    ("last element of short axes", "sizes", C, "for(jj = 0; jj < size; jj++) {\n        int pchange", "for(jj = 0; jj < size - (size > 200); jj++) {\n        int pchange"),
    ("stride of 0", "fixed", C, "if (stride != 1 || (type", "if ((stride != 1 && stride != 0) || (type"),
    ("failed allocation", "memory", C, "if (!bits || (iterations != 1 && !lists)) {", "if (0) {"),
    ("only equal strides overlap", "shared", PYTHON, "(np.may_share_memory(input, output)\n", "(np.may_share_memory(input, output) and input.strides == output.strides\n"),
    ("narrow origin", "odd", PYTHON, "origin = [-oo - (1 - ss % 2) for", "structure, origin = structure[tuple([slice(None, None, -1)] * structure.ndim)], [oo - ss for"),
    ("mask overlaps", "random", PYTHON, "and np.may_share_memory(mask, output))", "and False)"),
    ("elements that share memory", "itself", C, " || !own_memory(output)", ""),
    ("image that shares memory", "repeated", C, "!own_memory(input) || ", ""),
    ("only neighbors share memory", "itself", C, "if (least < reach)", "if (least < PyArray_ITEMSIZE(array))"),
    ("stride 0 along a line", "repeated", C, "stride = strides[last];", "stride = strides[last] + !strides[last];"),
    ("axes not sorted", "huge", C, "(next < 0 || step < least)", "(next < 0)"),  # then plain images take the old loop
    ("structure overlaps", "shared", PYTHON, "or np.may_share_memory(structure, output)\n", "or False\n"),
    ("reflect once", "random", PYTHON, "                tmp_in, structure, mask, tmp_out,\n                border_value, origin, invert, reflect, 1)", "                tmp_in, structure, mask, tmp_out,\n                border_value, origin, invert, False, 1)"),
    ("count", "random", PYTHON, "if iterations >= 1 and not iterations & 1:", "if iterations >= 1 and iterations & 1:"),
    ("one negative axis", "axes", PYTHON, "        axes = _ni_support._check_axes(axes, np.ndim(input))\n", "        pass\n"),
    ("one negative axis", "odd", PYTHON, "        axes = _ni_support._check_axes(axes, np.ndim(input))\n", "        pass\n"),
    ("empty structure", "odd", PYTHON, "    if structure.size < 1:\n        raise RuntimeError('structure must not be empty')\n", ""),
)  # fmt: skip


def load(library, source):
    """A copy of scipy.ndimage._morphology that uses this build of _nd_image."""
    importlib.import_module(PACKAGE)
    name = f"{PACKAGE}._nd_image"
    loader = importlib.machinery.ExtensionFileLoader(name, str(library))
    spec = importlib.util.spec_from_file_location(name, library, loader=loader)
    if spec is None:
        raise ImportError(f"no module in {library}")
    compiled = importlib.util.module_from_spec(spec)
    loader.exec_module(compiled)
    module = types.ModuleType(f"{PACKAGE}._morphology")
    module.__package__ = PACKAGE
    exec(compile(source.read_text(), str(source), "exec"), module.__dict__)  # noqa: S102
    module.__dict__["_nd_image"] = compiled
    return module


def files(arm):
    return BUILD / f"nd_image-{arm}.so", BUILD / f"morphology-{ARMS[arm]}.py"


# The reference: one element after the other, by the words of the documentation. Where the center of an even side lies is what SciPy does. The documentation does not say it.


def reference(kind, x, structure, iterations=1, mask=None, border=0, origin=None):
    """x, structure and mask are arrays of bool. The centre of the structure is at n // 2 + origin."""
    if origin is None:
        origin = (0,) * len(structure.shape)
    centre = [n // 2 + o for n, o in zip(structure.shape, origin, strict=True)]
    points = [
        tuple(i - c for i, c in zip(p, centre, strict=True))
        for p in np.ndindex(structure.shape)
        if structure[p]
    ]
    dilation = kind == "dilation"

    def one(x):
        y = x.copy()
        for p in np.ndindex(x.shape):
            if mask is not None and not mask[p]:
                continue
            y[p] = not dilation
            for d in points:
                q = tuple(
                    a - b if dilation else a + b for a, b in zip(p, d, strict=True)
                )
                inside = all(0 <= a < n for a, n in zip(q, x.shape, strict=True))
                if (x[q] if inside else bool(border)) == dilation:
                    y[p] = dilation
                    break
        return y

    for count in itertools.count(1):
        y = one(x)
        if (x == y).all() or count == iterations:
            return y
        if count > 10000:
            raise ValueError("no end")
        x = y


# Random calls


class Memory:
    """The arrays of a call, all in one buffer, so that every byte that a call may write is compared."""

    def __init__(self, r):
        self.r, self.size, self.views, self.values = r, 64, {}, {}

    def add(self, name, shape, dtype, values):
        """An array with a random layout, and random bytes around it."""
        r, n, kind = self.r, len(shape), self.r.integers(14)
        order, step, sign, shift = list(range(n)), [1] * n, [1] * n, 0
        if kind in (0, 1):
            order.reverse()
        elif kind == 2:
            order = [int(k) for k in r.permutation(n)]
        elif kind == 3:
            step = [int(k) for k in r.integers(1, 4, n)]
        elif kind == 4:
            sign = [int(k) for k in r.choice([1, -1], n)]
        elif kind == 5 and dtype.itemsize > 1:
            dtype = dtype.newbyteorder()
        elif kind == 6 and dtype.itemsize > 1:
            shift = 1  # not aligned
        strides, extent = [0] * n, dtype.itemsize
        for k in reversed(order):
            strides[k] = extent * step[k]
            extent *= max(1, shape[k]) * step[k]
        start = (self.size + 63) // 64 * 64 + shift
        self.size = start + extent + 16
        if min(shape, default=1) > 0:
            start += sum(
                (m - 1) * s
                for m, s, d in zip(shape, strides, sign, strict=True)
                if d < 0
            )
        strides = tuple(s * d for s, d in zip(strides, sign, strict=True))
        self.views[name] = start, shape, strides, dtype
        self.values[name] = values

    def beside(self, name, other):
        """An array that begins one element before or after another one, or at the same place."""
        start, shape, strides, dtype = self.views[other]
        if not shape or min(shape) == 0:
            return False
        start += strides[self.r.integers(len(shape))] * int(
            self.r.choice([-1, 0, 0, 1])
        )
        ends = [(m - 1) * s for m, s in zip(shape, strides, strict=True)]
        low, high = (start + sum(f(0, e) for e in ends) for f in (min, max))
        if low < 0 or high + dtype.itemsize > self.size:
            return False
        self.views[name] = start, shape, strides, dtype
        return True

    def build(self):
        self.raw = np.empty(self.size, np.uint8)
        self.raw[:] = self.r.integers(0, 256, self.size, np.uint8)
        arrays = self.arrays(self.raw)
        for name, values in self.values.items():
            if values is not None:
                arrays[name][...] = values
        return self

    def copy(self):
        whole = np.empty(self.size + 64, np.uint8)
        raw = whole[-whole.ctypes.data % 64 :][: self.size]
        raw[:] = self.raw
        return raw

    def arrays(self, raw):
        return {
            k: np.ndarray(s, t, raw, at, st) for k, (at, s, st, t) in self.views.items()
        }


def random_type(r):
    some = OTHER_TYPES if r.random() < 0.01 else TYPES
    return some[r.integers(len(some))]


def random_shape(r):
    n = int(r.choice(7, p=[0.01, 0.19, 0.45, 0.23, 0.07, 0.03, 0.02]))
    most = r.choice([60, 600, 3000, 20000], p=[0.35, 0.35, 0.25, 0.05])
    while True:
        shape = tuple(int(k) for k in r.choice(SIZES, n))
        if np.prod(shape) <= most:
            return (*shape[:-1], 0) if n and r.random() < 0.004 else shape


def path(shape):
    """One path of width 1 that begins at the edge."""
    x = np.zeros(shape, bool)
    x[1:-1:2, 1:-1] = x[2:-2:4, -2] = x[4:-2:4, 1] = x[0, 1] = True
    return x


def random_truth(r, shape):
    kind, size = r.random(), int(np.prod(shape))
    if kind < 0.16:
        return np.full(shape, kind < 0.08)
    if kind < 0.3 and len(shape) == 2 and min(shape) > 4:
        return path(shape) ^ (r.random() < 0.5)
    if kind < 0.5 and size > 30:  # blobs
        x = r.standard_normal(shape)
        for axis in (*range(len(shape)),) * 3:
            x = x + np.roll(x, 1, axis) + np.roll(x, -1, axis)
        return x > r.normal() * x.std() * 0.5
    return np.asarray(r.random(shape) < r.choice([0.02, 0.1, 0.3, 0.5, 0.7, 0.9, 0.98]))


def dress(r, truth, dtype):
    """Values of this type that are true and false in many ways."""
    if dtype.kind == "b":  # also bytes that are neither 0 nor 1
        high = r.choice([1, 2, 128, 255], truth.shape) if r.random() < 0.15 else 1
        return np.asarray(truth * high, np.uint8).view(bool)
    if dtype.kind in "iu":
        info = np.iinfo(dtype)
        some = 1, 2, 127, 128, 255, 256, 65536, 2**31, 2**40, 2**63, -1, -128, -256
        some = *(k for k in some if info.min <= k <= info.max), info.max, info.min or 1
        high = np.array(some, dtype)
    elif dtype.kind == "c":
        high = np.array([1, 1j, 0.5], dtype)
    else:
        high = [1, 0.5, -0.25, 3e4, np.inf, -np.inf, np.nan, 256, 1e-3]
        info = np.finfo(dtype)
        high = np.append(
            np.array(high, dtype), [info.smallest_subnormal, info.max, -info.tiny]
        )
    values = (
        r.choice(high, truth.shape) if r.random() < 0.6 else np.ones(truth.shape, dtype)
    )
    low = np.zeros(truth.shape, dtype)
    if dtype.kind == "f":
        low = np.where(r.random(truth.shape) < 0.5, low, -low)
    return np.where(truth, values, low).astype(dtype)


def cross(n, reach=1):
    return np.asarray(np.abs(np.indices((3,) * n) - 1).sum(0) <= reach)


def random_structure(r, shape):
    kind, n = r.random(), len(shape)
    if kind < 0.2 or n == 0:
        return None if kind < 0.6 else np.asarray(kind < 0.9)
    if kind < 0.35:
        return cross(n, int(r.integers(1, n + 1)))
    if kind < 0.5:
        return np.ones(r.choice([1, 2, 3, 3, 4, 5, 7], n), bool)
    if kind < 0.58:
        reach, flat = int(r.integers(1, 6)), min(n, 2)
        disk = ((np.indices((2 * reach + 1,) * flat) - reach) ** 2).sum(0) <= reach**2
        return disk.reshape((1,) * (n - flat) + disk.shape)
    if kind < 0.66:
        sides = [1] * n
        sides[r.integers(n)] = int(r.choice(LINES))
        return np.ones(sides, bool) if r.random() < 0.5 else r.random(sides) < 0.8
    if kind < 0.76:
        return (
            np.ones(shape, bool)
            if min(shape) and r.random() < 0.6
            else np.zeros(r.integers(1, 4, n), bool)
        )
    if kind < 0.8:
        return r.random(shape) < 0.6 if min(shape) else None
    return r.random(r.choice([1, 2, 3, 3, 4, 5, 6, 9], n)) < r.choice(
        [0.1, 0.3, 0.5, 0.8]
    )


def line(r):
    """A few lone elements on a line, and a line as structure, so that a change in one iteration begins or
    ends at a border between words of 64."""
    length = int(
        r.choice(
            [63, 64, 65, 66, 67, 68, 70, 96, 126, 127, 128, 129, 130, 132, 140, 200]
        )
    )
    size = int(r.integers(length, 3 * length))
    x = np.ones(size, bool)
    for _ in range(r.integers(1, 4)):
        at = (
            64 * r.integers(size // 64 + 1)
            + r.choice([length // 2, -(length // 2), 0])
            + r.integers(-2, 3)
        )
        x[at % size if r.random() < 0.7 else r.integers(size)] = False
    shape = [(size,), (2, size), (size, 3)][r.integers(3)]
    sides = [size if k == size else 1 for k in shape]
    x = np.broadcast_to(x.reshape(sides), shape) ^ (r.random() < 0.5)
    return shape, x, np.ones([length if k == size else 1 for k in shape], bool)


def ends(step, x):
    """Whether steps until nothing changes come to an end. Without its centre a structure may alternate."""
    for _ in range(80):
        y = step(x)
        if (x == y).all():
            return True
        x = y
    return False


class Call:
    """A random call of a function, or None in `skip` if it is run."""

    def __init__(self, r, step):
        self.skip = self.shape = None
        name = str(r.choice(FUNCTIONS))
        shape, x, structure = random_shape(r), None, None
        lone = r.random() < 0.06
        if lone:
            shape, x, structure = line(r)
            name = str(r.choice(["erosion", "dilation"]))
        n = len(shape)
        x = random_truth(r, shape) if x is None else x
        dtype = np.dtype(bool) if r.random() < 0.5 else random_type(r)
        self.name, self.shape, self.x, self.memory = name, shape, x, Memory(r)
        self.memory.add("input", shape, dtype, dress(r, x, dtype))
        self.options = options = {}
        axes = list(range(n))
        if n > 1 and not lone and r.random() < 0.15:
            axes = [int(k) for k in r.permutation(n)[: r.integers(0, n + 1)]]
            given = tuple(k - n if r.random() < 0.3 else k for k in axes)
            options["axes"] = given[0] if len(axes) == 1 and r.random() < 0.5 else given
        # The structure has the axes in ascending order.
        order = sorted(axes)
        structure = (
            structure if lone else random_structure(r, [shape[k] for k in order])
        )
        sides = (3,) * len(axes) if structure is None else structure.shape
        if structure is not None:
            kind = r.choice([np.dtype(bool)] * 4 + [np.dtype(t) for t in "Bld"])
            self.memory.add(
                "structure", structure.shape, kind, dress(r, structure, kind)
            )
        real = cross(len(axes)) if structure is None else structure
        # The same with all axes of the image
        full = [1] * n
        for k, side in zip(order, sides, strict=True):
            full[k] = side
        self.structure, points = real.reshape(full), int(real.sum())
        table = np.prod(
            [min(a, b) for a, b in zip(shape, full, strict=True)], dtype=float
        )
        if table * max(points, 1) * (n + 1) * 8 > 3e7 or np.prod(shape) * points > 3e6:
            self.skip = "too large for the table of the old code"
            return
        # The origin has them in the order of the argument, or in ascending order if it names all.
        self.origin, owners = [0] * n, axes if len(axes) < n else order
        if r.random() < 0.35:
            for k in owners:
                self.origin[k] = int(
                    r.integers(-(full[k] // 2), (full[k] - 1) // 2 + 1)
                )
        origin = [self.origin[k] for k in owners]
        if any(origin) or r.random() < 0.1:
            given = origin if len(set(origin)) != 1 or r.random() < 0.5 else origin[0]
            options["origin1" if name == "hit_or_miss" else "origin"] = given
        centre = tuple(k // 2 + at for k, at in zip(full, self.origin, strict=True))
        centre = bool(self.structure[centre])
        self.iterations, brute = (
            (-1 if name in ("propagation", "fill_holes") else 1),
            False,
        )
        self.mask, self.border = None, int(name == "fill_holes")
        if name not in ("fill_holes", "hit_or_miss"):
            self.border = options["border_value"] = int(r.choice([0, 0, 1, 1, 7]))
            if r.random() < 0.4:
                self.mask, kind = (
                    random_truth(r, shape),
                    np.dtype(bool) if r.random() < 0.2 else random_type(r),
                )
                self.memory.add("mask", shape, kind, dress(r, self.mask, kind))
        if name in ("erosion", "dilation", "opening", "closing"):
            some = (
                [1, 2, 2, 3, 3, 4, -1]
                if lone
                else [1, 1, 1, 1, 2, 2, 3, 4, 5, 9, 70, -1, -1, -1, 0]
            )
            self.iterations = options["iterations"] = int(r.choice(some))
            brute = bool(r.random() < 0.15)
            if brute:
                options["brute_force"] = True
        shared = self.output(r)
        self.memory.build()
        if self.iterations < 1 and not centre:
            if name in ("opening", "closing"):
                self.skip = "may not end"
                return
            f = step.binary_erosion if name == "erosion" else step.binary_dilation
            start, mask = (
                (np.zeros_like(x), ~x) if name == "fill_holes" else (x, self.mask)
            )
            given = {"mask": mask, "origin": self.origin, "border_value": self.border}
            if not ends(lambda y: f(y, self.structure, **given), start):
                self.skip = "does not end"
                return
        later = self.iterations != 1 and centre and not brute
        self.touched = self.changed_answers(later, shared)
        # A dilation puts the origin on the wrong axis today, and can crash
        even = any(k % 2 == 0 for k in sides) and name not in ("erosion", "hit_or_miss")
        self.unordered = 1 < len(axes) < n and axes != order and even
        # Two errors of 1.18.1 that main has repaired
        longer = any(a > b for a, b in zip(full, shape, strict=True))
        out = self.memory.arrays(self.memory.raw).get("output")
        copied = out is not None and not (out.dtype.isnative and out.flags.aligned)
        self.repaired = self.iterations != 1 and (longer or copied)

    def output(self, r):
        """Give the call no output, a type or an array. Tells what the output may overwrite."""
        kind, memory = r.random(), self.memory
        if kind < 0.1:
            self.options["output"] = self.out = random_type(r)
        elif kind < 0.42:
            self.out = np.dtype(bool) if r.random() < 0.2 else random_type(r)
            memory.add("output", self.shape, self.out, None)
        elif kind < 0.72:
            same = memory.views.get("structure", (0, None))[1] == self.shape
            other = str(r.choice([k for k in memory.views if k != "structure" or same]))
            if r.random() < 0.4 and memory.beside("output", other):
                pass
            else:
                memory.views["output"] = memory.views[other]
            self.out = memory.views["output"][3]
            return True
        else:
            self.out = np.dtype(bool)
        return False

    def changed_answers(self, later, shared):
        """Whether documented.patch may change what the call returns or overwrites."""
        arrays = self.memory.arrays(self.memory.raw)
        mask, given = (
            arrays.get("mask"),
            [a.dtype.newbyteorder("=") for a in arrays.values()],
        )
        if any(t in OTHER_TYPES for t in (*given, self.out)):
            return True  # the lost error
        read = [arrays[k] for k in ("mask", "structure") if k in arrays]
        if shared and any(np.may_share_memory(a, arrays["output"]) for a in read):
            return True
        if not later or (mask is None and self.name != "fill_holes"):
            return False
        lost = mask is not None and ((mask != 0) != (mask.astype(np.int8) != 0)).any()
        return (
            self.out.char in "fd"
            or lost
            or (mask is not None and mask.dtype == np.int8)
        )

    def run(self, module):
        """What the call returns or raises, all bytes of its arrays, and the values of the result."""
        raw = self.memory.copy()
        arrays = self.memory.arrays(raw)
        options = dict(self.options)
        options |= {
            k: arrays[k] for k in ("structure", "mask", "output") if k in arrays
        }
        if self.name == "hit_or_miss" and "structure" in options:
            options["structure1"] = options.pop("structure")
        try:
            y = getattr(module, f"binary_{self.name}")(arrays["input"], **options)
        except Exception as error:  # noqa: BLE001 any error must be the same in both
            return (type(error).__name__, str(error)), raw.tobytes(), None
        nothing = y is None  # fill_holes with an array for the output
        y = arrays["output"] if nothing else y
        return (nothing, y.dtype.str, y.shape, y.strides, y.tobytes()), raw.tobytes(), y

    def small(self):
        work = np.prod(self.shape) * max(1, int(self.structure.sum()))
        return (
            self.name != "hit_or_miss"
            and work * (1 if self.iterations == 1 else 4) < 4000
            and self.iterations < 10
        )

    def expected(self):
        def one(kind, x, mask=self.mask):
            return reference(
                kind, x, self.structure, self.iterations, mask, self.border, self.origin
            )

        if self.name == "opening":
            return one("dilation", one("erosion", self.x))
        if self.name == "closing":
            return one("erosion", one("dilation", self.x))
        if self.name == "fill_holes":
            # An array for 0 dimensions as well, since a NumPy scalar has no byte order
            return np.asarray(~one("dilation", np.zeros_like(self.x), ~self.x))
        return one("erosion" if self.name == "erosion" else "dilation", self.x)

    def __str__(self):
        views = {k: (v[1], v[3].str) for k, v in self.memory.views.items()}
        return f"{self.name} {views} {self.options}"


def random_calls(old, new, seed, count):
    """In every pair of builds. Yields a text, whether both do the same, and what kind of call it was."""
    for i in range(count):
        call = Call(np.random.default_rng([seed, i]), old)
        if call.skip:
            yield str(call.name), True, [call.skip]
            continue
        if old.arm in ("stock", "main") and call.unordered:
            yield (
                str(call.name),
                True,
                ["left out, may crash today for the order of its axes"],
            )
            continue
        if old.arm == "stock" and call.repaired:
            yield (
                str(call.name),
                True,
                ["left out, an error of 1.18.1 that main has repaired"],
            )
            continue
        a, b = call.run(old), call.run(new)
        same, kinds = a[:2] == b[:2], ["compared"]
        if a[2] is None:
            kinds.append("raise")
        if old.arm in ("stock", "main") and call.touched:
            kinds = ["documented.patch may change it"]
            if not same:
                kinds.append("documented.patch changes it")
            same = True
        elif new.arm != "again" and b[2] is not None and call.small():
            kinds.append("compared with the reference")
            same = (
                same and b[2].tobytes() == call.expected().astype(b[2].dtype).tobytes()
            )
        yield f"[{seed}, {i}] {call}", same, kinds


def lines(old, new, _seed, _count):
    """One false element on a line, and a longer line as structure."""
    for length, at, iterations in itertools.product(
        (65, 66, 67, 70, 128, 130), range(300), (1, 2, 3)
    ):
        x, structure = np.ones(300, bool), np.ones(length, bool)
        x[at] = False
        a, b = (
            m.binary_erosion(x, structure, iterations=iterations, border_value=1)
            for m in (old, new)
        )
        yield f"{length} {at} {iterations}", a.tobytes() == b.tobytes(), ["compared"]


def sizes(old, new, seed, _count):
    """Images around both limits below which one iteration takes single elements.

    All shapes of up to three dimensions with about as many elements as the first that are
    packed, and images whose axes are all shorter than the second limit, or just not.
    """
    source = (BUILD / "pass/scipy/ndimage/src/ni_morphology.c").read_text()
    limit = re.search(r"^#define NI_FEWEST_ELEMENTS (\d+)$", source, re.MULTILINE)
    divisor = re.search(r"DIM\(input, ii\) < NI_FEWEST_ELEMENTS / (\d+)\)", source)
    if limit is None or divisor is None:
        raise ValueError("missing NI_FEWEST_ELEMENTS thresholds in ni_morphology.c")
    fewest, part = int(limit[1]), int(divisor[1])
    if fewest <= 3 or part == 0 or fewest // part <= 1:
        raise ValueError(f"invalid morphology size thresholds {fewest} and {part}")
    r = np.random.default_rng(seed)
    todo = []
    for size in range(fewest - 3, fewest + 4):
        parts = [k for k in range(1, size + 1) if size % k == 0]
        shapes: list[tuple[int, ...]] = [(size,), *((k, size // k) for k in parts)]
        shapes += [
            (j, k, size // j // k)
            for j, k in itertools.product(parts, parts)
            if size // j % k == 0
        ]
        kind = f"{'below' if size < fewest else 'from'} {fewest} elements"
        todo += [(shape, kind) for shape in shapes]
    # The limit for one iteration, and the length from which on an axis can become the fastest
    for edge in {fewest // part, 16}:
        for n in range(2, 7):
            for _ in range(8):
                shape = [int(k) for k in r.integers(1, edge if n < 4 else 5, n)]
                shape[r.integers(n)] = edge - 1
                todo.append((tuple(shape), f"no axis of {edge}"))
                shape[shape.index(edge - 1)] = int(edge + r.integers(2))
                todo.append((tuple(shape), f"an axis of {edge} or {edge + 1}"))
        for k, n in ((2, 8), (2, 10), (3, 6), (4, 5), (edge - 1, 3)):
            todo.append(((k,) * n, f"no axis of {edge}"))
    for (shape, kind), name, border in itertools.product(
        todo, ("erosion", "dilation", "opening", "hit_or_miss"), (0, 1)
    ):
        sides = r.integers(1, 5 if len(shape) < 5 else 3, len(shape))
        structure = r.random(sides) < 0.8
        structure[tuple(k // 2 for k in sides)] = True
        x = r.random(shape) < r.choice([0.1, 0.5, 0.9])
        origin = tuple(int(r.integers(-(k // 2), (k - 1) // 2 + 1)) for k in sides)
        call = {
            "structure": structure,
            "origin": origin,
            "border_value": border,
            "mask": r.random(shape) < 0.8,
        }
        if name == "hit_or_miss":
            call = {"structure1": structure, "origin1": origin}
        elif border:
            del call["mask"]
        a, b = (getattr(m, f"binary_{name}")(x, **call) for m in (old, new))
        yield f"{name} {shape} {call}", a.tobytes() == b.tobytes(), [kind]


def no_memory(_old, new, _seed, _count):
    """An allocation in the C code that fails must raise MemoryError, and the next call must be right."""
    # So large that each array of the C code comes from the system: 64 MiB of bits, 32 of lists
    x, y = (np.zeros((1 << 13, 1 << 14), bool) for _ in range(2))
    small = np.random.default_rng(1).random((40, 40)) < 0.7
    want = new.binary_erosion(small, iterations=2).tobytes()
    least, most = resource.getrlimit(resource.RLIMIT_AS)
    for what, iterations, room in (
        ("bits", 1, 40),
        ("bits", 3, 40),
        ("lists", 3, 80),
        ("lists", -1, 80),
    ):
        text = Path("/proc/self/status").read_text()
        size = next(
            int(row.split()[1]) for row in text.splitlines() if row.startswith("VmSize")
        )
        resource.setrlimit(resource.RLIMIT_AS, ((size << 10) + (room << 20), most))
        try:
            new.binary_erosion(x, iterations=iterations, output=y)
            good = False
        except MemoryError:
            good = True
        finally:
            resource.setrlimit(resource.RLIMIT_AS, (least, most))
        yield (
            f"no memory for {what}, {iterations} iterations",
            good,
            [f"no memory for {what}"],
        )
        again = new.binary_erosion(small, iterations=2).tobytes() == want
        yield f"the call after no memory for {what}", again, ["the call after it"]


def huge_arrays(old, new, _seed, _count):
    """The C function on arrays that claim more memory than there is, with sizes whose products do not fit into 64 bits.

    It must raise MemoryError and compute no such product, which --sanitize sees. The
    functions in Python ask for memory of that size first. An axis of length 1 may have
    any stride.
    """
    byte, erosion = np.zeros(1, bool), new._nd_image.binary_erosion

    def view(array, shape, strides):
        described = {
            "version": 3,
            "typestr": "|b1",
            "data": (array.ctypes.data, False),
            "shape": shape,
            "strides": strides,
        }
        return np.asarray(types.SimpleNamespace(__array_interface__=described))

    x = np.random.default_rng(1).random((1, 200)) < 0.7
    for iterations in (1, 3):
        want = new.binary_erosion(x, iterations=iterations).tobytes()
        same = view(x, x.shape, (-(2**63), 1))
        found = new.binary_erosion(same, iterations=iterations).tobytes()
        text = f"stride of -2^63 on an axis of length 1, {iterations} iterations"
        yield text, found == want, ["any stride on an axis of length 1"]
        y = np.zeros(x.shape, bool)
        same = view(y, y.shape, (-(2**63), 1))
        cross = np.array([[0, 1, 0], [1, 1, 1], [0, 1, 0]], bool)
        erosion(x, cross, None, same, 0, (0, 0), 0, 0, iterations)
        text = f"{text}, of the output"
        yield text, y.tobytes() == want, ["any stride on an axis of length 1"]
        # An ordinary slice can have that stride: 2^60 elements of 8 bytes
        wide, y = (np.zeros((200, 3)) for _ in range(2))
        wide[:, :1] = x.T
        image, narrow = wide[:, :: 2**60], y[:, :: 2**60]
        new.binary_erosion(image, iterations=iterations, output=narrow)
        right = image.strides[1] == narrow.strides[1] == -(2**63)
        same = right and (narrow != 0).tobytes() == want and not y[:, 1:].any()
        text = f"slices of one column with a step of 2^60, {iterations} iterations"
        yield text, same, ["any stride on an axis of length 1"]
    # SciPy marks a place outside of the image by the longest side times the largest stride, plus 1.
    # Here that wraps to 1, which is also the step to the next element, so SciPy finds no neighbor.
    # The old loop in the patched code would not find it either, so this shows which loop runs.
    ones = np.ones((1, 2, 64), bool)
    x = view(ones, ones.shape, (2**58, 64, 1))
    for iterations in (1, 3):
        want = np.zeros(ones.shape, bool)
        want[..., iterations:-iterations] = True
        call = {"structure": np.ones((1, 1, 3), bool), "iterations": iterations}
        text = f"stride of 2^58 on an axis of length 1, {iterations} iterations"
        same = new.binary_erosion(x, **call).tobytes() == want.tobytes()
        yield text, same, ["any stride on an axis of length 1"]
        if old.arm in ("stock", "main", "again"):
            wrong = not old.binary_erosion(x, **call).any()
            yield f"{text}, {old.arm}", wrong, ["a stride that SciPy gets wrong"]
    for shape in (
        (2**30, 2**30, 2, 2),
        (2**31, 2**32 - 1),
        (2**32 - 1, 2**31),
        (2**63 - 1,),
    ):
        n = len(shape)
        # Nothing may be read or written, since these elements have no memory. With strides of 0
        # one iteration would take the old loop, which goes through all of them.
        x = view(byte, shape, tuple(math.prod(shape[k + 1 :]) for k in range(n)))
        structure = np.ones((3,) * n, bool)
        for iterations, reflect in ((1, 0), (1, 1), (3, 0)):
            try:
                erosion(x, structure, None, x, 0, (0,) * n, 0, reflect, iterations)
                good = False
            except MemoryError:
                good = True
            text = f"{shape}, {iterations} iterations, reflect {reflect}"
            yield text, good, ["more elements than fit"]


def layout(r, shape, size):
    """Strides with the axes in a random order, gaps and both signs. Also the bytes in front of the first element and in all."""
    strides, span = [0] * len(shape), size
    for k in r.permutation(len(shape)):
        strides[k] = span * int(r.choice([1, 1, 2, 3]))
        span = strides[k] * shape[k]
    whole = size + sum((m - 1) * s for m, s in zip(shape, strides, strict=True))
    strides = [int(s * r.choice([1, 1, -1])) for s in strides]
    front = sum((1 - m) * s for m, s in zip(shape, strides, strict=True) if s < 0)
    return tuple(strides), front, whole


def random_views(r):
    """Input, output, mask and structure in one small buffer, each with strides of its own, so that they meet in part."""
    n = int(r.integers(1, 4))
    shape = (9999,)
    while (
        np.prod(shape) > 2000
    ):  # the old code needs seconds for a structure as large as a larger image
        shape = tuple(int(k) for k in r.choice([1, 2, 3, 5, 8, 9, 17, 31, 33], n))
    shapes = {"input": shape, "output": shape}
    if r.random() < 0.5:
        shapes["mask"] = shape
    if r.random() < 0.5:
        shapes["structure"] = (
            tuple(int(k) for k in r.integers(1, 5, n)) if r.random() < 0.8 else shape
        )
    places = {}
    for name, sides in shapes.items():
        dtype = np.dtype(r.choice(["?", "?", "?", "B", "h", "f"]))
        places[name] = sides, dtype, *layout(r, sides, dtype.itemsize)
    size = max(p[-1] for p in places.values())
    size += int(r.integers(0, size // 2 + 2))
    views = {
        k: (int(r.integers(0, size - whole + 1)) + front, sides, strides, dtype)
        for k, (sides, dtype, strides, front, whole) in places.items()
    }
    same = {
        1: ("output", "mask"),
        2: ("mask", "input"),
        3: ("output", "structure"),
    }.get(int(r.integers(8)))
    if same and same[1] in views and views[same[1]][1] == shape:
        views[same[0]] = views[same[1]]
    elif same and same[1] in views:  # the structure is a corner of the output
        start, _, strides, dtype = views["output"]
        if all(a <= b for a, b in zip(shapes["structure"], shape, strict=True)):
            views["structure"] = start, shapes["structure"], strides, dtype
    return size, views


def chosen_views():
    """Rows of one table that meet in part, with one and two rows between them, below and above the size for bits."""
    for width in (3, 40):
        b = np.empty((34, width), np.uint8).view(bool)
        rows, other, square = b[14:31], b[0:34:2], b[: min(34, width), : min(34, width)]
        for some in (
            {"input": rows, "output": other}, {"input": other, "output": rows}, {"input": rows, "output": b[13:30]},
            {"input": rows, "output": rows[::-1]}, {"input": rows, "output": rows[:, ::-1]}, {"input": square, "output": square.T},
            {"input": rows, "output": other, "mask": other}, {"input": rows, "output": other, "mask": b[:17]},
            {"input": rows, "output": rows, "mask": rows}, {"input": b[:17], "output": other, "structure": other[1:4, :3]},
            {"input": rows, "output": other, "mask": other[::-1], "structure": other[2:7:2, :2]},
        ):  # fmt: skip
            yield (
                b.size,
                {
                    k: (a.ctypes.data - b.ctypes.data, a.shape, a.strides, a.dtype)
                    for k, a in some.items()
                },
            )


def shared_memory(old, new, seed, _count):
    """The result must be that of separate arrays, and no other byte of the buffer may change."""
    r = np.random.default_rng(seed)
    names = (
        "erosion",
        "dilation",
        "opening",
        "closing",
        "propagation",
        "fill_holes",
        "hit_or_miss",
    )
    some = (
        {"iterations": 1},
        {"iterations": 2},
        {"iterations": 5},
        {"iterations": -1},
        {"iterations": 3, "brute_force": True},
    )
    todo = [
        (*views, name, more)
        for views in chosen_views()
        for name in names
        for more in (some if name in names[:4] else ({},))
    ]
    for _ in range(8000):
        name = names[r.integers(len(names))]
        todo.append(
            (
                *random_views(r),
                name,
                some[r.integers(len(some))] if name in names[:4] else {},
            )
        )
    for size, views, name, more in todo:
        raw = (r.random(size) < r.choice([0.3, 0.6, 0.9])) * r.choice(
            [1, 1, 2, 255], size
        ).astype(np.uint8)
        views = {k: v for k, v in views.items() if k != "mask" or name not in names[5:]}

        def arrays(buffer, views=views):
            return {
                k: np.ndarray(s, t, buffer, at, st)
                for k, (at, s, st, t) in views.items()
            }

        given = arrays(raw)
        if "structure" in given:  # with a true centre every call ends
            given["structure"][tuple(k // 2 for k in given["structure"].shape)] = True
        meets = {
            k: np.may_share_memory(a, given["output"])
            for k, a in given.items()
            if k != "output"
        }
        documented = (
            meets.get("mask")
            or meets.get("structure")
            or ("mask" in given and more.get("iterations", -1) != 1)
        )
        if old.arm == "main" and (
            documented or (name == "fill_holes" and given["output"].dtype.char == "f")
        ):
            yield name, True, ["left out, documented.patch may change it"]
            continue

        def call(module, arguments, name=name, more=more):
            options = (
                dict(arguments)
                | more
                | ({} if name in ("fill_holes", "hit_or_miss") else {"border_value": 1})
            )
            if name == "hit_or_miss" and "structure" in options:
                options["structure1"] = options.pop("structure")
            y = getattr(module, f"binary_{name}")(**options)
            return arguments["output"] if y is None else y

        apart = {k: a.copy() for k, a in given.items()}
        want = raw.copy()
        arrays(want)["output"][...] = call(old, apart)
        found = []
        for module in (old, new):
            buffer = raw.copy()
            call(module, arrays(buffer))
            found.append(buffer.tobytes() == want.tobytes())
        kinds = [f"output meets {k}" for k, v in meets.items() if v] or ["separate"]
        yield f"{name} {more} {views}", all(found), kinds
    if old.arm != "main":  # there this call never ends
        for module in (old, new):
            yield (
                f"own structure, {module.arm}",
                own_structure_of(module),
                ["output is the structure, until nothing changes"],
            )


Axes = tuple[int, ...]


def shared_output(old, new, seed, _count):
    """One iteration at a time into an output whose own elements share memory, as as_strided makes it.

    The value written last stays, and it must be the one that SciPy writes last. The new loop
    goes along an axis that depends on the image, so these images have their longest axis at any
    place, and lie in memory in any order.
    """
    r = np.random.default_rng(seed)
    todo: list[tuple[Axes, Axes, Axes, Sequence[int], str, str, dict[str, int]]] = [
        ((32, 2), (0, 1), (1, 1), (1, 1), "?", "erosion", {})
    ]
    for _ in range(6000):
        n = int(r.integers(1, 4))
        shape = tuple(int(k) for k in r.choice([1, 2, 3, 5, 9, 17, 20, 33], n))
        whole = np.cumprod((1, *shape[:0:-1]))[::-1]  # the steps of an array in C order
        steps = [int(r.choice([0, 1, 2, k, k, k - 1, k // 2])) for k in whole]
        some = {}, {"iterations": 3, "brute_force": True}
        name = ("erosion", "dilation", "opening", "hit_or_miss")[r.integers(4)]
        more = {} if name == "hit_or_miss" else some[r.integers(2)]
        order = tuple(int(k) for k in r.permutation(n))
        signs = tuple(int(k) for k in r.choice([1, 1, -1], n))
        kind = str(r.choice(list("???bHfd")))
        todo.append((shape, order, signs, steps, kind, name, more))
    for i, (shape, order, signs, steps, kind, name, more) in enumerate(todo):
        x = r.random(shape) < 0.7
        x = x.transpose(order).copy().transpose(np.argsort(order))
        x = x[tuple(slice(None, None, s) for s in signs)]
        structure = r.random([int(k) for k in r.integers(1, 4, len(shape))]) < 0.8
        structure[tuple(k // 2 for k in structure.shape)] = True
        if i == 0:  # a reviewer's example
            x, structure = np.zeros(shape, bool), np.ones((1, 1), bool)
            x[1, 0] = True
        given = {"structure1" if name == "hit_or_miss" else "structure": structure}
        if name != "hit_or_miss" and r.random() < 0.3:
            given["mask"] = r.random(shape) < 0.8
        size = 1 + sum((k - 1) * s for k, s in zip(shape, steps, strict=True))
        found = []
        for module in (old, new):
            raw = np.zeros(size, kind)
            strides = [s * raw.itemsize for s in steps]
            y = np.lib.stride_tricks.as_strided(raw, shape, strides)
            getattr(module, f"binary_{name}")(x, **given, **more, output=y)
            found.append(raw.tobytes())
        places = np.tensordot(steps, np.indices(shape), 1)
        shared = len(np.unique(places)) < places.size
        kinds = ["elements share memory" if shared else "own memory"]
        text = f"{name} {shape} {more} {kind}, steps {steps}, image {order} {signs}"
        if old.arm in ("main", "stock") and "mask" in given and more:
            yield text, True, ["left out, documented.patch may change it"]
            continue
        yield text, found[0] == found[1], kinds
    yield from until_nothing_changes(old, new, r)


def until_nothing_changes(old, new, r):
    """Calls that repeat one iteration in Python until nothing changes, into such an output.

    That is a structure whose center is false, or brute_force. Some never end, today as well. So
    both modules get at most 200 calls of the C function, and must make the same number.
    """

    class Stop(Exception):
        pass

    def steps(module, name, x, y, options):
        compiled, count = module._nd_image, 0

        def one(*given):
            nonlocal count
            if module is new and given[-1] != 1:  # all iterations in one call
                raise Stop("in C")
            if count == 200:
                raise Stop("goes on")
            count += 1
            return compiled.binary_erosion(*given)

        module._nd_image = types.SimpleNamespace(binary_erosion=one)
        try:
            getattr(module, f"binary_{name}")(x, iterations=-1, output=y, **options)
        except Stop as why:
            return count, str(why)
        finally:
            module._nd_image = compiled
        return count, "ends"

    # The two smallest calls that a review found to end with SciPy's loop only
    first = (
        (2, 8, 4),
        (-1, -8, -4),
        (3, 2, 2),
        "dilation",
        {"origin": (1, 0, -1)},
        0.5,
    )
    second = ((65,), (0,), (2,), "erosion", {"brute_force": True}, 1)
    todo: list[
        tuple[Axes, Sequence[int], Axes, str, Mapping[str, int | Axes], float, str]
    ] = [(*case, "?") for case in (first, second) for _ in range(150)]
    for _ in range(1500):
        n = int(r.integers(1, 4))
        shape = tuple(int(k) for k in r.choice([1, 2, 3, 4, 8, 17], n))
        whole = np.cumprod((1, *shape[:0:-1]))[::-1]
        shares = [
            int(r.choice([0, 1, k, k - 1, k // 2]) * r.choice([1, 1, -1]))
            for k in whole
        ]
        options = {
            "brute_force": bool(r.integers(2)),
            "border_value": int(r.integers(2)),
        }
        sides = tuple(int(k) for k in r.integers(1, 4, n))
        name = ("erosion", "dilation")[r.integers(2)]
        todo.append(
            (shape, shares, sides, name, options, 0.5, str(r.choice(list("??bd"))))
        )
    for shape, strides, sides, name, options, true, kind in todo:
        x, structure = (
            r.random(shape) < r.choice([0.2, 0.5, 0.8]),
            r.random(sides) < true,
        )
        low = sum(min(0, (k - 1) * s) for k, s in zip(shape, strides, strict=True))
        size = 1 + sum((k - 1) * abs(s) for k, s in zip(shape, strides, strict=True))
        found = []
        for module in (new, old):
            raw = np.zeros(size, kind)
            by = [s * raw.itemsize for s in strides]
            y = np.lib.stride_tricks.as_strided(raw[-low:], shape, by)
            count, end = steps(module, name, x, y, {**options, "structure": structure})
            if end == "in C":  # the page names that such a result can differ
                break
            found.append((count, end, raw.tobytes()))
        else:
            text = f"{name} {shape} {strides} {sides} {options} {kind}, until nothing changes"
            ways = f"calls of the C function: {found[1][:2]} and {found[0][:2]}"
            yield (
                f"{text}, {ways}",
                found[0] == found[1],
                [f"repeated in Python, {found[1][1]}"],
            )


def repeated_elements(old, new, seed, _count):
    """The C function on images and masks with stride 0 along one, some or all axes, as np.broadcast_to makes them.

    SciPy copies such an image first. But when it repeats one iteration in Python, every second
    step reads the output of the caller, and that can have any strides. If all are 0, the table of
    SciPy is wrong: it takes the neighbors with a coordinate of 1 for places outside. The bytes and
    the answer whether anything changed must be those of the old loop all the same. The masks go
    to the new loop as they are.
    """
    r = np.random.default_rng(seed)

    def view(kind, shape, share):
        """Its elements have other elements next to them in memory, or stand for a whole axis."""
        steps, reach = [0] * len(shape), 1
        for k in r.permutation(len(shape)):
            if not share or r.random() < 0.5:
                steps[k] = reach * int(r.choice([1, 2]))
                reach = steps[k] * shape[k]
        steps = [int(s * r.choice([1, 1, -1])) for s in steps]
        low = sum(min(0, (k - 1) * s) for k, s in zip(shape, steps, strict=True))
        size = 2 + sum((k - 1) * abs(s) for k, s in zip(shape, steps, strict=True))
        raw = (r.random(size) < r.choice([0.3, 0.7])).astype(kind)
        by = [s * raw.itemsize for s in steps]
        return np.lib.stride_tricks.as_strided(raw[-low:], shape, by)

    for _ in range(4000):
        n = int(r.integers(1, 5))
        shape = (9999,)
        while np.prod(shape) > 5000:
            shape = tuple(int(k) for k in r.choice([1, 2, 3, 5, 9, 17, 40, 70], n))
        x = view(str(r.choice(list("???bHfd"))), shape, r.random() < 0.5)
        mask = (
            view(str(r.choice(list("?bd"))), shape, True) if r.random() < 0.5 else None
        )
        structure = r.random([int(k) for k in r.integers(1, 4, n)]) < 0.7
        origin = [int(r.integers(-(k // 2), (k - 1) // 2 + 1)) for k in structure.shape]
        border, invert = int(r.integers(2)), int(r.integers(2))
        found = []
        # SciPy's function is told whether the center is true, the other one looks itself.
        center = tuple(k // 2 + o for k, o in zip(structure.shape, origin, strict=True))
        for module, last in ((old, (int(structure[center]), 0)), (new, (0, 1))):
            y = np.zeros(shape, bool)
            changed = module._nd_image.binary_erosion(
                x, structure, mask, y, border, origin, invert, *last
            )
            found.append((bool(changed), y.tobytes()))
        answer, content = (a == b for a, b in zip(*found, strict=True))
        zeros = x.strides.count(0)
        kind = "all axes" if zeros == n else "some axes" if zeros else "no axis"
        text = f"{shape} {x.strides} {x.dtype} {origin} {border} {invert}, mask {mask is not None}"
        kinds = [f"image with stride 0 on {kind}"]
        yield (
            f"{text}, same answer {answer}, same bytes {content}",
            answer and content,
            kinds,
        )


def fixed_arrays(old, new, seed, _count):
    """Arrays that cannot be written, and arrays with stride 0, in which one row stands for many. The result must be that of plain copies."""
    r = np.random.default_rng(seed)
    names = (
        "erosion",
        "dilation",
        "opening",
        "closing",
        "propagation",
        "fill_holes",
        "hit_or_miss",
    )

    def array(shape, centre=False):
        """Read-only, with stride 0 along some axes in two of three cases."""
        repeated = r.random(len(shape)) < r.choice([0, 0.5, 1])
        base = r.random(
            [1 if k else m for k, m in zip(repeated, shape, strict=True)]
        ) < r.choice([0.4, 0.7, 0.9])
        if centre:  # then every call ends
            base[tuple(k // 2 for k in base.shape)] = True
        base = dress(r, base, np.dtype(r.choice(["?", "?", "B", "b", "h", "d"])))
        base.flags.writeable = False
        return np.broadcast_to(base, shape)

    for _ in range(5000):
        name, n = names[r.integers(len(names))], int(r.integers(1, 4))
        shape = (9999,)
        while np.prod(shape) > 2000:
            shape = tuple(int(k) for k in r.choice([1, 2, 3, 5, 9, 17, 64, 65, 130], n))
        given, options = {"input": array(shape)}, {}
        if r.random() < 0.7:
            key = "structure1" if name == "hit_or_miss" else "structure"
            given[key] = array(tuple(int(k) for k in r.integers(1, 5, n)), centre=True)
        if name not in names[5:]:
            options["border_value"] = int(r.integers(2))
            if r.random() < 0.8:
                given["mask"] = array(shape)
        if name in names[:4]:
            options["iterations"] = int(r.choice([1, 1, 2, 5, -1]))
            options["brute_force"] = bool(
                r.random() < 0.2 and options["iterations"] > 0
            )
        before = [a.tobytes() for a in given.values()]
        plain = getattr(old, f"binary_{name}")(
            **{k: a.copy() for k, a in given.items()}, **options
        )
        found = [getattr(m, f"binary_{name}")(**given, **options) for m in (old, new)]
        same = all(y.tobytes() == plain.tobytes() for y in found) and before == [
            a.tobytes() for a in given.values()
        ]
        kinds = [
            "read-only",
            *(
                f"stride 0 in {k.rstrip('1')}"
                for k, a in given.items()
                if any(
                    s == 0 and m > 1 for s, m in zip(a.strides, a.shape, strict=True)
                )
            ),
        ]
        yield (
            f"{name} {options} { {k: (a.shape, a.strides, a.dtype.str) for k, a in given.items()} }",
            same,
            kinds,
        )


def odd_arguments(old, new, seed, _count):
    """Calls with one wrong or unusual argument, and structures with another number of dimensions."""
    r = np.random.default_rng(seed)
    x, image = r.random((5, 6)) < 0.6, np.ones((3, 3), bool)
    wrong = [
        {"iterations": 1.5}, {"iterations": "one"}, {"iterations": np.int64(2)}, {"iterations": True},
        {"axes": 2}, {"axes": (0, 0)}, {"axes": 0.5}, {"axes": (0, 2)}, {"axes": -3}, {"axes": (1, 0)}, {"axes": ()},
        *({"axes": k, "structure": np.ones(3, bool)} for k in (0, 1, -1, -2, (1,), (-1,), [1], np.int64(1), 2, -3)),
        {"axes": -1, "structure": None}, {"axes": (1, 0), "origin": (1, 0)}, {"structure": [[1, 1, 0], [0, 1, 0]]},
        {"structure": np.ones((3, 3)).tolist()}, {"input": x.tolist()}, {"mask": x.tolist()}, {"brute_force": 1},
        {"border_value": -1}, {"border_value": 256}, {"border_value": True}, {"origin": np.array([1, -1])}, {"output": "int32"},
        {"origin": (0, 0, 0)}, {"origin": (0,)}, {"origin": 0.5}, {"mask": np.ones(5, bool)},
        {"output": np.zeros((6, 5), bool)}, {"output": np.zeros((5, 6), complex)}, {"output": np.complex64},
        {"output": np.float16}, {"output": np.zeros((5, 6), np.longdouble)}, {"output": "x"},
        {"border_value": "one"}, {"border_value": 0.5}, {"structure": np.zeros((0, 3), bool)},
        {"structure": np.ones((3, 3), bool), "axes": 0}, {"structure": np.ones(3, bool), "axes": 1},
        # Numbers of narrow types, where the arithmetic with the sides of the structure may wrap
        *({"origin": t(k)} for t, k in ((np.uint8, 0), (np.uint64, 0), (np.int8, 1), (np.int8, -1), (np.int64, 1), (np.bool_, 0))),
        {"origin": (np.uint8(0), np.int16(1))}, {"origin": np.int8(0), "structure": np.ones((257, 1), bool)},
        *({"origin": (0, np.int8(k)), "structure": np.ones((1, 255), bool)} for k in (-1, 0, 1)),
        {"iterations": np.int8(3)}, {"iterations": np.uint8(2)}, {"iterations": 2**31 - 1}, {"iterations": 1 - 2**31},
        {"border_value": np.int8(-1)}, {"border_value": np.uint8(255)}, {"border_value": np.float32(1)}, {"border_value": 2**31},
        {"brute_force": np.True_}, {"brute_force": "yes"}, {"axes": np.int8(-1), "structure": np.ones(3, bool)},
        {"input": x + 1j}, {"input": np.array(["a"])}, {"input": x.astype(object)},
        *({"input": r.random((5,) * n) < 0.7, "structure": np.ones((3,) * k, bool)} for n in range(4) for k in range(4)),
    ]  # fmt: skip
    names = "erosion", "dilation", "opening", "closing", "propagation", "fill_holes"
    for name, given in itertools.product(names, wrong):
        for more in (
            ({"iterations": 1}, {"iterations": 3}) if name in names[:4] else ({},)
        ):
            options = {"input": x, "structure": image} | more | given
            found = []
            for m in (old, new):
                try:
                    found.append(getattr(m, f"binary_{name}")(**options).tobytes())
                except Exception as error:  # noqa: BLE001 any error must be the same in both
                    found.append((type(error).__name__, str(error)))
            kind = "raise" if isinstance(found[0], tuple) else "do not raise"
            yield f"{name} {given}", found[0] == found[1], [kind]
    # The lowest number for a C int raises today
    a, b = (new.binary_dilation(x, iterations=k).tobytes() for k in (-(2**31), -1))
    yield "iterations -2^31", a == b, ["iterations of -2^31, as -1"]
    # Today these wrap in a dilation, so the old code may read outside the image
    unsigned = (
        (np.uint8(1), (1, 1), (3, 3)),
        (np.uint8(0), (0, 0), (4, 2)),
        (np.uint64(0), (0, 0), (2, 3)),
        (np.uint16(1), (1, 1), (5, 4)),
    )
    for name, (origin, same, sides), times in itertools.product(
        names[1:4], unsigned, (1, 3)
    ):
        given = {"structure": np.ones(sides, bool), "iterations": times}
        a, b = (
            getattr(new, f"binary_{name}")(x, origin=k, **given) for k in (origin, same)
        )
        yield (
            f"{name} {origin!r} {sides} {times}",
            a.tobytes() == b.tobytes(),
            ["unsigned origin, as the Python integer"],
        )


def all_axes(old, new, seed, _count):
    """Axes in every order and with every kind of sign, all sides up to 3, all origins.

    The dimensions of the structure lie along the axes in ascending order, whatever the order in the call.
    With some of the axes, origin[i] belongs to axes[i]. With all of them, it belongs to axis i.
    The new code must give what it gives for the same structure and origin written out for all axes.
    """
    x = np.random.default_rng(seed).random((5, 4, 6)) < 0.5
    once, again = {"iterations": 1}, {"iterations": 2}
    forms = [
        (name, o)
        for name in ("erosion", "dilation", "opening", "closing")
        for o in (once, again)
    ]
    forms += [
        ("dilation", {"iterations": -1}),
        ("propagation", {}),
        ("fill_holes", {}),
        ("hit_or_miss", {}),
    ]
    for n in (1, 2, 3):
        for axes, sides in itertools.product(
            itertools.permutations(range(3), n), itertools.product((1, 2, 3), repeat=n)
        ):
            order = sorted(axes)
            whole = [1, 1, 1]
            for k, side in zip(order, sides, strict=True):
                whole[k] = side
            owners = axes if n < 3 else order
            every = [
                *itertools.product(
                    *(range(-(whole[k] // 2), (whole[k] - 1) // 2 + 1) for k in owners)
                )
            ]
            signs = [axes, tuple(k - 3 for k in axes), (axes[0] - 3, *axes[1:])]
            for origin, given in itertools.product(
                every if n < 3 else {every[0], every[-1]}, signs
            ):
                full = [0, 0, 0]
                for k, at in zip(owners, origin, strict=True):
                    full[k] = at
                for name, options in forms:
                    call = [
                        {
                            "axes": given,
                            "structure": np.ones(sides, bool),
                            "origin": origin,
                        }
                    ]
                    call.append({"structure": np.ones(whole, bool), "origin": full})
                    if name == "hit_or_miss":
                        call = [
                            {
                                "axes": c.get("axes"),
                                "structure1": c["structure"],
                                "origin1": c["origin"],
                            }
                            for c in call
                        ]
                    f = getattr(new, f"binary_{name}")
                    got, want = (f(x, **options, **c) for c in call)
                    same, kinds = np.array_equal(got, want), ["compared with all axes"]
                    if n == 1 and name not in ("erosion", "hit_or_miss"):
                        alone = f(x, **options, **(call[0] | {"axes": given[0]}))
                        same &= np.array_equal(alone, want)
                        kinds.append("one axis as a number")
                    even = any(k % 2 == 0 for k in sides)
                    if (
                        old.arm in ("main", "stock")
                        and n == 2
                        and axes != tuple(order)
                        and even
                        and name not in ("erosion", "hit_or_miss")
                    ):
                        kinds.append(
                            "left out, may crash today for the order of its axes"
                        )
                    else:
                        same &= np.array_equal(
                            getattr(old, f"binary_{name}")(x, **options, **call[0]), got
                        )
                        kinds.append(
                            f"compared, {'an even side' if even else 'odd sides'}"
                        )
                    yield f"{name} {options} {call[0]}", same, kinds


CHECKS = {
    "random": random_calls,
    "bytes": random_calls,
    "small": random_calls,
    "sizes": sizes,
    "shared": shared_memory,
    "itself": shared_output,
    "repeated": repeated_elements,
    "fixed": fixed_arrays,
    "memory": no_memory,
    "huge": huge_arrays,
    "lines": lines,
    "odd": odd_arguments,
    "axes": all_axes,
}


def compare(check, old, new, seed, count, stop=False):
    """How many calls differ, the first of them, and how many there were of each kind."""
    warnings.filterwarnings("ignore")
    np.seterr(all="ignore")
    arms = []
    for name, paths in (old, new):
        module = load(*paths)
        module.arm = name
        arms.append(module)
    bad, kinds = [], Counter()
    for text, same, found in CHECKS[check](*arms, seed, count):
        kinds.update(found)
        if not same:
            bad.append(text)
            if stop:
                break
    return bad, kinds


# The build that gets a planted error, by the check that must find it. Most random images are small,
# so the errors in the code for bits go into the build that packs all of them.
PLANTED = {"bytes": "bytes", "small": "pass", "sizes": "pass"}
MACROS = {"pass": [], "bits": ["-DNI_FEWEST_ELEMENTS=0"]}
MACROS["bytes"] = [*MACROS["bits"], "-DNI_PACK_BY_WORDS=0"]


def plant(folder, defect):
    """The patched code with one error."""
    name, check, file, old, new = defect
    place = folder / f"{name}-{check}".replace(" ", "-")
    shutil.copytree(BUILD / "pass", place / "tree")
    arm = PLANTED.get(check, "bits" if file == C else "pass")
    shutil.copytree(BUILD / f"obj-{arm}", place / "obj")
    source = place / "tree/scipy/ndimage"
    path = source / file if file == PYTHON else source / "src" / file
    text = path.read_text()
    if text.count(old) != 1:
        raise ValueError(f"{name}: {text.count(old)} times {old!r}")
    path.write_text(text.replace(old, new))
    cc = os.environ.get("CC", "gcc")
    flags = (BUILD / "flags").read_text().split() + ["-O2", "-w", *MACROS[arm]]
    if file != PYTHON:
        target = place / "obj" / Path(file).with_suffix(".o")
        subprocess.run(
            [cc, *flags, f"-I{source / 'src'}", "-c", path, "-o", target], check=True
        )
    library = place / "nd_image.so"
    subprocess.run(
        [cc, "-shared", *sorted((place / "obj").glob("*.o")), "-lm", "-o", library],
        check=True,
    )
    return library, source / PYTHON


def own_structure(paths):
    """A call that writes into its own structure. Today it never ends, and with documented.patch it does."""
    return own_structure_of(load(*paths))


def own_structure_of(module):
    x, structure = np.array([0, 1, 0, 0], bool), np.array([1, 0, 0, 0], bool)
    want = module.binary_erosion(x, structure.copy(), iterations=0)
    return np.array_equal(
        module.binary_erosion(x, structure, iterations=0, output=structure), want
    )


def worker_killer():
    kill = getattr(ProcessPoolExecutor, "kill_workers", None)
    if not callable(kill):
        raise TypeError(
            "--defects needs ProcessPoolExecutor.kill_workers (Python 3.14+)"
        )
    return kill


@contextmanager
def isolated_worker():
    """A mutant can loop forever. Stop it before leaving the pool on an error."""
    kill = worker_killer()
    with ProcessPoolExecutor(1) as pool:

        def run(function, *args, timeout=None):
            try:
                return pool.submit(function, *args).result(timeout=timeout)
            except BaseException:
                kill(pool)
                raise

        yield run


def search(check, paths, count):
    """The first call that differs, in a process of its own, since a planted error may crash it or never end."""
    with isolated_worker() as run:
        old, new = ("again", files("again")), ("pass", paths)
        try:
            bad, kinds = run(compare, check, old, new, 7, count, True, timeout=PATIENCE)
        except BrokenProcessPool:
            return "found, the process crashed"
        except TimeoutError:
            # Unknown, not found: a slow machine looks the same
            return f"NO ANSWER in {PATIENCE} seconds"
        except Exception as error:  # noqa: BLE001 the old code raised none here
            return f"found, {type(error).__name__}: {error}"
    return f"found after {kinds.total()}" if bad else f"nothing in {kinds.total()}"


def defects(jobs, count, only):
    worker_killer()  # Check before building mutants or starting any worker.
    missed = 0
    # The same steps without an error must find nothing
    nothing = (
        "no error",
        "random",
        C,
        "reflect ? -distance : distance",
        "reflect ? -distance : distance",
    )
    todo = (nothing, *(d for d in DEFECTS if not only or only in d[0]))
    with (
        tempfile.TemporaryDirectory(dir=BUILD) as folder,
        ThreadPoolExecutor(jobs) as pool,
    ):
        built = list(pool.map(plant, [Path(folder)] * len(todo), todo))
        results = pool.map(search, [d[1] for d in todo], built, [count] * len(todo))
        for (name, check, *_), result in zip(todo, results, strict=True):
            missed += result.startswith("found") == (name == nothing[0])
            print(f"{name}: {result} ({check})", flush=True)

        if only:
            return missed

        def tests(*options):
            command = [sys.executable, "-B", __file__, *map(str, options)]
            return subprocess.run(command, capture_output=True, check=False).returncode

        # Pytest ends with 1 if a test failed
        code = tests("--own", *built[1])
        missed += code != 1
        print(f"{DEFECTS[0][0]}: SciPy's own tests end with {code}, 1 expected")
        # Without documented.patch the new test for the order of the axes fails or crashes
        code = tests("--only", "order_of_axes", "--own", *files("main"))
        missed += code not in (1, -11)
        print(
            f"order of the axes, today's code: the new test for SciPy ends with {code}, 1 or -11 expected"
        )
    # The shared check runs this call with the patches
    with isolated_worker() as run:
        # The same process answers with documented.patch, so a slow start is not taken for a call without an end
        missed += not run(own_structure, files("again"))
        try:
            run(own_structure, files("main"), timeout=5)
            missed, text = missed + 1, "ends, which was not expected"
        except TimeoutError:
            text = "has not ended after 5 seconds, as expected"
    print(f"output that is the structure, today's code: the call {text}")
    print(f"{missed} of {len(todo) + 3} not as expected")
    return missed


def equality(pool, count, seeds):
    jobs = []
    pairs = (
        (
            "again",
            "pass",
            (
                "random",
                "lines",
                "odd",
                "axes",
                "sizes",
                "shared",
                "itself",
                "repeated",
                "fixed",
                "memory",
                "huge",
            ),
        ),
        ("again", "pass-alt", ("random",)),
        ("again", "bytes", ("random", "lines")),
        ("main", "again", ("random", "axes", "shared")),
        ("main", "pass", ("random",)),
        ("stock", "pass", ("random",)),
        (
            "again",
            "bits",
            (
                "random",
                "lines",
                "odd",
                "axes",
                "sizes",
                "shared",
                "itself",
                "repeated",
                "fixed",
                "memory",
                "huge",
            ),
        ),
    )
    for k, (old, new, checks) in enumerate(pairs):
        for check in checks:
            for seed in range(seeds if check == "random" else 1):
                # Other calls for each pair of builds
                job = pool.submit(
                    compare,
                    check,
                    (old, files(old)),
                    (new, files(new)),
                    100 * k + seed,
                    count,
                )
                jobs.append((f"{new} against {old}, {check}", job))
    differ = 0
    for name, found in itertools.groupby(jobs, lambda j: j[0]):
        bad, kinds = zip(*(j.result() for _, j in found), strict=True)
        bad, total = [*itertools.chain(*bad)], sum(kinds, Counter())
        print(
            f"{name}: {len(bad)} differ.",
            ", ".join(f"{v} {k}" for k, v in total.items()),
            *bad[:3],
            sep="\n    ",
            flush=True,
        )
        differ += len(bad)
    return differ


# --own: the patched files take the place of the installed ones when SciPy is imported.


class Instead(importlib.abc.MetaPathFinder):
    def __init__(self, library, source):
        self.library, self.source = str(library), str(source)

    def find_spec(self, name, _path, _target=None):
        if name == f"{PACKAGE}._nd_image":
            loader = importlib.machinery.ExtensionFileLoader(name, self.library)
            return importlib.util.spec_from_file_location(
                name, self.library, loader=loader
            )
        if name == f"{PACKAGE}._morphology":
            return importlib.util.spec_from_file_location(name, self.source)
        return None


def own(library, source, only):
    """SciPy's tests of the release, and test_morphology.py of main with the tests of documented.patch."""
    sys.meta_path.insert(0, Instead(library, source))
    import pytest
    from scipy.ndimage import _morphology

    used = _morphology.__file__, _morphology._nd_image.__file__
    if used != (str(source), str(library)):
        raise ValueError(f"the tests would run {used}")
    package = sys.modules[PACKAGE].__file__
    if package is None:
        raise ImportError(f"{PACKAGE} has no package file")
    with tempfile.TemporaryDirectory(dir=BUILD) as folder:
        place = Path(folder, "patched_tests")
        place.mkdir()
        shutil.copy(Path(package).with_name("tests") / "__init__.py", place)
        shutil.copy(BUILD / "pass/scipy/ndimage/tests/test_morphology.py", place)
        fixtures = "check_fpu_mode, devices, pytest_runtest_setup, xp"
        (place / "conftest.py").write_text(f"from scipy.conftest import {fixtures}\n")
        # Main has repaired this one in _filters.py, which is the release's here. It crashes in grey_dilation.
        chosen = "not test_grey_footprint_all_zeros"
        if only:
            chosen = f"({only}) and {chosen}"
        quiet = ["-q", "-p", "no:cacheprovider"]
        found = int(
            pytest.main([*quiet, str(place / "test_morphology.py"), "-k", chosen])
        )
        return (
            found if found or only else int(pytest.main([*quiet, "--pyargs", PACKAGE]))
        )


# --memory and --count: the study has their numbers from these records

MEMORY = ROOT / "benchmarks/evidence/morphology-bits-memory.json"
COUNTS = ROOT / "benchmarks/evidence/morphology-bits-counts.json"
PEAKS = (  # call on an image that is half true, side, dimensions, side of the structure
    ("erosion", 4096, 2),
    ("fill_holes", 4096, 2),
    ("fill_holes", 256, 3),
    ("erosion", 512, 2, 101),
    ("erosion", 7, 4, 7),  # all axes below 8, so SciPy's loop with its table
)
MEASURED = "stock", "main", "again", "pass"
RUNS = 3


def record(path, what, mode, calls):
    """Write the numbers of the four builds with what they are about."""
    cpu = next(
        x
        for x in Path("/proc/cpuinfo").read_text().splitlines()
        if x.startswith("model name")
    )
    about = {
        "what": what,
        "command": f"tests/morphology_bits.py {mode} --save FILE",
        "utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "cpu": cpu.partition(": ")[2],
        "kernel": platform.release(),
        "packages": {
            "python": platform.python_version(),
            "numpy": np.__version__,
            "scipy": importlib.import_module("scipy").__version__,
        },
        "compiler": (BUILD / "compiler").read_text().strip(),
        "stamp": (BUILD / "stamp").read_text().splitlines(),
        "main": hashlib.sha256(files("main")[0].read_bytes()).hexdigest(),
    }
    path.write_text(json.dumps(about | {"calls": calls}, indent=1) + "\n")


def differences(path, calls, part, least=0.0):
    """How many medians are off from the record by more than this part of it."""
    bad = 0
    for new, old in zip(calls, json.loads(path.read_text())["calls"], strict=True):
        for arm in MEASURED:
            a, b = median(new["found"][arm]), median(old["found"][arm])
            if new["call"] != old["call"] or abs(a - b) > part * b + least:
                print(f"NOT AS IN THE RECORD: {new['call']} {arm}, {a} and {b}")
                bad += 1
    return bad


def peak(arm, call):
    """Run in a new process, since the kernel keeps the highest value."""
    name, side, n, *structure = call
    module = load(*files(arm))
    from scipy.ndimage import gaussian_filter

    noise = np.random.default_rng(1).standard_normal((side,) * n)
    x = gaussian_filter(noise, side / 40, mode="wrap") > 0
    options = {"structure": np.ones((structure[0],) * n, bool)} if structure else {}
    if structure:
        x[:] = False
    call = getattr(module, f"binary_{name}")
    call(np.zeros((9,) * n, bool))
    del noise

    def status(key):
        text = Path("/proc/self/status").read_text()
        return next(
            int(row.split()[1]) for row in text.splitlines() if row.startswith(key)
        )

    # Freed memory goes back to the system, or the call would use it again without a trace
    ctypes.CDLL(None).malloc_trim(0)
    Path("/proc/self/clear_refs").write_text("5")  # sets the peak to the present
    before = status("VmRSS")
    call(x, **options)
    return (status("VmHWM") - before) * 1024 / x.size


def alone(*arguments):
    with ProcessPoolExecutor(1) as pool:
        return pool.submit(peak, *arguments).result()


def memory(jobs, save):
    """The peak of each call with its output, in bytes for each element of the image."""
    todo = [(arm, call) for call in PEAKS for arm in MEASURED for _ in range(RUNS)]
    with ThreadPoolExecutor(jobs) as pool:
        found = iter([*pool.map(alone, *zip(*todo, strict=True))])
    calls = []
    for call in PEAKS:
        runs = {arm: [round(next(found), 3) for _ in range(RUNS)] for arm in MEASURED}
        calls.append({"call": " ".join(map(str, call)), "found": runs})
        print(*calls[-1].values(), flush=True)
    if not save:
        return differences(MEMORY, calls, 0.05, 0.05)
    what = "peak of one call with its output, in bytes for each element of the image"
    record(save, what, "--memory", calls)
    return 0


def instructions(arm, names):
    """The user instructions of each of these comparisons, the fewest of five calls."""
    sys.path.insert(0, str(ROOT / "benchmarks"))
    if TYPE_CHECKING:
        from benchmarks import morphology_bits as driver
        from benchmarks.morphology_bits_cells import cells, title
    else:
        import morphology_bits as driver
        from morphology_bits_cells import cells, title

    # A counter of the kernel for this process: instructions, and none of the kernel itself
    asked = struct.pack("<IIQQQQQ", 0, 112, 1, 0, 0, 0, 1 | 1 << 5 | 1 << 6) + bytes(64)
    libc = ctypes.CDLL(None, use_errno=True)
    counter = libc.syscall(298, asked, 0, -1, -1, 0)
    if counter < 0:
        raise OSError(ctypes.get_errno(), "perf_event_open")

    def once(call):
        for request in (0x2403, 0x2400):  # reset, enable
            libc.ioctl(counter, request, 0)
        call()
        libc.ioctl(counter, 0x2401, 0)  # disable
        return struct.unpack("<q", os.read(counter, 8))[0]

    module, found = load(*files(arm)), {}
    todo = {title(cell): cell for cell in cells()}
    for name in names:
        call, shape, kind = todo[name]
        x = driver.table(shape, kind, 11)
        ready = partial(driver.CALLS[call], module, x, driver.prepare(call, x, 11))
        found[name] = min(once(ready) for _ in range(6))
    return found


def count(names, save):
    """The user instructions of the four builds. They are no times, but they repeat."""
    with ProcessPoolExecutor(1, max_tasks_per_child=1) as pool:
        found = {
            arm: pool.submit(instructions, arm, names).result() for arm in MEASURED
        }
    calls = []
    for name in names:
        runs = {arm: [found[arm][name]] for arm in MEASURED}
        calls.append({"call": name, "found": runs})
        main = found["main"][name]
        ratios = (f"{arm} {found[arm][name] / main:.3f}" for arm in MEASURED)
        print(f"{name:46} main {main:11}, as parts of it:", *ratios, flush=True)
    if not save:
        return differences(COUNTS, calls, 0.02)
    record(save, "user instructions of one call", "--count", calls)
    return 0


# --sanitize: the patched C code under the address and undefined behavior sanitizers of the compiler


# Products before the test that they fit. The result stays, so only a sanitizer can find it.
OVERFLOW = (
    "signed overflow",
    "sanitize",
    C,
    "if (size > NPY_MAX_INTP / 8 / bits - pad) {",
    "end += (size - 1) * bits; end -= (size - 1) * bits; if (size > NPY_MAX_INTP / 8 / bits - pad) {",
)


# The lowest stride has no absolute value. No byte of the result differs, so only a sanitizer sees it.
LOWEST = (
    "absolute value of any stride",
    "sanitize",
    C,
    (
        "            if (seen[jj] || PyArray_DIM(array, jj) <= 1)\n"
        "                continue;\n"
        "            step = Py_ABS(PyArray_STRIDE(array, jj));\n"
    ),
    (
        "            step = Py_ABS(PyArray_STRIDE(array, jj));\n"
        "            if (seen[jj] || PyArray_DIM(array, jj) <= 1)\n"
        "                continue;\n"
    ),
)


def sanitized(folder, arm, defect=None):
    """A build of the patched code that ends the process at the first report."""
    cc, source = os.environ.get("CC", "gcc"), BUILD / "pass/scipy/ndimage/src"
    place = folder / (arm if defect is None else defect[0].replace(" ", "-"))
    shutil.copytree(source, place)
    if defect:
        text = (place / defect[2]).read_text()
        if text.count(defect[3]) != 1:
            raise ValueError(f"{defect[0]}: the text to replace is not there once")
        (place / defect[2]).write_text(text.replace(defect[3], defect[4]))
    checks = ["-fsanitize=address,undefined", "-fno-sanitize-recover=undefined"]
    flags = [*(BUILD / "flags").read_text().split(), "-O1", "-g", "-w", *MACROS[arm]]
    library, sources = place / "nd_image.so", sorted(place.glob("*.c"))
    command = [
        cc,
        *flags,
        *checks,
        f"-I{place}",
        "-shared",
        *sources,
        "-lm",
        "-o",
        library,
    ]
    subprocess.run(command, check=True)
    return library


def under_sanitizers(library, calls):
    """The checks in a process that loads the sanitizers first. Returns its exit code and what it wrote."""
    cc = os.environ.get("CC", "gcc")
    first = (
        subprocess.check_output([cc, f"-print-file-name=lib{n}.so"], text=True).strip()
        for n in ("asan", "ubsan")
    )
    more = {"LD_PRELOAD": ":".join(first), "ASAN_OPTIONS": "detect_leaks=0"}
    command = [
        sys.executable,
        "-B",
        __file__,
        "--library",
        library,
        "--calls",
        str(calls),
    ]
    done = subprocess.run(
        command, env=os.environ | more, capture_output=True, text=True, check=False
    )
    return done.returncode, done.stdout, done.stderr


def check_library(library, calls):
    """What a process of --sanitize runs.

    The strings of bits of a call share one allocation, so the sanitizer sees only what leaves
    all of them. A write from one into the next must show in the result.
    """
    differ = 0
    for check in (
        "random",
        "lines",
        "odd",
        "sizes",
        "shared",
        "itself",
        "repeated",
        "fixed",
        "huge",
    ):
        bad, kinds = compare(
            check,
            ("again", files("again")),
            ("pass", (library, files("pass")[1])),
            500,
            calls,
        )
        print(
            f"    {check}: {len(bad)} differ in {kinds.total()}", *bad[:2], flush=True
        )
        differ += len(bad)
    return differ


def sanitize(jobs, calls):
    """The three builds of the patched code must run without a report. With a planted error each sanitizer must report it."""
    planted = next(d for d in DEFECTS if d[0] == "length of the string")
    todo = (
        *((arm, None) for arm in ("pass", "bits", "bytes")),
        ("bits", planted),
        ("bits", OVERFLOW),
        ("bits", LOWEST),
    )
    wanted = {
        planted: "AddressSanitizer",
        OVERFLOW: "signed integer overflow",
        LOWEST: "negation of -9223372036854775808 cannot be represented",
    }
    wrong = 0
    with (
        tempfile.TemporaryDirectory(dir=BUILD) as folder,
        ThreadPoolExecutor(jobs) as pool,
    ):
        built = list(
            pool.map(sanitized, [Path(folder)] * len(todo), *zip(*todo, strict=True))
        )
        for (arm, defect), (code, out, err) in zip(
            todo, pool.map(under_sanitizers, built, [calls] * len(todo)), strict=True
        ):
            reports = re.findall(r"ERROR: AddressSanitizer: \S+|runtime error: .*", err)
            if defect:
                good = code != 0 and any(wanted[defect] in r for r in reports)
            else:
                good = code == 0 and not reports
            name = f"{arm} with a planted error, {defect[0]}" if defect else arm
            print(
                f"{name}: exit {code}, {len(reports)} reports",
                *reports[:1],
                "" if good else "NOT AS EXPECTED",
                flush=True,
            )
            print(out, end="")
            if not good:
                print(err[-3000:])
            wrong += not good
    return wrong


# Functions that others reach only through an address or a table of pointers
REACHED = """
extern double apply(double (*)(double), double);
#define APART __attribute__((noinline))
APART static double near(double x) { return x * NEAR; }
APART static double second(double x) { return x - 2.5; }
APART double global(double x) { return x + GLOBAL; }
APART double another(double x) { return x / 7; }
#ifdef BETWEEN
double between(double x) { return x * x * x + 11.0; }
#endif
double address(double x) { return apply(TARGET, x) + 1; }
double both(double x) { return second(x) + 3; }
static double (*const table[])(double) = {global, another};
double pointer(int i, double x) { return table[i](x) + 2; }
"""

# What an auditor found. The numbers in the comments are bytes after the address in an instruction.
FOUND = """
extern int use(int, int);
extern const int others[4];
extern __thread int far;
#define APART __attribute__((noinline))
APART static int near(int x) { return use(0, x * 7 + NEAR) + 1; }
APART __attribute__((cold)) static int rare(int x) { return use(1, x * 5 + RARE) + 1; }
#ifdef BETWEEN
APART __attribute__((cold)) int rarer(int x) { return use(2, x); }
int between(int x) { return x * x + 11; }
#endif
int jump(int x) { return near(x + 1); }
int cold(int x) { if (x > 5) return rare(x + 1); return use(x, x) + 3; }
double one(double x, double a, double b) { return x < LIMIT ? a : b; }  /* 1 */
static volatile short before = 1, two_bytes = TWO;
static volatile int ahead = 1, four_bytes = FOUR;
int two(void) { return two_bytes == 1000; }  /* 2 */
int four(void) { return four_bytes == 100000; }  /* 4 */
int other(int i) { return others[i & 3]; }
static __thread int first = THREAD;
int thread(void) { return first++; }
int distant(void) { return far++; }
static int zeros[ZEROS];
int room(int i) { return zeros[i]++; }
"""
SECOND = "const int others[4] = {1, 2, 3, OTHER}; __thread int far = FAR;"
# The auditor's own cases, each with the number that changes as @. In the last two the jump is long,
# and the pinned tool finds the change.
HEAD = """
extern int use(int (*)(int), int);
extern int put(const void *);
extern volatile int sink;
static __attribute__((noinline)) COLD int g(int x) { return use(0, x * 7 + @) + 1; }
"""
HOLES = {
    "short jump": (HEAD + "int Entry(int x) { return g(x + 1); }", 3, 5),
    "short jump of a static function between": (
        HEAD
        + "static __attribute__((noinline)) int f(int x) { return g(x + 1); }"
        + "int Entry(int x) { return f(x) + 2; }",
        *(3, 5),
    ),
    "short jump under a condition": (
        HEAD + "int Entry(int x) { if (x > 5) return g(x + 1); return x; }",
        *(3, 5),
    ),
    "short jump from a cold part": (
        HEAD.replace("COLD", "__attribute__((cold))")
        + "int Entry(int x) { if (x < 0) return g(x); return use(0, x) + 1; }",
        *(3, 5),
    ),
    "scalar comparison": (
        "double Entry(double x, double a, double b) { return x < @ ? a : b; }",
        *(1.5, 2.5),
    ),
    "vector comparison": (
        "#include <emmintrin.h>\n"
        + "__m128d Entry(__m128d x) { return _mm_cmplt_pd(x, _mm_setr_pd(1.5, @)); }",
        *(2.5, 3.5),
    ),
    "vector comparison with the second constant": (
        "#include <emmintrin.h>\n"
        + "__m128d Entry(__m128d x) { x = _mm_add_pd(x, _mm_setr_pd(4.5, 7.5));"
        + "return _mm_cmplt_pd(x, _mm_setr_pd(1.5, @)); }",
        *(2.5, 3.5),
    ),
    "variable compared with a number": (
        HEAD.replace("@", "3")
        + "static int flag = @, before = 3; void Set(int x) { before = flag = x; }"
        + "int Keep(void) { return before + g(1); }"
        + "int Entry(int x) { if (flag == 1000) return x; return use(0, x) + 1; }",
        *(1, 1000),
    ),
    "table in another file": (
        "extern int put(const void *); extern const double T[8];"
        + "int Entry(int x) { return put(T) + x; }",
        *(8, 9),
        "const double T[8] = {1, 2, 3, 4, 5, 6, 7, @};",
    ),
    "variable of a thread": (
        "static _Thread_local int level = @; void Set(int x) { level = x; }"
        + "int Entry(int x) { return level + x; }",
        *(3, 4),
    ),
    "long jump of a static function between": (
        HEAD
        + "static __attribute__((noinline)) int f(int x) {"
        + "sink = x; " * 60
        + "return g(x + 1); } int Entry(int x) { return f(x) + 2; }",
        *(3, 5),
    ),
    "long jump": (
        HEAD + "int Entry(int x) {" + "sink = x; " * 60 + "return g(x + 1); }",
        *(3, 5),
    ),
}


def tool():
    """unchanged_addresses.py must find each change, and unchanged.py those that we know it finds.

    CI's unit job has no LLVM. Its test reads a recorded listing, which must be the real one.
    """
    sys.path[:0] = map(str, (ROOT / "benchmarks", ROOT / "benchmarks/scipy_ndimage"))
    if TYPE_CHECKING:
        from benchmarks import test_morphology_bits_evidence as unit
    else:
        import test_morphology_bits_evidence as unit
    import unchanged
    import unchanged_addresses as addresses

    wrong = 0

    def report(name, good):
        nonlocal wrong
        wrong += not good
        print(name, "" if good else "NOT AS EXPECTED", flush=True)

    def build(place, files, flags):
        place.mkdir(parents=True)
        for file, text in files.items():
            (place / file).write_text(text)
            subprocess.run(["gcc", *flags, "-c", file], check=True, cwd=place)
        return place

    def compare_both(name, old, new, methods, gone, pinned):
        """Whether both tools call just these functions changed."""
        table = "".join(f'{{"{n}", (PyCFunction){n},\n' for n in methods)
        found = addresses.listed(old, new, table)
        less = unchanged.unchanged(
            *map(unchanged.load, (old, new)), unchanged.methods(table)
        )
        want = [sorted({*methods} - x) for x in (gone, pinned)]
        report(name, [found, less] == want)

    # flags of all builds, the changed ones, what must count as changed, and what the pinned tool says
    reached = {"NEAR": "3.5", "GLOBAL": "1.25", "TARGET": "near"}
    numbers = {"NEAR": 3, "RARE": 3, "LIMIT": 1.5, "TWO": 2, "FOUR": 4, "OTHER": 4}
    groups = {
        "reached": (
            {"f.c": REACHED},
            reached,
            ("address", "both", "pointer"),
            (
                ({}, set(), set()),
                ({"BETWEEN": 1}, set(), {"address"}),  # it only moved
                ({"TARGET": "second"}, {"address"}, {"address"}),
                ({"NEAR": "4.5"}, {"address"}, set()),
                ({"NEAR": "4.5", "BETWEEN": 1}, {"address"}, {"address"}),
                ({"GLOBAL": "2.25"}, {"pointer"}, set()),
            ),
        ),
        "found by the auditor": (
            {"f.c": FOUND, "others.c": SECOND},
            numbers | {"THREAD": 5, "FAR": 6, "ZEROS": 100},
            (
                "jump",
                "cold",
                "one",
                "two",
                "four",
                "other",
                "thread",
                "distant",
                "room",
            ),
            (
                ({}, set(), set()),
                ({"BETWEEN": 1}, set(), {"jump", "cold"}),  # they only moved
                ({"NEAR": 5}, {"jump"}, set()),
                ({"RARE": 5}, {"cold"}, set()),
                ({"LIMIT": 2.5}, {"one"}, set()),
                ({"TWO": 1000}, {"two"}, set()),
                ({"FOUR": 100000}, {"four"}, set()),
                ({"OTHER": 7}, {"other"}, set()),
                ({"THREAD": 7}, {"thread"}, set()),
                ({"FAR": 7}, {"distant"}, set()),
                ({"ZEROS": 200}, {"room"}, set()),
            ),
        ),
    }
    with tempfile.TemporaryDirectory() as folder:
        for group, (files, values, methods, cases) in groups.items():
            for i, (new, gone, pinned) in enumerate([({}, (), ()), *cases]):
                flags = ["-O2", "-fPIC", "-fno-toplevel-reorder"]
                flags += [f"-D{k}={v}" for k, v in (values | new).items()]
                place = build(Path(folder, group, str(i)), files, flags)
                if i:
                    name = f"{group}, {new or 'the same'}"
                    old = Path(folder, group, "0")
                    compare_both(name, old, place, methods, gone, pinned)
        flags = "-O3 -DNDEBUG -DCOLD= -fPIC -fvisibility=hidden -mtls-dialect=gnu"
        for name, (code, before, after, *more) in HOLES.items():
            old, same, new = (
                build(
                    Path(folder, name, str(i)),
                    {
                        f"f{j}.c": text.replace("@", str(number))
                        for j, text in enumerate((code, *more))
                    },
                    flags.split(),
                )
                for i, number in enumerate((before, before, after))
            )
            long = {"Entry"} if name.startswith("long") else set()
            compare_both(f"{name}, the same", old, same, ["Entry"], set(), set())
            compare_both(name, old, new, ["Entry"], {"Entry"}, long)
        for new in ({}, {"MOVED": 16}, {"NEAR": 5}):
            place = Path(folder, "-".join(["recorded", *new]))
            lines = unit.assembled(place, new)
            command = ["llvm-objdump", "-d", "-z", place / "f.o"]
            listing = subprocess.check_output(command, text=True)
            # Neither the names nor the instructions that only move the last function are recorded.
            real, known = (
                [
                    x.split()
                    for x in text.splitlines()
                    if x and not re.search("file format|>:$|nop$", x)
                ]
                for text in (listing, lines)
            )
            if real != known:
                print(listing)
            report(f"the recorded listing, {new or 'as it is'}", real == known)
    return wrong


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--defects", action="store_true")
    p.add_argument("--memory", action="store_true")
    p.add_argument("--count", action="store_true")
    p.add_argument("--save", type=Path, help="a new record of --memory or --count")
    p.add_argument(
        "--own", nargs="*", type=Path, help="other files in place of the patched ones"
    )
    p.add_argument("--sanitize", action="store_true")
    p.add_argument(
        "--tool", action="store_true", help="needs the llvm-objdump of the dev shell"
    )
    p.add_argument("--library", type=Path, help="used by --sanitize")
    p.add_argument(
        "--only", help="tests of SciPy, or planted errors, with this in their name"
    )
    p.add_argument("--calls", type=int, default=6000, help="random ones for each seed")
    p.add_argument("--seeds", type=int, default=4)
    p.add_argument("--jobs", type=int, default=2)
    a = p.parse_args()
    if a.own is not None:
        sys.exit(own(*(a.own or files("pass")), a.only))
    if a.memory:
        sys.exit(memory(a.jobs, a.save) > 0)
    if a.count:
        sys.path.insert(0, str(ROOT / "benchmarks"))
        if TYPE_CHECKING:
            from benchmarks.morphology_bits_evidence import COUNTED
        else:
            from morphology_bits_evidence import COUNTED

        sys.exit(count([*COUNTED], a.save) > 0)
    if a.defects:
        sys.exit(defects(a.jobs, 12000, a.only) > 0)
    if a.tool:
        sys.exit(tool() > 0)
    if a.library:
        sys.exit(check_library(a.library, a.calls) > 0)
    if a.sanitize:
        sys.exit(sanitize(a.jobs, a.calls) > 0)
    # Each check in a new process, because no_memory() must not find memory that another one has freed
    with ProcessPoolExecutor(a.jobs, max_tasks_per_child=1) as pool:
        sys.exit(equality(pool, a.calls, a.seeds) > 0)


if __name__ == "__main__":
    main()
