"""Compare SciPy's rank filters with benchmarks/rank_lines/lines.py.in and without it.

Run with build/rank_lines/venv/bin/python after benchmarks/rank_lines/build.sh. Random
public calls must give the same bytes, type, strides, errors and warnings as the wheel,
and leave the same memory behind. --defects plants an error at a time, and each must be
found.
"""

import argparse
import collections
import inspect
import subprocess
import sys
import time
import warnings
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import numpy as np
from scipy import ndimage, signal
from scipy.ndimage import _filters

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "benchmarks/rank_lines"))
from graft import LINES, graft

STOCK = _filters._rank_filter
MODES = ("reflect", "mirror", "nearest", "wrap", "constant", "grid-mirror", "grid-wrap")
CVALS = (0, 0.0, -0.0, 1, -1, 1.5, 0.1, 300, 1e300, np.nan, np.inf, np.float32(2.5))
CVALS = (*CVALS, np.int64(3), np.array(1.0), True)
BAD_CVALS = ("a", None, 1j, [1], np.array([1.0, 2.0]), 10**400)
# name, old text, new text
DEFECTS = (
    ("no guard", "if lowest == -2**(8*x.itemsize - 1) or np.isnan(x.max()):", "if False:"),
    ("NaN", " or np.isnan(x.max())", ""),
    ("negative zero", "lowest == -2**(8*x.itemsize - 1) or ", ""),
    ("rank", "(x_line, rank, size", "(x_line, rank - (rank > 1), size"),
    ("sign of origin", "origins[axis])", "-origins[axis])"),
    ("origin of another axis", "origins[axis])", "origins[-1])"),
    ("mode", "y_line, mode, 0.0", "y_line, 2 if mode == 3 else mode, 0.0"),
    ("axis", "output.swapaxes(axis, -1)[...] = y", "output.reshape(x.shape)[...] = y"),
    ("holes", " or not footprint.all()", ""),
    ("longer window", "not size < input.shape[axis] < 2**31 or ", ""),
    ("cval", "cval == 0\n", "cval == cval\n"),
    ("sign of cval", "math.copysign(1, cval) > 0", "True"),
    ("type of cval", "isinstance(cval, (int, float)) and cval == 0", "float(cval) == 0"),
    ("integers as float32", "else np.float64\n", "else np.float32\n"),
    ("uint64", "np.can_cast(input.dtype, np.int64)", "np.can_cast(input.dtype, np.float64)"),
    ("other output", "            or output.dtype.type is not input.dtype.type\n", ""),
    ("read-only output", "\n            or not output.flags.writeable", ""),
    ("warning", "np.errstate(invalid='ignore')", "np.errstate()"),
)  # fmt: skip


class Arm:
    """The wheel's _rank_filter with the new dispatch, and a count of its uses."""

    def __init__(self, lines=LINES, limits=None):
        self.space = dict(vars(_filters))
        self.count = 0
        code = compile(graft(source(), lines), "grafted", "exec")
        exec(code, self.space)  # noqa: S102
        if limits:
            names = "_RANK_FILTER_LINES_MIN_WINDOW", "_RANK_FILTER_LINES_MIN_INPUT"
            self.space.update(zip(names, limits, strict=True))
        new = self.space["_rank_filter_lines"]

        def counted(*args):
            used = new(*args)
            self.count += used
            return used

        self.space["_rank_filter_lines"] = counted
        self.filter = self.space["_rank_filter"]


def source():
    """Only the function that changes, with its decorator."""
    return inspect.getsource(STOCK)


def values(r, kind, dtype, shape):
    if dtype.kind == "b":
        return r.random(shape) < 0.5
    if dtype.kind in "iu":
        info = np.iinfo(dtype)
        native = dtype.newbyteorder("=")
        if kind in ("few", "zeros"):
            return r.integers(max(info.min, -2), 3, shape).astype(dtype)
        if kind == "huge":  # near both ends, where doubles cannot hold every int64
            near = r.integers(0, 120, shape).astype(native)
            low, high = np.array(info.min, native), np.array(info.max, native)
            return np.where(r.random(shape) < 0.5, high - near, low + near)
        return r.integers(info.min, info.max, shape, native, endpoint=True)
    if dtype.kind != "f":
        return r.integers(0, 50, shape).astype(dtype)
    x = r.standard_normal(shape)
    some = r.random(shape)
    if kind == "few":
        x = np.round(x) + 0
    elif kind == "huge":
        double = dtype.itemsize == 8
        powers = r.integers(-1074 if double else -149, 1000 if double else 126, shape)
        x = np.ldexp(x, powers) + 0.0
    elif kind == "nan":
        x[some < r.choice([0.001, 0.02, 0.3, 1.1])] = r.choice([np.nan, -np.nan])
    elif kind == "zeros":
        x = np.where(some < 0.5, 0.0, -0.0)
    elif kind == "one zero":
        x = np.abs(x)
        x[some < 0.01] = -0.0
    elif kind == "inf":
        x[some < 0.1] = np.inf
        x[some > 0.9] = -np.inf
    with np.errstate(over="ignore", under="ignore"):
        return x.astype(dtype.newbyteorder("="))


def layout(r, x, how):
    back = tuple(slice(None, None, -1) for _ in x.shape)
    if how == "fortran":
        return np.asfortranarray(x)
    if how == "reversed":
        return x[back].copy()[back]
    if how == "steps":
        base = np.zeros([2 * n + 1 for n in x.shape], x.dtype)
        view = base[tuple(slice(1, 2 * n + 1, 2) for n in x.shape)]
        view[...] = x
        return view
    if how == "permuted":
        order = r.permutation(x.ndim)
        return x.transpose(order).copy().transpose(np.argsort(order))
    if how == "unaligned" and x.size:
        view = np.zeros(x.nbytes + 1, "u1")[1:].view(x.dtype).reshape(x.shape)
        view[...] = x
        return view
    x = x.copy()
    x.flags.writeable = how != "read-only"
    return np.broadcast_to(x[:1], x.shape) if how == "broadcast" and len(x) else x


def target(kind, x, dtype):
    """The argument output."""
    if kind == "type":
        return dtype.type
    if kind == "name":
        return dtype.str
    if kind in ("same", "other", "swapped"):
        found = {"same": x.dtype, "other": dtype, "swapped": x.dtype.newbyteorder()}
        return np.full(x.shape, 7, found[kind])
    if kind == "steps":
        base = np.full([2 * n + 1 for n in x.shape], 7, x.dtype)
        return base[tuple(slice(1, 2 * n + 1, 2) for n in x.shape)]
    if kind == "input":
        return x
    if kind == "overlap":
        return x[tuple(slice(None, None, -1) for _ in x.shape)]
    if kind == "shape":
        return np.zeros([n + 1 for n in x.shape], x.dtype)
    if kind == "read-only":
        found = np.zeros(x.shape, x.dtype)
        found.flags.writeable = False
        return found
    return None


def memory(x):
    x = x if x.base is None else x.base
    return x.tobytes() if isinstance(x, np.ndarray) else b""


def outcome(rank_filter, function, x, output, arguments):
    """Everything that a caller can see."""
    _filters._rank_filter = rank_filter
    # With a bad cval and a swapped output the wheel only reports an error that it ignored.
    ignored = []
    sys.unraisablehook = lambda error: ignored.append(error.exc_type.__name__)
    with warnings.catch_warnings(record=True) as seen:
        warnings.simplefilter("always")
        try:
            if function is not signal.medfilt:
                arguments = {**arguments, "output": output}
            y = function(x, **arguments)
        except Exception as error:  # noqa: BLE001 - errors must be equal as well
            result = type(error).__name__, str(error)
        else:
            result = y.dtype.str, y.shape, y.strides, y.tobytes(), y is output
        finally:
            _filters._rank_filter = STOCK
            sys.unraisablehook = sys.__unraisablehook__
    notes = [(w.category.__name__, str(w.message)) for w in seen]
    out = memory(output) if isinstance(output, np.ndarray) else b""
    return result, notes, ignored, memory(x), out


def draw(r, small):
    """An array and a call. None if the wheel itself reads outside the array."""

    def one(*some):
        return some[r.integers(len(some))]

    ndim = one(1, 2, 2, 2, 3, 4)
    shape = [int(r.integers(1, one(4, 8, 20) if small else 45)) for _ in range(ndim)]
    if ndim == 4:
        shape = [min(n, 9) for n in shape]
    axis = int(r.integers(ndim))
    if not small:
        shape[axis] = int(r.integers(20, 140))
    if r.random() < 0.02:
        shape[int(r.integers(ndim))] = 0
    dtype = np.dtype(one(*"?bBhHiIlLqQffffdddd"))
    if r.random() < 0.03:
        dtype = np.dtype(one("e", "g", "F", "D"))
    if r.random() < 0.15 and ndim > 1:
        dtype = dtype.newbyteorder()
    kind = one("any", "any", "few", "few", "huge", "nan", "zeros", "one zero", "inf")
    how = one("C", "C", "fortran", "reversed", "steps", "permuted", "unaligned")
    if r.random() < 0.2:
        how = one("read-only", "broadcast")
    x = layout(r, values(r, kind, dtype, shape).astype(dtype), how)
    length = shape[axis]
    some = (
        int(r.integers(1, length + 3)),
        int(r.integers(max(1, length - 2), length + 3)),
    )
    size = one(1, 2, 3, 4, 5, 8, 21, 22, 31, *some, *some)
    origin = [0] * ndim
    if r.random() < 0.35:
        origin[axis] = int(r.integers(-(size // 2), (size - 1) // 2 + 1))
    elif r.random() < 0.05:
        origin[int(r.integers(ndim))] = int(r.integers(-3, 4))
    sizes = [1] * ndim
    sizes[axis] = size
    arguments = {"origin": origin, "size": tuple(sizes)}
    form = r.random()
    if form < 0.15:
        axes = one(axis, (axis,), (axis - ndim,))
        arguments = {"origin": origin[axis], "size": size, "axes": axes}
    elif form < 0.35:
        footprint = np.ones(sizes, bool)
        if r.random() < 0.3:
            footprint.flat[int(r.integers(size))] = False
        arguments = {"origin": origin, "footprint": footprint}
    elif form < 0.4:
        arguments["size"] = tuple(size if i == axis else 2 for i in range(ndim))
    mode = arguments["mode"] = one(*MODES)
    if r.random() < 0.02:
        arguments["mode"] = one("bogus", None)
    if r.random() < 0.45:
        arguments["cval"] = one(*(CVALS if r.random() < 0.95 else BAD_CVALS))
    function = one(ndimage.median_filter, ndimage.rank_filter, ndimage.rank_filter)
    if r.random() < 0.25:
        function = one(ndimage.percentile_filter, signal.medfilt)
    if function is ndimage.rank_filter:
        some = int(r.integers(-size, size))
        arguments["rank"] = one(0, -1, 1, -2, size // 2, size - 2, some, some, size + 1)
    elif function is ndimage.percentile_filter:
        arguments["percentile"] = one(0, 100, 50, -20, float(r.uniform(0, 100)), 101)
    elif function is signal.medfilt:
        arguments = {"kernel_size": [2 * (n // 2) + 1 for n in sizes]}
        mode, origin = "constant", [0]
        size = 2 * (size // 2) + 1
    # SciPy issue 27351: the wheel reads outside the line in these modes.
    if mode in ("reflect", "grid-mirror") and size // 2 + max(origin) >= 4 * length:
        return None
    # One-dimensional arrays do not reach the change. The wheel has errors of its own there.
    if ndim == 1 and size >= length:
        return None
    outputs = "same", "same", "steps", "input", "overlap", "shape", "read-only"
    if ndim > 1:
        outputs = *outputs, "type", "name", "other", "swapped"
    out = one(None, None, *outputs), np.dtype(one(*"?bBhHiIlLqQfdF"))
    return x, function, arguments, out


def compare(arm, seed, seconds, small=False, first=False):
    """Random calls for some time. Returns the counts of what happened."""
    r = np.random.default_rng(seed)
    seen = collections.Counter()
    end = time.monotonic() + seconds
    while time.monotonic() < end:
        case = draw(r, small)
        if case is None:
            seen["left out"] += 1
            continue
        x, function, arguments, (kind, dtype) = case
        before = arm.count
        found = []
        for rank_filter in (STOCK, arm.filter):
            data = x
            if kind in ("input", "overlap"):  # these write to the input
                data = x.copy()
            out = target(kind, data, dtype)
            found.append(outcome(rank_filter, function, data, out, arguments))
        used = arm.count > before
        seen["calls"] += 1
        seen["by lines"] += used
        seen["errors"] += len(found[0][0]) == 2
        if found[0] == found[1]:
            continue
        if used and x.size and not any(x.strides) and kind not in ("input", "overlap"):
            # The wheel takes elements of such an array for elements outside of it.
            again = outcome(
                STOCK, function, x.copy(), target(kind, x, dtype), arguments
            )
            if again[0] == found[1][0]:
                seen["wheel wrong"] += 1
                continue
        seen["different"] += 1
        if seen["different"] <= 3:
            text = x.dtype.str, x.shape, x.strides, function.__name__, arguments, kind
            print("different:", *text, [a[0][:2] for a in found], flush=True)
        if first:
            break
    return seen


def planted(name):
    """The new dispatch with one error."""
    old, new = next(pair for key, *pair in DEFECTS if key == name)
    if LINES.count(old) != 1:
        raise ValueError(f"{name}: expected once: {old!r}")
    return Arm(LINES.replace(old, new), limits=(2, 1))


def defects(seconds):
    """Each defect in a process of its own, because some of them write out of bounds."""

    def look(name):
        command = [sys.executable, "-B", __file__, "--defect", name]
        command += ["--seconds", str(seconds)]
        done = subprocess.run(command, capture_output=True, text=True, check=False)
        text = done.stdout + done.stderr
        crashed = done.returncode < 0
        found = crashed or (done.returncode == 1 and "different:" in text)
        how = "crash" if crashed else " ".join(text.split())[:150]
        print(f"{name}: {'found' if found else 'MISSED'}, {how}")
        return found

    names = [name for name, _, _ in DEFECTS]
    with ThreadPoolExecutor(4) as pool:
        found = list(pool.map(look, names))
    return [name for name, ok in zip(names, found, strict=True) if not ok]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--seconds", type=float, default=60)
    p.add_argument("--seed", type=int, default=1)
    p.add_argument("--defects", action="store_true")
    p.add_argument("--defect", help=argparse.SUPPRESS)
    a = p.parse_args()
    if a.defects:
        missed = defects(a.seconds)
        if missed:
            raise SystemExit(f"not found: {missed}")
        print(f"{len(DEFECTS)} of {len(DEFECTS)} defects found")
        return
    if a.defect:
        seen = compare(planted(a.defect), a.seed, a.seconds, small=True, first=True)
        raise SystemExit(seen["different"])
    bad = 0
    for limits, small in ((None, False), ((2, 1), True)):
        seen = compare(Arm(limits=limits), a.seed, a.seconds, small)
        print(f"limits {limits or 'as they are'}: {dict(seen)}", flush=True)
        bad += seen["different"]
        if not seen["by lines"]:
            raise SystemExit("no call took the new path")
    if bad:
        raise SystemExit(f"{bad} calls differ")


if __name__ == "__main__":
    main()
