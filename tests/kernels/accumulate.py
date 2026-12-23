"""Compare ufunc.accumulate of the patched NumPy builds with stock NumPy, byte by byte.

benchmarks/numpy_accumulate/build.sh builds the arms. Without a mode this draws random arrays and
also checks what a caller sees besides the numbers. The mode "defects" plants errors in
the C code, builds NumPy's core library again for each one, and requires a difference.

Where two different NaNs meet, stock NumPy's own loops do not agree on which one they
keep. Such differences are counted and do not fail the test. All other bits must be equal.
"""

import argparse
import hashlib
import itertools
import json
import subprocess
import sys
import tempfile
import warnings
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
BUILD = ROOT / "build/numpy"
SOURCE = "numpy/_core/src/umath/ufunc_object.c"
SEEDS = 8
# In place of a seed: the one known difference, the output after an error. See docs/accumulate.md.
EARLY = -2
TYPES = "?bBhHiIlLqQefdgFDGmM"
COMMON = ["add", "multiply", "maximum", "minimum", "fmax", "fmin"]
COMMON += ["logical_or", "logical_and", "bitwise_xor"]
LENGTHS = (0, 1, 2, 3, 4, 7, 8, 9, 15, 17, 24, 31, 32, 33, 40, 65)
# Around the blocks of 8,192 doubles, 16,384 floats and 4,096 complex numbers
WIDE = (500, 2049, 4095, 8191, 8192, 8193, 16383, 16385, 24600, 33000)
OUTPUTS = (
    "none",
    "none",
    "new",
    "same",
    "shifted",
    "flipped",
    "type",
    "order",
    "repeated",
)

DEFECTS = {
    "the last block is lost": (
        "n = nlanes - start < 2 * block ? nlanes - start : block;",
        "n = nlanes - start < block ? nlanes - start : block; if (start && n < block) break;",
    ),
    "strided lanes are copied as contiguous": (
        "if (lane_strides[0] == elsize && lane_strides[1] == elsize) {",
        "if (lane_strides[0] == elsize) {",
    ),
    "object arrays go by rows": (
        "nout == 1 && !needs_api\n            && copy_info[0].func == NULL\n",
        "nout == 1\n",
    ),
    "the output may overlap itself": (
        "                && solve_may_have_internal_overlap(op[0], 1) == 0;",
        ";",
    ),
    "the input steps like the output": (
        "in += axis_strides[1];",
        "in += axis_strides[0];",
    ),
    "only the first of the outer blocks": (
        "count, nlanes);\n            } while (res == 0 && iternext(iter));",
        "count, nlanes);\n            } while (0);",
    ),
    "loops with other bits are let through": (
        "            && lanes_keep_bits(ufunc, context.method, descrs[0]->type_num)\n",
        "",
    ),
    "the third row starts from the first": (
        "out = args[2];",
        "out = args[2]; if (i == 2) args[0] -= axis_strides[0];",
    ),
    "input and running value change places": (
        "{out, in, out + axis_strides[0]};",
        "{in, out, out + axis_strides[0]};",
    ),
    "the output has the lanes of the input": (
        "lane_strides[2] = lane_strides[0];",
        "lane_strides[2] = lane_strides[0] = lane_strides[1];",
    ),
}


def floats(np, r, dt, n):
    """Random words, plain numbers or subnormals, and in half of the arrays special values."""
    kind = r.integers(5)
    if kind == 0 and dt.char != "g":
        return np.frombuffer(r.bytes(n * dt.itemsize), dt).copy()
    if kind == 1:
        x = (np.finfo(dt).smallest_normal * (r.random(n) - 0.5).astype(dt)).astype(dt)
    else:
        x = (r.standard_normal(n) * 10.0 ** r.integers(-3, 4)).astype(dt)
    if r.random() < 0.5:
        special = np.array(["nan", "-nan", "inf", "-inf", "0", "-0"], dt)
        if dt.char != "g":  # payloads, and a signalling NaN
            bits = np.dtype(f"u{dt.itemsize}")
            quiet = int(special[:1].view(bits)[0])
            words = [quiet | int(p) for p in r.integers(1, 200, 3)]
            words.append(quiet ^ (1 << (np.finfo(dt).nmant - 1)) | 5)
            special = np.concatenate([special, np.array(words, bits).view(dt)])
        at = r.random(n) < r.choice([0.002, 0.05])
        x[at] = special[r.integers(len(special), size=at.sum())]
    return x


def elements(np, r, dt, n):
    if dt.kind == "b":  # any byte but zero is true
        return r.integers(0, r.choice([2, 4]), n).astype(np.uint8).view(bool)
    if dt.kind in "iu":
        x = np.frombuffer(r.bytes(n * dt.itemsize), dt).copy()
        small = r.random(n) < r.choice([0, 0.5, 1])
        x[small] = r.integers(0, 4, small.sum()).astype(dt)
        return x
    if dt.kind in "mM":
        x = r.integers(-1000, 1000, n).astype(dt)
        x[r.random(n) < 0.02] = np.array("NaT", dt)
        return x
    if dt.kind == "c":
        x = np.empty(n, dt)
        x.real, x.imag = (floats(np, r, x.real.dtype, n) for _ in range(2))
        return x
    return floats(np, r, dt, n)


def layout(np, r, shape, dt, values=None):
    """A view with a random order of axes, steps and offset, and the bytes around it."""
    axes = r.permutation(len(shape)) if r.random() < 0.5 else np.arange(len(shape))
    steps = r.choice([1, 1, 1, 1, 2, -1, -2, 3], len(shape))
    whole = [max(n * abs(s), 1) for n, s in zip(shape, steps, strict=True)]
    size, offset = int(np.prod(whole)), int(r.choice([0, 0, 0, 1]))
    raw = np.full(size * dt.itemsize + 64, 0xA5, np.uint8)
    a = raw[offset : offset + size * dt.itemsize].view(dt)
    if values is not None:
        a[:] = elements(np, r, values, size).astype(dt)
    a = a.reshape([whole[k] for k in axes]).transpose(np.argsort(axes))
    a = a[tuple(slice(None, None, s) for s in steps)]
    return a[tuple(slice(n) for n in shape)], raw


def words(np, x):
    """The bytes of an array in native order, without the padding of long double."""
    x = np.array(x, x.dtype.newbyteorder("="), order="C")
    if x.dtype.char in "gG" and np.finfo(np.longdouble).nmant == 63:
        return x.view(np.uint8).reshape(-1, 16)[:, :10].tobytes()
    return x.tobytes()


def one_nan(np, x):
    """A copy that has the same NaN wherever a number or a part of it is NaN."""
    x = np.array(x, x.dtype.newbyteorder("="), order="C")
    if x.dtype.kind in "fc" and x.size:
        parts = x.reshape(-1).view(x.real.dtype)
        parts[np.isnan(parts)] = np.nan
    return x


def draw(np, r, ufuncs):
    """One random call: a description, the ufunc, the input, its arguments, all output bytes."""
    name = str(r.choice(COMMON if r.random() < 0.6 else ufuncs))
    dt = np.dtype(str(r.choice(list(TYPES))))
    dt = np.dtype(dt.str + "[s]") if dt.kind in "mM" else dt
    native = dt
    if dt.itemsize > 1 and dt.kind in "iuf" and r.random() < 0.05:
        dt = dt.newbyteorder()
    ndim = int(r.choice([1, 2, 2, 2, 3, 3, 4]))
    shape = [int(n) for n in r.choice(LENGTHS, ndim)]
    if r.random() < 0.6:
        shape = [max(n, 1) for n in shape]
    if ndim == 2 and r.random() < 0.25:
        shape = [int(r.integers(1, 6)), int(r.choice(WIDE))]
        shape = shape[::-1] if r.random() < 0.25 else shape
    elif np.prod(shape) > 60_000:
        shape = [min(n, 15) for n in shape]
    axis = int(r.integers(-ndim, ndim))
    a, raw = layout(np, r, shape, dt, native)
    if r.random() < 0.05:
        one = tuple(slice(1) if r.random() < 0.5 else slice(None) for _ in shape)
        a = np.broadcast_to(a[one], shape)
    kind = str(r.choice(OUTPUTS)) if a.flags.writeable else "none"
    out = None
    if kind == "new":
        out, raw = layout(np, r, shape, dt)
    elif kind == "same":
        out = a
    elif kind == "shifted" and shape[0] > 2:
        a, out = (a[:-1], a[1:]) if r.random() < 0.5 else (a[1:], a[:-1])
    elif kind == "flipped":
        out = a[::-1]
    elif kind == "type":
        out, raw = layout(np, r, shape, np.dtype(str(r.choice(list("fdlqgDe")))))
    elif kind == "order":
        out = raw = np.zeros(shape, dt, order=str(r.choice(["C", "F"])))
    elif kind == "repeated":  # all rows of the output are one row
        row = np.zeros(max([*shape, 1]), dt)
        strides = (0,) * (ndim - 1) + (dt.itemsize,)
        out, raw = np.lib.stride_tricks.as_strided(row, shape, strides), row
    given = {} if out is None else {"out": out}
    if r.random() < 0.15:
        given["dtype"] = np.dtype(str(r.choice(list("fdlgDe"))))
    return (
        f"{name} {dt.str} {shape} {axis} {kind}",
        getattr(np, name),
        a,
        axis,
        given,
        raw,
    )


def random_calls(np, seed, cases):
    ufuncs = sorted(
        n
        for n in dir(np)
        if isinstance(f := getattr(np, n), np.ufunc)
        and (f.nin, f.nout, f.signature, f.__name__) == (2, 1, None, n)
    )
    for i in range(cases):
        r = np.random.default_rng([seed, i])
        text, ufunc, a, axis, given, raw = draw(np, r, ufuncs)
        state = str(r.choice(["warn", "warn", "raise", "ignore"]))
        h, exact = hashlib.sha256(), hashlib.sha256()
        with warnings.catch_warnings(record=True) as caught, np.errstate(all=state):
            warnings.simplefilter("always")
            try:
                x = ufunc.accumulate(a, axis=axis, **given)
            except (TypeError, ValueError, ArithmeticError, RuntimeError) as e:
                answer = f"{type(e).__name__} {e}".replace("\n", " ")
            else:
                answer = x.dtype.str
                h.update(words(np, one_nan(np, x)))
                exact.update(words(np, x))
                if given.get("out") is not None and x.dtype.char not in "gG":
                    x[...] = 0  # what is left are the bytes around the output
                    h.update(raw.tobytes())
        seen = sorted({str(w.message) for w in caught})
        yield f"{seed}.{i} {text} {state} | {answer} {seen} {h.hexdigest()} {exact.hexdigest()}"


def visible(np):
    """What a caller sees besides numbers: order of Python calls, errors, warnings, user types."""
    log = []

    class Item:
        def __init__(self, v):
            self.v = v

        def __add__(self, other):
            log.append((self.v, other.v))
            if other.v == 307:
                raise RuntimeError(f"stopped after {len(log)} calls")
            return Item(3 * self.v + other.v)

    a = np.empty((6, 40), object)
    for i, j in np.ndindex(a.shape):
        a[i, j] = Item(50 * i + j)
    x = np.add.accumulate(a, axis=0)
    yield f"objects {log} {[y.v for y in x.flat]}"
    for i, j in np.ndindex(a.shape):
        a[i, j] = Item(100 * i + j)
    log.clear()
    try:
        np.add.accumulate(a, axis=0)
    except RuntimeError as e:
        yield f"objects {e}"
    calls = []
    f = np.frompyfunc(lambda p, q: calls.append((p, q)) or p + q, 2, 1)
    f.accumulate(np.arange(240).reshape(6, 40).astype(object), axis=0)
    yield f"frompyfunc {calls}"
    text = np.array(
        [["ab" * (i % 9), "c", "é"] * 10 for i in range(6)], np.dtypes.StringDType()
    )
    yield f"strings {np.add.accumulate(text, axis=0).tolist()}"
    from numpy._core._rational_tests import rational

    q = np.array([[rational(i + 1, j + 2) for j in range(40)] for i in range(6)])
    for ufunc in (np.add, np.multiply, np.maximum):
        try:
            yield f"rational {ufunc.accumulate(q, axis=0).tolist()}"
        except OverflowError as e:
            yield f"rational {e}"
    big = np.full((5, 100), 1e308)
    big[2, 7], big[3, 7], big[1, 3] = np.inf, -np.inf, np.nan
    for state, ufunc in itertools.product(
        ("raise", "call"), (np.add, np.multiply, np.maximum)
    ):
        got, out = [], np.zeros(big.shape)
        try:
            with np.errstate(all=state, call=lambda *e, got=got: got.append(e)):
                ufunc.accumulate(big, axis=0, out=out)
        except FloatingPointError as e:
            got.append(e)
        yield f"errors {state} {got} {hashlib.sha256(out.tobytes()).hexdigest()}"
    masked = np.ma.masked_greater(np.arange(450.0).reshape(9, 50), 400)
    yield f"masked {np.cumsum(masked, axis=0).filled(-1).tolist()}"


def early_return(np):
    """The loop for timedelta64 returns at the first overflow. The last lane of `out` after the error."""
    a = np.ones((3, 40), "m8[s]")
    a[:2, 5] = np.iinfo(np.int64).max
    out = np.zeros_like(a)
    try:
        np.add.accumulate(a, axis=0, out=out)
    except OverflowError:
        return " ".join(map(str, out.astype(np.int64)[:, 39]))
    return "no error"


def worker(seed, cases):
    import numpy as np

    print(np._core._multiarray_umath.__file__)
    if seed == EARLY:
        print(early_return(np))
        return
    lines = (
        (f"{x} -" for x in visible(np)) if seed < 0 else random_calls(np, seed, cases)
    )
    print(*lines, sep="\n")


def answers(site, seed, cases):
    env = {
        "PYTHONPATH": str(site),
        "PYTHONDONTWRITEBYTECODE": "1",
        "PATH": "/nonexistent",
    }
    command = [str(BUILD / "python"), __file__, "worker", str(seed), str(cases)]
    p = subprocess.run(command, check=False, env=env, capture_output=True, text=True)
    if p.returncode > 0:  # an error of this test
        raise SystemExit(f"{site.name} seed {seed}: {p.stderr[-2000:]}")
    if p.returncode < 0:  # a signal: the build crashed, and that is an answer too
        return [f"stopped with {p.returncode} -"]
    found, *lines = p.stdout.splitlines()
    if Path(found).parents[2] != site:
        raise SystemExit(f"{site.name} runs {found}")
    return lines


def compare(sites, cases, pool):
    """For each build but the first: the answers that differ from those of the first one, how
    many more keep another NaN, and how many of the runs crashed."""
    jobs = [(site, seed) for site in sites for seed in range(-1, SEEDS)]
    found = dict(zip(jobs, pool.map(lambda j: answers(*j, cases), jobs), strict=True))
    first = [x for k in range(-1, SEEDS) for x in found[sites[0], k]]
    if any(x.startswith("stopped with") for x in first):
        raise SystemExit("\n".join(x for x in first if x.startswith("stopped with")))
    good = sum("Error" not in x for x in first)
    print(f"{len(first)} answers of {sites[0].name}, {good} of them not an error")
    result = {}
    for site in sites[1:]:
        other = []
        for k in range(-1, SEEDS):
            pairs = itertools.zip_longest(
                found[sites[0], k], found[site, k], fillvalue="- -"
            )
            other += [(x, y) for x, y in pairs if x != y]
        real = [(x, y) for x, y in other if x.rsplit(" ", 1)[0] != y.rsplit(" ", 1)[0]]
        crashed = sum(
            found[site, k][0].startswith("stopped with") for k in range(-1, SEEDS)
        )
        result[site.name] = real, len(other) - len(real), crashed
    return result


def driver():
    sys.path.insert(0, str(ROOT / "benchmarks"))
    import accumulate

    accumulate.BUILD = BUILD
    return accumulate


def package(folder, library):
    folder.mkdir()
    return driver().package(folder, library)


def plant(folder, name, k):
    """Compile the patched ufunc_object.c with one defect and link the core library again."""
    tree, old = BUILD / "tree", DEFECTS[name][0]
    text = (tree / SOURCE).read_text()
    if text.count(old) != 1:
        raise SystemExit(f"{name}: {text.count(old)} sites")
    copy = tree / SOURCE.replace("ufunc_object.c", f"defect{k}.c")
    copy.write_text(text.replace(*DEFECTS[name]))
    [stock] = (BUILD / "site/numpy/_core").glob("_multiarray_umath.*.so")
    target = f"numpy/_core/{stock.name}"
    unit = f"{target}.p/src_umath_ufunc_object.c.o"

    tool = ["ninja", "-t", "compdb", "-x"]
    listed = subprocess.run(tool, cwd=tree / "build", check=True, capture_output=True)
    commands = {e["output"]: e["command"] for e in json.loads(listed.stdout)}
    compile_ = commands[unit].replace("/ufunc_object.c", f"/{copy.name}")
    compile_ = compile_.replace(f"-o {unit}", f"-o {folder}/{k}.o")
    compile_ = compile_.replace(f"-MF {unit}.d", f"-MF {folder}/{k}.d")
    library = folder / f"{k}.so"
    link = commands[target].replace(unit, f"{folder}/{k}.o")
    link = link.replace(f"-o {target}", f"-o {library}")
    for command in (compile_, link):
        subprocess.run(command, shell=True, cwd=tree / "build", check=True)
    copy.unlink()
    return package(folder / f"defect-{k}", library)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument(
        "mode", nargs="?", choices=("arms", "defects", "worker"), default="arms"
    )
    p.add_argument("numbers", nargs="*", type=int)
    p.add_argument("--cases", type=int, default=5000, help="random calls per seed")
    p.add_argument("--jobs", type=int, default=2)
    a = p.parse_args()
    if a.mode == "worker":
        worker(*a.numbers)
        return
    driver().check_build()
    with (
        tempfile.TemporaryDirectory(dir=BUILD) as folder,
        ThreadPoolExecutor(a.jobs) as pool,
    ):
        folder = Path(folder).resolve()
        stock = package(folder / "stock", BUILD / "numpy-stock.so")
        if a.mode == "arms":
            arms = ("lanes", "register", "both")
            sites = [package(folder / x, BUILD / f"numpy-{x}.so") for x in arms]
            for site in (stock, *sites):
                [after] = answers(site, EARLY, 0)
                print(f"{site.name}: a lane after a timedelta64 overflow: {after}")
                if after != ("1 0 1" if site.name in ("lanes", "both") else "1 2 3"):
                    raise SystemExit("not what docs/accumulate.md says")
            for name, found in compare([stock, *sites], a.cases, pool).items():
                other, nans, crashed = found
                print(
                    f"{name}: {len(other)} answers differ, {nans} keep another NaN, {crashed} crashes"
                )
                if other:
                    raise SystemExit("\n".join(x[:300] for x in other[0]))
            return
        plants = list(pool.map(lambda x: plant(folder, *x), zip(DEFECTS, range(99))))
        missed = 0
        found = compare([stock, *plants], a.cases, pool).values()
        for name, (other, _, crashed) in zip(DEFECTS, found, strict=True):
            end = "" if other else ", MISSED"
            print(f"{name}: {len(other)} answers differ, {crashed} crashes{end}")
            missed += not other
        if missed:
            raise SystemExit(f"{missed} defects were not found")


if __name__ == "__main__":
    main()
