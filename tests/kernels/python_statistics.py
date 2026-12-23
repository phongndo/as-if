"""Check the exact sums that statistics.patch gives to CPython.

Builds benchmarks/cpython/exact_sums.h as an extension of the running Python and
puts it in front of this Python's own statistics module. Every result must have
the type and the bits of the unchanged module. A quarter of the lists is also
compared with sums of Fractions.
"""

import argparse
import importlib.util
import math
import random
import struct
import subprocess
import sys
import sysconfig
from collections import deque
from decimal import Decimal
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
HEADER = ROOT / "benchmarks/cpython/exact_sums.h"
PATCH = ROOT / "benchmarks/cpython/statistics.patch"
GLUE = """
#define Py_BUILD_CORE_MODULE 1
#include "Python.h"
#include "pycore_critical_section.h"
#include "%s"
static PyObject *sums(PyObject *m, PyObject *args) {
    PyObject *data; int squares;
    if (!PyArg_ParseTuple(args, "Op", &data, &squares)) return NULL;
    return _statistics__exact_sums_impl(m, data, squares);
}
static PyMethodDef methods[] = {{"exact_sums", sums, METH_VARARGS, NULL}, {0}};
static struct PyModuleDef module = {PyModuleDef_HEAD_INIT, "exact_moments", NULL, 0, methods};
PyMODINIT_FUNC PyInit_exact_moments(void) { return PyModule_Create(&module); }
"""
SIZES = (0, 1, 2, 2, 3, 3, 4, 5, 8, 10, 17, 40, 100)
FUNCTIONS = ("mean", "variance", "pvariance", "stdev", "pstdev", "_mean_stdev")


class Whole(int):
    """Exact arithmetic has to ask a subclass for its value."""

    def as_integer_ratio(self):
        return 3 * int(self) + 1, 2


class Real(float):
    def as_integer_ratio(self):
        return 7, 4


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def same_source():
    """The patch adds every line of the header, in order."""
    header = HEADER.read_text().split("*/\n\n", 1)[1]
    added = "\n".join(x[1:] for x in PATCH.read_text().splitlines() if x[:1] == "+")
    head, body = header.split("static PyObject *\n_statistics__exact_sums_impl", 1)
    for part in head, body[body.index("{\n") :]:
        require(part.strip() in added, "statistics.patch and exact_sums.h differ")


def build(out):
    out.mkdir(parents=True, exist_ok=True)
    source, library = out / "exact_moments.c", out / "exact_moments.so"
    source.write_text(GLUE % HEADER)
    library.unlink(missing_ok=True)
    include = sysconfig.get_paths()["include"]
    subprocess.run(
        ["cc", "-std=c11", "-O3", "-DNDEBUG", "-Wall", "-Wextra", "-Werror",
         "-Wno-unused-parameter", "-Wno-missing-field-initializers", "-fPIC", "-shared",
         f"-I{include}", f"-I{include}/internal", source, "-o", library],
        check=True,
    )  # fmt: skip
    return load("exact_moments", library)


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    if spec is None or spec.loader is None:
        raise ValueError(f"no module in {path}")
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


def patched(helper):
    """A second copy of statistics with the two insertions of the patch."""
    import statistics

    module = load("patched_statistics", statistics.__file__)
    old_sum, old_ss = module._sum, module._ss
    used = [0, 0]

    def sums(data, squares):
        found = helper.exact_sums(data, squares)
        used[found is not None] += 1
        return found

    def _sum(data):
        if (found := sums(data, False)) is not None:
            T, count, sx, _, e = found
            return T, Fraction(sx, 1 << e), count
        return old_sum(data)

    def _ss(data, c=None):
        if c is None and (found := sums(data, True)) is not None:
            T, count, sx, sxx, e = found
            ssd = Fraction(count * sxx - sx * sx, count << 2 * e)
            return T, ssd, Fraction(sx, count << e), count
        return old_ss(data, c)

    module._sum, module._ss = _sum, _ss
    return statistics, module, used


def words(x):
    if type(x) is float:
        return "float " + struct.pack(">d", x).hex()
    if type(x) is tuple:
        return tuple(map(words, x))
    return f"{type(x).__name__} {x!r}"


def outcome(f, data):
    try:
        return words(f(data))
    except Exception as e:  # noqa: BLE001 - the exceptions must be equal as well
        return f"{type(e).__name__}: {e}"


def lists(r, rounds):
    """Kinds of items, then sums whose low digits carry or cancel."""

    def sign():
        return r.choice((-1, 1))

    def full(e):
        return math.ldexp(r.getrandbits(53) | 1 | 1 << 52, e - 53)

    kinds = (
        lambda: r.gauss(10, 1),
        r.random,
        lambda: r.randrange(10**6) / 100,
        lambda: float(r.randrange(-50, 50)),
        lambda: sign() * full(r.randrange(-1020, 1024)),
        lambda: sign() * r.getrandbits(r.randrange(1, 60)) * 5e-324,
        lambda: sign() * math.ldexp(1, r.randrange(-1074, 1024)),
        lambda: sign() * sys.float_info.max,
        lambda: r.choice((0.0, -0.0)),
        lambda: r.randrange(-100, 100),
        lambda: sign() * r.getrandbits(r.randrange(1, 64)),
        lambda: r.choice((2**63 - 1, -(2**63), 2**62, 2**63, -(2**63) - 1, 2**32, -1)),
        lambda: r.choice((r.randrange(-9, 9), r.random(), 2**60, 0.5)),
        lambda: math.ldexp(2**53 - 1, r.randrange(-1074, 971)),
        lambda: r.choice((1, 2.5, True, Fraction(1, 3), 3)),
        lambda: r.choice((Decimal("1.5"), 2, Decimal("-.1"))),
        lambda: r.choice((1.0, 2.5, 3, math.inf, -math.inf, math.nan)),
        lambda: r.choice((1.0, "x")),
        lambda: r.choice((1, 2.5, 4, Whole(3), Whole(-8))),
        lambda: r.choice((1, 2.5, 0.5, Real(3), Real(-0.1))),
    )
    for _ in range(rounds):
        kind = r.choice(kinds)
        yield [kind() for _ in range(r.choice(SIZES))]
        yield [math.ldexp(1.0, r.randrange(-1074, 1000))] * 2 ** r.randrange(1, 6)
        e = r.randrange(-1000, 960)
        some = [sign() * full(e + r.randrange(40)) for _ in range(r.choice(SIZES))]
        yield some + [-x for x in some]


def finite(x):
    return type(x) is int or (type(x) is float and math.isfinite(x))


def check(old, new, used, rounds, seed):
    cases = nans = references = 0
    for data in lists(random.Random(seed), rounds):
        cases += 1
        for form in (data, tuple(data), deque(data)) if cases % 8 == 0 else (data,):
            for name in FUNCTIONS:
                taken = used[1]
                want = outcome(getattr(old, name), form)
                found = outcome(getattr(new, name), form)
                if want == found:
                    continue
                # Two calls of the stock code can differ in the sign of a NaN.
                a, b = (str(x).replace("fff8", "7ff8") for x in (want, found))
                require(
                    a == b and used[1] == taken, f"{name}{data[:5]}: {want} != {found}"
                )
                nans += 1
        if cases % 4 == 0 and len(data) > 1 and all(map(finite, data)):
            references += 1
            q = [Fraction(x) for x in data]
            mean = sum(q) / len(q)
            want = sum((x - mean) ** 2 for x in q), mean
            require(new._ss(data)[1:3] == want, f"not the exact sums of {data[:5]}")
    require(used[0] and used[1] > cases, f"helper used {used[1]} times")
    print(
        f"exact-moments: {cases} lists, {references} against Fractions, all equal; "
        f"{nans} NaNs of another sign from stock code; "
        f"helper used {used[1]} times, declined {used[0]}"
    )


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--rounds", type=int, default=2000)
    p.add_argument("--seed", type=int, default=20261222)
    a = p.parse_args()
    old, new, used = patched(build(ROOT / "build/exact-moments"))
    check(old, new, used, a.rounds, a.seed)
    # Last, so that a planted defect in the header has to show in the results.
    same_source()


if __name__ == "__main__":
    main()
