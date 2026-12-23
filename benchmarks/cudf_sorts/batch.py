# The program of the third session, as it was sent, in the layout of this repository.
# The reader compares the syntax tree with the one in the archive. So no statement may
# change here, also where a linter would ask for it.
# ruff: noqa: B023, BLE001, F401, PLW1510
# ty: ignore
"""Sorts and medians in released cuDF with the rules of a patch: which code runs at which size, equal words, whole calls. README.md has the commands.

expect   NumPy computes the expected words for every case and size   (local)
drive    the whole job on the runtime: install, run, pack            (runtime)
run      all cases in one process                                    (runtime)
check    reads a result, refuses it or prints the tables             (local)
mutate   damaged results that `check` must refuse                    (local)
kernels  writes the kernels' sources, for a compiler check           (local)
model    prints the rules and the predictions                        (local)
part     prints the hash that ties expect.json to this file          (local)
covered  has expect.json every cell?                                 (local)
stub     a stand-in for the Colab CLI, for the rehearsal             (local)
"""

import argparse
import contextlib
import gc
import gzip
import hashlib
import json
import os
import re
import shutil
import statistics
import subprocess
import sys
import threading
import time
from collections import namedtuple
from fractions import Fraction
from importlib.metadata import version
from pathlib import Path
from types import SimpleNamespace

import numpy as np

MIN_ROUNDS, ROUNDS, WARM = 7, 101, 2
QS = {"median": [0.5], "quantile": [0.25, 0.5, 0.75], "describe": [0.25, 0.5, 0.75]}
BLOCK = 256
SPAN = 1 << 14  # rows for each block of threads when zeros are counted
FEW = 16  # results of at most this many words are kept as words, not as a hash
LOSS = 0.95  # with the limits below no cell may be under this, at any size
MANY = 3  # quantiles in one call that are selected one by one

# ---------------------------------------------------------------- the rules of the patch: from how many rows on it acts
# Chosen after two sessions on a T4 (2^14, 2^17, 2^20, 2^22 and 2^24 rows), so this session tests them. Below a limit the release's own path runs.
LIMITS = {
    "float key": 1 << 17,  # one f64 key, or one f32 key with nulls
    "f32 key": 1 << 20,  # one f32 key without nulls
    "keys, 64 bits": 1
    << 14,  # several keys of 64 bits together or less. Nothing smaller was measured
    "keys": 1 << 20,  # several keys of more than 64 bits together
    "float quantile": 1 << 22,  # up to 3 quantiles
    "i64 quantile": 1 << 17,
}
RULE = 1 << 22  # the size of the rules with a limit of 2
CARDS = ("T4", "L4")
SCALE = 5  # the rehearsal: 2^22 becomes 2^17


def small(n, scale):
    """Sizes and limits of a rehearsal are 2^scale times smaller, with one row less where the real size has one row less."""
    return ((n + 1) >> scale) - 1 if n & 1 else n >> scale


def called(n):
    k = n.bit_length()
    return (
        f"2^{k - 1}" if n == 1 << (k - 1) else f"2^{k}-1" if n + 1 == 1 << k else str(n)
    )


# Order of the run. 2^22 decides, so it comes early. Around each limit: one row less, where the release must run, and the limit itself.
SIZES = [
    1 << 17,
    1 << 22,
    1 << 20,
    (1 << 17) - 1,
    (1 << 20) - 1,
    (1 << 22) - 1,
    1 << 14,
    (1 << 14) - 1,
    1 << 24,
]
SPARE = 1 << 24  # may be skipped, with a reason

# ---------------------------------------------------------------- cases and arms
ARMS = {  # arm: (what it is, kind)
    "S": ("cuDF as released", "stock"),
    "K": ("the patch of the sorts, with its limits", "patch"),
    "D": ("the whole patch, with its limits", "patch"),
    "U": ("two sorts, or the key by CuPy", "user"),
    "V": ("both keys in one int64, its argsort, take", "user"),
    "T": ("top_k with k = n/2 + 1, then two minima", "user"),
}
USERS = {"sort-f64": "U", "sort2-i32": "UV", "median-r64": "T"}  # at 2^22 only
ALL, SOME = (14, 17, 20, 22, 24), (22,)
Case = namedtuple(
    "Case", "group limit inputs at keys flat", defaults=(0, False)
)  # at: sizes beside those around the limit; keys: how many inputs a frame is sorted by; flat: sorted already
CASES = {
    # C3: one float key as one word
    "sort-f64": Case("C3", "float key", ["f64"], ALL),
    "argsort-f64": Case("C3", "float key", ["f64"], ALL),
    "sort-f32": Case("C3", "f32 key", ["f32"], ALL),
    "argsort-f32": Case("C3", "f32 key", ["f32"], ALL),
    "sort-n32": Case("C3", "float key", ["n32"], ALL),
    "sort-n64": Case("C3", "float key", ["n64"], SOME),
    # C2: several keys
    "sort2-i32": Case("C2", "keys, 64 bits", ["a32", "i32"], ALL, 2),
    "sort2-f32": Case("C2", "keys, 64 bits", ["f32", "g32"], ALL, 2),
    "sort2-few": Case("C2", "keys, 64 bits", ["e32", "h32"], ALL, 2),
    "sort2-done": Case("C2", "keys, 64 bits", ["da32", "db32"], ALL, 2),
    "sort2-wide": Case(
        "C2",
        "keys, 64 bits",
        ["a32", "i32", "r64", "f64", "i64", "a64", "r32", "f32", "g32", "e32"],
        (14, 17, 20, 22),
        2,
    ),
    "sort2-i64": Case("C2", "keys", ["a64", "i64"], ALL, 2),
    "sort2-i64-done": Case("C2", "keys", ["da64", "db64"], ALL, 2),
    "sort2-i32f64": Case("C2", "keys", ["a32", "f64"], ALL, 2),
    "sort3-i32": Case("C2", "keys", ["a32", "e32", "i32"], ALL, 3),
    # C1b: selection by top_k
    "median-r64": Case("C1b", "float quantile", ["r64"], ALL),
    "median-r32": Case("C1b", "float quantile", ["r32"], ALL),
    "median-n32": Case("C1b", "float quantile", ["n32"], ALL),
    "median-z64": Case("C1b", "float quantile", ["z64"], ALL),
    "median-t64": Case("C1b", "float quantile", ["t64"], (24,)),
    "median-c64": Case("C1b", "float quantile", ["c64"], (17,), 0, True),
    "median-s64": Case("C1b", "float quantile", ["s64"], (17,), 0, True),
    "quantile-r64": Case("C1b", "float quantile", ["r64"], ALL),
    "quantile-y64": Case("C1b", "float quantile", ["y64"], (24,)),
    "describe-r64": Case("C1b", "float quantile", ["r64"], ALL),
    "median-i64": Case("C1b", "i64 quantile", ["i64"], ALL),
    "median-a64": Case("C1b", "i64 quantile", ["a64"], SOME),
    "median-da64": Case("C1b", "i64 quantile", ["da64"], SOME, 0, True),
}


def cells(case, scale=0):
    """The sizes of a case."""
    c = CASES[case]
    return [
        n
        for n in (small(n, scale) for n in SIZES)
        if n
        in {
            small(k, scale)
            for k in (*(1 << a for a in c.at), LIMITS[c.limit] - 1, LIMITS[c.limit])
        }
    ]


def arms(case, n, scale=0):
    c = CASES[case]
    return ("SKD" if c.limit == "float quantile" else "SD") + (
        USERS.get(case, "") if n == small(RULE, scale) else ""
    )


def route(case, arm, n, scale=0):
    """Which code must have run, by the limits. The program notes on the device which did, and the reader compares."""
    c, reached = CASES[case], lambda k: n >= small(LIMITS[k], scale)
    if arm not in "KD":
        return ""
    if c.group != "C1b":
        return "radix" if reached(c.limit) else "release"
    if arm == "D" and reached(c.limit) and not c.flat:
        return "select"
    narrow = c.inputs[0] == "r32"  # the only f32 column without nulls
    sort = (
        ""
        if c.flat
        else "release"
        if c.limit == "i64 quantile"
        else "radix"
        if reached("f32 key" if narrow else "float key")
        else "release"
    )
    return " ".join(w for w in ("kept" if arm == "D" else "", sort) if w)


# wrong arms: run once at the first size with the limits switched off, never timed; each must give other words than expected
PLANTED = {
    "sort-f64": {
        "raw": "NaN by its own bits",
        "zeros": "-0 before +0",
        "ties": "equal keys in reverse order",
    },
    "sort-f32": {
        "raw": "NaN by its own bits",
        "zeros": "-0 before +0",
        "ties": "equal keys in reverse order",
    },
    "median-r64": {"rank": "one rank too low"},
    "median-z64": {
        "plain": "a zero without its sign",
        "zeroth": "the zero before the right one",
    },
    "quantile-r64": {"rank": "one rank too low"},
    "sort2-i32": {"swap": "the keys in the wrong order"},
    "sort2-i64": {"swap": "the keys in the wrong order"},
    "sort3-i32": {"last": "the last key ignored"},
    "sort-n32": {"side": "nulls on the wrong side"},
}
# a limit that is off by one row: the noted route must differ from the expected one at one row less ("early") or at the limit ("late")
SHIFTS = {"early": -1, "late": 1}
LOOSE = {"T"}  # need not keep the sign of a zero: compared by value
# (group, case, first arm, second arm, limit, text), all at 2^22. The limits of 2 were fixed by the lead before the first and the second session.
RULES = [
    (
        "C3",
        "sort-f64",
        "S",
        "D",
        2.0,
        "Series.sort_values of f64, the claim about whole calls",
    ),
    (
        "C3",
        "argsort-f64",
        "S",
        "D",
        2.0,
        "Series.argsort of f64, a smaller claim of its own",
    ),
    ("C2", "sort2-i32", "S", "D", 2.0, "sort_values(by=[a, b]) of two i32 keys"),
    (
        "C1b",
        "median-r64",
        "K",
        "D",
        2.0,
        "Series.median of f64 by top_k against the release with the patch of the sorts",
    ),
    (
        "C3",
        "sort-f64",
        "U",
        "D",
        None,
        "Series.sort_values of f64 against the best that a user can write",
    ),
    (
        "C2",
        "sort2-i32",
        "U",
        "D",
        None,
        "two i32 keys against two calls of sort_values",
    ),
    (
        "C2",
        "sort2-i32",
        "V",
        "D",
        None,
        "two i32 keys against one int64 key made by the user",
    ),
    (
        "C1b",
        "median-r64",
        "T",
        "D",
        None,
        "Series.median of f64 against the user's top_k, which may lose the sign of a zero",
    ),
]
# Predictions of S/arm where the patch acts, for 2^14, 2^17, 2^20, 2^22, 2^24, written before the run. Ratios of the second session, or guesses for the
# new cases (n64, t64, y64, a64). U and T: first session. V: a guess. K is the patch of the sorts. Below a limit: the arm that then runs, so 1.00 for the release. For a T4.
AT = (14, 17, 20, 22, 24)
LOOK = {
    "sort-f64": {"D": (0, 1.22, 1.95, 2.2, 2.3), "U": (0, 0, 0, 1.7, 0)},
    "argsort-f64": {"D": (0, 1.5, 3.0, 3.6, 3.9)},
    "sort-f32": {"D": (0, 0, 1.2, 1.3, 1.3)},
    "argsort-f32": {"D": (0, 0, 1.45, 1.8, 1.9)},
    "sort-n32": {"D": (0, 1.2, 1.6, 2.7, 4.5)},
    "sort-n64": {"D": (0, 1.1, 0, 2.3, 0)},
    "sort2-i32": {
        "D": (1.2, 1.3, 2.5, 4.6, 6.8),
        "U": (0, 0, 0, 3.2, 0),
        "V": (0, 0, 0, 4.2, 0),
    },
    "sort2-f32": {"D": (1.2, 1.3, 1.9, 3.2, 5.0)},
    "sort2-few": {"D": (1.3, 1.5, 2.4, 2.9, 3.2)},
    "sort2-done": {"D": (1.2, 1.2, 1.6, 1.9, 2.0)},
    "sort2-wide": {"D": (1.2, 1.2, 1.9, 2.6, 0)},
    "sort2-i64": {"D": (0, 0, 3.3, 4.9, 6.3)},
    "sort2-i64-done": {"D": (0, 0, 2.2, 3.2, 3.8)},
    "sort2-i32f64": {"D": (0, 0, 2.7, 4.3, 5.7)},
    "sort3-i32": {"D": (0, 0, 2.9, 5.1, 6.9)},
    "median-r64": {
        "K": (0, 1.3, 2.1, 2.8, 3.4),
        "D": (0, 0, 0, 6.4, 13.5),
        "T": (0, 0, 0, 10.2, 0),
    },
    "median-r32": {"K": (0, 0, 1.2, 1.6, 1.8), "D": (0, 0, 0, 3.0, 4.9)},
    "median-n32": {"K": (0, 1.3, 1.85, 4.9, 10.9), "D": (0, 0, 0, 8.4, 26.0)},
    "median-z64": {"K": (0, 1.3, 2.2, 3.0, 3.4), "D": (0, 0, 0, 5.5, 10.0)},
    "median-t64": {"K": (0, 0, 0, 2.8, 3.4), "D": (0, 0, 0, 4.4, 8.0)},
    "median-c64": {"K": (1.0,) * 5, "D": (1.0,) * 5},
    "median-s64": {"K": (1.0,) * 5, "D": (1.0,) * 5},
    "quantile-r64": {"K": (0, 1.2, 2.0, 2.9, 3.35), "D": (0, 0, 0, 4.35, 7.0)},
    "quantile-y64": {"K": (0, 0, 0, 2.9, 3.35), "D": (0, 0, 0, 3.0, 4.4)},
    "describe-r64": {"K": (0, 1.06, 1.5, 2.2, 2.8), "D": (0, 0, 0, 2.8, 4.6)},
    "median-i64": {"D": (0, 1.3, 2.0, 3.6, 5.6)},
    "median-a64": {"D": (0, 1.2, 0, 3.0, 0)},
    "median-da64": {"D": (1.0,) * 5},
}


def model(case, n, arm, base="S"):
    """Predicted base/arm at a size of the paid run; None where there is no prediction."""
    look, k = (
        LOOK[case],
        n.bit_length() - 1 + (n & 1),
    )  # one row less than a limit: the times of the limit, by the other route

    def gain(a):
        if a == "D" and n < LIMITS[CASES[case].limit]:
            a = "K" if "K" in look else "S"
        if a == "K" and n < LIMITS["f32 key" if case == "median-r32" else "float key"]:
            a = "S"
        return 1.0 if a == "S" else look[a][AT.index(k)]

    if k not in AT or not gain(arm) or not gain(base):
        return None
    return gain(arm) / gain(base)


# ---------------------------------------------------------------- inputs and expected words, NumPy only


def words(tag, n):
    """SplitMix64, so that inputs do not depend on the version of NumPy."""
    seed = np.uint64(
        int.from_bytes(hashlib.sha256(tag.encode()).digest()[:8], "little")
    )
    z = np.arange(1, n + 1, dtype=np.uint64) * np.uint64(0x9E3779B97F4A7C15) + seed
    z = (z ^ (z >> np.uint64(30))) * np.uint64(0xBF58476D1CE4E5B9)
    z = (z ^ (z >> np.uint64(27))) * np.uint64(0x94D049BB133111EB)
    return z ^ (z >> np.uint64(31))


F = {np.dtype("f4"): (np.uint32, 32, 23), np.dtype("f8"): (np.uint64, 64, 52)}


def special(tag, n, dt):
    """Many ties, NaN of both signs with several payloads, both zeros, infinities, subnormals, and any word."""
    U, bits, man = F[np.dtype(dt)]
    r, s = words(tag, n), words(tag + "/special", n)
    out = (((r >> np.uint64(44)).astype(dt) - (1 << 19)) / 8).view(U).copy()
    kind, low = (
        (s >> np.uint64(58)).astype(np.uint32),
        (r if bits == 64 else s & np.uint64(0xFFFFFFFF)).astype(U),
    )
    sign, inf, frac = (
        U(1) << U(bits - 1),
        U((1 << (bits - 1 - man)) - 1) << U(man),
        U((1 << man) - 1),
    )
    payload = (low & frac) | U(1)
    for k, w in enumerate(
        (
            inf | payload,
            sign | inf | payload,
            np.zeros(n, U),
            np.full(n, sign),
            np.full(n, inf),
            np.full(n, sign | inf),
            (low & sign) | (low % U(100) + U(1)),
            low,
        )
    ):
        out = np.where(kind == k, w, out)
    return out.view(dt)


def normal(tag, n, dt):
    """Signs, 32 exponents around 1 and random fractions: no special value, few ties."""
    U, bits, man = F[np.dtype(dt)]
    r, s = words(tag, n), words(tag + "/s", n)
    e = ((s >> np.uint64(8)) % np.uint64(32)).astype(U) + U(
        (1 << (bits - 2 - man)) - 1 - 20
    )
    return (
        ((s >> np.uint64(63)).astype(U) << U(bits - 1))
        | (e << U(man))
        | (r.astype(U) & U((1 << man) - 1))
    ).view(dt)


BIG = (1 << 40) + 12345  # spreads few distinct values over all bytes of an i64


def column(name, n):
    t = f"{name}/{n}/"
    if name in ("f32", "g32"):
        return special(t, n, "f4")
    if name == "f64":
        return special(t, n, "f8")
    if name in ("i32", "i64"):
        return (
            words(t, n).astype(np.uint32).view(np.int32)
            if name == "i32"
            else words(t, n).view(np.int64)
        )
    if name in ("a32", "a64"):  # 1024 distinct values
        a = (words(t, n) >> np.uint64(54)).astype(np.int64) - 512
        return a.astype(np.int32) if name == "a32" else a * BIG
    if name in ("e32", "h32"):  # 8 and 5 distinct values
        return (words(t, n) % np.uint64(8 if name == "e32" else 5)).astype(np.int32) - 2
    if name in ("da32", "da64"):  # sorted, 1024 distinct values
        a = np.arange(n, dtype=np.int64) * 1024 // n - 512
        return a.astype(np.int32) if name == "da32" else a * BIG
    if name in ("db32", "db64"):  # rises from row to row
        bits, m = 32 if name == "db32" else 64, (n - 1).bit_length()
        w = (np.arange(n, dtype=np.uint64) << np.uint64(bits - m)) + (
            words(t, n) >> np.uint64(64 - bits + m)
        )
        return (
            (w.astype(np.uint32) ^ np.uint32(1 << 31)).view(np.int32)
            if bits == 32
            else (w ^ np.uint64(1 << 63)).view(np.int64)
        )
    if name in ("r32", "r64"):
        return normal(t, n, "f4" if name == "r32" else "f8")
    if (
        name == "z64"
    ):  # the median is a zero: 45% below, 45% above, 10% zeros of both signs
        x, s = normal(t, n, "f8").copy(), words(t + "zero", n)
        zero = s % np.uint64(10) == 0
        x[zero] = 0
        at = np.flatnonzero(zero)
        x[at] = np.where(s[at] >> np.uint64(63), -0.0, 0.0)
        below = int((x < 0).sum())
        for r in (
            (n - 1) // 2,
            n // 2,
        ):  # so that taking the first zero, or any +0, shows
            x[at[r - below]] = -0.0
        x[at[(n - 1) // 2 - below - 1]] = 0.0
        return x
    if name in ("n32", "n64"):  # 10% NaN: cuDF's constructor makes them null
        x = normal(t, n, "f4" if name == "n32" else "f8")
        return np.where(
            words(t + "null", n) % np.uint64(10) == 0, x.dtype.type(np.nan), x
        )
    if name == "t64":  # two neighbours, so that no digit but the last tells them apart
        return (words(t, n) >> np.uint64(63)).view(np.int64).astype(
            np.float64
        ) * 2.0**-52 + 1.0
    if name == "y64":  # 60% zeros of both signs, so that all three quartiles are zeros
        x, s = normal(t, n, "f8").copy(), words(t + "zero", n)
        zero = s % np.uint64(10) < 6
        return np.where(zero, np.where(s >> np.uint64(63), -0.0, 0.0), x)
    if name == "c64":
        return np.full(n, 1.5)
    if name == "s64":  # sorted, all distinct
        return (np.arange(n, dtype=np.float64) - n // 3) / 8
    raise KeyError(name)


def key(a, asc=True, null=None):
    """NumPy's version of the one-word key. A null gets the word after or before every other word."""
    if a.dtype.kind == "i":
        U = np.dtype(f"u{a.dtype.itemsize}").type
        k = a.view(U) ^ (U(1) << U(8 * a.dtype.itemsize - 1))
        return k if asc else ~k
    U, bits, _ = F[a.dtype]
    b, sign = a.view(U), U(1) << U(bits - 1)
    k = np.where(b & sign, ~b, b | sign)
    k = np.where(a == 0, sign, k)
    nan = np.isnan(a)
    k = np.where(nan, ~U(1), k)
    if not asc:
        k = ~k
    if null:
        k = np.where(nan, {"last": ~U(0), "first": U(0)}[null], k)
    return k


def lerp_all(lo, hi, f):
    """Results of (1 - f) * lo + f * hi in double: plain, and with either product fused."""
    lo, hi, g = float(lo), float(hi), 1.0 - f
    fused = lambda a, b, c: (
        float(Fraction(a) * Fraction(b) + Fraction(c)) if a * b + c else a * b + c
    )
    return [g * lo + f * hi, fused(g, lo, f * hi), fused(f, hi, g * lo)]


def ranks(n, q):
    v = q * (n - 1)
    return int(np.floor(v)), int(np.ceil(v)), v - np.floor(v)


def wanted(case, col):
    """List of accepted outputs; more than one only where the compiler may fuse a product and a sum."""
    c, a, keys = case, [col(k) for k in CASES[case].inputs], CASES[case].keys
    x = a[0]
    if keys:
        p = np.lexsort([key(k) for k in reversed(a[:keys])])
        return [[p, *(v[p] for v in a)]]
    if c.startswith(("sort-", "argsort-")):
        p = np.argsort(
            key(x, null="last" if c.endswith(("n32", "n64")) else None), kind="stable"
        )
        return [[p, x[p]] if c.startswith("sort-") else [p]]
    x = x[~np.isnan(x)]
    x = x[np.argsort(key(x), kind="stable")]
    out, kind = [], c.split("-")[0]
    alts = [
        lerp_all(x[lo], x[hi], f) for lo, hi, f in (ranks(len(x), q) for q in QS[kind])
    ]
    for k in range(3):
        v = np.array([w[k] for w in alts])
        if kind == "median" and x.dtype.kind == "f":
            v = v.astype(x.dtype)
        if kind == "describe":
            v = np.r_[len(x), x[0], v, x[-1]].astype(np.float64)
        out.append([v])
    return out


def pin(arrays):
    """A name for the words: the words themselves if they are few, else a hash."""
    arrays = [np.ascontiguousarray(a) for a in arrays]
    if sum(a.size for a in arrays) <= FEW:
        return " ".join(
            f"{a.dtype}:"
            + ",".join(f"{int(w):x}" for w in a.reshape(-1).view(f"u{a.itemsize}"))
            for a in arrays
        )
    h = hashlib.blake2b(digest_size=32)
    for a in arrays:
        h.update(f"{a.dtype} {a.shape};".encode())
        h.update(memoryview(a).cast("B"))
    return h.hexdigest()


def numbers(p):
    """The values of a pin of few words, for the arms that may lose the sign of a zero."""
    t, w = p.split(":")
    return (
        np.array([int(k, 16) for k in w.split(",")], f"u{np.dtype(t).itemsize}").view(t)
        + 0.0
    ).tolist()


def same(got, want, loose=False):
    return got in want or bool(
        loose and ":" in got and any(numbers(got) == numbers(w) for w in want)
    )


def first_diff(got, want):
    for i, (g, w) in enumerate(zip(got, want)):
        if g.shape != w.shape or g.dtype != w.dtype:
            return {
                "output": i,
                "shape": [str(g.dtype), list(g.shape), str(w.dtype), list(w.shape)],
            }
        U = f"u{g.itemsize}"
        a, b = (
            np.ascontiguousarray(g).reshape(-1).view(U),
            np.ascontiguousarray(w).reshape(-1).view(U),
        )
        bad = np.flatnonzero(a != b)
        if len(bad):
            j = int(bad[0])
            return {
                "output": i,
                "index": j,
                "got": f"{int(a[j]):x}",
                "want": f"{int(b[j]):x}",
                "differ": len(bad),
                "of": len(a),
            }
    return None


class Columns:
    """Columns of one size, made once."""

    def __init__(self, n):
        self.n, self.have = n, {}

    def __call__(self, name):
        if name not in self.have:
            self.have[name] = column(name, self.n)
        return self.have[name]


def part(o=None):
    """Hash of this file down to the kernels: cases, inputs and expected words. expect.json is tied to it."""
    h = hashlib.sha256(
        Path(__file__)
        .read_text()
        .split("\n# " + "-" * 64 + " the kernels of")[0]
        .encode()
    ).hexdigest()
    return print(h) if o else h


def covered(o):
    """Has expect.json the words for every cell of the paid run and of the rehearsal?"""
    e = json.loads(Path(o.expect).read_text())
    want = {f"{c}/{n}" for k in (0, SCALE) for c in CASES for n in cells(c, k)}
    lack = sorted(want - set(e["cases"]))
    print(
        f"{len(want) - len(lack)} of {len(want)} cells have expected words", *lack[:5]
    )
    return int(bool(lack) or e.get("part") != part())


def expected(o):
    f = Path(o.out)
    out = json.loads(f.read_text()) if o.add and f.exists() else {}
    if out.get("part") != part():
        out = {"part": part(), "cases": {}, "inputs": {}}
    out["numpy"] = np.__version__
    for n in dict.fromkeys(small(n, k) for k in o.scales for n in (o.sizes or SIZES)):
        todo = [c for c in CASES if any(n in cells(c, k) for k in o.scales)]
        col = Columns(n)
        for case in todo:
            out["cases"][f"{case}/{n}"] = list(
                dict.fromkeys(pin(w) for w in wanted(case, col))
            )
        out["inputs"].update({f"{k}/{n}": pin([v]) for k, v in col.have.items()})
        print(f"{called(n)}: {len(todo)} cases, {len(col.have)} columns", flush=True)
    f.write_text(json.dumps(out, indent=1))


# ---------------------------------------------------------------- the kernels of the patched arms

KERNELS = r"""
// The word whose unsigned order is cuDF's order: both zeros one word, every NaN one word above infinity.
// 0 and the largest word are left free on both sides, also after the flip for descending: they are for nulls.
__device__ K key(K b) {
  const K sign = (K)1 << (BITS - 1), a = b & ~sign;
#ifndef ZEROS
  if (a == 0) return sign;
#endif
#ifndef RAW
  if (a > INF) return ~(K)1;
#endif
  return (b & sign) ? ~b : (b | sign);
}
__device__ bool valid(const unsigned int *mask, int i) { return !mask || ((mask[i >> 5] >> (i & 31)) & 1u); }

extern "C" __global__ void keys(const K *x, const unsigned int *mask, K null, K flip, int n, K *out) {
  const int i = blockIdx.x * blockDim.x + threadIdx.x;
  if (i < n) out[i] = valid(mask, i) ? (K)(key(x[i]) ^ flip) : null;
}

extern "C" __global__ void ikeys(const K *x, K flip, int n, K *out) {
  const int i = blockIdx.x * blockDim.x + threadIdx.x;
  if (i < n) out[i] = x[i] ^ flip;
}

extern "C" __global__ void pack(const unsigned int *hi, const unsigned int *lo, int n, unsigned long long *out) {
  const int i = blockIdx.x * blockDim.x + threadIdx.x;
  if (i < n) out[i] = (unsigned long long)hi[i] << 32 | lo[i];
}

// For each SPAN of rows: zeros of either sign, zeros with the sign bit, other words with the sign bit, in 20 bits each. Nulls do not count.
extern "C" __global__ void zeros(const K *x, const unsigned int *mask, int n, unsigned long long *out) {
  const int begin = blockIdx.x * SPAN, end = n - begin < SPAN ? n : begin + SPAN;
  unsigned long long c = 0;
  for (int i = begin + threadIdx.x; i < end; i += blockDim.x) {
    if (!valid(mask, i)) continue;
    const bool sign = x[i] >> (BITS - 1);
    c += (K)(x[i] << 1) == 0 ? 1ull | (unsigned long long)sign << 20 : (unsigned long long)sign << 40;
  }
  if (c) atomicAdd(&out[blockIdx.x], c);
}
"""


def source(bits, defect=""):
    word, inf = (
        ("unsigned int", "0x7F800000u")
        if bits == 32
        else ("unsigned long long", "0x7FF0000000000000ull")
    )
    return (
        f"typedef {word} K;\n#define BITS {bits}\n#define INF {inf}\n#define SPAN {SPAN}\n"
        + (f"#define {defect}\n" if defect else "")
        + KERNELS
    )


class Lab:
    """The release and the arms. Everything goes through public calls of CuPy and pylibcudf;
    only the two functions that a patch would change are replaced inside cudf (`patched`)."""

    def __init__(self, scale=0):
        import cudf
        import cupy
        import pylibcudf
        import rmm
        from cudf.core._internals import sorting
        from cudf.core.column import numerical_base
        from cudf.core.column.column import ColumnBase

        self.cudf, self.cp, self.plc, self.rmm = cudf, cupy, pylibcudf, rmm
        self.sorting, self.base, self.ColumnBase = (
            sorting,
            numerical_base.NumericalBaseColumn,
            ColumnBase,
        )
        self.stock_order_by, self.stock_quantile = sorting.order_by, self.base.quantile
        T = pylibcudf.types.TypeId
        self.dtypes = {
            T.FLOAT32: np.dtype("f4"),
            T.FLOAT64: np.dtype("f8"),
            T.INT32: np.dtype("i4"),
            T.INT64: np.dtype("i8"),
        }
        self.modules, self.functions, self.orders, self.wrong = {}, {}, {}, ""
        self.limits, self.force, self.took = (
            {k: small(v, scale) for k, v in LIMITS.items()},
            False,
            [],
        )
        o, n = pylibcudf.types.Order, pylibcudf.types.NullOrder
        self.up, self.down, self.after, self.before = (
            o.ASCENDING,
            o.DESCENDING,
            n.AFTER,
            n.BEFORE,
        )

    def kernel(self, bits, name):
        defect = {"raw": "RAW", "zeros": "ZEROS"}.get(self.wrong, "")
        if (bits, defect) not in self.modules:
            self.modules[bits, defect] = self.cp.RawModule(code=source(bits, defect))
        if (bits, defect, name) not in self.functions:
            self.functions[bits, defect, name] = self.modules[
                bits, defect
            ].get_function(name)
        return self.functions[bits, defect, name]

    def rows(self, bits, name, n, *args):
        self.kernel(bits, name)(
            ((n + BLOCK - 1) // BLOCK,), (BLOCK,), args
        )  # the grid counts blocks

    def view(self, buffer, dtype):
        """The memory of a buffer as an array, by its address: cudf's own array interface would count as a write and may copy."""
        if isinstance(buffer, self.cp.ndarray):
            return buffer.view(dtype)
        dtype = np.dtype(dtype)
        cai = {
            "data": (buffer.ptr, False),
            "shape": (buffer.size // dtype.itemsize,),
            "typestr": dtype.str,
            "version": 3,
        }
        return self.cp.asarray(
            SimpleNamespace(__cuda_array_interface__=cai, owner=buffer)
        )

    def column(self, array):
        return self.plc.Column.from_cuda_array_interface(array)

    def host(self, col):
        """The values of a column on the host, whatever stands under a null."""
        if not col.size():
            return np.empty(0, self.dtypes[col.type().id()])
        return self.cp.asnumpy(
            self.view(col.data(), self.dtypes[col.type().id()])[: col.size()]
        )

    # ------------------------------------------------ pieces of a patch, on pylibcudf columns
    def data(self, col):
        """Words and null mask of a column that starts at row 0."""
        if col.offset():
            raise ValueError("a sliced column")
        size = self.plc.types.size_of(col.type())
        U = np.dtype(f"u{size}")
        x = self.view(col.data(), U)[: col.size()]
        mask = (
            self.view(col.null_mask(), np.uint32) if col.null_count() else np.uint64(0)
        )
        return x, mask, U.type, 8 * size

    # ------------------------------------------------ the rules: which columns, and from how many rows
    def reached(self, limit, n):
        return self.force or n >= self.limits[limit] + SHIFTS.get(self.wrong, 0)

    def sort_limit(self, cols):
        """The limit for a sort by these cudf columns; None: the patch has nothing for them. An integer with nulls has no word to spare for a null."""
        if not all(
            c.dtype in self.dtypes.values()
            and (c.dtype.kind == "f" or not c.null_count)
            for c in cols
        ):
            return None
        if len(cols) > 1:
            return (
                "keys, 64 bits" if sum(c.dtype.itemsize for c in cols) <= 8 else "keys"
            )
        c = cols[0]  # one integer key takes the radix sort already
        return (
            None
            if c.dtype.kind != "f"
            else "f32 key"
            if c.dtype.itemsize == 4 and not c.null_count
            else "float key"
        )

    def quantile_limit(self, dtype):
        return (
            {"f": "float quantile", "i": "i64 quantile"}[dtype.kind]
            if dtype in self.dtypes.values()
            and (dtype.itemsize == 8 or dtype.kind == "f")
            else None
        )

    def word(self, col, asc=True, null_last=True):
        x, mask, U, bits = self.data(col)
        n, ones = col.size(), ~U(0)
        out = self.cp.empty(n, U)
        flip = U(0) if asc else ones
        if self.dtypes[col.type().id()].kind == "f":
            if self.wrong == "side":
                null_last = not null_last
            self.rows(
                bits,
                "keys",
                n,
                x,
                mask,
                ones if null_last else U(0),
                flip,
                np.int32(n),
                out,
            )
        else:
            self.rows(bits, "ikeys", n, x, U(1) << U(bits - 1) ^ flip, np.int32(n), out)
        return out

    def order(self, words):
        """The radix argsort of the release, on an unsigned column."""
        plc = self.plc
        order = lambda w: plc.sorting.stable_sorted_order(
            plc.Table([self.column(w)]), [self.up], [self.after]
        )
        if self.wrong == "ties":
            return self.column(
                self.cp.ascontiguousarray(
                    self.view(order(~words).data(), np.int32)[::-1]
                )
            )
        return order(words)

    def take(self, col, order):
        g = self.plc.copying
        return g.gather(
            self.plc.Table([col]), order, g.OutOfBoundsPolicy.DONT_CHECK
        ).columns()[0]

    def orders_by(self, words):
        """Order by columns of 32-bit or 64-bit words, the first most significant.
        Two neighbours of 32 bits go into one word. Then one stable argsort for each word, the last first."""
        if self.wrong == "swap":
            words = words[::-1]
        if self.wrong == "last":
            words = words[:-1]
        parts, i = [], len(words)
        while i:
            w = words[i - 1]
            if i > 1 and w.itemsize == 4 and words[i - 2].itemsize == 4:
                both = self.cp.empty(len(w), np.uint64)
                self.rows(32, "pack", len(w), words[i - 2], w, np.int32(len(w)), both)
                w, i = both, i - 1
            parts.append(w)
            i -= 1
        order = self.order(parts[0])
        for w in parts[1:]:
            w = self.view(self.take(self.column(w), order).data(), w.dtype)
            order = self.take(order, self.order(w))
        return order

    def select(self, col, n, q, name, exact):
        """Quantiles of the n >= 2 valid rows of a column without NaN. top_k promises which keys it returns, not which of the tied rows and not their order."""
        plc, top, at, memo = self.plc, self.plc.sorting.top_k, [], []
        for v in q:
            lo, hi, f = ranks(n, v)
            if (
                name not in ("linear", "midpoint") and self.wrong != "nearest"
            ):  # one element: name its rank here, the rounding of a half depends on the rank
                lo = hi = {
                    "lower": lo,
                    "higher": hi,
                    "nearest": int(np.rint(v * (n - 1))),
                }[name]
                f = 0.0
            at.append((lo, hi, f))
        near, found, short = {a[:2] for a in at}, {}, self.wrong == "rank"
        for side in (
            sorted((a for a in near if a[1] < n - a[0]), reverse=True),
            sorted(a for a in near if a[1] >= n - a[0]),
        ):
            t = col
            for (
                lo,
                hi,
            ) in (
                side
            ):  # from the smaller side, each selection from the rows of the one before
                small = hi < n - lo
                t = top(
                    t,
                    (hi + 1 if small else n - lo) - short,
                    self.up if small else self.down,
                )
                found[lo, hi] = top(t, hi - lo + 1, self.down if small else self.up)
        out = []
        for lo, hi, f in at:
            p = found[lo, hi]
            v = self.host(p)
            if v.dtype.kind == "f" and (v == 0).any():
                p, v = self.signed(col, p, np.sort(v), lo, memo)
            order = (0, 0) if lo == hi else (0, 1) if v[0] <= v[1] else (1, 0)
            if self.wrong == "onerow" and lo == hi:
                order = (0,)
            if order not in self.orders:
                self.orders[order] = self.column(
                    self.cp.asarray(np.array(order, np.int32))
                )
            how = (
                "lower" if self.wrong == "skipped" and lo == hi else name
            )  # the value itself, where the release computes 1 * x + 0 * x
            out.append(
                plc.quantiles.quantile(
                    p,
                    [f],
                    plc.types.Interpolation[how.upper()],
                    self.orders[order],
                    exact,
                )
            )
        return out[0] if len(out) == 1 else plc.concatenate.concatenate(out)

    def signed(self, col, p, v, lo, memo):
        """A stable sort keeps zeros in the order of the input, top_k may return any of them. So give each zero in v, ranks lo and up, its own sign."""
        cp = self.cp
        x, mask, U, bits = self.data(col)
        if self.wrong == "plain":
            v = v + 0.0
            return self.column(cp.asarray(v)), v
        if not memo:  # one look at the column, however many quantiles are zeros
            out = cp.zeros((len(x) + SPAN - 1) // SPAN, np.uint64)
            self.kernel(bits, "zeros")(
                (len(out),), (BLOCK,), (x, mask, np.int32(len(x)), out)
            )
            memo += [
                (out.get() >> np.uint64(20 * k) & np.uint64(2**20 - 1)).astype(np.int64)
                for k in range(3)
            ]
        zeros, minus, below = memo
        if not minus.sum():
            return p, self.host(p)
        end = np.cumsum(zeros)
        for j in np.flatnonzero(v == 0):
            t = (
                lo + int(j) - int(below.sum()) - (self.wrong == "zeroth")
            )  # the t-th zero of the column
            b = int(np.searchsorted(end, t, side="right"))
            i = slice(b * SPAN, min((b + 1) * SPAN, len(x)))
            w = x[i].get()
            is_zero = w << U(1) == 0
            if col.null_count():
                is_zero &= np.unpackbits(
                    mask[i.start // 32 : (i.stop + 31) // 32].get().view(np.uint8),
                    bitorder="little",
                )[: len(w)].astype(bool)
            v[j] = w[np.flatnonzero(is_zero)[t - int(end[b] - zeros[b])]].view(v.dtype)
        return self.column(cp.asarray(v)), v

    # ------------------------------------------------ the two functions of cudf that a patch would change
    def order_by(self, columns_from_table, ascending, na_position, *, stable):
        cols, asc, na = list(columns_from_table), list(ascending), list(na_position)
        limit = self.sort_limit(cols)
        if limit and self.reached(limit, len(cols[0])):
            with self.sorting.access_columns(
                *cols, mode="read", scope="internal"
            ) as got:
                p = [c.plc_column for c in got]
                if not any(c.offset() for c in p):
                    self.took.append("radix")
                    return self.orders_by(
                        [self.word(c, a, k == "last") for c, a, k in zip(p, asc, na)]
                    )
        self.took.append("release")
        return self.stock_order_by(cols, asc, na, stable=stable)

    def quantile(lab):
        def quantile(self, q, interpolation, exact, return_scalar):
            def kept():
                lab.took.append("kept")
                return lab.stock_quantile(self, q, interpolation, exact, return_scalar)

            limit = lab.quantile_limit(self.dtype)
            if (
                not limit
                or not lab.reached(limit, len(self))
                or not 0 < len(q) <= MANY
                or np.logical_or(q < 0, q > 1).any()
            ):
                return kept()
            no_nans = self.nans_to_nulls()
            n = len(no_nans) - no_nans.null_count
            if (
                n < 2
                or no_nans.is_monotonic_increasing
                or (no_nans.is_monotonic_decreasing and lab.wrong != "reverse")
            ):
                return kept()  # sorted either way: the release takes its short cut
            with lab.sorting.access_columns(
                no_nans, mode="read", scope="internal"
            ) as got:
                col = (got[0] if isinstance(got, (tuple, list)) else got).plc_column
                if col.offset():
                    return kept()
                lab.took.append("select")
                r = lab.select(
                    col,
                    n,
                    [float(v) for v in q],
                    interpolation,
                    exact and interpolation in {"linear", "midpoint"},
                )
            r = lab.ColumnBase.create(r, lab.dtypes[r.type().id()])
            if not return_scalar:
                return r
            r = r.element_indexing(0)
            if (
                interpolation in {"lower", "higher", "nearest"}
                and self.dtype.type(r) == r
            ):  # as the release ends its function
                r = self.dtype.type(r)
            return r

        return quantile

    @contextlib.contextmanager
    def patched(self, arm):
        """K: the sorts; D: the sorts and the quantiles. The other arms run the release as it is."""
        self.took = []
        if arm in ("K", "D"):
            self.sorting.order_by = self.order_by
        if arm == "D":
            self.base.quantile = self.quantile()
        try:
            yield
        finally:
            self.sorting.order_by, self.base.quantile = (
                self.stock_order_by,
                self.stock_quantile,
            )

    # ------------------------------------------------ what a user can write today
    def user_sort(self, s):
        cp, x = self.cp, s.values
        U, bits, _ = F[np.dtype(x.dtype)]
        w, sign = x.view(U), U(1) << U(bits - 1)
        zero = (
            (w & ~sign) == 0
        )  # not x == 0: CuPy compiles with -ftz=true, which takes a subnormal f32 for a zero
        w = cp.where(
            zero, sign, cp.where(cp.isnan(x), ~U(1), cp.where(w & sign, ~w, w | sign))
        )
        return s.take(self.cudf.Series(w).argsort())

    def user_pack(self, d, a, b):
        a, b = d[a].values.astype(np.int64), d[b].values.astype(np.int64)
        return d.take(self.cudf.Series(a * 2**32 + (b + 2**31)).argsort())

    def user_top_k(self, s):
        plc, cp = self.plc, self.cp
        n = len(s) - s.null_count
        t = self.cudf.Series.from_pylibcudf(
            plc.sorting.top_k(s.to_pylibcudf()[0], n // 2 + 1)
        ).values
        lo = t.min()
        if n % 2:
            return float(lo)
        hi = cp.where(
            cp.count_nonzero(t == lo) > 1, lo, cp.where(t > lo, t, np.inf).min()
        )
        return 0.5 * float(lo) + 0.5 * float(hi)

    # ------------------------------------------------ cases
    def fresh(self, case, dev):
        """New Python objects on the same device memory, so that no arm meets a cached answer."""
        c = CASES[case]
        S = lambda k: self.cudf.Series(dev[k], nan_as_null=k in ("n32", "n64"))
        return (
            self.cudf.DataFrame({k: S(k) for k in c.inputs}, nan_as_null=False)
            if c.keys
            else S(c.inputs[0])
        )

    def call(self, case, arm, x):
        c, kind = CASES[case], case.split("-")[0]
        by = c.inputs[: c.keys]
        if arm == "T":
            return self.user_top_k(x)
        if arm == "V":
            return self.user_pack(x, *by)
        if arm == "U":
            return (
                x.sort_values(by=by[1]).sort_values(by=by[0])
                if by
                else self.user_sort(x)
            )
        if by:
            return x.sort_values(by=by)
        return {
            "sort": x.sort_values,
            "argsort": x.argsort,
            "median": x.median,
            "quantile": lambda: x.quantile(QS[kind]),
            "describe": x.describe,
        }[kind]()

    def words(self, case, r):
        c, kind = CASES[case], case.split("-")[0]
        host = lambda s: self.cp.asnumpy(s.values)
        index = lambda r: r.index.to_numpy().astype(np.int64)
        if c.keys:
            return [index(r), *(host(r[k]) for k in c.inputs)]
        if c.inputs[0] in ("n32", "n64") and kind == "sort":
            t = np.dtype("f" + str(int(c.inputs[0][1:]) // 8)).type
            v = r.to_numpy(na_value=np.nan).astype(t)
            return [index(r), np.where(np.isnan(v), t(np.nan), v)]
        if kind == "sort":
            return [index(r), host(r)]
        if kind == "argsort":
            return [host(r).astype(np.int64)]
        if kind == "median":
            return [np.array([r], "f4" if case.endswith("32") else "f8")]
        if kind == "quantile":
            return [host(r)]
        return [host(r).astype(np.float64)[[0, 3, 4, 5, 6, 7]]]


# ---------------------------------------------------------------- small columns: every interpolation, both ends, ties, zeros, infinities, nulls
FIT_SIZES, FIT_Q = (
    (1, 2, 3, 10, 1001, 40001),
    ([0.0], [1.0], [0.5], [0.3], [0.25, 0.5, 0.75], [0.9, 0.1]),
)
FIT_HOW = ("linear", "lower", "higher", "midpoint", "nearest")
FIT_KEYS = (
    ("i4", "i4"),
    ("i4", "i4", "i4"),
    ("i4", "f8"),
    ("i8", "i8"),
    ("f4", "f8", "i4"),
    ("f8", "i4"),
    ("f4", "f4"),
)
FIT_COLUMNS = ("f8", "f4", "inf", "zero", "zeronull", "fall", "rise", "same", "i8")
FITS = {  # checks and the defects that each must catch
    "quantile": (
        len(FIT_COLUMNS) * len(FIT_SIZES) * len(FIT_Q) * len(FIT_HOW),
        ("skipped", "nearest", "plain", "reverse"),
    ),
    "order": (len(FIT_KEYS) * len(FIT_SIZES) * 6, ("last", "swap", "side")),
    "top_k": (4 * 2 * 5, ("short",)),
}

# Planted changes that are no defects, by the source of the release. They must give equal words on the device; anything else means that the source was misread.
EQUAL = {
    "quantile": {
        "onerow": "one row in the order column instead of the same row twice. quantile.cu:90 calls select_quantile_data (quantiles_util.hpp:147-179), which has no short cut for one row: "
        "val = 0 * (1 - 1) = 0, so lower = higher = 0 and fraction = 0, the same formula on the same row, nothing read outside"
    }
}


def fit_column(name, n, tag=""):
    """f4 and f8 hold every special value; NaN become null in a Series made with nan_as_null."""
    t = f"fit/{tag}{name}/{n}"
    r = words(t, n)
    of = lambda *v: np.array(v)[(r % np.uint64(len(v))).astype(np.int64)]
    if name in ("f4", "f8"):
        return special(t, n, name)
    if name == "i4":  # a key of the frames
        return (r % np.uint64(7)).astype(np.int32) - 3
    if name == "i8":  # more than a double can hold
        return ((r >> np.uint64(61)).astype(np.int64) - 4) * ((1 << 60) + 1)
    x = {
        "inf": lambda: of(-np.inf, 1.0, np.inf),
        "zero": lambda: of(-1.0, -0.0, 0.0, 2.0),
        "zeronull": lambda: of(-1.0, -0.0, 0.0, np.nan),
        "same": lambda: of(-0.0, 0.0),
        "rise": lambda: of(-1.0, -0.0, 0.0, 2.0),
        "fall": lambda: of(-1.0, -0.0, 0.0, 2.0),
    }[name]()
    if name in ("rise", "fall"):  # stable, so the zeros keep their mixture of signs
        x = x[np.argsort(x + 0.0 if name == "rise" else -(x + 0.0), kind="stable")]
    return x


def fit_jobs(lab, kind):
    """Pairs of functions: what must come out, and what the arm gives. Quantiles and orders are compared with the release itself."""
    cudf, cp, plc = lab.cudf, lab.cp, lab.plc

    def result(arm, f):
        with lab.patched(arm):
            r = f()
        if not isinstance(r, cudf.Series):
            a = np.atleast_1d(np.asarray(r))
            return str(r) if a.dtype == object else pin([a])
        col = r.to_pylibcudf()[0]
        return (
            f"{col.null_count()} nulls of {col.size()}"
            if col.null_count()
            else pin([lab.host(col)])
        )

    if kind == "quantile":
        for name in FIT_COLUMNS:
            for n in FIT_SIZES:
                x = cp.asarray(fit_column(name, n))
                for q in FIT_Q:
                    for how in FIT_HOW:
                        f = lambda: cudf.Series(x, nan_as_null=True).quantile(
                            q[0] if len(q) == 1 else q, interpolation=how
                        )
                        yield (
                            f"{name} {n} {q} {how}",
                            lambda: result("S", f),
                            lambda: result("D", f),
                        )
    if kind == "order":
        for types in FIT_KEYS:
            for n in FIT_SIZES:
                x = [cp.asarray(fit_column(t, n, f"{i}/")) for i, t in enumerate(types)]
                for asc in ([True] * 3, [False] * 3, [True, False, True]):
                    for na in ("first", "last"):

                        def f():
                            d = cudf.DataFrame(
                                {
                                    f"c{i}": cudf.Series(v, nan_as_null=True)
                                    for i, v in enumerate(x)
                                },
                                nan_as_null=False,
                            )
                            r = d.sort_values(
                                by=[f"c{i}" for i in range(len(x))],
                                ascending=asc[: len(x)],
                                na_position=na,
                            )
                            return r.index.to_numpy().astype(np.int64)

                        yield (
                            f"{types} {n} {asc} {na}",
                            lambda: result("S", f),
                            lambda: result("D", f),
                        )
    if (
        kind == "top_k"
    ):  # what the arm relies on: which keys come back, whatever the ties
        for name in ("f8", "f4", "i8", "zero"):
            n = max(FIT_SIZES)
            a = fit_column(name, n)
            x = cp.asarray(a)
            for order in (lab.up, lab.down):
                w = np.sort(key(a))
                w = w if order == lab.up else w[::-1]
                for k in (1, 2, n // 3, n // 2 + 1, n):

                    def g():
                        got = lab.host(
                            plc.sorting.top_k(
                                cudf.Series(x, nan_as_null=False).to_pylibcudf()[0],
                                k,
                                order,
                            )
                        )
                        if lab.wrong == "short":
                            got[0] = got[-1]
                        return pin([np.sort(key(got))])

                    yield f"{name} k={k} {order}", lambda: pin([np.sort(w[:k])]), g


def fits(lab):
    out, lab.force = {}, True  # the limits would leave all of these to the release
    for kind, (_, defects) in FITS.items():
        o, want = (
            out.setdefault(kind, {"checks": 0, "different": [], "planted": {}}),
            [],
        )
        for label, w, g in fit_jobs(lab, kind):
            want.append(w())
            got = g()
            o["checks"] += 1
            if got != want[-1] and len(o["different"]) < 9:
                o["different"].append([label, want[-1][:300], got[:300]])
        for defect in (*defects, *EQUAL.get(kind, ())):
            lab.wrong, o["planted"][defect] = defect, "MISSED"
            try:
                for w, (label, _, g) in zip(want, fit_jobs(lab, kind)):
                    if g() != w:
                        o["planted"][defect] = "caught"
                        break
            except Exception as e:
                o["planted"][defect] = f"failed: {type(e).__name__}: {e}"[:300]
            lab.wrong = ""
        print(f"small columns, {kind}: {json.dumps(o)[:1500]}", flush=True)
    lab.force = False
    return out


# ---------------------------------------------------------------- the run


def known(f):
    """A fact for the record must not stop the run."""
    try:
        return f()
    except Exception as e:
        return f"unknown: {type(e).__name__}"


def run(o):
    start = time.monotonic()
    left = lambda: o.seconds - (time.monotonic() - start)
    out = Path(o.out)
    todo = [n for n in (small(n, o.scale) for n in SIZES) if not o.only or n in o.only]
    spare = small(SPARE, o.scale)
    result = {
        "meta": {
            "scale": o.scale,
            "limits": LIMITS,
            "source": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        },
        "cases": [],
    }

    def save():
        tmp = out.with_suffix(".tmp")
        tmp.write_text(json.dumps(result))
        tmp.replace(out)

    save()
    lab = Lab(o.scale)
    cp, runtime = lab.cp, lab.cp.cuda.runtime
    props = runtime.getDeviceProperties(0)
    pool = int(min(o.pool * 2**30, props["totalGlobalMem"] * 0.85)) // 256 * 256
    lab.rmm.reinitialize(pool_allocator=True, initial_pool_size=pool)
    from rmm.allocators.cupy import rmm_cupy_allocator

    cp.cuda.set_allocator(rmm_cupy_allocator)
    name = props["name"]
    result["meta"].update(
        device=name.decode() if isinstance(name, bytes) else name,
        l2=int(props["l2CacheSize"]),
        memory=int(props["totalGlobalMem"]),
        pool=pool,
        **{
            k: known(lambda: version(d))
            for k, d in (
                ("cudf", "cudf-cu12"),
                ("pylibcudf", "pylibcudf-cu12"),
                ("rmm", "rmm-cu12"),
                ("cupy", "cupy-cuda12x"),
            )
        },
        numpy=np.__version__,
        python=sys.version.split()[0],
        fake=getattr(cp, "FAKE", False),
        driver=known(runtime.driverGetVersion),
        runtime=known(runtime.runtimeGetVersion),
        options={
            k: known(lambda: str(lab.cudf.get_option(k)))
            for k in ("mode.pandas_compatible", "spill")
        },
        imported=round(time.monotonic() - start, 1),
    )
    print(json.dumps(result["meta"]), flush=True)
    expect = json.loads(Path(o.expect).read_text())
    gc.collect()
    gc.freeze()
    gc.disable()
    for n in todo:
        cases = [c for c in CASES if n in cells(c, o.scale)]
        if n == spare and left() < o.reserve:
            result["cases"] += [
                {"case": c, "n": n, "arms": {}, "skipped": f"{left():.0f} s left"}
                for c in cases
            ]
            print(f"{called(n)}: skipped, {left():.0f} s left", flush=True)
            continue
        col, dev, t0 = Columns(n), {}, time.monotonic()
        for k in dict.fromkeys(k for c in cases for k in CASES[c].inputs):
            dev[k] = cp.asarray(col(k))
        inputs = {k: pin([v]) for k, v in col.have.items()}
        print(
            f"{called(n)}: {len(dev)} columns in {time.monotonic() - t0:.1f} s",
            flush=True,
        )
        for case in cases:
            entry = {
                "case": case,
                "n": n,
                "arms": {},
                "inputs": {k: inputs[k] for k in CASES[case].inputs},
            }
            result["cases"].append(entry)
            if n == spare and left() < o.reserve:
                entry["skipped"] = f"{left():.0f} s left"
                print(f"{case} {called(n)}: skipped, {entry['skipped']}", flush=True)
                continue
            one_case(
                lab,
                case,
                n,
                entry,
                expect["cases"][f"{case}/{n}"],
                col,
                dev,
                o,
                n == todo[0],
            )
            print(f"    {left():.0f} s left", flush=True)
        save()
        if n == todo[0]:
            try:
                result["fits"] = fits(lab)
            except Exception as e:
                result["fits"] = {"failed": f"{type(e).__name__}: {e}"[:600]}
                print("small columns: FAILED", result["fits"]["failed"], flush=True)
            lab.force, lab.wrong = False, ""
            print(f"    {left():.0f} s left", flush=True)
        save()
        del dev
        gc.collect()
    result["complete"] = True
    save()


def one_case(lab, case, n, entry, want, col, dev, o, plant):
    sync = lab.cp.cuda.runtime.deviceSynchronize

    def timed(arm):
        with lab.patched(arm):
            x = lab.fresh(case, dev)
            gc.collect()
            sync()
            t0 = time.perf_counter_ns()
            r = lab.call(case, arm, x)
            sync()
            return time.perf_counter_ns() - t0, r

    once, at = {}, f"{case} {called(n)}"
    for arm in arms(case, n, o.scale):
        try:
            got = lab.words(case, timed(arm)[1])
            a = entry["arms"][arm] = {
                "pin": pin(got),
                "route": " ".join(dict.fromkeys(lab.took)),
            }
            a["ok"] = same(a["pin"], want, arm in LOOSE)
            if not a["ok"]:
                a["first_diff"] = first_diff(got, wanted(case, col)[0])
            once[arm] = min(timed(arm)[0] for _ in range(WARM))
        except (
            Exception
        ) as e:  # the other arms still give data; the reader refuses the file
            a = entry["arms"][arm] = {"failed": f"{type(e).__name__}: {e}"[:600]}
        if not a.get("ok"):
            print(
                f"{at} {arm}: {'WRONG' if 'pin' in a else 'FAILED'} {json.dumps(a)[:500]}",
                flush=True,
            )
    if plant and case in PLANTED:
        entry["planted"], lab.force = {}, True
        for defect in PLANTED[case]:
            lab.wrong = defect
            try:
                r = timed("D")[1]
                lab.wrong = ""
                entry["planted"][defect] = (
                    "MISSED" if same(pin(lab.words(case, r)), want) else "caught"
                )
            except Exception as e:
                entry["planted"][defect] = f"failed: {type(e).__name__}: {e}"[:300]
        lab.force, lab.wrong = False, ""
        print(f"{at}: planted defects {json.dumps(entry['planted'])}", flush=True)
    for (
        shift,
        by,
    ) in SHIFTS.items():  # a limit that is off by one row, seen by the noted route
        limit = lab.limits[CASES[case].limit]
        if n == limit - (by < 0) and not CASES[case].flat:
            lab.wrong = shift
            try:
                timed("D")
                seen = " ".join(dict.fromkeys(lab.took))
                entry["shifted"] = {
                    shift: "MISSED"
                    if seen == route(case, "D", n, o.scale)
                    else "caught"
                }
            except Exception as e:
                entry["shifted"] = {shift: f"failed: {type(e).__name__}: {e}"[:300]}
            lab.wrong = ""
    if not once:
        return
    rounds = int(max(MIN_ROUNDS, min(ROUNDS, o.cap / (sum(once.values()) * 1e-9))))
    samples, seq = {arm: [] for arm in once}, list(once)
    for r in range(rounds):
        turn = seq[r % len(seq) :] + seq[: r % len(seq)]
        for arm in turn[:: 1 if r % 2 else -1]:
            samples[arm].append(timed(arm)[0])
    entry["rounds"] = rounds
    for arm, ns in samples.items():
        entry["arms"][arm]["ns"] = ns
    med = {k: statistics.median(v) / 1e6 for k, v in samples.items()}
    ok = "".join(k for k in once if entry["arms"][k]["ok"])
    print(
        f"{at}: {rounds} rounds, ms "
        + " ".join(f"{k} {v:.3f}" for k, v in med.items())
        + f", words right: {ok}",
        end="",
        flush=True,
    )


# ---------------------------------------------------------------- the whole job on the runtime

HOST_ENV = (
    "PYTHONPATH",
    "UV_SYSTEM_PYTHON",
    "UV_CONSTRAINT",
    "UV_BUILD_CONSTRAINT",
    "UV_OVERRIDE",
    "UV_PRERELEASE",
    "PIP_CONSTRAINT",
)


def install(job, work, env, note):
    """The pinned wheels in an own environment, inside install_seconds. Raises when it fails or takes longer."""
    end = time.monotonic() + job["install_seconds"]

    def step(cmd):
        t = end - time.monotonic()
        if t <= 0:
            raise subprocess.TimeoutExpired(cmd, 0)
        subprocess.run(cmd, check=True, timeout=t, env=env)

    if job.get("installer"):  # the rehearsal
        step(job["installer"])
        return sys.executable
    uv, venv = shutil.which("uv"), work / "env"
    py = str(venv / "bin/python")
    # --no-deps: the files list every package, without the five CUDA maths libraries that nothing here loads
    get = lambda f: [
        uv,
        "pip",
        "install",
        "-q",
        "--python",
        py,
        "--no-deps",
        "--require-hashes",
        "--only-binary",
        ":all:",
        "-r",
        str(work / f),
    ]
    step([uv, "venv", "-q", "--python", "3.12", str(venv)])
    step(get("requirements.txt"))
    look = [
        py,
        "-c",
        "import cudf, cupy; print(cudf.__version__, cupy.__version__, cudf.Series([3.0, 1.0, 2.0]).median(), cupy.median(cupy.asarray([3.0, 1.0, 2.0])))",
    ]
    try:
        step(look)
    except subprocess.CalledProcessError:
        note["maths"] = "needed"
        step(get("maths.txt"))
        step(look)
    return py


def drive(o):
    start = time.monotonic()
    job = json.loads(Path(o.job).read_text())
    left = lambda: job["seconds"] - (time.monotonic() - start)
    here = Path(__file__).resolve()
    work = here.parent
    note, res = {"job": job}, work / "run.json"
    if job["platform"] == "cuda":
        q = "name,driver_version,memory.total,clocks.max.memory,clocks.max.sm,power.limit"
        note["nvidia-smi"] = subprocess.run(
            ["nvidia-smi", f"--query-gpu={q}", "--format=csv"],
            capture_output=True,
            text=True,
        ).stdout
        print(note["nvidia-smi"], flush=True)
    # Colab sets PYTHONPATH and constraints for its own packages. They must not reach the pinned release.
    env = {
        k: v
        for k, v in os.environ.items()
        if k not in HOST_ENV
        and not k.startswith(("CUDF_", "LIBCUDF_", "CUPY_", "RMM_"))
    }
    env.update(
        {k: v.replace("@WORK@", str(work)) for k, v in job.get("env", {}).items()}
    )
    try:
        py = install(job, work, env, note)
        note["install"] = "done"
    except (subprocess.SubprocessError, OSError, TypeError) as e:
        py, note["install"] = None, f"failed: {type(e).__name__}"
    note["install_took"] = time.monotonic() - start
    print("install", note["install"], f"{note['install_took']:.0f} s", flush=True)
    note["exit"] = "not run"
    if py:
        budget = left() - 10
        cmd = [
            py,
            str(here),
            "run",
            "--expect",
            str(work / "expect.json"),
            "--out",
            str(res),
            "--seconds",
            str(budget - 10),
            "--cap",
            str(job["cap"]),
            "--reserve",
            str(job["reserve"]),
            "--pool",
            str(job["pool"]),
            "--scale",
            str(job["scale"]),
            "--only",
            *map(str, job.get("only", [])),
        ]
        t0 = time.monotonic()
        try:
            note["exit"] = subprocess.run(
                cmd, env=env, timeout=max(budget, 1)
            ).returncode
        except subprocess.TimeoutExpired:
            note["exit"] = "timeout"
        note["run_took"] = time.monotonic() - t0
    note["took"] = time.monotonic() - start
    with gzip.open(work / "result.json.gz", "wt") as f:
        json.dump(
            {
                "note": note,
                "run": json.loads(res.read_text()) if res.exists() else None,
            },
            f,
        )
    f = work / "result.json.gz"
    print(
        "file",
        f.name,
        hashlib.sha256(f.read_bytes()).hexdigest(),
        f.stat().st_size,
        flush=True,
    )
    print("DONE", json.dumps({k: v for k, v in note.items() if k != "job"}), flush=True)
    return 0 if note["exit"] == 0 else 1


# ---------------------------------------------------------------- reading a result


class Refused(Exception):
    pass


def verify(res, expect, rehearsal):
    """Raises with every reason why this file must not be used."""
    bad, run_ = [], res.get("run")
    if not run_:
        raise Refused(
            f"no run: install {res['note'].get('install')}, exit {res['note'].get('exit')}"
        )
    meta, job = run_["meta"], res["note"]["job"]
    scale, only = job["scale"], set(job.get("only", []))
    for k in ("device", "l2", "cudf", "cupy", "pylibcudf", "driver", "source", "pool"):
        if not meta.get(k) or str(meta[k]).startswith("unknown"):
            bad.append(f"no {k}")
    if bool(meta.get("fake")) != rehearsal:
        bad.append(
            "a rehearsal read as a real run"
            if meta.get("fake")
            else "a real run read as a rehearsal"
        )
    if not rehearsal and (scale or only):
        bad.append("other sizes than planned")
    if not rehearsal and (
        job["card"] not in CARDS or job["card"] not in str(meta.get("device")).split()
    ):
        bad.append(f"ran on {meta.get('device')}, asked for {job['card']}")
    if meta.get("scale") != scale or meta.get("limits") != LIMITS:
        bad.append("other limits")
    if meta.get("cudf", "").split(".")[:2] != ["26", "12"]:
        bad.append(f"cuDF {meta.get('cudf')}")
    if meta["source"] != expect["source"]:
        bad.append("another version of the program")
    if not run_.get("complete"):
        bad.append("the process did not finish")
    seen = {(c["case"], c["n"]): c for c in run_["cases"]}
    plan = [
        (case, n) for case in CASES for n in cells(case, scale) if not only or n in only
    ]
    if len(seen) != len(run_["cases"]) or set(seen) - set(plan):
        bad.append("a cell twice, or one that was not planned")
    for case, n in plan:
        at, c = f"{case} {called(n)}", seen.get((case, n))
        if c is None:
            bad.append(f"{at}: missing")
            continue
        if "skipped" in c:
            if n != small(SPARE, scale):
                bad.append(f"{at}: skipped")
            continue
        if c.get("inputs") != {
            k: expect["inputs"][f"{k}/{n}"] for k in CASES[case].inputs
        }:
            bad.append(f"{at}: other inputs")
        for arm in arms(case, n, scale):
            a = c["arms"].get(arm)
            if a is None or "failed" in a:
                if (
                    a is None or ARMS[arm][1] != "user"
                ):  # a user's arm may fail; the report says so
                    bad.append(f"{at} {arm}: {a['failed'] if a else 'missing'}")
                continue
            if not same(a.get("pin", ""), expect["cases"][f"{case}/{n}"], arm in LOOSE):
                bad.append(
                    f"{at} {arm}: other words, {json.dumps(a.get('first_diff'))}"
                )
            if a.get("route") != route(case, arm, n, scale):
                bad.append(
                    f"{at} {arm}: took '{a.get('route')}', the limits say '{route(case, arm, n, scale)}'"
                )
            ns = a.get("ns")
            if (
                not ns
                or len(ns) != c.get("rounds", 0)
                or len(ns) < MIN_ROUNDS
                or min(ns) <= 0
            ):
                bad.append(f"{at} {arm}: bad samples")
        limit = small(LIMITS[CASES[case].limit], scale)
        if not CASES[case].flat and n in (limit - 1, limit):
            shift = "early" if n < limit else "late"
            if c.get("shifted") != {shift: "caught"}:
                bad.append(f"{at}: a limit off by one row: {c.get('shifted')}")
    first = next(n for n in (small(n, scale) for n in SIZES) if not only or n in only)
    for case, defects in PLANTED.items():
        got = seen.get((case, first), {}).get("planted", {})
        bad += [
            f"{case}: planted defect '{d}' {got.get(d, 'not run')}"
            for d in defects
            if got.get(d) != "caught"
        ]
    checks_ = run_.get("fits") or {}
    for kind, (checks, defects) in FITS.items():
        f = checks_.get(kind, {})
        if f.get("checks") != checks or f.get("different"):
            bad.append(
                f"small columns, {kind}: {f.get('checks')} of {checks} checks, different: {json.dumps(f.get('different'))[:600]} {checks_.get('failed', '')}"
            )
        got = f.get("planted", {})
        bad += [
            f"small columns, {kind}: planted defect '{d}' {got.get(d, 'not run')}"
            for d in defects
            if got.get(d) != "caught"
        ]
        bad += [
            f"small columns, {kind}: '{d}' should be equal by the source, but: {got.get(d, 'not run')}"
            for d in EQUAL.get(kind, ())
            if got.get(d) != "MISSED"
        ]
    if bad:
        raise Refused("\n".join(bad))


def spread(ns):
    q = statistics.quantiles(ns, n=4)
    return q[1] / 1e6, q[0] / 1e6, q[2] / 1e6


def report(res):
    note, run_ = res["note"], res.get("run")
    print(
        "device:",
        (note.get("nvidia-smi") or "").strip().replace("\n", " | ")
        or "rehearsal without a GPU",
    )
    print(
        "install:",
        note.get("install"),
        f"{note.get('install_took', 0):.0f} s",
        "| maths libraries",
        note.get("maths", "not needed"),
        "| seconds:",
        f"{note['took']:.0f}",
    )
    if not run_ or "device" not in run_["meta"]:
        print("no data")
        return
    meta = run_["meta"]
    print(
        f"L2 cache {meta['l2']} bytes, pool {meta['pool'] / 2**30:.1f} GiB, driver {meta['driver']}, runtime {meta['runtime']}, options {meta['options']}"
    )
    print(
        f"cuDF {meta['cudf']}, pylibcudf {meta['pylibcudf']}, CuPy {meta['cupy']}, RMM {meta['rmm']}, NumPy {meta['numpy']}, Python {meta['python']}"
    )
    print(
        f"scale {meta['scale']}, limits: "
        + ", ".join(f"{k} {called(small(v, meta['scale']))}" for k, v in LIMITS.items())
    )
    real = not meta["scale"] and not meta["fake"]
    med = {
        (c["case"], c["n"], a): statistics.median(v["ns"]) / 1e6
        for c in run_["cases"]
        for a, v in c["arms"].items()
        if "ns" in v
    }
    over = lambda case, n, a, b: (
        med[case, n, a] / med[case, n, b]
        if (case, n, a) in med and (case, n, b) in med
        else None
    )
    said = lambda case, n, b, a="S": (
        f"{model(case, n, b, a):.2f}" if real and model(case, n, b, a) else ""
    )
    for group in ("C3", "C2", "C1b"):
        print(
            f"\n{group}, whole calls from Python\n{'case':<15} {'rows':>7} {'arm':<3} {'median ms':>10} {'middle half':>17} {'calls':>5} {'S/arm':>6} {'said':>5} {'K/arm':>6} words route"
        )
        for c in sorted(
            (c for c in run_["cases"] if CASES[c["case"]].group == group),
            key=lambda c: (list(CASES).index(c["case"]), c["n"]),
        ):
            case, n = c["case"], c["n"]
            if "skipped" in c:
                print(f"{case:<15} {called(n):>7} skipped: {c['skipped']}")
            for arm, a in c["arms"].items():
                label = f"{case:<15} {called(n):>7} {arm:<3}"
                if "ns" not in a:
                    print(label, "FAILED", str(a.get("failed"))[:160])
                    continue
                mid, lo, hi = spread(a["ns"])
                show = lambda b, on: (
                    f"{over(case, n, b, arm):.2f}"
                    if on and over(case, n, b, arm)
                    else ""
                )
                print(
                    f"{label} {mid:>10.3f} {f'{lo:.3f}-{hi:.3f}':>17} {len(a['ns']):>5} {show('S', arm != 'S'):>6} {said(case, n, arm) if arm != 'S' else '':>5} {show('K', arm == 'D'):>6} {'right' if a['ok'] else 'WRONG'} {a.get('route', '')}"
                )
    print(
        "\nThe arms:",
        *(f"{k}: {kind}, {what}" for k, (what, kind) in ARMS.items()),
        sep="\n  ",
    )
    print(
        "\nPlanted defects:",
        *(
            f"{c['case']}: {json.dumps(c['planted'])}"
            for c in run_["cases"]
            if "planted" in c
        ),
        sep="\n  ",
    )
    shifted = [v for c in run_["cases"] for v in c.get("shifted", {}).values()]
    print(
        f"  limits off by one row: {shifted.count('caught')} of {len(shifted)} seen by the route"
    )
    print(
        "\nSmall columns, limits off:",
        *(f"{k}: {json.dumps(v)}" for k, v in (run_.get("fits") or {}).items()),
        sep="\n  ",
    )
    got, slow = verdict(run_)
    print(
        f"\nRule 1, fixed before the run: no cell under {LOSS} with the limits on: S/D, K/D and S/K."
    )
    print(
        f"  {len(got)} ratios, smallest "
        + ", ".join(
            f"{c} {called(n)} {b}/{a} {v:.3f}" for v, c, n, b, a in sorted(got)[:5]
        )
    )
    print(
        *(f"  BLOCKS: {c} {called(n)}: {b}/{a} = {v:.3f}" for v, c, n, b, a in slow)
        if slow
        else ["  PASS"],
        sep="\n",
    )
    n = small(RULE, meta["scale"])
    print(f"\nRule 2, fixed before the run, at {called(n)}:")
    for group, case, a, b, limit, text in RULES:
        v = over(case, n, a, b)
        if not v:
            print(f"  {group}: no data for {text}")
            continue
        print(
            f"  {group}: {text}: {a}/{b} = {v:.2f}, predicted {said(case, n, b, a) or '-'}, "
            + (
                "no rule"
                if limit is None
                else f"limit {limit}: {'PASS' if v >= limit else 'KILL'}"
            )
        )
    if meta["fake"]:
        print(
            "REHEARSAL: every time above comes from NumPy on a CPU and means nothing."
        )


def verdict(run_):
    """All ratios that rule 1 looks at, and those under it: (ratio, case, rows, baseline, arm)."""
    got = []
    for c in run_["cases"]:
        t = {a: statistics.median(v["ns"]) for a, v in c["arms"].items() if "ns" in v}
        got += [
            (t[b] / t[a], c["case"], c["n"], b, a)
            for b, a in ("SD", "KD", "SK")
            if a in t and b in t
        ]
    return got, sorted(g for g in got if g[0] < LOSS)


def predictions(o):
    """Tables for README.md."""
    print(
        "| rule | call | ratio | 2^20 | 2^22 | 2^24 | limit at 2^22 |\n| --- | --- | --- | ---: | ---: | ---: | --- |"
    )
    tell = lambda v: f"{v:.2f}" if v else ""
    for group, case, a, b, limit, text in RULES:
        print(
            f"| {group} | {text} | {a}/{b} | "
            + " | ".join(tell(model(case, 1 << k, b, a)) for k in (20, 22, 24))
            + f" | {limit or 'none, reported beside'} |"
        )
    print(
        "\n| case | acts from | sizes | "
        + " | ".join(f"2^{k}" for k in AT)
        + " |\n| --- | --- | --- |"
        + " ---: |" * len(AT)
    )
    for case, c in CASES.items():
        print(
            f"| `{case}` | {'never: sorted already' if c.flat else called(LIMITS[c.limit])} | {', '.join(map(called, sorted(cells(case))))} | "
            + " | ".join(
                tell(model(case, 1 << k, "D") if 1 << k in cells(case) else None)
                for k in AT
            )
            + " |"
        )


def load(p):
    return json.loads(gzip.open(p, "rt").read())


def expectations(o):
    """The expected words, and the hash of the program that was sent: go.sh keeps a copy beside the result."""
    expect, sent = (
        json.loads(Path(o.expect).read_text()),
        Path(o.result).with_name("batch.py"),
    )
    if expect["part"] != part():
        raise SystemExit(
            "expect.json belongs to other cases or inputs: run expect again"
        )
    expect["source"] = hashlib.sha256(
        (sent if sent.exists() else Path(__file__)).read_bytes()
    ).hexdigest()
    return expect


def check(o):
    res, expect = load(o.result), expectations(o)
    try:
        verify(res, expect, o.rehearsal)
    except Refused as e:
        print("REFUSED\n" + str(e))
        if o.show:
            report(res)
        return 1
    report(res)
    print(
        "\nACCEPTED: every arm is present, every word is right, every call took the way that the limits say, every planted defect was caught."
    )
    for kind in FITS:
        for d, why in EQUAL.get(kind, {}).items():
            print(
                f"  Not a defect: '{d}' ({kind}) gives equal words, as it must: {why}."
            )
    return 0


def mutate(o):
    good, expect = load(o.result), expectations(o)
    rehearsal = bool(good["run"]["meta"]["fake"])
    verify(good, expect, rehearsal)
    at = lambda r, case: next(c for c in r["run"]["cases"] if c["case"] == case)
    changes = {}
    scale, cells_ = (
        good["run"]["meta"]["scale"],
        [(c["case"], c["n"]) for c in good["run"]["cases"] if "skipped" not in c],
    )
    cell = lambda r, k: next(c for c in r["run"]["cases"] if (c["case"], c["n"]) == k)
    for k in cells_:
        name, (case, n) = f"{k[0]} {called(k[1])}", k
        changes[f"{name} missing"] = lambda r, k=k: r["run"]["cases"].remove(cell(r, k))
        changes[f"{name} twice"] = lambda r, k=k: r["run"]["cases"].append(cell(r, k))
        for a in arms(case, n, scale):
            changes[f"{name} {a} missing"] = lambda r, k=k, a=a: cell(r, k)["arms"].pop(
                a
            )
            changes[f"{name} {a} other words, called right"] = lambda r, k=k, a=a: cell(
                r, k
            )["arms"][a].update(pin="0" * 64, ok=True)
            changes[f"{name} {a} another way"] = lambda r, k=k, a=a: cell(r, k)["arms"][
                a
            ].update(
                route={
                    "radix": "release",
                    "release": "radix",
                    "select": "kept radix",
                }.get(cell(r, k)["arms"][a]["route"], "select")
            )
        if "shifted" in cell(good, k):
            changes[f"{name} limit off by one row not seen"] = lambda r, k=k: cell(
                r, k
            )["shifted"].update({next(iter(cell(r, k)["shifted"])): "MISSED"})
            changes[f"{name} limit off by one row not tried"] = lambda r, k=k: cell(
                r, k
            ).pop("shifted")
    for case, defects in PLANTED.items():
        for d in defects:
            changes[f"{case} planted {d} missed"] = lambda r, case=case, d=d: at(
                r, case
            )["planted"].update({d: "MISSED"})
    n0 = good["run"]["cases"][0]["n"]
    flip = expect["cases"][f"median-z64/{n0}"][0]
    for kind, (_, defects) in FITS.items():
        fit = lambda r, kind=kind: r["run"]["fits"][kind]
        changes |= (
            {
                f"small columns, {kind}, missing": lambda r, kind=kind: r["run"][
                    "fits"
                ].pop(kind),
                f"small columns, {kind}, one check less": lambda r, fit=fit: fit(
                    r
                ).update(checks=fit(r)["checks"] - 1),
                f"small columns, {kind}, one different": lambda r, fit=fit: fit(r)[
                    "different"
                ].append(["x", "1", "2"]),
            }
            | {
                f"small columns, {kind}, {d} missed": lambda r, fit=fit, d=d: fit(r)[
                    "planted"
                ].update({d: "MISSED"})
                for d in defects
            }
            | {
                f"small columns, {kind}, {d} {v}": lambda r, fit=fit, d=d, v=v: fit(r)[
                    "planted"
                ].update({d: v})
                for d in EQUAL.get(kind, ())
                for v in ("caught", "failed: x")
            }
            | {
                f"small columns, {kind}, {d} not run": lambda r, fit=fit, d=d: fit(r)[
                    "planted"
                ].pop(d)
                for d in (*defects, *EQUAL.get(kind, ()))
                if d in fit(good)["planted"]
            }
        )
    changes |= {
        "stock's zero with the other sign": lambda r: at(r, "median-z64")["arms"][
            "S"
        ].update(pin=flip.replace("8000000000000000", "0")),
        "an arm that failed": lambda r: at(r, "sort-f32")["arms"].update(
            D={"failed": "x"}
        ),
        "a sample missing": lambda r: at(r, "sort-f32")["arms"]["D"]["ns"].pop(),
        "a sample of zero": lambda r: at(r, "sort-f32")["arms"]["D"]["ns"].__setitem__(
            2, 0
        ),
        "no samples": lambda r: at(r, "sort-f32")["arms"]["D"].pop("ns"),
        "a required size skipped": lambda r: r["run"]["cases"].__setitem__(
            0, {"case": next(iter(CASES)), "n": n0, "arms": {}, "skipped": "x"}
        ),
        "other inputs": lambda r: at(r, "sort2-i32")["inputs"].update(i32="0" * 64),
        "defects not run": lambda r: at(r, "median-z64").pop("planted"),
        "small columns failed": lambda r: r["run"].update(fits={"failed": "x"}),
        "no L2 size": lambda r: r["run"]["meta"].update(l2=0),
        "another release": lambda r: r["run"]["meta"].update(cudf="26.10.0"),
        "a version not known": lambda r: r["run"]["meta"].update(
            pylibcudf="unknown: PackageNotFoundError"
        ),
        "other limits": lambda r: r["run"]["meta"]["limits"].update({"keys": 1}),
        "another scale": lambda r: r["run"]["meta"].update(scale=1),
        "another card": lambda r: (
            (
                r["note"]["job"].update(card="L4"),
                r["run"]["meta"].update(device="Tesla T4"),
            )
            if not rehearsal
            else r["run"]["meta"].update(fake=False, device="Tesla T4")
        ),
        "another program": lambda r: r["run"]["meta"].update(source="0" * 64),
        "process cut short": lambda r: r["run"].pop("complete"),
        "nothing ran": lambda r: r.update(run=None),
    }
    missed = []
    text = json.dumps(good)
    for name, f in changes.items():
        r = json.loads(text)
        f(r)
        try:
            verify(r, expect, rehearsal)
            missed.append(name)
        except Refused:
            pass
    try:
        verify(good, expect, not rehearsal)
        missed.append("a rehearsal read as a real run, or the reverse")
    except Refused:
        pass
    print(
        f"{len(changes) + 1 - len(missed)} of {len(changes) + 1} damaged results refused",
        *missed,
        sep="\n  MISSED ",
    )
    return 1 if missed else 0


def kernels(o):
    out = Path(o.out)
    out.mkdir(exist_ok=True)
    for bits in (32, 64):
        for defect in ("", "RAW", "ZEROS"):
            (out / f"k{bits}{defect}.cu").write_text(source(bits, defect))


# ---------------------------------------------------------------- a stand-in for the Colab CLI


def stub(argv):
    root = Path(os.environ["STUB_DIR"])
    root.mkdir(exist_ok=True)
    cmd, fail = argv[0], os.environ.get("STUB_FAIL", "")
    with open(root / "log", "a") as f:
        f.write(" ".join(argv) + "\n")
    live = root / "live"
    if cmd == "sessions":
        print(
            f"[{live.read_text()}] stub"
            if live.exists()
            else "[colab] No active sessions found on server."
        )
        return 0
    if cmd == "usage":
        rate = {"norate": 0, "price": 9.9}.get(fail, 1.32) * live.exists()
        print(
            f"Current balance: 0.00 compute units\nUsage rate: {rate:.2f}/hr\nActive assignments: {int(live.exists())}"
        )
        return 0
    name = argv[argv.index("-s") + 1]
    if cmd == "new":
        live.write_text(name)
        colab = root / "content/google/colab"
        colab.mkdir(parents=True, exist_ok=True)
        (colab / "runtime.py").write_text(
            f"import os\ndef unassign():\n    os.remove({str(live)!r}); open({str(root / 'log')!r}, 'a').write('unassign from inside\\n')\n"
        )
        return int(fail == "new")
    if cmd == "stop":
        if fail == "stop":
            return 1
        live.unlink()
        return 0
    if not live.exists() or live.read_text() != name:
        return 1
    if cmd == "upload":
        shutil.copyfile(
            argv[-2], root / argv[-1]
        )  # as on the server: paths start at its root, programs run in /content
        return 0
    if cmd == "download":
        if fail == "download":
            return 1
        shutil.copyfile(root / argv[-2], argv[-1])
        if fail == "corrupt":
            Path(argv[-1]).write_bytes(b"x")
        return 0
    if cmd == "exec":
        if fail == "exec":
            return 1
        if fail == "hang":
            time.sleep(10**6)
        code = Path(argv[argv.index("-f") + 1]).read_text()
        launch = "import sys; exec(compile(sys.stdin.read(), 'cell', 'exec'), {'get_ipython': None, '__name__': '__main__'})"
        return subprocess.run(
            [sys.executable, "-c", launch], input=code, text=True, cwd=root / "content"
        ).returncode
    return 2


def main():
    if sys.argv[1:2] == ["stub"]:
        return stub(sys.argv[2:])
    p = argparse.ArgumentParser()
    s = p.add_subparsers(dest="cmd", required=True)
    a = s.add_parser("expect")
    a.add_argument("--out", default="expect.json")
    a.add_argument(
        "--add", action="store_true", help="keep the sizes that the file already has"
    )
    a.add_argument(
        "--sizes", type=int, nargs="+", help="rows at scale 0; all by default"
    )
    a.add_argument("--scales", type=int, nargs="+", default=[SCALE, 0])
    a = s.add_parser("drive")
    a.add_argument("--job", default="job.json")
    a = s.add_parser("run")
    a.add_argument("--expect", required=True)
    a.add_argument("--out", required=True)
    a.add_argument("--seconds", type=float, required=True)
    a.add_argument("--cap", type=float, default=2)
    a.add_argument("--reserve", type=float, default=60)
    a.add_argument("--pool", type=float, default=12)
    a.add_argument(
        "--scale",
        type=int,
        default=0,
        help="sizes and limits are 2^scale times smaller",
    )
    a.add_argument(
        "--only", type=int, nargs="*", default=[], help="only these numbers of rows"
    )
    s.add_parser("model")
    s.add_parser("part")
    a = s.add_parser("covered")
    a.add_argument("--expect", default=str(Path(__file__).with_name("expect.json")))
    a = s.add_parser("kernels")
    a.add_argument("out")
    for name in ("check", "mutate"):
        a = s.add_parser(name)
        a.add_argument("result")
        a.add_argument("--expect", default=str(Path(__file__).with_name("expect.json")))
        a.add_argument("--rehearsal", action="store_true")
        a.add_argument(
            "--show",
            action="store_true",
            help="print the tables of a refused result too",
        )
    o = p.parse_args()
    return {
        "expect": expected,
        "drive": drive,
        "run": run,
        "check": check,
        "mutate": mutate,
        "kernels": kernels,
        "model": predictions,
        "part": part,
        "covered": covered,
    }[o.cmd](o)


if __name__ == "__main__":
    if (
        "get_ipython" in globals()
    ):  # sent as a cell: start the uploaded copy as a program and pass its output on

        def end():  # when the sender is gone, nobody else stops this runtime
            from google.colab import runtime

            runtime.unassign()

        timer = threading.Timer(json.loads(Path("job.json").read_text())["life"], end)
        timer.daemon = True
        timer.start()
        child = subprocess.Popen(
            [sys.executable, "-u", "batch.py", "drive"],
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
        )
        for line in child.stdout:
            print(line, end="", flush=True)
        if child.wait():
            raise SystemExit(child.returncode)
    else:
        raise SystemExit(main())
