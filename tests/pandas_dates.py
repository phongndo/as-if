"""Compare to_datetime with and without benchmarks/pandas/strptime.patch on random calls.

Run with build/pandas-dates/venv/bin/python after benchmarks/pandas/build_dates.sh. The
module of the wheel and the patched one run every call in one process. Compared are the
bytes of the values, the type, time zone, index, names, attrs, flags, every warning with
its line, and every exception with its text and cause. A second check gives Python's
LocaleTime the names of other languages, a third covers the ends of the range, and a fourth
arrays in which C code left a NULL. --defects plants an error at a time in the patched
source, and each must be found.
"""

import _strptime
import argparse
import collections
import ctypes
import datetime
import importlib.machinery
import importlib.util
import itertools
import multiprocessing
import os
import random
import shutil
import subprocess
import sys
import sysconfig
import tempfile
import warnings
from pathlib import Path

import numpy as np
import pandas as pd
from pandas._libs.tslibs import strptime as stock
from pandas.core.tools import datetimes

ROOT = Path(__file__).resolve().parents[1]
BUILD = ROOT / "build/pandas-dates"
SOURCE = BUILD / "strptime-pass.pyx"
CC = os.environ.get("CC", "cc")

COMMON = [
    *("%d/%m/%Y", "%m/%d/%Y", "%d.%m.%Y %H:%M", "%m/%d/%Y %H:%M", "%d/%m/%Y %H:%M:%S"),
    *("%m/%d/%Y %I:%M:%S %p", "%m/%d/%Y %I:%M %p", "%d-%b-%Y", "%d%b%y", "%d%b%Y"),
    *(
        "%b %d, %Y",
        "%B %d, %Y",
        "%d %B %Y",
        "%Y%m%d%H%M%S",
        "%Y%m%d%H%M",
        "%Y%m%d %H%M%S",
    ),
    *("%H:%M:%S", "%H:%M", "%m-%Y", "%b-%y", "%B %Y", "%y%m%d", "%d%m%Y", "%d/%m/%y"),
    *("%d/%b/%Y:%H:%M:%S %z", "%a %b %d %H:%M:%S %z %Y", "%a %b %d %H:%M:%S %Y"),
    *("%b %d %H:%M:%S", "%a, %d %b %Y %H:%M:%S %z", "%d/%m/%Y %H:%M:%S.%f"),
    *("%m/%d/%Y %H:%M:%S.%f%z", "%Y.%m.%d %H:%M:%S", "%Y-%m-%d %I:%M:%S %p"),
    *("%Y-%m-%d", "%Y-%m-%d %H:%M:%S", "%Y/%m/%d %H:%M:%S.%f", "ISO8601"),
]
# Formats that the patch declines, that do not compile, or that hold one field only
STRANGE = [
    *("%Y", "%m", "%d", "%f", "%b", "%p", "%z", "%Y%f", "%f%H", "%H%f", "%a", "%Y-%j"),
    *(
        "%G-%V-%u",
        "%Y%U%w",
        "%d/%m/%Y %Z",
        "%A %d %b %Y %I:%M:%S %p",
        "nan",
        "%d nan",
        "",
    ),
    *(
        "%",
        "%Q",
        "%d %d",
        "%Y %y",
        "%H %I",
        "%m %b",
        "%b %B",
        "%d  %m %Y",
        "%d\t%m\t%Y",
    ),
    *(
        "%d\\%m\\%Y",
        "%%%d",
        "%d'%m'%Y",
        "(%d)[%m]{%Y}",
        "%dé%m",
        "%-d/%m/%Y",
        " %d/%m/%Y",
    ),
    *("%d/%m/%Y %z%H%M", "%d/%m/%Y %z:%S"),
    *("%d/%m/%Y ", "%H.%f", "%S%f", "%S.%f", "%Y %d"),
]
LITERALS = [*" /-.:,_T", "", "", " at ", "h", "0", "7", "'", "+", "Z", "\u0661", "\xe9"]
FIELDS = "dmYyHIMSfpbBaz"
OTHERS = "jUWwZAGVuN%"
OFFSETS = ["+0000", "-0500", "+05:30", "-07:00"]
ODD_OFFSETS = [
    *("Z", "z", "+2359", "+2400", "-9900", "+0160", "+01:0", "+0100:30", "+010030"),
    *("+01:00:30.5", "-0030", "+1", "", "+01 00", "GMT"),
]
INSERTED = [
    *"0123456789 /-:.,Tta",
    "\u0665",
    "\uff11",
    "\xb2",
    "\u212a",
    "\u017f",
    "\n",
]
INSERTED += ["\x00", "\xa0", "", "  "]


class Text(str):
    """A string that is not of the type str."""


def a_format(r):
    if r.random() < 0.75:
        return r.choice(COMMON if r.random() < 0.6 else STRANGE)
    letters = FIELDS + OTHERS if r.random() < 0.3 else FIELDS
    count = r.randint(1, 6)
    some = [r.choice(LITERALS) + "%" + r.choice(letters) for _ in range(count)]
    return "".join(some) + r.choice(LITERALS)


def a_day(r):
    k = r.random()
    if k < 0.8:
        year = r.randint(1950, 2068)
    elif k < 0.9:
        year = r.choice([1, 1677, 1678, 2262, 2263, 9999, 1900, 2000, 1969, 2069])
    else:
        year = r.randint(1, 9999)
    first = datetime.datetime(year, r.randint(1, 12), 1)
    day = r.choice([1, 28, 29, 30, 31, r.randint(1, 31)])
    while True:
        try:
            first = first.replace(day=day)
            break
        except ValueError:
            day -= 1
    minute = r.choice([0, r.randint(0, 59)])
    return first.replace(hour=r.randint(0, 23), minute=minute, second=r.randint(0, 59))


def digits(r, count):
    return "".join(r.choice("0123456789") for _ in range(count))


def write(r, form, day, plain=False):
    """A string for this format, often with a fault, or none if it is plain."""
    fill = "0" if plain else r.choice(["0", "0", "0", "", " ", None])
    numbers = {
        "d": day.day,
        "m": day.month,
        "H": day.hour,
        "I": (day.hour + 11) % 12 + 1,
        "M": day.minute,
        "S": day.second,
    }
    out, i = [], 0
    while i < len(form):
        if form[i] != "%" or i + 1 == len(form):
            out.append(form[i])
            i += 1
            continue
        c = form[i + 1]
        i += 2
        if c == "f":
            out.append(digits(r, r.choice([1, 2, 3, 3, 6, 6, 9, 7, 10])))
        elif c == "z":
            usual = plain or r.random() < 0.7
            out.append(
                OFFSETS[0] if plain else r.choice(OFFSETS if usual else ODD_OFFSETS)
            )
        elif c == "Z":
            out.append(r.choice(["UTC", "US/Pacific", "Europe/Berlin", "XXX"]))
        elif c == "N":
            out.append(digits(r, 9))
        elif c == "Y":
            out.append(f"{day.year:04d}" if plain or r.random() < 0.99 else "0000")
        elif c in "bBaAp":
            name = day.strftime("%" + c)
            out.append(r.choice([name, name, name.lower(), name.upper()]))
        elif c in numbers:
            v = numbers[c]
            if not plain and r.random() < 0.01:
                v = r.choice([0, 12, 13, 24, 29, 30, 31, 32, 59, 60, 61, 62, 99])
            pad = r.choice(["0", "", " "]) if fill is None else fill
            out.append(str(v).rjust(2, pad) if pad else str(v))
        elif c in "yjUWwGVu%":
            out.append(day.strftime("%" + c))
        else:
            out.append("?")
    return "".join(out) if plain else damage(r, "".join(out))


def damage(r, s):
    u = r.random()
    if u < 0.06 and s:
        k = r.randrange(len(s))
        return s[:k] + r.choice(INSERTED) + s[k + r.choice([0, 1]) :]
    if u < 0.10 and " " in s:
        blank = r.choice(["  ", "   ", " \t", "\t", "\t ", ""])
        return s.replace(" ", blank, r.choice([1, 1, 9]))
    if u < 0.12:
        ends = [" ", "\n", "", "\t", "x", "0", "\x00"]
        return r.choice(ends[:4]) + s + r.choice(ends)
    return s[: r.randrange(len(s) + 1)] if u < 0.13 else s


def an_item(r, form, odd):
    day = a_day(r)
    if r.random() >= odd:
        return write(r, form, day)
    return r.choice(
        [
            *(
                None,
                np.nan,
                pd.NaT,
                pd.NA,
                "",
                "NaT",
                "nan",
                "NaN",
                "0001-01-01",
                "9999",
                "\u0131",  # its first byte in memory is a digit
            ),
            *(20200105, 1.5, day, day.date(), pd.Timestamp(day), float("inf")),
            *(np.datetime64("2020-01-01"), np.datetime64("2020-01-01T01", "ns")),
            *(day.replace(tzinfo=datetime.UTC), b"01/02/2020"),
            day.replace(tzinfo=datetime.timezone(datetime.timedelta(hours=1))),
            *(Text(write(r, form, day)), np.str_(write(r, form, day))),
        ]
    )


def objects(values, step=1):
    """An array of these values, with this many places from one to the next."""
    out = np.empty(len(values), dtype=object)
    out[:] = values
    if step == 2:
        return out.repeat(2)[::2]
    return out if step == 1 else out[::-1].copy()[::-1]


def runs(r, form):
    """Strings that the new loop reads and strings that it leaves to the old one, in runs
    around the length that turns the new one off."""
    slow = r.choice(["tab", "tab", "word", "any"])
    hit, out = r.random() < 0.5, []
    for _ in range(r.randint(1, 5)):
        for _ in range(r.choice([1, 2, 30, 62, 63, 64, 65, 66, 130])):
            s = write(r, form, a_day(r), plain=True)
            if not hit:
                if slow == "any":
                    s = an_item(r, form, 0.5)
                elif slow == "tab" and " " in s:
                    s = s.replace(" ", "\t")
                else:
                    s = f"word {r.randint(0, 9)}"
            out.append(s)
        hit = not hit
    for _ in range(r.choice([0, 0, 1, 3])):
        out[r.randrange(len(out))] = an_item(r, form, 1)
    return out


def a_call(r):
    """What to print about a random call, and the call for a given module."""
    form = a_format(r)
    n = r.choice([0, 1, 2, 3, 5, 60, 120] if r.random() < 0.3 else [1, 1, 2, 3])
    odd = r.choice([0, 0, 0, 0.05, 0.3])
    pool = [an_item(r, form, odd) for _ in range(min(n, r.choice([5, 200])))]
    values = [r.choice(pool) for _ in range(n)] if n > len(pool) else pool
    if r.random() < 0.08:
        form = r.choice(COMMON)
        values = runs(r, form)
        n = len(values)
    options = {
        "errors": r.choice(["raise", "coerce", "coerce"]),
        "exact": r.random() < 0.8,
        "utc": r.random() < 0.3,
    }
    if r.random() < 0.5:
        if r.random() < 0.6:
            options["creso"] = r.choice([7, 8, 9, 10])  # seconds to nanoseconds
        step = r.choice([1, 1, 1, 2, -1])
        return (form, values, options, step), lambda m: m.array_strptime(
            objects(values, step), form, **options
        )
    box = r.choice(
        ["list", "series", "index", "array", "str", "same", "one", "category"]
    )
    options |= {"cache": r.random() < 0.7, "dayfirst": r.random() < 0.5}
    if r.random() < 0.9:
        options["format"] = form

    def go(module):
        datetimes.array_strptime = module.array_strptime
        x = objects(values)
        if box == "list":
            x = list(values)
        elif box == "one" and n:
            x = values[0]
        elif box == "index":
            x = pd.Index(x, dtype=object, name="n")
        elif box != "array":
            index = pd.Index([7] * n, name="k") if box == "same" else None
            x = pd.Series(x, dtype=object, name="when", index=index)
            if box in ("str", "category") and all(type(v) is str for v in values):
                x = x.astype(box)
            x.attrs["a"] = 1
        return pd.to_datetime(x, **options)

    return (form, values, options, box), go


def error(e):
    if e is None:
        return None
    return type(e).__name__, str(e), repr(e.args), error(e.__cause__)


def one(value):
    """A single value. repr fails for years that Python's datetime does not have."""
    if isinstance(value, pd.Timestamp):
        return repr((int(value._value), value.unit, value.tz))
    return repr(value)


def shown(x):
    """Everything that a caller can see of a result."""
    if isinstance(x, tuple):
        return tuple(map(shown, x))
    if isinstance(x, np.ndarray):
        data = str(list(map(one, x))) if x.dtype == object else x.tobytes()
        return "array", str(x.dtype), x.shape, data
    if isinstance(x, pd.Series):
        parts = shown(x.array), shown(x.index)
        return "series", *parts, repr(x.name), repr(x.attrs), repr(x.flags)
    if isinstance(x, pd.DatetimeIndex):
        return "dates", str(x.dtype), x.asi8.tobytes(), repr(x.name), repr(x.freq)
    if isinstance(x, pd.Index):
        return type(x).__name__, str(x.dtype), str(list(map(one, x))), repr(x.name)
    if hasattr(x, "asi8"):
        return (
            type(x).__name__,
            str(x.dtype),
            repr(getattr(x, "tz", None)),
            x.asi8.tobytes(),
        )
    return type(x).__name__, one(x)


def outcome(call, module):
    answer = failure = None
    with warnings.catch_warnings(record=True) as seen:
        warnings.simplefilter("always")
        try:
            answer = call(module)
        except Exception as e:  # noqa: BLE001 the exception is part of the result
            failure = error(e)
    # shown is not inside the try: a fault there has to stop the test.
    said = [(w.category.__name__, str(w.message), w.filename, w.lineno) for w in seen]
    if failure:
        return "failed", failure, said
    return "fine", shown(answer), said


def calls(seed, new, count):
    r = random.Random(seed)
    for _ in range(count):
        what, call = a_call(r)
        found = []
        for module in (stock, new):
            # CPython warns about a day without a year once, when it compiles the format.
            module._regex_cache.clear()
            found.append(outcome(call, module))
        yield what, *found


ENGLISH = (
    "january february march april may june july august september october november december",
    "jan feb mar apr may jun jul aug sep oct nov dec",
    "mon tue wed thu fri sat sun",
    "am pm",
)
GERMAN = (
    "januar februar märz april mai juni juli august september oktober november dezember",
    "jan feb mär apr mai jun jul aug sep okt nov dez",
    "mo di mi do fr sa so",
    "",
)
FRENCH = (
    "janvier février mars avril mai juin juillet août septembre octobre novembre décembre",
    "janv. févr. mars avril mai juin juil. août sept. oct. nov. déc.",
    "lun. mar. mer. jeu. ven. sam. dim.",
    "",
)
INDONESIAN = (
    "januari februari maret april mei juni juli agustus september oktober november desember",
    "jan feb mar apr mei jun jul agu sep okt nov des",
    "sen sel rab kam jum sab min",
    "",
)
LANGUAGES = {
    "english": ENGLISH,
    "german": GERMAN,
    "french": FRENCH,
    "indonesian": INDONESIAN,
    "evening first": (*ENGLISH[:3], "pm am"),
    "same start": (
        ENGLISH[0].replace("july", "junb"),
        ENGLISH[1].replace("jul", "jun"),
        *ENGLISH[2:],
    ),
    "a month later": (
        ENGLISH[0].partition(" ")[2] + " january",
        ENGLISH[1].partition(" ")[2] + " jan",
        ENGLISH[2].partition(" ")[2] + " mon",
        ENGLISH[3],
    ),
}
NAMED = (
    "%d %B %Y",
    "%d-%b-%Y",
    "%b %d, %Y",
    "%a %d %b %Y",
    "%d %b %Y %I %p",
    "%d/%m/%Y",
)


def speak(new, names):
    """Python's names of months and days, as another locale would give them."""
    long, short, days, halves = (x.split() for x in names)
    halves = halves or ["", ""]
    kind = _strptime.LocaleTime

    def months(self):
        self.f_month, self.a_month = ["", *long], ["", *short]

    def week(self):
        self.f_weekday, self.a_weekday = list(days), list(days)

    kind._LocaleTime__calc_month = months
    kind._LocaleTime__calc_weekday = week
    kind._LocaleTime__calc_am_pm = lambda self: setattr(self, "am_pm", list(halves))
    for module in (stock, new):
        # As after setlocale: the module sees another language and clears its caches.
        module._TimeRE_cache.locale_time.lang = "another", "language"
    return long, short, days, halves


def languages(seed, new, count):
    r = random.Random(seed)
    names = [*LANGUAGES, *reversed(LANGUAGES), "a month later", "english"]
    kept = {
        k: v
        for k, v in vars(_strptime.LocaleTime).items()
        if k.startswith("_LocaleTime")
    }
    try:
        for name in names:
            words = speak(new, LANGUAGES[name])
            for _ in range(count):
                long, short, days, halves = words
                if r.random() < 0.2:
                    long, short, days, halves = map(
                        str.split, r.choice([ENGLISH, GERMAN])
                    )
                k, form = r.randrange(12), r.choice(NAMED)
                s = form
                for field, value in (
                    ("%d", f"{r.randint(1, 28):02d}"),
                    ("%m", f"{k + 1:02d}"),
                    ("%Y", str(r.randint(1950, 2050))),
                    ("%I", f"{r.randint(1, 12):02d}"),
                    ("%B", long[k]),
                    ("%b", short[k]),
                    ("%a", r.choice(days)),
                    ("%p", r.choice(halves or [""])),
                ):
                    s = s.replace(field, value)
                s = r.choice([s, s, s.upper(), s.title()])

                def call(module, s=s, form=form):
                    return module.array_strptime(objects([s]), form)

                yield (name, form, s), outcome(call, stock), outcome(call, new)
    finally:
        for key, value in kept.items():
            setattr(_strptime.LocaleTime, key, value)
        for module in (stock, new):
            module._TimeRE_cache.locale_time.lang = "another", "language"


def edge(_seed, new, _count):
    """The one value that would be read as missing, and its neighbours."""
    form = "%d/%m/%Y %H:%M:%S.%f"
    for last in ("145224191", "145224192", "145224193", "145224194"):
        for value in (f"21/09/1677 00:12:43.{last}", "11/04/2262 23:47:16.854775807"):

            def call(module, value=value):
                return module.array_strptime(objects([value]), form, creso=10)

            yield value, outcome(call, stock), outcome(call, new)
    form += "%z"
    for offset in ("+0001", "-0001", "+2359", "-2359"):
        for value in ("21/09/1677 00:12:43.145224193", "11/04/2262 23:47:16.854775807"):

            def call(module, value=value + offset):
                return module.array_strptime(objects([value]), form, creso=10)

            yield value + offset, outcome(call, stock), outcome(call, new)


def with_nulls(values, places, step):
    """An array of objects without a pointer at these places, as C code may leave one."""
    out = objects([None if i in places else v for i, v in enumerate(values)], step)
    for i in places:  # None is never freed, so its lost reference does no harm
        at = ctypes.c_void_p.from_address(out.ctypes.data + i * out.strides[0])
        at.value = None
    return out


def on_nulls(values, places, step, form, errors):
    """The calls for such an array: the function itself, and to_datetime."""

    def direct(module):
        array = with_nulls(values, places, step)
        return module.array_strptime(array, form, errors=errors)

    def whole(module):
        datetimes.array_strptime = module.array_strptime
        array = with_nulls(values, places, step)
        return pd.to_datetime(array, format=form, errors=errors)

    return direct, whole


def null(_seed, new, _count):
    """NULL counts as None. Both loops have to see it, before and after the new one is off."""
    fits = "31/12/2024 23:59"
    tabs = fits.replace(" ", "\t")  # only the expression reads these
    for form, good, odd in (
        ("%d/%m/%Y %H:%M", fits, tabs),
        ("%d/%m/%Y %H:%M", fits, "unknown"),
        ("%Y %j", "2024 366", "2024 1"),  # the new loop declines this format
    ):
        for before, after, step, errors in itertools.product(
            (0, 1, 63, 64, 65), (0, 1, 2, 64, 65), (1, 2), ("raise", "coerce")
        ):
            values = [odd] * before + [good] * after
            n = len(values)
            some = {0}, {n // 2}, {n - 1}, set(range(0, n, 2)), set(range(n))
            for places in some if n else ():
                what = form, before, after, step, errors, sorted(places)
                for call in on_nulls(values, places, step, form, errors):
                    yield what, outcome(call, stock), outcome(call, new)


CHECKS = {
    "calls": (calls, 50000),
    "languages": (languages, 1000),
    "edge": (edge, 0),
    "null": (null, 0),
}
# name, check that finds it, old text, new text
DEFECTS = (
    ("month's days", "calls", "day > get_days_in_month(year, month)", "day > 31"),
    ("century", "calls", "2000 if value <= 68 else", "2000 if value <= 69 else"),
    ("midnight", "calls", "        if hour == 12:\n            hour = 0\n        if after", "        if after"),
    ("noon", "calls", "        if afternoon:\n            hour += 12", "        if afternoon and hour:\n            hour += 12"),
    ("sign", "calls", 'offset[0] = -value if s[j] == c"-" else value', "offset[0] = value"),
    ("unit", "calls", "    elif digits <= 6:\n", "    elif digits <= 7:\n"),
    ("fraction", "calls", "for k in range(digits, 9):", "for k in range(digits, 8):"),
    ("rest", "calls", "if j != n or year < 1", "if year < 1"),
    ("second 61", "calls", "highest = 59\n", "highest = 61\n"),
    ("literal", "calls", "if j >= n or s[j] != c:", "if j >= n:"),
    ("offset's seconds", "calls", 'if j < n and (s[j] == c":" or is_digit(s[j])):', "if False:"),
    ("offset's minutes", "calls", "if value > 23 or key > 59:", "if value > 23:"),
    ("offset's hours", "calls", "if value > 23 or key > 59:", "if key > 59:"),
    ("long month", "calls", "if (s[j + value] | 0x20) != fields.month_name[k][value]:", "if False:"),
    ("weekday", "calls", "                if fields.weekday_key[k] == key:\n                    break\n            else:\n                return False\n", "                if fields.weekday_key[k] == key:\n                    break\n"),
    ("year 0", "calls", "year < 1 or", ""),
    ("name of a missing value", "calls", "        not has_number\n        or {", "        {"),
    ("spaces in the string", "calls", 'while j < n and s[j] == c" ":', 'while j < n and (s[j] == c" " or s[j] == c"0"):'),
    ("June", "calls", "month = k + 1", "month = k + 1 if k != 5 else 7"),
    ('coarser unit', 'calls', '            state.update_creso(item_reso)\n            if infer_reso:\n                creso = state.creso\n            # _regex_loop', '            if infer_reso:\n                creso = state.creso\n            # _regex_loop'),
    ('aware', 'calls', '                state.found_aware_str = True\n            else:\n                if value', '            else:\n                if value'),
    ('naive', 'calls', '                if not state.found_naive_str:\n                    state.found_naive_str = True\n                    state.out_tzoffset_vals.add("naive")\n', ''),
    ('None', 'calls', '                    break\n                iresult[i] = NPY_NAT\n                i += 1\n                continue\n            if not PyUnicode_IS_ASCII', '                    break\n                i += 1\n                continue\n            if not PyUnicode_IS_ASCII'),
    ('other objects', 'calls', '                if not checknull_with_nat_and_na(val):\n                    break\n', ''),
    ('faults as missing', 'calls', '                if PyUnicode_GET_LENGTH(val) != 0 and val not in nat_strings:\n                    break\n', ''),
    ('not ASCII', 'calls', '            if not PyUnicode_IS_ASCII(val):\n                break\n', ''),
    ('out of bounds', 'calls', '    except OverflowError:\n        pass\n    return i', '    finally:\n        pass\n    return i'),
    ('where it turns off', 'calls', '                use_fields = False\n        tz_out', '                use_fields = False\n                i += 1\n        tz_out'),
    ('where it ends', 'calls', '                use_fields = False\n        tz_out', '                use_fields = False\n                n -= 1\n                stop = n\n        tz_out'),
    ('one too far', 'calls', '        i = stop\n\n', '        i = stop + 1\n\n'),
    ('warned again', 'calls', '        tz_out = _regex_loop(\n', '        warned_numeric = False\n        tz_out = _regex_loop(\n'),
    ('zone forgotten', 'calls', 'state, tz_out, &warned_numeric', 'state, None, &warned_numeric'),
    ('stride', 'calls', 'Py_ssize_t stride = cnp.PyArray_STRIDE(values, 0)', 'Py_ssize_t stride = 8'),
    ('overflow', 'edge', '                if checked_sub(value, nsecs * periods_per_second(creso), &value):\n                    break\n                if value', '                checked_sub(value, nsecs * periods_per_second(creso), &value)\n                if value'),
    ('missing value', 'edge', '            else:\n                if value == NPY_NAT:\n                    break\n                if not state', '            else:\n                if not state'),
    ("old language", "languages", "            _regex_cache.clear()\n            _fields_cache.clear()\n        if len(_regex_cache)", "            _regex_cache.clear()\n        if len(_regex_cache)"),
    ("evening", "languages", ' and list(locale_time.am_pm) != ["am", "pm"]:', " and False:"),
    ("same start", "languages", "if len({name[:3] for name in names}) != 12:", "if False:"),
    ("NULL in the new loop", "null", "        while i < n:\n            val = _element(data + i * stride)", "        while i < n:\n            val = <object>(<PyObject**>(data + i * stride))[0]"),
    ("NULL in the old loop", "null", "    for i in range(start, stop):\n        val = _element(data + i * stride)", "    for i in range(start, stop):\n        val = <object>(<PyObject**>(data + i * stride))[0]"),
)  # fmt: skip


def load(path):
    name = "pandas._libs.tslibs.strptime"
    loader = importlib.machinery.ExtensionFileLoader(name, str(path))
    spec = importlib.util.spec_from_file_location(name, path, loader=loader)
    if spec is None:
        raise ImportError(f"no module in {path}")
    module = importlib.util.module_from_spec(spec)
    loader.exec_module(module)
    return module


def build(folder, number, old, new):
    """The patched module with one change, built in the folder's own copy of the source."""
    text = SOURCE.read_text()
    if text.count(old) != 1:
        raise ValueError(f"{text.count(old)} times {old!r}")
    module = "pandas/_libs/tslibs/strptime.pyx"
    (folder / module).write_text(text.replace(old, new))
    subprocess.run(
        [sys.executable, "-m", "cython", "-3", "-X", "always_allow_keywords=true",
         module, "-o", folder / f"{number}.c"], check=True, cwd=folder)  # fmt: skip
    out = folder / f"{number}.so"
    subprocess.run(
        [CC, "-O1", "-w", "-DNDEBUG", "-DNPY_NO_DEPRECATED_API=0", "-DCYTHON_USE_TYPE_SPECS=1",
         "-DNPY_TARGET_VERSION=NPY_1_21_API_VERSION", "-fPIC", "-shared",
         f"-I{np.get_include()}", f"-I{sysconfig.get_path('include')}",
         f"-I{folder}/pandas/_libs/include", folder / f"{number}.c", "-lm", "-o", out],
        check=True)  # fmt: skip
    return out


def compare(check, seed, new, count=None, show=0):
    generate, usual = CHECKS[check]
    results, differ, kinds = 0, 0, collections.Counter()
    for what, want, found in generate(seed, new, usual if count is None else count):
        results += 1
        kinds[want[0]] += 1
        kinds["warned"] += bool(want[2])
        if want != found:
            differ += 1
            if differ <= show:
                print("DIFFERENT", what, want, found, sep="\n  ")
    return results, differ, dict(kinds)


def judge(name, check, path):
    """In a process of its own, because some defects make it crash: that counts as found."""

    def work():
        few = {"calls": 25000, "languages": 200}.get(check, 0)
        results, differ, _ = compare(check, 7, load(path), few)
        word = "found" if differ else "MISSED"
        print(f"{name}: {word}, {differ} of {results} results differ", flush=True)
        sys.exit(not differ)

    child = multiprocessing.get_context("fork").Process(target=work)
    child.start()
    child.join()
    status = child.exitcode
    if status is None:
        raise RuntimeError(f"{name}: worker returned no exit status after join")
    if status < 0:
        print(f"{name}: found, exit {status}", flush=True)
    return status <= 0


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--defects", action="store_true")
    p.add_argument("--share", default="0/1", help="1/4: defects 1, 5, 9 and so on")
    p.add_argument("--seed", type=int, default=11)
    p.add_argument("--calls", type=int, help="random calls (50,000)")
    p.add_argument(
        "--module",
        type=Path,
        action="append",
        help="compare this build, not the two of build_dates.sh",
    )
    a = p.parse_args()
    bad = 0
    if a.defects:
        with tempfile.TemporaryDirectory(dir=BUILD) as folder:
            own = Path(folder, "pandas")
            shutil.copytree(BUILD / "tree/pandas/_libs", own / "_libs")
            shutil.copy(BUILD / "tree/pandas/__init__.py", own)
            first, step = map(int, a.share.split("/"))
            for i, (name, check, old, new) in [*enumerate(DEFECTS)][first::step]:
                bad += not judge(name, check, build(Path(folder), i, old, new))
    else:
        both = [BUILD / f"strptime-{name}.so" for name in ("pass", "pass-alt")]
        for path in a.module or both:
            name, module = path.stem.removeprefix("strptime-"), load(path)
            for check in CHECKS:
                count = a.calls if check == "calls" else None
                results, differ, kinds = compare(check, a.seed, module, count, show=3)
                bad += differ
                print(
                    f"{name} {check}: {results} results {kinds}, {differ} differ",
                    flush=True,
                )
    sys.exit(bad > 0)


if __name__ == "__main__":
    main()
