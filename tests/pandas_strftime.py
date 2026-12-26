"""Compare dt.strftime with and without benchmarks/pandas/strftime.patch.

Run with build/pandas-strftime/venv/bin/python after benchmarks/pandas/build_strftime.sh. Both
versions of the changed method run in one process on the wheel's own modules. Compared are
every text, its type, the shape and the type of the array, the type, text and cause of
every exception, and the warnings of whole calls. The patch looks for equal dates from 1,000
values on. Here it does so from one value on, so that short columns test it too, and the check
"limits" tests the real rule. "questions" counts how often each time zone is asked.
--defects plants an error at a time in the patched file. Each must be found, also those that only
cost time, but for two changes that do neither. --own runs pandas' own tests with
strftime-tests.patch on both arms, and the new ones of them on every planted error that changes a
text. Needs localedef of glibc for the languages.
"""

import argparse
import contextlib
import datetime
import importlib.resources
import io
import itertools
import locale
import multiprocessing
import os
import random
import shutil
import subprocess
import sys
import tempfile
import warnings
import zoneinfo
from functools import partial
from pathlib import Path
from typing import TYPE_CHECKING

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "benchmarks"))
import numpy as np

if TYPE_CHECKING:
    from benchmarks.pandas_strftime import ADDED, CHANGED, METHOD, Arms, version
else:
    from pandas_strftime import ADDED, CHANGED, METHOD, Arms, version

BUILD = ROOT / "build/pandas-strftime"
LOCALES = BUILD / "locales"
# Languages by the names that localedef has for them, and their character sets. Seven have
# no text for %p.
LANGUAGES = {
    **{f"{name}.utf8": (name, "UTF-8") for name in (
        "en_US", "de_DE", "fr_FR", "ja_JP", "ru_RU", "ar_SA", "fa_IR", "vi_VN", "pl_PL", "am_ET")},
    "ja_JP.eucjp": ("ja_JP", "EUC-JP"),
    "de_DE.iso88591": ("de_DE", "ISO-8859-1"),
}  # fmt: skip
# One that does not exist, with names that are empty or hold directives
ODD = """LC_TIME
abday "S|n";"";"Tu";"We";"Th%d";"Fr";"Sa"
day "Sun day";"Mon|day";"Tuesday";"Wednesday";"";"Friday";"Saturday"
abmon "J|";"Fe";"||";"Ap";"May";"Jun";"Jul";"Aug";"Sep";"Oct";"";"<U00C4>"
mon "January";"Feb|ruary";"March";"April";"May";"June";"July";"August";"September";"October";"November";"December"
am_pm "a|m";""
d_t_fmt "%a %d %b %Y"
d_fmt "%d"
t_fmt "%T"
t_fmt_ampm "%I"
week 7;19971130;1
END LC_TIME
"""
COPIED = (
    *("IDENTIFICATION", "CTYPE", "COLLATE", "MONETARY", "NUMERIC", "MESSAGES"),
    *("PAPER", "NAME", "ADDRESS", "TELEPHONE", "MEASUREMENT"),
)
HOME = "C.utf8"
ALL = ("C", HOME, *LANGUAGES, "od_DD.utf8")
UNITS = {"s": 1, "ms": 10**3, "us": 10**6, "ns": 10**9}
DAY, HOUR, NAT = 86400, 3600, np.iinfo(np.int64).min
# The fields that the patch takes for the date, and for the hour and the minute
DATE, MINUTE = "aAbBCdDeFgGhjmuUVwWxyY", "HIklMpPR"
NAMES = ["%b", "%B", "%a", "%A", "%p", "%I", "%j", "%y"]
FAST = ["%Y", "%m", "%d", "%H", "%M", "%S", "%f", "%N"]
FORMS = [
    *("%b %d, %Y", "%B %Y", "%I:%M %p", "%p", "%a %d. %B %y, %I %p | %j", "%A|%b"),
    *("||%b||%p|", "%b%b%B%b", "%a %b %d %H:%M:%S.%f %Y %N", *NAMES),
]


def compile_languages():
    """Write the languages of the checks to the build folder, once."""
    if not LOCALES.is_dir():
        # In a folder of its own first, because another run may do the same.
        with tempfile.TemporaryDirectory(dir=BUILD) as folder:
            odd = Path(folder, "od_DD.source")
            parts = [f'LC_{c}\ncopy "en_US"\nEND LC_{c}\n' for c in COPIED]
            odd.write_text("comment_char %\nescape_char /\n" + "".join(parts) + ODD)
            new = Path(folder, "locales")
            new.mkdir()
            for name, (source, charset) in {
                **LANGUAGES,
                "od_DD.utf8": (str(odd), "UTF-8"),
            }.items():
                what = ["-c", "-i", source, "-f", charset, new / name]
                command = ["localedef", "--no-archive", *what]
                subprocess.run(command, check=False, capture_output=True)
            with contextlib.suppress(OSError):  # the other run was first
                new.rename(LOCALES)
    for name in ALL:  # an error if one is missing
        locale.setlocale(locale.LC_ALL, name)
    locale.setlocale(locale.LC_ALL, HOME)


def second(text):
    return int(np.datetime64(text, "s").astype(np.int64))


class Found(Exception):
    """A difference, if the first one is enough."""


class Check:
    """Runs calls with both versions of the method and counts the differences."""

    def __init__(self, arms, change=str, limits=str, stop=False):
        path = BUILD / "pass" / CHANGED
        self.arms, self.stop, self.count, self.bad = arms, stop, 0, 0
        self.real = version(path, "real", limits).DatetimeArray
        low = version(path, "low", lambda text: change(lowered(text))).DatetimeArray
        self.uses = self.used = 0
        inner = vars(low)[ADDED]

        def counted(array, form):
            codes, values = inner(array, form)
            self.uses += codes is not None
            self.used += array.size if codes is not None else 0
            return codes, values

        arms.methods["pass"] = vars(low)[METHOD]
        setattr(arms.array, ADDED, counted)

    def differs(self, what, want, found):
        self.bad += 1
        if self.stop:
            raise Found
        if self.bad <= 5:
            print("DIFFERENT", *what, want, found, sep="\n  ")

    def array(self, values, tz, unit):
        kind = self.arms.modules["stock"].tz_to_dtype(tz, unit)
        return self.arms.array._simple_new(values.view(f"M8[{unit}]"), dtype=kind)

    def outcome(self, arm, call):
        self.arms.use(arm)
        try:
            return call()
        except Exception as e:  # noqa: BLE001 every fault has to be the same
            return type(e), str(e), type(e.__cause__)

    def same(self, values, form, tz=None, unit="s", na="NaT"):
        """Compare the two on an array of numbers since 1970."""
        array = self.array(values, tz, unit)
        want, found = (
            self.outcome(arm, lambda: getattr(array, METHOD)(na_rep=na, date_format=form))
            for arm in ("stock", "pass")
        )  # fmt: skip
        self.count += values.size
        if isinstance(want, tuple) or isinstance(found, tuple):  # an exception
            good = type(want) is type(found) and want == found
        else:
            good = (want.shape, want.dtype) == (found.shape, found.dtype) and all(
                type(a) is type(b) and (a is b or a == b)
                for a, b in zip(want.ravel(), found.ravel(), strict=True)
            )
        if not good:
            what = form, tz, unit, locale.setlocale(locale.LC_TIME)
            self.differs(what, str(want)[:300], str(found)[:300])

    def call(self, what, call):
        """Compare the two in a call of pandas, with its warnings."""

        def noted(arm):
            with warnings.catch_warnings(record=True) as seen:
                warnings.simplefilter("always")
                answer = shown(self.outcome(arm, call))
            return answer, [(w.category, str(w.message), w.lineno) for w in seen]

        want, found = noted("stock"), noted("pass")
        self.count += 1
        if want != found:
            self.differs((what,), str(want)[:300], str(found)[:300])


def shown(x):
    """All that a caller can see of a result."""
    if isinstance(x, tuple | str):
        return x
    kind = getattr(x, "dtype", None)
    return (
        *(type(x), kind, repr(kind), getattr(kind, "storage", None)),
        *(str(getattr(x, "index", "")), getattr(x, "name", None)),
        [str(value) + type(value).__name__ for value in x],
    )


def two_years(r):
    """A time in every fifth hour of two years, and a missing value."""
    at = second("2023-01-01") + np.arange(0, 731 * 24, 5) * HOUR
    return np.append(at + r.integers(0, HOUR, len(at)), NAT)


def few_days(r):
    """Five days, each with eight times."""
    clock = 0, 31, 60, 3 * HOUR, 9 * HOUR + 307, 12 * HOUR, 12 * HOUR + 31, DAY - 1
    dates = "2023-01-05", "2023-01-06", "2023-02-05", "2024-01-05", "1965-06-30"
    again = np.array([second(d) + s for d in dates for s in clock])
    r.shuffle(again)
    return again


def languages(check, r, _):
    """Usual formats, and every field that the patch accepts with every flag, in each language."""
    when = two_years(r)
    some = np.concatenate([when[::13], few_days(r)])
    fields = [f"%{flag}{c}" for c in DATE + MINUTE for flag in ("", *"-_0^#")]
    for name in ALL:
        locale.setlocale(locale.LC_ALL, name)
        for form in FORMS:
            check.same(when, form)
        for form in (*fields, "%x %b", "%^a %x", "%#p %l"):
            check.same(some, form)
    for name in ALL:  # the names of one language in the character set of another
        for charset in ("C", "en_US.utf8", "ja_JP.eucjp"):
            locale.setlocale(locale.LC_CTYPE, charset)
            locale.setlocale(locale.LC_TIME, name)
            for form in FORMS[:9]:
                check.same(when[::7], form)


def switches(check, r, _):
    """Another language in the next call."""
    few = two_years(r)[:200]
    for a, b in itertools.permutations(ALL, 2):
        for name in (a, b, a):
            locale.setlocale(locale.LC_ALL, name)
            for form in ("%b %B %a %A", "%p"):
                check.same(few, form)


def sizes(check, r, _):
    when = two_years(r)
    for rows in range(64):
        for form in FORMS:
            check.same(when[r.integers(0, len(when), rows)], form)
        check.same(second("2023-01-01") + np.arange(rows) * 31 * DAY, "%b %a %p %j")
        check.same(np.full(rows, NAT), "%b")


def days(check, r, _):
    """Every day of the calendar once, every second of a day, and many nanoseconds of it."""
    every = np.arange(second("0001-01-01"), second("9999-12-31") + 1, DAY)
    every += r.integers(0, DAY, len(every))
    for form in ("%a %d %b %Y", "%A %B %j %y", "%B %Y", "%A"):
        check.same(every, form)
    start = second("2023-01-01")
    for form in ("%I:%M %p", "%p", "%I:%M:%S %p"):
        check.same(start + np.arange(DAY), form)
    fine = start * 10**9 + r.integers(0, 90 * DAY * 10**9, 50000)
    for form in ("%b %d", "%I:%M %p", "%b %f %N %p"):
        check.same(fine, form, unit="ns")


def directives(check, r, _):
    """Every directive of one character, with flags, beside others, and odd formats."""
    some = np.append(two_years(r)[::97], NAT)
    again = few_days(r)
    some = np.concatenate([some, again])
    fine = again * 10**9 + np.arange(len(again)) * 1_000_001
    east = zoneinfo.ZoneInfo("America/New_York")
    for c in map(chr, range(33, 127)):
        for form in (
            *(f"%{c}", f"%b %{c}", f"%{c}%p", f"%%{c} %b", f"%-{c} %b", f"%_{c}%y"),
            *(f"%^{c}%a", f"%E{c} %b", f"%O{c} %B", f"%5{c} %j", f"%b %d%%{c}"),
            f"{c}%b{c}",
        ):
            check.same(some, form)
        for form in (f"%{c}", f"%b %{c}", f"%{c}%p", f"%a%{c}", f"%-{c}"):
            check.same(fine, form, tz=east, unit="ns")
    for form in (
        *("", "%", "%%", "%b%", "%b %", "%b %%", "%%b", "%%%b", "%b\0%d", "\0%b"),
        *("%b é", "%b – %Y", "\ud800%b", "%B 日", "%b\n%d", "%b\t\x1f%p"),
        *("%b " + "x" * 5000, "^`PC`^ %d", "{0} %b {}", "%b %-d", "%e %b", "%b %U"),
        *("%c %b", "%x %b", "%b %Z", "%b %z", "%s %b"),
    ):
        for tz in (None, datetime.UTC, zoneinfo.ZoneInfo("Asia/Tokyo")):
            check.same(some, form, tz=tz)


class Odd(datetime.tzinfo):
    """A time zone that pandas does not know."""

    def utcoffset(self, when):
        return datetime.timedelta(hours=1 if when is None or when.month < 6 else 3)

    def dst(self, _):
        return datetime.timedelta(0)

    def tzname(self, _):
        return "odd"


def every_zone():
    import dateutil.tz
    import pytz

    yield from map(zoneinfo.ZoneInfo, sorted(zoneinfo.available_timezones()))
    for name in ("America/New_York", "Asia/Kolkata", "Europe/London"):
        yield dateutil.tz.gettz(name)
    yield from (dateutil.tz.tzlocal(), dateutil.tz.tzutc(), datetime.UTC, Odd())
    for minutes in (-1439, -330, 1, 345, 1439):
        yield datetime.timezone(datetime.timedelta(minutes=minutes))
    for seconds in (1, -3661):
        yield datetime.timezone(datetime.timedelta(seconds=seconds))
    for name in ("America/New_York", "Asia/Kolkata", "Europe/Dublin"):
        yield pytz.timezone(name)
    yield pytz.FixedOffset(90)


def numbers(r, pick, unit, rows):
    """Random times: any, the ends of the range, turns of the year, some missing, or one alone."""
    scale, top = UNITS[unit], 2**63 - 1
    kind = pick.randrange(6)
    if kind == 0:
        if unit == "ns":
            return r.integers(-top, top, rows)
        return r.integers(-6 * 10**10, 25 * 10**10, rows) * scale
    if kind == 1:
        edge = 14 * HOUR * scale
        ends = [-top, 1 - top, top, top - 1, 0, -1, 1, NAT, top - edge, edge - top]
        return np.array(ends)[r.integers(0, len(ends), rows)]
    if kind == 2:
        years = [100, 1000, 1900, 1, 9999, 10000, 1970]
        turns = [second(f"{y:04d}-01-01") - (y == 9999) for y in years]
        near = r.choice(turns, rows) + r.integers(-2, 3, rows)
        return near * (1 if unit == "ns" else scale)
    span = 10**9
    when = (second("2023-01-01") + r.integers(-span, span, rows)) * scale
    when += r.integers(0, scale, rows)
    if kind == 3:
        when[r.random(rows) < 0.3] = NAT
    if kind == 4:
        return np.full(rows, when[0] if rows else 0)
    return when


def zones(check, r, pick):
    months = [
        second(f"{y}-{m:02d}-01") for y in range(1900, 2040, 9) for m in range(1, 13)
    ]
    turns = np.concatenate([np.array(months) + k * 6 * HOUR for k in range(0, 124, 9)])
    changes = (
        "2024-03-10",
        "2024-03-31",
        "2024-04-07",
        "2024-10-06",
        "2024-10-27",
        "2024-11-03",
    )
    clock = np.concatenate([second(d) + np.arange(-24, 48, 2) * HOUR for d in changes])
    for tz in every_zone():
        unit = pick.choice([*UNITS])
        scale = UNITS[unit]
        check.same(turns * scale, "%a %b %d %j %y %I:%M:%S %p", tz=tz, unit=unit)
        for u in UNITS:
            form = pick.choice(FORMS[:3])
            check.same(numbers(r, pick, u, 30), form, tz=tz, unit=u)
        for n, form in enumerate(("%b %d", "%b %Y", "%A", "%I:%M %p", "%U %a")):
            check.same(turns[n % 3 :: 3] * scale, form, tz=tz, unit=unit)
        for form in ("%b %d", "%A", "%I:%M %p", "%b %Z", "%d %b %z", "%p %Z", "%a %z"):
            check.same(clock * scale, form, tz=tz, unit=unit)  # fmt: skip


def ends(check, r, _):
    """The first and the last times of the calendar and of the numbers, among usual ones.

    Without a time zone, and in UTC, the patch looks for equal dates up to the very ends."""
    offsets = [
        datetime.timezone(datetime.timedelta(hours=h)) for h in (14, 23, -12, -23)
    ]
    names = "Pacific/Kiritimati", "America/New_York"
    for unit, tz in itertools.product(
        UNITS, (None, datetime.UTC, *offsets, *map(zoneinfo.ZoneInfo, names))
    ):
        scale = UNITS[unit]
        day = DAY * scale
        low, high = second("0001-01-01") * scale, second("10000-01-01") * scale - 1
        if unit == "ns":
            low, high = NAT + 1, 2**63 - 1
        inside = low, low + 1, low + day, high - day, high - 1, high
        outside = () if unit == "ns" else (low - 1, low - day, high + 1, high + day)
        for end in (*inside, *outside):
            # Nine days with the same time as the end, so that it shares its weekday and minute
            twins = second("2024-01-01") * scale + end % day + np.arange(9) * day
            usual = (second("2023-01-01") + r.integers(0, 700 * DAY, 40)) * scale
            when = np.concatenate([twins, usual, [end, NAT]])
            r.shuffle(when)
            for form in ("%b %d, %Y", "%b %Y", "%A", "%I:%M %p", "%G %V"):
                before = check.uses
                check.same(when, form, tz=tz, unit=unit)
                looked, good = check.uses > before, end in inside
                # A nonzero fixed offset reserves two days at both ends.
                # Every endpoint sampled here is at most one day from an end.
                if tz in offsets:
                    good = False
                if (tz in (None, datetime.UTC) or tz in offsets) and looked != good:
                    check.differs((form, tz, unit, end), good, looked)


class Asked(datetime.tzinfo):
    """A time zone that counts how often it is asked."""

    count = 0

    def fromutc(self, when):
        Asked.count += 1
        return super().fromutc(when)

    def utcoffset(self, dt):
        Asked.count += 1
        return super().utcoffset(dt)


def questions(check, r, _):
    """No time zone is asked more often than by the old code.

    The patch looks for equal dates in time zones of which pandas has a table, up to 2037."""
    import dateutil.tz
    import pytz

    class Zone(Asked, zoneinfo.ZoneInfo):
        pass

    class Local(Asked, dateutil.tz.tzlocal):
        pass

    berlin = importlib.resources.files("tzdata.zoneinfo.Europe") / "Berlin"
    with berlin.open("rb") as one, berlin.open("rb") as two:
        files = Zone.from_file(one), Zone.from_file(two, key="Europe/Berlin")
    end = second("2038-01-01")
    early = second("1850-01-01") + r.permutation(187)[:60] * 365 * DAY
    early = np.append(early + r.integers(0, DAY, 60), [end - 1, end - 60 * DAY])
    late = np.append(early[:9], end + np.arange(0, 120 * 365 * DAY, 3001 * DAY))
    fixed = datetime.timezone(datetime.timedelta(hours=-7))
    others = (
        Local(),
        *files,
        dateutil.tz.gettz("Asia/Tokyo"),
        pytz.timezone("Asia/Tokyo"),
    )
    cases = [(tz, early, False) for tz in (*others, Odd())]
    cases += [(fixed, early, True), (fixed, late, True)]
    for name in sorted(zoneinfo.available_timezones()):
        cases += [(Zone(name), early, True), (Zone(name), late, False)]
    for tz, when, table in cases:
        for form in ("%b %d", "%A", "%I:%M %p"):
            before = check.uses
            check.same(when, form, tz=tz)
            looked, count = check.uses > before, []
            array = check.array(when, tz, "s")
            for arm in ("stock", "pass"):
                Asked.count = 0
                check.outcome(arm, lambda: getattr(array, METHOD)(date_format=form))  # noqa: B023 called at once
                count.append(Asked.count)
            check.count += 1
            if looked != table or count[1] > count[0]:
                check.differs((form, tz, when is late), table, (looked, count))
            asks = (
                isinstance(tz, Local)
                or tz in files
                or (str(tz) == "Europe/Berlin" and when is late)
            )
            if asks and not count[0]:
                sys.exit(f"{tz} was not asked, so this check counts nothing")


def tables(check, r, _):
    """The end of 2037 in each unit, where the table of a time zone can end, and what is UTC."""
    import dateutil.tz
    import pytz

    names = "Europe/Berlin", "America/New_York", "Asia/Tokyo", "Etc/UTC", "GMT"
    named = [(zoneinfo.ZoneInfo(name), False) for name in names]
    utc = datetime.UTC, zoneinfo.ZoneInfo("UTC"), pytz.utc, dateutil.tz.UTC
    end, last = second("2038-01-01"), second("9999-12-31")
    for unit, (tz, always) in itertools.product(
        UNITS, (*named, *((tz, True) for tz in utc))
    ):
        scale = UNITS[unit]
        usual = (second("2023-01-01") + r.integers(0, 700 * DAY, 40)) * scale
        ends = [(end * scale - 1, True), (end * scale, always)]
        if unit != "ns":  # these numbers end with the year 2262
            ends.append((last * scale, always))
        for (one, good), form in itertools.product(
            ends, ("%b %d, %Y", "%A", "%I:%M %p")
        ):
            before = check.uses
            check.same(np.append(usual, [one, NAT]), form, tz=tz, unit=unit)
            looked = check.uses > before
            if looked != good:
                check.differs((form, tz, unit, one), good, looked)


def keys(check, r, _):
    """What may count as equal: the month, the weekday, the week, and the year of the week."""
    forms = [
        *("%B", "%b %Y", "%Y-%-m %h", "%C%y %B", "%A", "%a %w %u", "%%%b%%", "%U", "%W"),
        *("%j", "%G", "%g", "%V", "%G %B", "%g %b", "%V %b", "%U %b %Y", "%W %A", "%V %u"),
        *("%b %a", "%^a|%-m|%h", "%x", "%b %e", "%B %H", "%A %M", "%a %p"),
    ]  # fmt: skip
    first, last = second("0001-01-01"), second("9999-12-31")
    many = [
        np.arange(second("1800-01-01"), second("2200-01-01"), DAY),
        np.arange(first, second("1800-01-01"), 11 * DAY),
        np.arange(second("2200-01-01"), last, 13 * DAY),
        *(np.array([second(f"{y:04d}-{d}") for y in range(1, 10000, 3)])
          for d in ("01-01", "01-04", "12-28", "12-31")),
    ]  # fmt: skip
    many = np.concatenate(many)
    many = np.append(many + r.integers(0, DAY, len(many)), NAT)
    r.shuffle(many)
    for form in forms:
        check.same(many, form)
    for unit in ("ms", "us", "ns"):
        near = abs(many) < 9 * 10**9 if unit == "ns" else True
        some = many[(many == NAT) | near][:20000]
        # In a time zone the patch leaves the first days and those after 2037 to the old way.
        here = many[
            (many == NAT)
            | near & (many > first + 3 * DAY) & (many < second("2038-01-01"))
        ][:20000]
        some, here = (
            np.where(x == NAT, NAT, x * np.where(x == NAT, 1, UNITS[unit]))
            for x in (some, here)
        )
        for form in forms:
            check.same(some, form, unit=unit)
            check.same(here, form, tz=zoneinfo.ZoneInfo("Asia/Kathmandu"), unit=unit)


def mixtures(check, r, pick):
    """Random formats, languages, units, shapes and texts for missing values."""
    seldom = [*NAMES, *FAST, "%e", "%-d", "%%", "%U", "%"]
    towns = "America/New_York", "Asia/Kolkata", "UTC", "Europe/Paris"
    for k in range(6000):
        if k % 60 == 0:
            locale.setlocale(locale.LC_ALL, pick.choice(ALL))
        usual = NAMES, FAST, [" ", ", ", "|", "-", ":", "T", "x"], [""]
        form = "".join(
            pick.choice(pick.choice(usual) if pick.random() < 0.85 else seldom)
            for _ in range(pick.randrange(1, 9))
        )
        unit = pick.choice([*UNITS])
        when = numbers(r, pick, unit, pick.randrange(80))
        if when.size % 2 == 0 and pick.random() < 0.3:
            when = when.reshape(2, -1)
            when = pick.choice([when, np.asfortranarray(when), when[:, ::2]])
        tz = pick.choice([None, None, zoneinfo.ZoneInfo(pick.choice(towns))])
        na = pick.choice(["NaT", np.nan, ""])
        check.same(when, form, tz=tz, unit=unit, na=na)


def calls(check, r, _):
    """Whole calls of pandas, with each kind of text that it has."""
    pd, when = check.arms.pd, two_years(r)
    for texts, storage in itertools.product(
        (True, False), ("auto", "python", "pyarrow")
    ):
        options = "future.infer_string", texts, "mode.string_storage", storage
        with pd.option_context(*options):
            for unit, tz, name in itertools.product(
                UNITS, (None, "America/New_York"), (HOME, "de_DE.utf8", "ja_JP.eucjp")
            ):
                locale.setlocale(locale.LC_ALL, name)
                held = np.append(when[:60:3], NAT).astype("M8[s]").astype(f"M8[{unit}]")
                index = pd.DatetimeIndex(held, name="when")
                index = index.tz_localize("UTC").tz_convert(tz)
                s = pd.Series(index, name="t")
                back = s[::-1].reset_index(drop=True)
                table = pd.DataFrame({"a": s, "b": back, "x": 1.5})
                by = table.set_index("a")
                for form in (
                    "%b %d, %Y",
                    "%I:%M %p",
                    "%p",
                    "%B %-d",
                    5,
                    None,
                    np.str_("%b"),
                ):
                    what = f"{form!r} {texts} {storage} {unit} {tz} {name}"
                    for kind, call in {
                        "index": partial(index.strftime, form),
                        "column": partial(s.dt.strftime, form),
                        "no rows": partial(s[:0].dt.strftime, form),
                        "to_csv": partial(table.to_csv, date_format=form),
                        "to_csv, index": partial(
                            by.to_csv, date_format=form, na_rep="NA"
                        ),
                    }.items():
                        check.call(f"{kind} {what}", call)
                check.call("to_string", table.to_string)  # fmt: skip


def limits(check, r, _):
    """Equal dates are looked for from 1,000 values on that are a quarter of the rows, and only
    if the format shows a slow field, and only the date or only the hour and the minute."""
    yes = "%b %d, %Y", "%B", "%A", "%I:%M %p", "%j", "%x", "%-d. %b %%", "%p", "%e %h"
    no = (
        *("%Y-%m-%d", "%Y%m%d %H:%M:%S.%f", "", "%%", "%b %H", "%p %S", "%c", "%b %Z"),
        *("%b %f", "%z %a", "%d %p", "%s", "%Q %b", "%b %", "%Ey", "%5b", None, 5),
    )
    cases = [(n, n) for n in (0, 1, 999, 1000, 1001)]
    cases += [(n, 1000) for n in (1001, 3999, 4000, 4001, 10000)]
    cases += [(n, 999) for n in (1000, 1001)]
    cases += [(10000, n) for n in (0, 2499, 2500, 2501)]
    method = vars(check.real)[ADDED]
    for rows, full in cases:
        when = np.full(rows, NAT)
        at = r.permutation(rows)[:full]
        when[at] = second("2023-01-01") + r.integers(0, 10**8, full)
        many = full >= 1000 and 4 * full >= rows
        for shape in ((rows,), (1, rows)):
            array = check.array(when.reshape(shape), None, "s")
            for form in (*yes, *no):
                found = method(array, form)[0] is not None
                check.count += 1
                if found != (many and form in yes):
                    check.differs((rows, full, form), not found, found)


CHECKS = {
    f.__name__: f
    for f in (
        *(languages, switches, sizes, days, directives, zones, keys, mixtures, calls),
        *(ends, questions, tables, limits),
    )
}


def replaced(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f"{text.count(old)} times {old!r}")
    return text.replace(old, new)


def lowered(text):
    """The patch without its limits."""
    text = replaced(text, "i8values.size < 1000", "i8values.size < 1")
    text = replaced(text, "count < 1000 or", "count < 1 or")
    return replaced(text, "count < i8values.size / 4", "False")


BOUNDS = (
    "i8values.min(where=~mask, initial=info.max) < lower\n"
    "            or i8values.max(where=~mask, initial=info.min) > upper"
)
MARGIN = "            lower += 2 * per_day\n            upper -= 2 * per_day\n"
ZONE = "        tz = self.tz\n        if tz is not None"
TABLE = "                upper = min(upper, 24837 * per_day - 1)\n"
OTHERS = "            elif not isinstance(tz, timezone):\n                return None, i8values\n"
FILES = "except PicklingError:  # made by ZoneInfo.from_file\n                    return None, i8values"
# name, checks that find it, old text, new text
DEFECTS = (
    ("the hour counts as the day", "directives", f"{DATE}]", "aAbBCdDeFgGhHjmuUVwWxyY]"),
    ("the second counts as the minute", "directives", "[HIklMpPR]", "[HIklMpPRS]"),
    ("the offset counts as the day", "zones", f"{DATE}]", "aAbBCdDeFgGhjmuUVwWxyYzZ]"),
    ("%c counts as the day", "directives", f"{DATE}]", "aAbBcCdDeFgGhjmuUVwWxyY]"),
    ("the day in UTC", "zones", "local = self._local_timestamps()", "local = i8values"),
    ("missing values have no key", "languages", "        keys[mask] = iNaT\n", ""),
    ("the hour alone as key", "directives", "(per_day // 1440)", "(per_day // 24)"),
    ("no limit of the years", "ends", BOUNDS, "False"),
    ("texts kept between calls", "switches", "        return result if codes is None else result[codes]", "        return result if codes is None else KEPT.setdefault((date_format, len(codes)), result)[codes]"),
    ("None counts as a format", "calls", "self._factorize_for_strftime(date_format)\n", "self._factorize_for_strftime(date_format or '%b')\n"),
    ("days before 1970 rounded up", "days", "keys = local // per_day\n", "keys = (local / per_day).astype('i8')\n"),
    ("the shape of a table lost", "mixtures", "else result[codes]", "else result[codes.ravel()]"),
    ("the week counts as the month", "keys", "[bBChmyY]", "[bBChmyYU]"),
    ("the year of the week counts as the year", "keys", "[bBChmyY]", "[bBChmyYG]"),
    ("the week counts as the weekday", "keys", "[aAuw]", "[aAuwV]"),
    ("the day of the year counts as the month", "keys", "[bBChmyY]", "[bBChmyYj]"),
    ("the month without its year", "keys", '.astype("M8[M]").view("i8")', '.astype("M8[M]").view("i8") % 12'),
    ("the date of the language counts as the month", "languages", "[bBChmyY]", "[bBChmyYx]"),
    ("no margin for the local time", "ends", MARGIN, ""),
)  # fmt: skip
# These change no text, but how often the patch looks for equal dates or asks a time zone.
COSTS = (
    ("accept a field width", "limits", f"[-_0^#]*[{DATE}]", f"[-_0^#]*[0-9]*[{DATE}]"),
    ("a two-hour margin for local times", "ends", MARGIN, MARGIN.replace("2 * per_day", "per_day // 12")),
    ("missing values count for the limit", "limits", "count < 1000 or count < i8values.size / 4", "False"),
    ("a margin without a time zone", "ends", ZONE, f"        lower, upper = lower + 2 * per_day, upper - 2 * per_day\n{ZONE}"),
    ("every time zone asked twice", "questions", OTHERS, ""),
    ("a ZoneInfo from a file asked twice", "questions", FILES, "except PicklingError:\n                    pass"),
    ("a ZoneInfo asked twice after its table", "questions", TABLE, ""),
    ("the end of a table in seconds, whatever the unit", "tables", TABLE, TABLE.replace("per_day", "86400")),
    ("the end of a table in seconds only", "tables", TABLE, TABLE.replace("24837", "24837 * (per_day // 86400)")),
)  # fmt: skip
# These two change no text, so they must not be found. The first accepts %Ey and %Od, which the
# patch leaves alone as a precaution. The second formats the last row of a day, not the first.
HARMLESS = (
    ("%E and %O accepted", "languages directives mixtures", "%(?:%|[-_0^#]*[aAb", "%(?:%|[-_0^#EO]*[aAb"),
    ("the last row of a day", "languages directives mixtures", "first[codes[::-1]] = np.arange(len(codes) - 1, -1, -1)", "first[codes] = np.arange(len(codes))"),
)  # fmt: skip


# pandas' own tests of these calls, in its folder of tests
OWN = (
    *("series/accessors", "indexes/datetimes", "arrays/test_datetimes.py", "tslibs"),
    *("io/formats/test_to_csv.py", "frame/methods/test_to_csv.py"),
)


class Uses:
    """Counts, for pytest, how often tests make the patch look for equal dates."""

    def __init__(self):
        self.count = {"new": 0, "old": 0}

    def pytest_configure(self):
        from pandas.core.arrays.datetimes import DatetimeArray

        inner = getattr(DatetimeArray, ADDED, None)
        if inner is None:
            return
        if not callable(inner):
            raise TypeError(f"DatetimeArray.{ADDED} is not callable")

        def counted(array, form):
            answer = inner(array, form)
            new = "strftime_repeated" in os.environ.get("PYTEST_CURRENT_TEST", "")
            self.count["new" if new else "old"] += answer[0] is not None
            return answer

        setattr(DatetimeArray, ADDED, counted)


def own(arm, change=None):
    """Run pandas' own tests with strftime-tests.patch on one arm, or only the new tests on a change."""
    import pytest

    with tempfile.TemporaryDirectory(dir=BUILD) as folder:
        shutil.copytree(BUILD / arm / "pandas", Path(folder, "pandas"))
        tests = ROOT / "benchmarks/pandas/strftime-tests.patch"
        with tests.open() as patch:
            command = ["patch", "-s", "--fuzz=0", "-p1", "-d", folder]
            subprocess.run(command, stdin=patch, check=True)
        if change:
            path = Path(folder, CHANGED)
            path.write_text(change(path.read_text()))
        sys.path.insert(0, folder)
        os.environ["PYTHONPATH"] = folder  # one of the tests starts another Python
        sys.dont_write_bytecode = True
        uses = Uses()
        options = ["-q", "-p", "no:cacheprovider", "-c", "/dev/null", "-W", "ignore"]
        options += [f"--rootdir={folder}", f"--basetemp={folder}/tmp", "--tb=no"]
        some = ["-k", "strftime_repeated"] if change else []
        paths = [
            f"{folder}/pandas/tests/{name}" for name in (OWN[:1] if change else OWN)
        ]
        with contextlib.redirect_stdout(io.StringIO()) as out:
            code = pytest.main([*options, *some, *paths], plugins=[uses])
    last = out.getvalue().strip().splitlines()[-1]
    return code, last, uses.count


def own_tests():
    """Both arms, and then every planted error against the new tests alone."""

    def work(arm, change, name, wanted):
        code, last, count = own(arm, change)
        good = (code != 0) == wanted
        looked = f"looked for equal dates {count['old']} times in the old tests, {count['new']} in the new"
        print(f"{name}: {last}; {looked}{'' if good else ', WRONG'}", flush=True)
        os._exit(not good)

    todo = [(arm, None, arm, False) for arm in ("stock", "pass")]
    for name, _, old, new in DEFECTS:
        todo.append(("pass", partial(planted, old=old, new=new), name, True))
    good = True
    for args in todo:
        child = multiprocessing.get_context("fork").Process(target=work, args=args)
        child.start()
        child.join()
        good &= child.exitcode == 0
    return good


def planted(text, old, new):
    """The patched file with one change, and a place to keep things between calls."""
    return replaced(text, old, new).replace("\n_DATE", "\nKEPT = {}\n_DATE", 1)


def prepare():
    # One of the options of the check "calls" is deprecated.
    warnings.filterwarnings("ignore", "The 'future.infer_string' option")
    zoneinfo.reset_tzpath(())  # the time zones of the package tzdata
    os.environ["LOCPATH"] = str(LOCALES)
    compile_languages()
    return Arms("stock", BUILD)


def go(check, name, seed):
    locale.setlocale(locale.LC_ALL, HOME)
    CHECKS[name](check, np.random.default_rng(seed), random.Random(seed))
    locale.setlocale(locale.LC_ALL, HOME)


def judge(arms, defect, wanted):
    """In a process of its own, because the checks change the language and the class."""
    name, checks, old, new = defect

    change = partial(planted, old=old, new=new)

    def work():
        check = Check(
            arms, stop=True, **{"limits" if checks == "limits" else "change": change}
        )
        found = False
        for which in checks.split():
            try:
                go(check, which, 7)
            except Found:
                found = True
                break
        word = "found" if found else "not found"
        good = found == wanted
        print(f"{name}: {word}{'' if good else ', WRONG'}", flush=True)
        os._exit(not good)

    child = multiprocessing.get_context("fork").Process(target=work)
    child.start()
    child.join()
    return child.exitcode == 0


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--defects", action="store_true")
    p.add_argument("--share", default="0/1", help="1/4: defects 1, 5, 9 and so on")
    p.add_argument("--own", action="store_true", help="pandas' own tests")
    p.add_argument("--seed", type=int, default=17)
    p.add_argument("--only", choices=CHECKS, action="append")
    a = p.parse_args()
    if a.own:  # before pandas is imported
        os.environ["LOCPATH"] = str(LOCALES)
        compile_languages()
        sys.exit(not own_tests())
    arms = prepare()
    if a.defects:
        first, step = map(int, a.share.split("/"))
        todo = [(d, True) for d in (*DEFECTS, *COSTS)] + [(d, False) for d in HARMLESS]
        good = [judge(arms, d, wanted) for d, wanted in todo[first::step]]
        sys.exit(not all(good))
    bad = 0
    check = Check(arms)
    for name in a.only or CHECKS:
        count, uses, used = check.count, check.uses, check.used
        go(check, name, a.seed)
        print(
            f"{name}: {check.count - count:,} compared, equal dates looked for in "
            f"{check.uses - uses:,} calls with {check.used - used:,} values, {check.bad - bad} differ",
            flush=True,
        )
        bad = check.bad
        if name != "limits" and check.uses == uses:  # "limits" calls the method itself
            sys.exit(f"{name} never reached the new code")
    sys.exit(bad > 0)


if __name__ == "__main__":
    main()
