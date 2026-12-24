"""The comparisons of pandas-dates-plan.md and their parts. Needs no pandas, so the reader can use it."""

SEEDS = (11, 29, 47)
# A name for each format: exports of open data, Europe, a date, a bank's date, a date in
# words, digits only, a web server's log, and C's ctime.
FORMATS = {
    "ampm": "%m/%d/%Y %I:%M:%S %p",
    "europe": "%d/%m/%Y %H:%M:%S",
    "date": "%m/%d/%Y",
    "bank": "%d-%b-%Y",
    "words": "%B %d, %Y",
    "digits": "%Y%m%d%H%M%S",
    "log": "%d/%b/%Y:%H:%M:%S %z",
    "ctime": "%a %b %d %H:%M:%S %Y",
    "iso": "%Y-%m-%d %H:%M:%S",
    "zone": "%d/%m/%Y %H:%M %Z",
    "year_day": "%Y %j",
}
LARGE = 20000
SOME = 4000
# What else a column can look like. All of these stay on the new path for most strings.
SHAPES = ("object", "missing", "unknown", "unpadded")
# Columns in which the new path meets misses: none but words in the first 64 strings, where
# it is turned off, or in the first 63, where it is not; in every second string; in 99% of
# them; and a column without any string.
MISSES = ("words64", "words63", "alternate", "rare", "none")
# Columns that are expected to lose: one string in 64 fits, so the new path is never turned
# off and gains almost nothing. The others are words, which become missing values, or have
# tabs for spaces, which the regular expression reads. They have a floor of their own.
EXPECTED = ("sparse", "sparse_tabs")
# Strings, or whole columns, that only the regular expression can read or refuse. Nothing
# can be gained here, and trying the new path first costs time.
REFUSED = (
    ("ampm", "longer"),
    ("ampm", "other"),
    ("ampm", "text"),
    ("ampm", "around"),
    ("europe", "tabs"),
    ("log", "seconds"),
    ("zone", "plain"),
    ("year_day", "plain"),
    ("iso", "plain"),
)
BASELINES = ("again", "stock")


def cells():
    """(format, shape, rows)."""
    for form in list(FORMATS)[:8]:
        yield form, "plain", LARGE
        for rows in (1, 10, 100, 1000) if form == "ampm" else (100,):
            yield form, "plain", rows
    for shape in SHAPES:
        yield "ampm", shape, LARGE
    yield "europe", "guessed", LARGE  # pandas does not guess the first format
    yield "date", "repeated", LARGE  # 365 different strings: pandas parses each once
    yield "date", "half", SOME  # day first, so half of the column fails
    for shape in (*MISSES, *EXPECTED):
        yield "ampm", shape, SOME
    for form, shape in REFUSED:
        for rows in (1, 100, SOME):
            yield form, shape, rows


def title(cell):
    form, shape, rows = cell
    return f"{form}-{shape}-{rows}"


def baseline(name, arm):
    """again has two places, and an arm is compared with the one of its own place.
    record.py ends the name of a table at the last hyphen, so the arm's name has none."""
    return name + "_alt" * (name == "again" and arm.endswith("-alt"))


def modules(arm):
    """The files that a comparison with this arm loads: the wheel's, its source built here
    at the arm's place, and the changed source beside it."""
    place = "-alt" * arm.endswith("-alt")
    return ["strptime-stock", f"strptime-again{place}", f"strptime-{arm}"]


def seconds(cell):
    """About how long a cell takes with all seeds, from the screens. It only sets the parts."""
    form, shape, rows = cell
    ns = {"zone": 2900, "log": 1500, "iso": 80}.get(form, 900)
    ns = {"repeated": 60, "none": 20}.get(shape, ns)
    once = 35e3 + rows * ns  # nanoseconds of the slower arm
    slow = (form, shape) in REFUSED or shape in ("words64", "rare", *EXPECTED)
    fast = 35e3 + rows * (ns if slow else 50)
    return 0.1 + 3 * 33 * 1e-9 * (once + fast) * max(1, 8e5 / fast)


def blocks(some):
    """The cells in order, cut into blocks of at most 28 seconds."""
    found, used = [[]], 0.0
    for cell in some:
        if found[-1] and used + seconds(cell) > 28:
            found.append([])
            used = 0.0
        found[-1].append(cell)
        used += seconds(cell)
    return found


def plan(part=None):
    """(arm, baseline, cells) for one part, or for all."""
    every = list(cells())
    whole = [(arm, base, every) for arm in ("pass", "pass-alt") for base in BASELINES]
    if part is None:
        return whole
    return [[(arm, base, b)] for arm, base, some in whole for b in blocks(some)][part]


PARTS = sum(len(blocks(some)) for _, _, some in plan())
