"""Read the GPU sessions of the cuDF sort study and print its tables.

usage: python3 -B benchmarks/cudf_sorts_evidence.py [--show] [--verify docs/cudf-sorts.md]
       python3 -B benchmarks/cudf_sorts_evidence.py --save NAME PROGRAMS RESULT

An archive holds the program as it was sent, the launcher, the pinned packages, the
expected words from NumPy, the log of the runtime and the samples. The reader checks
- that the log names the SHA-256 of the samples, and the samples that of the program,
- the release of cuDF, against the pinned packages, and the card,
- that every planned case, size and arm is there with all its samples,
- the hash of the inputs and the output words of every arm,
- the median of every arm against the log, so that two arms cannot change places,
- that every planted defect was caught,
- that the kernels for the keys are the same text in every program.
The third session ran the limits of the patch. Its program is benchmarks/cudf_sorts/
batch.py but for comments and layout: both must have the same syntax tree. The reader
takes the plan from it: which cells there are and which code must have run in each. Then it computes the ratios. It cannot show that
a time is genuine.

A rule fixed before the third session allowed no cell under `LOSS`. One was under it, for
quantiles, so `median` and `quantile` are no part of the claim. `BLOCKED` names the cell,
and the reader fails if another one is under the rule or if this one is not.

The second session was refused by the reader it was sent with, for one planted change
that is no defect by cuDF's source. The archive has that output, and `REFUSAL` here is
the only reason that it may hold.
"""

import argparse
import ast
import getpass
import gzip
import hashlib
import io
import json
import re
import statistics
import tarfile
from collections import namedtuple
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
EVIDENCE = HERE / "evidence"
PROGRAM = HERE / "cudf_sorts" / "batch.py"
DEVICE = {"t4": "Tesla T4", "l4": "NVIDIA L4"}
RELEASE = "26.12.0"
MIN_ROUNDS = 7
LOSS = 0.95  # rule 1 of the third session: no cell under it with the limits on
REFUSAL = "small columns, quantile: planted defect 'onerow' MISSED"
MEMBERS = {
    "batch.py",
    "check.txt",
    "expect.json",
    "go.sh",
    "job.json",
    "maths.txt",
    "requirements.txt",
    "result.json.gz",
    "run.txt",
}

# Arms by session. S: the release. U and T: what a user can write. The rest: a patch.
FIRST = {
    "SKU": ["sort-f32", "sort-f64"],
    "SK": ["argsort-f32", "argsort-f64", "sort-f32-desc", "argsort-f32-desc"]
    + ["sort-f64-desc", "argsort-f64-desc", "sort-n32"]
    + ["k-order-f32", "k-order-f64", "k-order-n32"],
    "S": ["sort-i32", "sort-i64", "group-1000", "group-n/10"],
    "SKHTVQ": ["median-r32", "median-r64", "median-z32", "median-z64"]
    + ["median-n32", "median-c32", "median-s32"],
    "SKHV": ["quantile-r32", "quantile-r64", "quantile-n32"],
    "SKH": ["describe-r32", "describe-r64"]
    + ["k-median-r32", "k-median-r64", "k-median-c32"],
    "SPCU": ["sort2-i32", "sort2-f32"],
    "SPC": ["k-order2-i32", "k-order2-f32", "k-group-1000", "k-group-n/10"],
}
SECOND = {
    "SK": ["sort-f64", "argsort-f64", "sort-f32", "argsort-f32", "sort-n32"]
    + ["k-order-f64", "k-order-n32"],
    "SKBT": ["median-r64"],
    "SKB": ["median-r32", "median-z64", "median-n32", "median-c64", "median-s64"]
    + ["quantile-r64", "describe-r64", "k-q01-r64", "k-q25-r64", "k-median-r64"],
    "SB": ["median-i64"],
    "SP": ["sort2-i32", "sort2-f32", "sort2-few", "sort2-done", "sort2-wide"]
    + ["sort2-i64", "sort2-i64-done", "sort2-i32f64", "sort3-i32"]
    + ["k-order2-i32", "k-order2-i64", "k-order2-done", "k-order3-i32"],
}
BAD_FLOATS = frozenset({"raw", "zeros", "ties"})
PLANTED = {
    "first": {
        **dict.fromkeys(("sort-f32", "sort-f64"), BAD_FLOATS),
        **dict.fromkeys(("median-r32", "median-r64"), frozenset({"rank"})),
        **dict.fromkeys(("median-z32", "median-z64"), frozenset({"first"})),
        "sort-f32-desc": {"ties"},
        "sort2-i32": {"swap"},
        "k-group-1000": {"swap"},
        "sort-n32": {"side"},
    },
    "second": {
        **dict.fromkeys(("sort-f32", "sort-f64"), BAD_FLOATS),
        **dict.fromkeys(("median-r64", "quantile-r64"), frozenset({"rank"})),
        **dict.fromkeys(("sort2-i32", "sort2-i64"), frozenset({"swap"})),
        "median-z64": {"plain"},
        "sort3-i32": {"last"},
        "sort-n32": {"side"},
    },
}
# Small columns against the release itself: checks, wrong arms that must be caught.
FITS = {
    "second": {
        "quantile": (1500, {"nearest", "plain", "reverse"}),
        "order": (210, {"last", "swap", "side"}),
        "top_k": (40, {"short"}),
    }
}
# Cells of the third session under LOSS: (case, rows, slow arm, fast arm).
BLOCKED = {("quantile-y64", 1 << 22, "K", "D")}
SAME = {"onerow"}  # a planted change that must give the same words

Session = namedtuple("Session", "kind card source sizes")
SESSIONS = {
    "cudf-sorts-first-t4": Session(
        "first",
        "t4",
        "15fb5ca087ee72d45d86047b0bbf814cca0316c9be67a2ddf50231c680f79fd2",
        (17, 20, 22, 24),
    ),
    "cudf-sorts-second-t4": Session(
        "second",
        "t4",
        "72d734e21745b31a1bc1925476ce2844b979bda7690b7b4a05bc54bfa51d0c14",
        (14, 17, 20, 22, 24),
    ),
    "cudf-sorts-limits-t4": Session(
        "limits",
        "t4",
        "e7462d7041a5f5bac81056018c0661ac4058af53497089325e376ebea3d14225",
        (),
    ),
}


class Refused(Exception):
    pass


def require(good, why):
    if not good:
        raise Refused(why)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def unpack(data):
    with tarfile.open(fileobj=io.BytesIO(gzip.decompress(data))) as t:
        files = t.getmembers()
        require(all(m.isfile() for m in files), "not only files in an archive")
        names = [m.name for m in files]
        require(len(set(names)) == len(names), "a name twice in an archive")
        out = {m.name: t.extractfile(m) for m in files}
        return {name: f.read() for name, f in out.items() if f}


def private(name, data, words=("/home/", "/Users/", "/nix/")):
    text = gzip.decompress(data) if name.endswith(".gz") else data
    for word in words:
        # a name only as a whole word, a path anywhere
        found = re.search(
            rf"(?<![A-Za-z0-9]){re.escape(word)}(?![A-Za-z0-9])"
            if word.isalnum()
            else re.escape(word),
            text.decode(),
        )
        require(not found, f"{name} holds {word}")


def rows_of(name):
    """2^17 or 2^17-1 as a number."""
    power, _, less = name.removeprefix("2^").partition("-")
    return (1 << int(power)) - (less == "1")


def called(n):
    k = n.bit_length()
    return f"2^{k - 1}" if n == 1 << (k - 1) else f"2^{k}-1"


# ---------------------------------------------------------------- the plans


class Plan:
    """Which cells a session must have, and what must be noted in each."""

    def __init__(self, kind, sizes, program):
        self.kind = kind
        self.code: dict[str, Any] = {}
        self.arms, self.routes, self.shifts, self.spare = {}, {}, {}, set()
        if kind != "limits":
            for arms, cases in {"first": FIRST, "second": SECOND}[kind].items():
                for case in cases:
                    self.arms |= {(case, 1 << k): arms for k in sizes}
            self.planted, self.fits = PLANTED[kind], FITS.get(kind, {})
            self.loose = {"T", "V", "Q"} if kind == "first" else {"T"}
            self.first = 1 << 17
            return
        # The part of the program between two of its headings is the plan, without NumPy.
        text = program.decode()
        start, end = (
            text.index("MIN_ROUNDS,"),
            text.index(
                "# ---------------------------------------------------------------- inputs"
            ),
        )
        code: dict[str, Any] = {"namedtuple": namedtuple}
        exec(compile(text[start:end], str(PROGRAM), "exec"), code)  # noqa: S102, our own file or one with a pinned hash
        self.code = code
        for case, c in code["CASES"].items():
            for n in code["cells"](case):
                self.arms[case, n] = code["arms"](case, n)
                self.routes |= {
                    (case, n, a): code["route"](case, a, n) for a in self.arms[case, n]
                }
                limit = code["LIMITS"][c.limit]
                if not c.flat and n in (limit - 1, limit):
                    self.shifts[case, n] = "early" if n < limit else "late"
        self.planted = {case: set(d) for case, d in code["PLANTED"].items()}
        self.fits = {
            "quantile": (1620, {"skipped", "nearest", "plain", "reverse"}),
            "order": (252, {"last", "swap", "side"}),
            "top_k": (40, {"short"}),
        }
        self.loose, self.first, self.spare = (
            code["LOOSE"],
            code["SIZES"][0],
            {code["SPARE"]},
        )


def key_kernels(program):
    """The text of the kernels that make the sort keys, without the others."""
    text = program.decode()
    out = []
    for start, end in (
        ("__device__ K key(K b) {", "\n}\n"),
        ("__device__ bool valid(", "\n"),
        (") void keys(", "\n}\n"),
        (") void ikeys(", "\n}\n"),
        (") void pack(", "\n}\n"),
    ):
        start = start.replace(") void", "__global__ void")
        require(text.count(start) == 1, f"{start} is not in the program once")
        at = text.index(start)
        out.append(text[at : text.index(end, at)])
    return out


# ---------------------------------------------------------------- the checks


def parse_log(text):
    """What the runtime printed: files, and for each cell its rounds and medians."""
    files = dict(re.findall(r"^file (\S+) (\w{64}) \d+$", text, re.MULTILINE))
    cells = {}
    row = r"^(\S+) (2\^\d+(?:-1)?): (\d+) rounds, ms (.*), words right: (\w+) +-?\d+ s left$"
    for case, size, rounds, times, right in re.findall(row, text, re.MULTILINE):
        at = case, rows_of(size)
        require(at not in cells, f"{at} twice in the log")
        words = times.split()
        cells[at] = int(rounds), dict(zip(words[::2], words[1::2], strict=True)), right
    return files, cells


def numbers(pin):
    """Few words are kept as they are. Here with both zeros as one."""
    out = []
    for part in pin.split(" "):
        kind, _, words = part.partition(":")
        sign = {"float32": 1 << 31, "float64": 1 << 63}.get(kind)
        out.append(
            (
                kind,
                tuple(
                    0 if int(w, 16) == sign else int(w, 16) for w in words.split(",")
                ),
            )
        )
    return out


def same_words(pin, want, loose):
    return pin in want or (
        loose and ":" in pin and any(numbers(pin) == numbers(w) for w in want)
    )


def opened(what, files):
    """Everything in an archive that does not depend on the samples, checked."""
    require(set(files) == MEMBERS, "other files in the archive")
    for name, data in files.items():
        private(name, data)
    shas, log = parse_log(files["run.txt"].decode())
    require(
        shas == {"result.json.gz": digest(files["result.json.gz"])},
        "result.json.gz is not the file of the log",
    )
    require(
        digest(files["batch.py"]) == what.source,
        "batch.py is not the program of this session",
    )
    pins = files["requirements.txt"].decode()
    for package in ("cudf-cu12", "pylibcudf-cu12", "rmm-cu12"):
        require(
            re.search(rf"^{package}=={re.escape(RELEASE)}\s", pins, re.MULTILINE),
            f"{package} is not pinned to {RELEASE}",
        )
    refused = files["check.txt"].decode().splitlines()
    if what.kind == "second":
        require(refused[:2] == ["REFUSED", REFUSAL], "refused for another reason")
        require(
            refused[2] == "" or refused[2].startswith("device:"),
            "refused for one more reason",
        )
    else:
        accepted = [line for line in refused if line.startswith("ACCEPTED")]
        require(
            "REFUSED" not in refused and len(accepted) == 1,
            "its own reader did not accept it",
        )
    return {
        "what": what,
        "log": log,
        "plan": Plan(what.kind, what.sizes, files["batch.py"]),
        "expect": json.loads(files["expect.json"]),
        "keys": key_kernels(files["batch.py"]),
        "result": json.loads(gzip.decompress(files["result.json.gz"])),
    }


def judge(session, result):
    """Check the samples. Returns those of each arm: {(case, rows, arm): ns}."""
    what, plan, log, expect = (session[k] for k in ("what", "plan", "log", "expect"))
    run = result["run"]
    require(run and run.get("complete") is True, "the run did not finish")
    meta = {
        "source": what.source,
        "device": DEVICE[what.card],
        "cudf": RELEASE,
        "pylibcudf": RELEASE,
        "rmm": RELEASE,
        "fake": False,
    }
    if what.kind == "limits":
        meta |= {"limits": plan.code["LIMITS"], "scale": 0}
        require(
            result["note"]["job"]["card"] == what.card.upper(), "asked for another card"
        )
    for key, value in meta.items():
        require(run["meta"].get(key) == value, f"{key} is {run['meta'].get(key)!r}")
    old = what.kind != "limits"
    size = lambda n: str(n.bit_length() - 1) if old else str(n)
    cells = {}
    for c in run["cases"]:
        at = c["case"], 1 << c["log2n"] if old else c["n"]
        require(at not in cells, f"{at} twice")
        cells[at] = c
    require(set(cells) == set(plan.arms), "other cells than planned")
    samples, skipped = {}, set()
    for (case, n), arms in plan.arms.items():
        at, c = f"{case} {called(n)}", cells[case, n]
        if "skipped" in c:
            require(
                n in plan.spare and not c["arms"] and (case, n) not in log,
                f"{at}: skipped",
            )
            skipped.add((case, n))
            continue
        for name, sha in c["inputs"].items():
            require(expect["inputs"][f"{name}/{size(n)}"] == sha, f"{at}: other inputs")
        require(c["inputs"], f"{at}: no inputs")
        want = expect["cases"][f"{case}/{size(n)}"]
        rounds, medians, right = log[case, n]
        users = set(arms) & set("UVT") if not old else set()
        ran = [
            a
            for a in arms
            if "failed" not in c["arms"].get(a, {"failed": ""}) or a not in users
        ]
        require(
            set(c["arms"]) == set(arms) and right == "".join(ran), f"{at}: other arms"
        )
        require(list(medians) == list(ran), f"{at}: other arms in the log")
        require(rounds == c["rounds"] >= MIN_ROUNDS, f"{at}: rounds")
        for arm in ran:
            a = c["arms"][arm]
            require("failed" not in a, f"{at} {arm}: did not run")
            require(
                same_words(a["pin"], want, arm in plan.loose),
                f"{at} {arm}: other words",
            )
            require(
                a.get("route", "") == plan.routes.get((case, n, arm), ""),
                f"{at} {arm}: another route",
            )
            ns = a.get("ns", [])
            require(len(ns) == rounds and min(ns) > 0, f"{at} {arm}: samples")
            middle = f"{statistics.median(ns) / 1e6:.3f}"
            require(
                middle == medians[arm],
                f"{at} {arm}: median {middle}, in the log {medians[arm]}",
            )
            samples[case, n, arm] = ns
        shift = plan.shifts.get((case, n))
        require(
            c.get("shifted") == ({shift: "caught"} if shift else None),
            f"{at}: a limit off by one row",
        )
        planted = plan.planted.get(case, set()) if n == plan.first else set()
        require(
            c.get("planted", {}) == dict.fromkeys(planted, "caught"),
            f"{at}: planted defects",
        )
    require(set(log) == set(cells) - skipped, "other cells in the log")
    fits = run.get("fits") or {}
    require(set(fits) == set(plan.fits), "small columns")
    for name, (checks, defects) in plan.fits.items():
        found = dict(fits[name]["planted"])
        for change in SAME & set(found):
            require(found.pop(change) == "MISSED", f"{name}: {change} gave other words")
        require(found == dict.fromkeys(defects, "caught"), f"{name}: planted defects")
        require(
            fits[name]["checks"] == checks and fits[name]["different"] == [],
            f"{name}: small columns",
        )
    return samples


def verify(what, files):
    session = opened(what, files)
    return judge(session, session["result"])


def same_kernels(opened_):
    """The keys were made by the same kernels in every session, and those are in the tree."""
    texts = [s["keys"] for s in opened_.values()]
    require(all(t == texts[0] for t in texts), "other kernels for the keys")
    require(
        key_kernels(PROGRAM.read_bytes()) == texts[0],
        "other kernels in benchmarks/cudf_sorts",
    )


def same_program(sent, tree):
    """No statement, name or text differs. Comments and the layout may."""
    same = ast.dump(ast.parse(sent)) == ast.dump(ast.parse(tree))
    require(same, "the timed program is not the one in benchmarks/cudf_sorts")


def load(name):
    return unpack((EVIDENCE / f"{name}.tar.gz").read_bytes())


def sessions():
    found = {name: opened(what, load(name)) for name, what in SESSIONS.items()}
    same_kernels(found)
    if "limits" in KINDS:
        sent = load(KINDS["limits"])["batch.py"]
        same_program(sent, PROGRAM.read_bytes())
    return {name: judge(s, s["result"]) for name, s in found.items()}


# ---------------------------------------------------------------- tables


def ms(ns):
    return statistics.median(ns) / 1e6


def show_ms(ns):
    t = ms(ns)
    return f"{t:.2f}" if t < 10 else f"{t:.1f}"


def factor(r):
    return "" if r is None else f"{r:.2f}" if r < 10 else f"{r:.1f}"


def ratio(samples, case, n, slow, fast):
    """Ratio of the medians, or None if an arm was not there."""
    a, b = samples.get((case, n, slow)), samples.get((case, n, fast))
    return None if a is None or b is None else ms(a) / ms(b)


def table(head, rows):
    return "\n".join(
        "| " + " | ".join(r) + " |" for r in (head, ["---"] * len(head), *rows)
    )


NAMES = {
    "sort-f64": "`sort_values`, f64",
    "argsort-f64": "`argsort`, f64",
    "sort-f32": "`sort_values`, f32",
    "argsort-f32": "`argsort`, f32",
    "sort-n32": "`sort_values`, f32 with 10% nulls",
    "sort-n64": "`sort_values`, f64 with 10% nulls",
    "sort2-i32": "two i32 keys",
    "sort2-f32": "two f32 keys",
    "sort2-few": "two i32 keys, 8 and 5 values",
    "sort2-done": "two i32 keys, sorted already",
    "sort2-wide": "two i32 keys, 8 more columns",
    "sort2-i64": "two i64 keys",
    "sort2-i64-done": "two i64 keys, sorted already",
    "sort2-i32f64": "an i32 and an f64 key",
    "sort3-i32": "three i32 keys",
    "median-r64": "`median`, f64",
    "median-r32": "`median`, f32",
    "median-n32": "`median`, f32 with 10% nulls",
    "median-z64": "`median` is a zero, f64",
    "median-t64": "`median` between two neighbours, f64",
    "median-i64": "`median`, i64",
    "median-a64": "`median`, i64 with 1024 values",
    "quantile-r64": "three quartiles, f64",
    "quantile-y64": "three quartiles, all zeros, f64",
    "describe-r64": "`describe`, f64",
}
SORTS = {case: name for case, name in NAMES.items() if "sort" in case}  # the claim
QUANTILES = {
    case: name for case, name in NAMES.items() if case not in SORTS
}  # out by the rule
PATCH = {
    "first": "KP",
    "second": "BKP",
    "limits": "D",
}  # the arm with the most of the patch
BIG = [1 << k for k in (17, 20, 22, 24)]
KINDS = {what.kind: name for name, what in SESSIONS.items()}


def patched(kind, samples, case, n):
    """The release over the patch."""
    if kind == "first" and case in QUANTILES:
        return None  # its arm for quantiles was another one and is dropped
    arm = next((a for a in PATCH[kind] if (case, n, a) in samples), None)
    return ratio(samples, case, n, "S", arm) if arm else None


def ratio_table(found):
    head = ["case"]
    for n in BIG:
        head += [f"{called(n)}, first", "second"] + ["third"] * ("limits" in KINDS)
    rows = []
    for case, name in SORTS.items():
        row = [
            factor(patched(k, found[s], case, n)) for n in BIG for k, s in KINDS.items()
        ]
        if any(row):
            rows.append([name, *row])
    return table(head, rows)


USERS = [
    ("sort-f64", "U", "an integer key made with CuPy, `argsort`, `take`"),
    ("sort2-i32", "U", "`sort_values` by the second key, then by the first"),
    ("sort2-i32", "V", "both keys in one int64 made with CuPy, `argsort`, `take`"),
]
MEDIAN_USERS = [
    ("median-r64", "T", "`top_k` and two minima, may lose the sign of a zero"),
]
ORDINAL = {"first": "first", "second": "second", "limits": "third"}


def user_table(found, users=USERS):
    """What a user can write today, at 2^22 rows."""
    n, rows = 1 << 22, []
    for case, user, form in users:
        for kind, s in KINDS.items():
            samples = found[s]
            if (
                patched(kind, samples, case, n) is None
                or (case, n, user) not in samples
            ):
                continue
            arm = next(a for a in PATCH[kind] if (case, n, a) in samples)
            times = [show_ms(samples[case, n, a]) for a in ("S", user, arm)]
            gains = [factor(ratio(samples, case, n, a, arm)) for a in ("S", user)]
            rows.append([NAMES[case], form, ORDINAL[kind], *times, *gains])
    head = ["call", "a user writes", "session", "release, ms", "user, ms", "patch, ms"]
    return table([*head, "release over patch", "user over patch"], rows)


def middle_half(ns):
    low, _, high = statistics.quantiles(ns, n=4)
    return f"{low / 1e6:.2f} to {high / 1e6:.2f}"


def times_table(found):
    samples, rows = found[KINDS["limits"]], []
    for case, name in SORTS.items():
        for n in (1 << 20, 1 << 22):
            if (case, n, "D") in samples:
                a, b = samples[case, n, "S"], samples[case, n, "D"]
                rows.append(
                    [
                        name,
                        called(n),
                        show_ms(a),
                        middle_half(a),
                        show_ms(b),
                        middle_half(b),
                        factor(ms(a) / ms(b)),
                    ]
                )
    head = ["call", "rows", "release, ms", "middle half", "patch, ms", "middle half"]
    return table([*head, "ratio"], rows)


def limits_table(found):
    """Each limit from both sides: the release over the patch."""
    code = Plan("limits", (), PROGRAM.read_bytes()).code
    samples, rows = found[KINDS["limits"]], []
    for case, name in SORTS.items():
        limit = code["LIMITS"][code["CASES"][case].limit]
        pair = [ratio(samples, case, n, "S", "D") for n in (limit - 1, limit)]
        rows.append([name, called(limit), *map(factor, pair)])
    return table(["call", "limit", "one row less", "at the limit"], rows)


def quantile_table(found):
    """What the selection adds to the patch of the sorts, which rule 1 is about. The sorts
    do not touch a column of i64, so there the release stands for them."""
    second, third = (found[KINDS[k]] for k in ("second", "limits"))
    rows = []
    for case, name in QUANTILES.items():
        base = "K" if (case, 1 << 22, "K") in third else "S"
        row = [
            ratio(at, case, n, base, arm)
            for n in (1 << 22, 1 << 24)
            for at, arm in ((second, "B"), (third, "D"))
        ]
        times = [show_ms(third[case, 1 << 22, arm]) for arm in ("S", base, "D")]
        rows.append([name, *map(factor, row), *times])
    head = [
        "patched sorts over the selection",
        "2^22, second",
        "third",
        "2^24, second",
        "third",
    ]
    return table(
        [*head, "release, ms, 2^22, third", "patched sorts, ms", "selection, ms"], rows
    )


def kept(found):
    """All ratios of rule 1, smallest first: (ratio, case, rows, slow arm, fast arm)."""
    samples = found[KINDS["limits"]]
    cells = {at[:2] for at in samples}
    got = [
        (ratio(samples, case, n, a, b), case, n, a, b)
        for case, n in cells
        for a, b in ("SD", "KD", "SK")
    ]
    return sorted(g for g in got if g[0] is not None)


def small_table(found):
    samples = found[KINDS["second"]]
    rows = []
    for case, name in SORTS.items():
        r = patched("second", samples, case, 1 << 14)
        if r is not None:
            rows.append(
                [name, factor(r), factor(patched("second", samples, case, 1 << 17))]
            )
    return table(["second session, no limits", "2^14", "2^17"], rows)


def losses(found):
    """Cells of the sessions without limits where the patch was under LOSS."""
    return {
        (kind, case, n, arm)
        for kind in ("first", "second")
        for case, n, arm in found[KINDS[kind]]
        if arm in "KPB" and ratio(found[KINDS[kind]], case, n, "S", arm) < LOSS
    }


def tables(found):
    out = {
        "user": user_table(found),
        "ratios": ratio_table(found),
        "small": small_table(found),
    }
    if "limits" in KINDS:
        out |= {"times": times_table(found), "limits": limits_table(found)}
        out |= {
            "quantiles": quantile_table(found),
            "median user": user_table(found, MEDIAN_USERS),
        }
    return out


def check_document(text, found):
    """Every table is in the document as computed, and prose has no other factor."""
    known = set()
    for name, t in tables(found).items():
        require(text.count(t) == 1, f"the table {name} is not the computed one")
        text = text.replace(t, "")
        known |= set(re.findall(r"\d+\.\d+", t))
    for number in re.findall(r"(\d+(?:\.\d+)?) times", text):
        require(number in known, f"{number} times is in no table")


def save(name, programs, result):
    """PROGRAMS holds the launcher and the pinned files, RESULT what came back and the program as sent."""
    files = {}
    for member in sorted(MEMBERS):
        path = Path(result) / member
        path = path if path.is_file() else Path(programs) / member
        files[member] = path.read_bytes()
        private(member, files[member], (getpass.getuser(), "/home/", "/nix/"))
    verify(SESSIONS[name], files)
    raw = io.BytesIO()
    with tarfile.open(fileobj=raw, mode="w", format=tarfile.USTAR_FORMAT) as t:
        for member, data in files.items():
            info = tarfile.TarInfo(member)  # no owner, no date
            info.size = len(data)
            t.addfile(info, io.BytesIO(data))
    out = EVIDENCE / f"{name}.tar.gz"
    require(not out.exists(), f"{out.name} exists")
    out.write_bytes(gzip.compress(raw.getvalue(), mtime=0))
    print(out.name, out.stat().st_size, "bytes")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--show", action="store_true", help="print the tables")
    parser.add_argument("--verify", type=Path, help="check the tables of this document")
    parser.add_argument("--save", nargs=3, metavar=("NAME", "PROGRAMS", "RESULT"))
    args = parser.parse_args()
    if args.save:
        save(*args.save)
        return
    found = sessions()
    for name, samples in found.items():
        n = sum(map(len, samples.values()))
        print(
            f"{name}: {DEVICE[SESSIONS[name].card]}, cuDF {RELEASE}, {len(samples)} arms, {n:,} samples"
        )
    if args.show:
        for name, t in tables(found).items():
            print(f"\n{name}\n\n{t}")
        print("\nunder", LOSS, "without limits:", *sorted(losses(found)), sep="\n")
    if "limits" in KINDS:
        got = kept(found)
        under = {g[1:] for g in got if g[0] < LOSS}
        require(under == BLOCKED, f"under {LOSS} with the limits on: {sorted(under)}")
        print(
            f"with the limits on: {len(got)} ratios, {len(under)} under {LOSS}, the smallest",
            factor(got[0][0]),
        )
    if args.verify:
        check_document(args.verify.read_text(), found)
        print(f"{len(tables(found))} tables of {args.verify} are the computed ones")


if __name__ == "__main__":
    main()
