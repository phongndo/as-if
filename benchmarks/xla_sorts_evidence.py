"""Read the GPU sessions of the XLA sort study and print its tables.

usage: python3 -B benchmarks/xla_sorts_evidence.py [--show] [--verify docs/xla-sorts.md]
       python3 -B benchmarks/xla_sorts_evidence.py --save NAME PROGRAMS PLAN RESULT

An archive holds the programs as they ran, the expected words from NumPy, the log
of the runtime, the samples and the compiled HLO of every arm. The reader checks
- that the log names the SHA-256 of the samples and of the HLO,
- that the samples name the program, the plan and the release in the archive,
- the hash of the inputs and of the output words of every arm,
- the path of every arm (radix sorts, other sorts), counted again in its HLO,
- the path, the verdict and the median of every arm against the log, so that two
  arms cannot change places,
- that every planned case and arm is there with all its samples.
Then it computes the ratios. It cannot show that a time is genuine.

A second record holds the checks of the changed passes on the CPU, made by
xla_sorts/check.py. It names the SHA-256 of the patches and of the scripts.
"""

import argparse
import functools
import getpass
import gzip
import hashlib
import io
import json
import re
import statistics
import tarfile
from pathlib import Path

EVIDENCE = Path(__file__).resolve().parent / "evidence"
DEVICE = {"t4": "Tesla T4", "l4": "NVIDIA L4"}
FLAGS = {"sorts": "", "rows": "--xla_gpu_deterministic_ops=true"}
ROUNDS = 5  # at the least, with two samples of each arm

# Session 1, `release`: stock JAX 0.12.2 against the other form written in JAX.
# The value is the known order that an arm must give. None: the words are free.
RELEASE = {
    "lex2-small": dict.fromkeys(("S0", "S1", "S3", "P32", "P64"), "sorted"),
    "lex2-full": dict.fromkeys(("S0", "S1", "S3", "P64"), "sorted"),
    "lex2-float": dict.fromkeys(("S0", "S1", "S3", "P64"), "sorted"),
    "lex3-small": dict.fromkeys(("S0", "S1", "S3", "P32"), "sorted"),
    "grad": dict.fromkeys(("G0", "G1", "G2"), "sorted"),
    "bcoo": dict.fromkeys(("B0", "B1", "B2"), "sorted"),
    "axis0": dict.fromkeys(("A0", "A1"), "sorted"),
    "floor": {"D3": None, "D2f": "tree"},
    "rows": {"D0": None, "D1": "tree", "D2": "tree", "D1m": "tree"},
}
RELEASE_SIZES = (17, 20, 22, 24)
UNTIMED = {"D1m"}

# Sessions 2 and 3, `main`: XLA main against the output of the changed passes. The plan
# in the archive lists the arms. Main sorts rows without stability, so its words
# are its own order.
FREE = {("rows", arm) for arm in "MJR"}

SESSIONS = {
    "xla-sorts-release-t4": ("release", "t4", "0.12.2"),
    "xla-sorts-main-t4": ("main", "t4", "0.12.3.dev20261222"),
    "xla-sorts-main-l4": ("main", "l4", "0.12.3.dev20261222"),
}
MEMBERS = {
    "release": {"sorts.py", "expect.json"},
    "main": {"bench.py", "sorts.py", "plan.json", "expect.json", "arms.tar.gz"},
}
RESULT = {"run.txt", "result.json.gz", "hlo.tar.gz"}
COMMON = {"go.sh", "requirements.txt"}
# Where the changed passes were slower than main. They decline this shape since.
LOSSES = {"t4": {("major", "18x2")}, "l4": set()}
SOURCES = Path(__file__).resolve().parent / "xla_sorts"
CHECKS = "xla-sorts-checks.json.gz"


class Refused(Exception):
    pass


def require(good, why):
    if not good:
        raise Refused(why)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def unpack(data):
    with tarfile.open(fileobj=io.BytesIO(gzip.decompress(data))) as t:
        files = [m for m in t if not m.isdir()]
        require(all(m.isfile() for m in files), "a link in an archive")
        names = [m.name for m in files]
        require(len(set(names)) == len(names), "a name twice in an archive")
        out = {}
        for m in files:
            f = t.extractfile(m)
            require(f is not None, m.name)
            out[m.name] = f.read() if f else b""
        return out


def private(name, data, words=("/home/", "/Users/", "/nix/")):
    """No local path in a file, also inside of packed ones."""
    if name.endswith(".tar.gz"):
        for inner, content in unpack(data).items():
            private(f"{name}/{inner}", content, words)
        return
    text = gzip.decompress(data) if name.endswith(".gz") else data
    for word in words:
        require(word.encode() not in text, f"{name} holds {word}")


def path_of(text):
    """The number of radix sorts and of other sorts in compiled HLO."""
    calls = re.findall(r'custom_call_target="([^"]+)"', text)
    radix = [c for c in calls if "cub" in c.lower() and "sort" in c.lower()]
    sorts = re.findall(r"^\s*(?:ROOT )?%?[\w.\-]+ = .*? sort\(", text, re.MULTILINE)
    return [len(radix), len(sorts)]


def parse_log(kind, text):
    """What the runtime printed: files, and for each arm its verdict, path and median."""
    files = {
        name: sha
        for name, sha in re.findall(r"^file (\S+) (\w{64}) \d+$", text, re.MULTILINE)
    }
    arms, medians = {}, {}
    if kind == "release":
        arm = r"^(\S+) 2\^(\d+) (\w+): (\w+) compile \d+ ms radix (\d+) sort (\d+)$"
        row = r"^(\S+) 2\^(\d+): (\d+) rounds, ms (.*), -?\d+ s left$"
    else:
        arm = r"^(\w+)/(\w+) (\w+) (\w+) radix (\d+) sort (\d+) compile \d+ ms$"
        row = r"^(\w+)/(\w+) (\d+) rounds, ms (.*) -?\d+ s left$"
    for case, size, name, verdict, radix, other in re.findall(arm, text, re.MULTILINE):
        at = case, size, name
        require(at not in arms, f"{at} twice in the log")
        arms[at] = verdict, [int(radix), int(other)]
    for case, size, rounds, times in re.findall(row, text, re.MULTILINE):
        words = times.split()
        for name, ms in zip(words[::2], words[1::2], strict=True):
            medians[case, size, name] = int(rounds), ms
    return files, arms, medians


def planned(kind, plan):
    """Every arm: set, case, size, name, the wanted order, the path if it is planned."""
    if kind == "release":
        for case, arms in RELEASE.items():
            for size in RELEASE_SIZES:
                for arm, want in arms.items():
                    part = "rows" if case == "rows" else "sorts"
                    yield part, case, str(size), arm, want, None
        return
    for c in plan["cases"]:
        for arm in c["arms"]:
            want = None if (c["case"], arm) in FREE else "gpu"
            yield c["set"], c["case"], c["size"], arm, want, c["paths"][arm]


def opened(kind, card, version, files):
    """Everything in an archive that does not depend on the samples, checked."""
    require(set(files) == MEMBERS[kind] | RESULT | COMMON, "other files in the archive")
    for name, data in files.items():
        private(name, data)
    shas, log_arms, log_medians = parse_log(kind, files["run.txt"].decode())
    require(set(shas) == RESULT - {"run.txt"}, "the log does not name its files")
    for name, sha in shas.items():
        require(digest(files[name]) == sha, f"{name} is not the file of the log")
    expect = json.loads(files["expect.json"])
    source = digest(files["sorts.py" if kind == "release" else "bench.py"])
    require(expect["source"] == source, "expected words of another program")
    pins = files["requirements.txt"].decode()
    for package in ("jax", "jaxlib"):
        require(
            re.search(rf"^{package}=={re.escape(version)}\s", pins, re.MULTILINE),
            f"{package} is not pinned to {version}",
        )
    meta = {
        "platform": "gpu",
        "device": DEVICE[card],
        "jax": version,
        "jaxlib": version,
        "source": source,
    }
    plan = {}
    if kind == "main":
        plan = json.loads(files["plan.json"])
        meta["plan"] = digest(files["plan.json"])
        require(expect["plan"] == meta["plan"], "expected words of another plan")
        require(plan["card"] == card, "the plan of another card")
        arms = {n[5:]: digest(d) for n, d in unpack(files["arms.tar.gz"]).items()}
        require(arms == plan["files"], "the arms are not those of the plan")
        for name in ("sorts.py", "requirements.txt"):  # the launcher refused others
            sha = digest(files[name]).encode()
            require(sha in files["go.sh"], f"{name} is not the one of the launcher")
    hlo = unpack(files["hlo.tar.gz"]).items()
    return {
        "kind": kind,
        "arms": list(planned(kind, plan)),
        "meta": meta,
        "expect": expect["cases"],
        "log": (log_arms, log_medians),
        "paths": {n[4:-4]: path_of(d.decode()) for n, d in hlo},
        "result": json.loads(gzip.decompress(files["result.json.gz"])),
    }


def judge(session, result):
    """Check the samples. Returns those of each arm: {(case, size, arm): ns}."""
    kind, arms, expect = session["kind"], session["arms"], session["expect"]
    log_arms, log_medians = session["log"]
    cases = {}
    require(set(result["parts"]) == set(FLAGS), "a set is missing")
    for name, flags in FLAGS.items():
        part = result["parts"][name]
        require(part and part.get("complete") is True, f"{name} did not finish")
        for key, value in (session["meta"] | {"XLA_FLAGS": flags}).items():
            found = part["meta"].get(key)
            require(found == value, f"{name}: {key} is {found!r}")
        for c in part["cases"]:
            at = name, c["case"], str(c["size"] if kind == "main" else c["log2n"])
            require(at not in cases, f"{at} twice")
            cases[at] = c
    require({a[:3] for a in arms} == set(cases), "other cases than planned")
    samples = {}
    for part, case, size, arm, want, path in arms:
        at = f"{case} {size} {arm}"
        c = cases[part, case, size]
        names = {a[3] for a in arms if a[:3] == (part, case, size)}
        require("skipped" not in c and set(c["arms"]) == names, f"{at}: other arms")
        pin = expect[f"{case}/{size}"]
        require(c["inputs"] == pin["inputs"], f"{at}: other inputs")
        a = c["arms"][arm]
        require("failed" not in a and "absent" not in a, f"{at}: did not run")
        require(re.fullmatch("[0-9a-f]{64}", a["hash"] or ""), f"{at}: no words")
        if want:
            require(a["hash"] == pin["want"][want], f"{at}: other words")
        name = f"{case}-{size}-{arm}"
        counted = session["paths"][name if kind == "main" else f"{part}-{name}"]
        require([a["radix"], a["sorts"]] == counted, f"{at}: the HLO has another path")
        require(path in (None, counted), f"{at}: not the planned path")
        verdict, logged = log_arms[case, size, arm]
        require(logged == counted, f"{at}: the log has another path")
        same = want is not None or a["hash"] == pin["want"].get("gpu")
        require(verdict == ("ok" if same else "free"), f"{at}: verdict {verdict}")
        if arm in UNTIMED:
            require("ns" not in a, f"{at}: samples")
            continue
        require("ns" in a, f"{at}: no samples")
        ns = a["ns"]
        rounds, median = log_medians[case, size, arm]
        require(rounds == c["rounds"] >= ROUNDS, f"{at}: rounds")
        require(len(ns) == 2 * rounds and min(ns) > 0, f"{at}: samples")
        middle = f"{statistics.median(ns) / 1e6:.3f}"
        require(middle == median, f"{at}: median {middle}, in the log {median}")
        samples[case, size, arm] = ns
    timed = len([a for a in arms if a[3] not in UNTIMED])
    require(len(log_arms) == len(arms), "other arms in the log")
    require(len(log_medians) == timed == len(samples), "other times in the log")
    require(len(session["paths"]) == len(arms), "other HLO than planned")
    return samples


def verify(kind, card, version, files):
    session = opened(kind, card, version, files)
    return judge(session, session["result"])


def same_words(expected):
    """Sessions with the same inputs were held to the same words."""
    known = {}
    for cases in expected:
        for at, pin in cases.items():
            want = pin["want"].get("gpu") or pin["want"].get("sorted")
            want = want or pin["want"]["tree"]
            old = known.setdefault(pin["inputs"], want)
            require(old == want, f"{at}: other words than in another session")
    return known


def load(name):
    return unpack((EVIDENCE / f"{name}.tar.gz").read_bytes())


def sessions():
    found = {name: opened(*what, load(name)) for name, what in SESSIONS.items()}
    same_words(session["expect"] for session in found.values())
    return {name: judge(session, session["result"]) for name, session in found.items()}


@functools.cache
def changed_arms():
    """The arms of the changed passes in the archived plans, P as they are, F forced."""
    found = set()
    for card in LOSSES:
        plan = json.loads(load(f"xla-sorts-main-{card}")["plan.json"])
        for c in plan["cases"]:
            found |= {(card, c["case"], c["size"], a) for a in c["arms"] if a in "PF"}
    return found


def recorded():
    """The record of the checks, and the SHA-256 of what is in the tree now."""
    record = json.loads(gzip.decompress((EVIDENCE / CHECKS).read_bytes()))
    files = [p for p in SOURCES.iterdir() if p.suffix in (".patch", ".py", ".cc")]
    return record, {p.name: digest(p.read_bytes()) for p in files}


FORCED = {"itself", "by force"}  # below 2^17 the gradient needs no force


def arm_states(record):
    return {tuple(row[:4]): row[4] for row in record["arms"]}


def judge_checks(record, sources):
    """Refuse a record of other sources, with a wrong row or with a part missing."""
    require(record["patches"] | record["scripts"] == sources, "a record of other files")
    version = SESSIONS["xla-sorts-main-t4"][2]
    require(record["jaxlib"] == version, "a record of another release")
    defects = re.findall(
        r'^    "([\w-]+)": \($', (SOURCES / "defects.py").read_text(), re.MULTILINE
    )
    require(list(record["defects"]) == sorted(defects), "other defects")
    for name, (rules, values) in record["defects"].items():
        require(rules + values > 0, f"the defect {name} was not caught")
    for name in ("driver", "control", "decline"):
        require(record[name] and all(r[-1] == 1 for r in record[name]), name)
    words = record["words"]
    sizes = {(case, size) for case, size, *_ in words}
    require(len(words) == 2 * len(sizes), "a module without its two modes")
    for case, size, *_, verdict in words:
        want = "main's HLO" if case == "rowsD1" else "equal"
        require(verdict == want, f"{case} {size}: {verdict}")
    require(len(record["arms"]) == len(changed_arms()), "an arm twice or missing")
    require(set(arm_states(record)) == changed_arms(), "other arms than planned")
    for (card, *shape, arm), state in arm_states(record).items():
        lost = tuple(shape) in LOSSES[card]
        want = {"declined"} if lost else {"itself"} if arm == "P" else FORCED
        require(state in want, f"{card} {shape} {arm}: {state}")
    require(record["ordinary"], "ordinary")
    for name, passes, *state in record["ordinary"]:
        require(state == [0, 1, 1, 1], f"{name} changed under {passes}")
    require(all(r[1] for r in record["jax"]["rows"]), "the patch for JAX")
    require(not all(r[1] for r in record["jax, wrong order"]["rows"]), "JAX, wrong")


# ---------------------------------------------------------------- tables


def ms(ns):
    return statistics.median(ns) / 1e6


def show_ms(ns):
    t = ms(ns)
    return f"{t:.3f}" if t < 10 else f"{t:.1f}"


def middle_half(ns):
    low, _, high = statistics.quantiles(ns, n=4)
    return f"{low / 1e6:.2f} to {high / 1e6:.2f}"


def factor(r):
    return f"{r:.2f}" if r < 10 else f"{r:.1f}"


def ratio(samples, case, size, slow, fast):
    """Ratio of the medians, or None if an arm was not planned."""
    a, b = samples.get((case, size, slow)), samples.get((case, size, fast))
    return None if a is None or b is None else ms(a) / ms(b)


# name, case and arms of the first session, case of the second
CASES = [
    ("`lexsort`, two i32 keys", "lex2-small", "S0", "S1", "lex2i"),
    ("`lexsort`, two f32 keys", "lex2-float", "S0", "S1", "lex2f"),
    ("`lexsort`, three i32 keys", "lex3-small", "S0", "S1", "lex3i"),
    ("`BCOO.sort_indices`", "bcoo", "B0", "B1", "bcoo"),
    ("gradient of `sort`", "grad", "G0", "G1", "grad"),
    ("`sort(axis=0)`, 8 columns", "axis0", "A0", "A1", "major"),
    ("rows of 64 f32", "rows", "D1", "D2", "rows"),
]


def table(head, rows):
    return "\n".join(
        ["| " + " | ".join(r) + " |" for r in (head, ["---"] * len(head), *rows)]
    )


def cell(r):
    return "" if r is None else factor(r)


def main_table(one, two):
    head = ["case"]
    for size in RELEASE_SIZES:
        head += [f"2^{size}, first", "second"]
    rows = []
    for name, old, slow, fast, new in CASES:
        row = [name]
        for size in RELEASE_SIZES:
            at = f"{size - 3}x8" if new == "major" else str(size)
            row.append(cell(ratio(one, old, str(size), slow, fast)))
            row.append(cell(ratio(two, new, at, "M", "P")))
        rows.append(row)
    return table(head, rows)


def times_table(two):
    rows = []
    for name, *_, case in CASES:
        for size in ("17x8", "19x8") if case == "major" else ("20", "22"):
            if (case, size, "P") not in two:
                continue  # the L4 leaves 8 columns alone, columns_l4_table has them
            m, p = two[case, size, "M"], two[case, size, "P"]
            elements = "2^20" if size in ("20", "17x8") else "2^22"
            row = [name, elements, show_ms(m), middle_half(m), show_ms(p)]
            rows.append([*row, middle_half(p), factor(ms(m) / ms(p))])
    head = ["case", "elements", "main, ms", "middle half", "changed, ms"]
    return table([*head, "middle half", "ratio"], rows)


def shape(size):
    n, _, columns = size.partition("x")
    return f"2^{n} x {columns}"


def columns(samples, card):
    """Each shape along `axis=0`: its names, its arm by radix, if the patch changes it."""
    for case, size, arm in samples:
        if case.startswith("major") and arm == "M":
            patch = "P" if (case, size, "P") in samples else "F"
            what = "`sort` i32" if case == "major" else "`argsort` f32"
            acts = patch == "P" and (case, size) not in LOSSES[card]
            yield case, size, what, patch, acts


def columns_table(two):
    rows = []
    for case, size, what, patch, acts in columns(two, "t4"):
        times = [show_ms(two[case, size, arm]) for arm in ("M", patch, "T")]
        r = cell(ratio(two, case, size, "M", patch))
        rows.append([what, shape(size), *times, r, "changed" if acts else "declined"])
    head = ["`axis=0`", "shape", "main, ms", "radix, ms", "by hand, ms", "ratio"]
    return table([*head, "the patch now"], rows)


def columns_l4_table(three):
    """The changed shapes first, then those that XLA's table leaves on the network."""
    rows = []
    for case, size, what, patch, acts in columns(three, "l4"):
        times = [show_ms(three[case, size, arm]) for arm in ("M", patch, "T")]
        pairs = (("M", patch), ("M", "T"), ("T", patch))
        ratios = [cell(ratio(three, case, size, a, b)) for a, b in pairs]
        note = "changed" if acts else "left alone"
        rows.append([what, shape(size), *times, *ratios, note])
    rows.sort(key=lambda row: row[-1])
    head = ["`axis=0`, L4", "shape", "main, ms", "radix, ms", "by hand, ms"]
    return table(
        [*head, "main / radix", "main / by hand", "by hand / radix", "the patch"], rows
    )


def l4_table(three):
    sizes = ("17", "18", "20", "22", "24")
    rows = [
        [name, *(cell(ratio(three, case, s, "M", "P")) for s in sizes)]
        for name, *_, case in CASES
        if case != "major"
    ]
    return table(["L4, main to changed passes", *(f"2^{s}" for s in sizes)], rows)


def limit_table(record, two, three):
    """Small sizes. "By force": the patch leaves this size alone."""
    states = arm_states(record)
    rows = []
    for name, *_, case in CASES:
        for card, samples in (("t4", two), ("l4", three)):
            row = [name, card.upper()]
            for size in ("15", "16", "17", "18"):
                arm = "P" if (case, size, "P") in samples else "F"
                r = cell(ratio(samples, case, size, "M", arm))
                forced = states.get((card, case, size, arm)) == "by force"
                row.append(f"{r}, by force" if forced else r)
            if (case, "15", "F") in samples:
                rows.append(row)
    return table(["network to radix", "card", "2^15", "2^16", "2^17", "2^18"], rows)


USER = [
    ("two i32 keys", "`lexsort(batch_size=1)`", "lex2-small", "S0", "S3"),
    ("two i32 keys, 25 bits in all", "one packed u32 key", "lex2-small", "S0", "P32"),
    ("two i32 keys, full range", "one packed u64 key", "lex2-full", "S0", "P64"),
    ("`BCOO.sort_indices`", "one flat u32 key", "bcoo", "B0", "B2"),
    ("gradient of `sort`", "gradient of `x[argsort(x)]`", "grad", "G0", "G2"),
    ("`sort(axis=0)`, 8 columns", "transpose, sort, transpose", "axis0", "A0", "A1"),
]


def user_table(one):
    rows = [
        [
            name,
            form,
            *(cell(ratio(one, case, str(s), a, b)) for s in RELEASE_SIZES),
        ]
        for name, form, case, a, b in USER
    ]
    return table(["case", "a user writes", *(f"2^{s}" for s in RELEASE_SIZES)], rows)


def rows_table(one, two, three):
    pairs = [
        ("first: release to one number at a time", one, "D0", "D1"),
        ("first: release to rows", one, "D0", "D2"),
        ("first: one number at a time to rows", one, "D1", "D2"),
        ("second: main to changed passes", two, "M", "P"),
        ("second: the release's form to main, both by main", two, "R", "M"),
        ("L4: main to changed passes", three, "M", "P"),
        ("L4: the release's form to main, both by main", three, "R", "M"),
    ]
    rows = [
        [name, *(cell(ratio(samples, "rows", str(s), a, b)) for s in RELEASE_SIZES)]
        for name, samples, a, b in pairs
    ]
    return table(["deterministic scatter", *(f"2^{s}" for s in RELEASE_SIZES)], rows)


def checks_table(record):
    words = record["words"]
    free = sum(row[-1] != "equal" for row in words)
    jax, wrong = (record[k]["rows"] for k in ("jax", "jax, wrong order"))
    defects = len(record["defects"])
    arms, lost = record["arms"], sum(map(len, LOSSES.values()))
    right = [
        (
            "the driver prints what the nightly's own passes print",
            len(record["driver"]),
        ),
        ("the unchanged modules give NumPy's words", len(record["control"])),
        ("the changed ones do, with the limits and without", len(words) - free),
        ("scatters of single numbers keep main's text", free),
        ("the arms timed on the T4 and the L4 come out again", len(arms) - lost),
        ("the arm that lost is declined now", lost),
        ("the decline rules, from both sides", len(record["decline"])),
        ("modules without sort and scatter stay the same", len(record["ordinary"])),
        ("the patch for JAX gives NumPy's words", len(jax)),
    ]
    rows = [[name, str(n), "0"] for name, n in right]
    seen = sum(not r[1] for r in wrong)
    rows.append(
        ["the same with the keys in the wrong order", str(len(wrong)), str(seen)]
    )
    rows.append(["planted defects in the C++", str(defects), f"all {defects} seen"])
    return table(["check on the CPU", "cases", "wrong"], rows)


def memory_table(record):
    rows = []
    for name, *_, case in CASES:
        by = {arm: b for c, _, arm, b in record["memory"] if c == case}
        if by:
            rows.append([name, f"{by['M']:.0f}", f"{by['P']:.0f}"])
    head = ["temporary bytes for each element, 2^22", "main", "changed"]
    return table(head, rows)


def borders_table(record):
    names = [f"2^{m}" for card, m, _ in record["borders"] if card == "t4"]
    rows = []
    for card in DEVICE:
        row = [f"{card.upper()}, columns from 1 to 256 that change"]
        for c, _, parts in record["borders"]:
            if c == card:
                spans = [str(a) if a == b else f"{a} to {b}" for a, b in parts]
                row.append(", ".join(spans) or "none")
        rows.append(row)
    return table(["`axis=0`, i32, rows:", *names], rows)


def tables(found):
    one, two, three = (
        found[f"xla-sorts-{n}"] for n in ("release-t4", "main-t4", "main-l4")
    )
    record, _ = recorded()
    return {
        "checks": checks_table(record),
        "memory": memory_table(record),
        "borders": borders_table(record),
        "ratios": main_table(one, two),
        "times": times_table(two),
        "columns": columns_table(two),
        "l4": l4_table(three),
        "l4times": times_table(three),
        "l4columns": columns_l4_table(three),
        "limit": limit_table(record, two, three),
        "user": user_table(one),
        "rows": rows_table(one, two, three),
    }


def losses(samples):
    """Arms of the changed passes that were slower than main."""
    return {
        (case, size)
        for case, size, arm in samples
        if arm == "P" and (ratio(samples, case, size, "M", "P") or 0) < 1
    }


def check_document(text, found):
    """Every table is in the document as computed, and prose has no other factor."""
    known = set()
    for name, t in tables(found).items():
        require(text.count(t) == 1, f"the table {name} is not the computed one")
        text = text.replace(t, "")
        known |= set(re.findall(r"\d+\.\d+", t))
    number = r"\d+(?:\.\d+)?"
    for part in re.findall(rf"((?:{number}(?:, | and | to ))*{number}) times", text):
        for n in re.findall(number, part):
            require(n in known, f"{n} times is in no table")


def save(name, programs, plan, result):
    kind, card, version = SESSIONS[name]
    folders = [Path(programs), Path(plan), Path(result)]
    files = {}
    for member in sorted(MEMBERS[kind] | RESULT | COMMON):
        found = [f / member for f in folders if (f / member).is_file()]
        require(len({p.resolve() for p in found}) == 1, f"{member}: {len(found)} files")
        files[member] = found[0].read_bytes()
        private(member, files[member], (getpass.getuser(), "/home/", "/nix/"))
    verify(kind, card, version, files)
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
    parser.add_argument(
        "--save", nargs=4, metavar=("NAME", "PROGRAMS", "PLAN", "RESULT")
    )
    args = parser.parse_args()
    if args.save:
        save(*args.save)
        return
    found = sessions()
    for name, samples in found.items():
        _, card, version = SESSIONS[name]
        n = sum(map(len, samples.values()))
        print(
            f"{name}: {DEVICE[card]}, JAX {version}, {len(samples)} arms, {n:,} samples"
        )
    for card, want in LOSSES.items():
        lost = losses(found[f"xla-sorts-main-{card}"])
        require(lost == want, f"slower than main, {card}: {sorted(lost)}")
        names = ", ".join(f"{c} {shape(s)}" for c, s in sorted(lost)) or "none"
        print(f"slower than main on the {DEVICE[card]}: {names}")
    judge_checks(*recorded())
    if args.show:
        for name, t in tables(found).items():
            print(f"\n{name}\n\n{t}")
    if args.verify:
        check_document(args.verify.read_text(), found)
        print(f"{len(tables(found))} tables of {args.verify} are the computed ones")


if __name__ == "__main__":
    main()
