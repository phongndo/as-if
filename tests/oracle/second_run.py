"""Acquire the second binary32 reference, including live negative controls."""

import hashlib
import json
import platform
import re
import shlex
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor
from functools import cache
from pathlib import Path

import core_math
import scalar_record
import second_domain as domain
import second_midpoints
from cases import FUNCTIONS, SOURCE, corpus, corrections
from revisions import CURRENT, FLAGS, ORACLE, PLAN
from scalar_words import CFLAGS, check_revision, now, require, sha

PROGRAM = Path("build/oracle-second")
WIDE = Path("build/oracle-second-v4")
NAMES = [name for name in FUNCTIONS if name[:-1] not in core_math.NAMES]
SAMPLES = domain.SAMPLES
BESSEL = domain.BESSEL
ROUTES = ("formula", "special", "nan_block", "polynomial", "extreme", "wave")
BOUNDARY_FIELDS = ("boundaries", "rejected", "ties", "tie_positive", "tie_negative")
COUNTS = (
    "inputs",
    "wrong",
    "unresolved",
    "signaling",
    "formula",
    "nodes",
    *ROUTES[1:],
    *BOUNDARY_FIELDS,
)
PANEL = {
    "inputs": 12360,
    "rows": 187716,
    "outside": 19023,
    "nonfinite": 61446,
    "accepted": 10241,
    "rejected": 97006,
    "ties": 2,
}
FAULTS = {
    "input": "missing candidate",
    "repeat": "argument order",
    "omit": "missing comparison",
    "duplicate": "comparison order",
    "fit": "unwritten polynomial verdict",
    "sample": "missing sample",
    "nonfinite": "invalid margin",
    "chunk": "duplicate chunk",
    "node": "repeated interpolation node",
    "resample": "sample word",
}

# A zero of each sign, both ends of the subnormals, the least normal number, the
# largest finite one, both infinities, a NaN of each kind, one half, ordinary
# numbers, and large ones where only the direct Bessel path runs.
WORDS = (
    0x00000000, 0x80000000, 0x00000001, 0x80000001, 0x007FFFFF, 0x807FFFFF,
    0x00800000, 0x7F7FFFFF, 0xFF7FFFFF, 0x7F800000, 0xFF800000, 0x7FC00000,
    0x7F800001, 0x3F000000, 0x3F800001, 0x3DCCCCCD, 0xBDCCCCCD, 0x40490FDB,
    0xC0490FDB, 0x4B000001, 0x50123457,
)  # fmt: skip
TIE = ("hypot1f", 0x44FFFFFF)  # The exact value is a midpoint.


def sources():
    paths = [
        SOURCE,
        PLAN,
        Path("tests/sweep_threads.h"),
        *(
            ORACLE / file
            for file in (
                "candidate.c",
                "functions.inc",
                "cases.py",
                "core_math.py",
                "revisions.py",
                "scalar_words.py",
                "scalar_record.py",
                "apple_domain.py",
                "second.cpp",
                "second.h",
                "second_bounds.h",
                "second_domain.py",
                "second_midpoints.py",
                "second_run.py",
            )
        ),
    ]
    return {str(path.resolve().relative_to(Path.cwd())): sha(path) for path in paths}


def commands(libs):
    return [
        [*CFLAGS, "-c", str(ORACLE / "candidate.c"), "-o", "@/candidate.o"],
        [
            "clang++",
            "-std=c++20",
            *FLAGS,
            "-O3",
            "-march=x86-64-v4",
            "-pthread",
            str(ORACLE / "second.cpp"),
            "@/candidate.o",
            *libs,
            "-lm",
            "-o",
            "@/second",
        ],
    ]


def identity(directory):
    return {file: sha(directory / file) for file in ["candidate.o", "second"]}


def execute(program, *args, data=None, status=0):
    done = subprocess.run(
        [str(program), *map(str, args)],
        input=data,
        capture_output=True,
        text=True,
        check=False,
    )
    if done.returncode != status:
        raise SystemExit(
            f"{args}: status {done.returncode}\n{done.stdout}{done.stderr}"
        )
    if status == 0 and done.stderr:
        raise SystemExit(f"{args}: {done.stderr}")
    return done.stdout, done.stderr


@cache
def expected():
    """64 sums per function, computed before using the new output."""
    result = {}
    for row in scalar_record.reference():
        name, side, *sums, inputs, quiet = row.split()
        if name in NAMES:
            require(
                side == "0" and len(sums) == 64 and inputs == "inputs=4294967296", name
            )
            result[name] = f" {quiet} raw={''.join(sums)}"
    require(list(result) == NAMES, "missing candidate sum prediction")
    return result


def tally(name, line, *, full=True, wrong=0, signaling=0, rejected=0):
    require(type(line) is str, f"{name} sweep")
    match = re.fullmatch(
        name
        + "".join(rf" {field}=(0|[1-9][0-9]{{0,11}})" for field in COUNTS)
        + (re.escape(expected()[name]) if full else ""),
        line,
    )
    if not match:
        raise ValueError(f"bad sweep fields or raw comparison for {name}")
    counts = dict(zip(COUNTS, map(int, match.groups()), strict=True))
    require(
        counts["inputs"] == (1 << (32 if full else 16))
        and sum(counts[r] for r in ROUTES) == counts["inputs"]
        and counts["wrong"] == wrong
        and counts["rejected"] == rejected
        and counts["signaling"] == signaling
        and rejected <= counts["boundaries"] <= counts["inputs"]
        and (
            name in second_midpoints.NAMES
            or not any(counts[k] for k in BOUNDARY_FIELDS)
        )
        and not counts["unresolved"]
        and (not counts["wave"] or name in BESSEL),
        f"{name} bad comparison counts {counts}",
    )
    if full:
        # Each top-level block can visit at most 1+4+16+64+256+1024+2048 fits.
        require(
            counts["special"] >= 2
            and counts["nan_block"] >= 2 * ((1 << 23) - 1)
            and bool(counts["wave"]) == (name in BESSEL)
            and counts["polynomial"] > 0
            and counts["extreme"] % 32 == 0
            and 18 * ((counts["extreme"] + counts["polynomial"] + 65535) // 65536)
            <= counts["nodes"]
            <= 65536 * 3413 * 18,
            f"{name} impossible reference routes",
        )
        algebraic = name in second_midpoints.NAMES
        ordinary = (1 << 32) - sum(domain.predict(name))
        require(
            counts["boundaries"] == (ordinary if algebraic else 0)
            and (not algebraic or counts["extreme"] == 0)
            and counts["ties"] == (2 if name == TIE[0] else 0)
            and counts["tie_positive"] == (TIE[1] if name == TIE[0] else 0)
            and counts["tie_negative"]
            == (TIE[1] | domain.SIGN if name == TIE[0] else 0),
            f"{name} midpoint coverage or witnesses",
        )
        minimum = domain.forced_formula(name)
        if name in BESSEL:
            # Large, finite magnitudes. Negative Y inputs are outside the domain.
            tail = (0x7F800000 - 0x4B000000) * (2 if name.startswith("j") else 1)
            require(
                counts["wave"] <= tail,
                f"{name} Bessel tail",
            )
            minimum += tail - counts["wave"]
        require(counts["formula"] >= minimum, f"{name} impossible formula count")
    return counts


@cache
def fixed_cases():
    hard = {name: [] for name in NAMES}
    for name, word, _ in corrections(SOURCE.read_text()):
        if name in hard:
            hard[name].append(word)
    return {
        name: [*WORDS, *words[:3], *([TIE[1]] if name == TIE[0] else [])]
        for name, words in hard.items()
    }


@cache
def fixed_corpus():
    require(
        len(set(core_math.NAMES)) == 36
        and len(set(NAMES)) == len(NAMES) == 64
        and len(FUNCTIONS) == 100,
        "expected 36 CORE-MATH functions and 64 second-reference functions",
    )
    return "".join(
        r
        for r in b"".join(corpus(32)).decode().splitlines(keepends=True)
        if r.split()[0] in NAMES
    )


def diagnostics(program):
    """Insist on failures at the actual comparison site, including NaN class."""
    faults = {}
    for fault, diagnostic in FAULTS.items():
        out, err = execute(program, "fault", fault, status=1)
        require(
            not out and err == f"Incomplete second reference ({diagnostic})\n", fault
        )
        faults[fault] = diagnostic
    word = "7fc00001"
    out, err = execute(program, "sweep", 1, "sigmoidf", word, "400000", status=1)
    require(not err and out.endswith("\n"), "signaling sweep")
    counts = tally("sigmoidf", out[:-1], full=False, signaling=1)
    require(counts["nan_block"] == 65536, "signaling NaN block")
    out, err = execute(program, "words", "400000", data=f"sigmoidf {word}\n", status=1)
    require(
        not err
        and out
        == "sigmoidf 7fc00001 got=7f800001 want=7fc00000\n"
        "checked=1 wrong=1 unresolved=0\n",
        "signaling corpus",
    )
    for fault, row in (
        ("truncated", "sigmoidf"),
        ("overflow", "sigmoidf 100000000"),
        ("extra", "sigmoidf 00000000 0"),
    ):
        out, err = execute(program, "words", data=f"sigmoidf 00000000\n{row}", status=1)
        require(not out and err == "Incomplete second reference (word record)\n", fault)
        faults[fault] = "word record"
    return faults | {"signal": "signaling=1", "words": "7f800001"}


def controls(program, name):
    """Plant one error at a time. Insist on the exact word and only that word."""
    words = fixed_cases()[name]
    data = "".join(f"{name} {w:08x}\n" for w in words)
    clean, _ = execute(program, "words", data=data)
    require(clean == f"checked={len(words)} wrong=0 unresolved=0\n", clean)
    # A flipped low bit in a quiet NaN still leaves a quiet NaN.
    loud, err = execute(program, "words", "1", data=data, status=1)
    rows = loud.splitlines()
    require(
        not err
        and rows
        and rows[-1] == f"checked={len(words)} wrong={len(rows) - 1} unresolved=0",
        f"{name} flipped words",
    )
    numbers = {}
    for line in rows[:-1]:
        m = re.fullmatch(
            rf"{name} ([0-9a-f]{{8}}) got=([0-9a-f]{{8}}) want=([0-9a-f]{{8}})", line
        )
        if not m or int(m[1], 16) not in words or int(m[2], 16) ^ int(m[3], 16) != 1:
            raise ValueError(line)
        numbers[int(m[1], 16)] = int(m[3], 16)
    require(
        sum(word in numbers for word in words) == len(rows) - 1,
        f"{name} duplicate mismatch",
    )
    caught = 0
    for word in words:
        mask = 1 if word in numbers else 0x7F800000
        out, err = execute(
            program, "sweep", 1, name, f"{word:x}", f"{mask:x}", status=1
        )
        require(out.endswith("\n"), "missing sweep output")
        signaling = int(numbers.get(word, 0) & 0x7FFFFFFF == 0x7F800000)
        # An ordinary input of the algebraic subset must also fail the
        # independent boundary test. The other inputs are outside its scope.
        regular = (
            name in second_midpoints.NAMES
            and second_midpoints.result(name, word) is not None
        )
        tally(
            name,
            out[:-1],
            full=False,
            wrong=1,
            signaling=signaling,
            rejected=int(regular),
        )
        m = re.fullmatch(
            rf"{name} x={word:08x} got=([0-9a-f]{{8}}) want=([0-9a-f]{{8}})\n", err
        )
        if not m:
            raise ValueError(
                f"{name} {word:08x} plant detected at wrong position: {err}"
            )
        got, want = int(m[1], 16), int(m[2], 16)
        if word in numbers:
            require(want == numbers[word] and got ^ want == mask, err)
        else:
            require(want & 0x7FC00000 == 0x7FC00000 and got & 0x7F800000 == 0, err)
        caught += 1
    if name in {NAMES[0], TIE[0]}:
        out, _ = execute(program, "sweep", 1, name, f"{words[-1]:x}", 0)
        tally(name, out.removesuffix("\n"), full=False)
    return caught


def quick(program, jobs):
    data = fixed_corpus()
    count = data.count("\n")
    clean, _ = execute(program, "words", data=data)
    if clean != f"checked={count} wrong=0 unresolved=0\n":
        raise SystemExit(clean)
    fixed_cases()
    with ThreadPoolExecutor(jobs) as pool:
        caught = dict(
            zip(NAMES, pool.map(lambda n: controls(program, n), NAMES), strict=True)
        )
    faults = diagnostics(program)
    panel = second_midpoints.check(program)
    require(panel == PANEL, "unexpected midpoint panel coverage")
    print(
        f"{count} corpus rows agree, {sum(caught.values())} planted errors"
        f" caught in {len(caught)} functions",
        flush=True,
    )
    print(
        f"Second reference rejected {len(faults)} faults in coverage, margins and NaN handling",
        flush=True,
    )
    print(
        f"Integer boundaries matched {panel['rows']} cases for {panel['inputs']} inputs, "
        f"{panel['ties']} exact ties",
        flush=True,
    )
    return {
        "panel": panel,
        "corpus": count,
        "corpus_sha256": hashlib.sha256(data.encode()).hexdigest(),
        "planted": caught,
        "faults": faults,
    }


def command(*args):
    return subprocess.check_output(args, text=True).strip()


def acquire(revision, jobs):
    require(
        platform.system() == "Linux" and platform.machine() == "x86_64",
        "need Linux x86-64",
    )
    inputs = sources()
    check_revision(revision, inputs)
    expected()
    cpu = Path("/proc/cpuinfo").read_text()
    processors = re.findall(r"^model name\s*: (.*)$", cpu, re.MULTILINE)
    flags = re.findall(r"^flags\s*: (.*)$", cpu, re.MULTILINE)
    needed = {"avx512f", "avx512dq", "avx512cd", "avx512bw", "avx512vl", "fma"}
    require(
        processors
        and len(set(processors)) == 1
        and len(flags) == len(processors)
        and all(needed <= set(s.split()) for s in flags),
        "need x86-64-v4",
    )
    started = now()
    libraries = shlex.split(command("pkg-config", "--cflags", "--libs", "mpfr", "gmp"))
    cmds = commands(libraries)
    with tempfile.TemporaryDirectory(dir="build") as temp:
        directory = Path(temp)
        for cmd in cmds:
            subprocess.run([s.replace("@", temp) for s in cmd], check=True)
        program = directory / "second"
        binary = identity(directory)
        require(
            binary["candidate.o"]
            == json.loads(PLAN.read_bytes())["builds"][CURRENT]["object"],
            "wrong candidate object",
        )
        require(sha(WIDE) == binary["second"], "fresh build disagrees with make")
        report = {
            "revision": revision,
            "started": started,
            "cpu": processors[0],
            "jobs": jobs,
            "compiler": command("clang", "--version").splitlines()[0],
            "cxx": command("clang++", "--version").splitlines()[0],
            "mpfr": command("pkg-config", "--modversion", "mpfr"),
            "gmp": command("pkg-config", "--modversion", "gmp"),
            "build": cmds,
            "sources": inputs,
            "binaries": binary,
            **quick(program, jobs),
        }
        report["margins"] = execute(program, "check", SAMPLES, jobs)[0].splitlines()
        print(f"Margins on {SAMPLES} samples per function", flush=True)
        sweeps = []
        for name in NAMES:
            out, _ = execute(program, "sweep", jobs, name)
            require(out.endswith("\n"), f"{name} incomplete summary")
            counts = tally(name, out[:-1])
            print(name, counts, flush=True)
            sweeps.append(out[:-1])
        require(
            identity(directory) == binary and sources() == inputs,
            "changed during sweep",
        )
        return {**report, "sweeps": sweeps, "finished": now()}
