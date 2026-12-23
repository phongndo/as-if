"""Time Python's exact mean, variance and stdev with and without statistics.patch.

See exact-moments-plan.md. Run it with the Python that benchmarks/cpython/build.sh
builds. --check compares every output without timing.
"""

import argparse
import importlib.machinery
import importlib.util
import math
import os
import random
import struct
import subprocess
import sys
import tempfile
import time
from collections import deque
from decimal import Decimal
from functools import partial
from pathlib import Path

from cpython import python_only
from fresh import fresh_libraries
from trial import Buffer, Session, digest

BUILD = Path("build/cpython")
FRESH = BUILD / "fresh"  # one name, so that all sessions list the same copies
PYTHON = BUILD / "tree/python"
# What build.sh reads. The reader compares them with the committed files.
SOURCES = [
    f"benchmarks/cpython/{name}"
    for name in ("build.sh", "SHA256SUMS", "exact_sums.h", "statistics.patch")
]
SEEDS = (11, 29, 47)
LAYOUTS = ("", "-alt")
ARMS = ("stock", "patch")
FUNCTIONS = ("mean", "variance", "stdev")
LENGTHS = (2, 3, 10, 30, 100, 1000, 100_000)


def floats(r, n):
    return [r.gauss(10, 3) for _ in range(n)]


def prices(r, n):
    return [r.randrange(1, 10**6) / 100 for _ in range(n)]


def wide(r, n):
    return [math.ldexp(r.random() - 0.5, r.randrange(-300, 300)) for _ in range(n)]


def ints(r, n):
    return [r.randrange(1000) for _ in range(n)]


def mixed(r, n):
    return [r.choice((r.randrange(9), r.random())) for _ in range(n)]


def late(r, n):
    return [*floats(r, n - 1), True]


def decimals(r, n):
    return [Decimal(r.randrange(10**4)) / 100 for _ in range(n)]


def queue(r, n):
    return deque(floats(r, n))


TAKEN = (floats, prices, wide, ints, mixed)
# The helper reads these in vain, up to the last item, the first, or the container.
DECLINED = (late, decimals, queue)
SCRIPT = Path(__file__).with_name("cpython") / "summary.py"
LINES = (10, 1000, 100_000)
# While a program is timed, this script sits on a CPU in the other half of the chip. On the
# measured CPU it would wait for the program that it started.
CONTROLLER = 6
WAIT = 0.01  # the largest part of its time that a program may wait for its CPU


def cells():
    """(function, kind of data, length, baseline)."""
    for kind in TAKEN:
        for n in LENGTHS if kind is floats else (10, 1000):
            for f in FUNCTIONS if kind is floats else ("mean", "stdev"):
                yield f, kind, n, "stock"
                if kind is floats and f != "variance":
                    yield f, kind, n, "python"
    for kind in DECLINED:
        for n in (3, 10, 1000):
            for f in ("mean", "stdev"):
                yield f, kind, n, "stock"


def program_cells():
    for kind in (ints, prices):
        for n in LINES:
            yield kind, n


# Parts of a session, see parts.py. Each has one layout and all seeds.
PARTS = {"calls": 8, "program": 4}


def plan(suite, part=None):
    """Layouts with their cells: those of one part, or all."""
    todo = list(cells() if suite == "calls" else program_cells())
    if part is None:
        return [(alt, todo) for alt in LAYOUTS]
    each = PARTS[suite] // len(LAYOUTS)
    alt, piece = divmod(part, each)
    # The lists of 100,000 items are not spread evenly, so some parts take longer.
    return [(LAYOUTS[alt], todo[piece::each])]


def library(arm, alt):
    return BUILD / arm / f"_statistics-{arm}{alt}.so"


def extensions():
    """The extension modules that this process has loaded."""
    files = [getattr(m, "__file__", None) for m in list(sys.modules.values())]
    return [os.path.relpath(f) for f in files if f and f.endswith(".so")]


def stamp():
    """The hashes of the last build. It has to be whole and the files unchanged."""
    path = BUILD / "stamp"
    if not path.is_file():
        raise ValueError(f"no {path}. Run benchmarks/cpython/build.sh")
    found = {}
    for line in path.read_text().splitlines():
        value, name = line.split("  ", 1)
        found[name] = value
        if not Path(name).is_file() or digest(Path(name).read_bytes()) != value:
            raise ValueError(f"{name} changed. Run benchmarks/cpython/build.sh again")
    timed = [PYTHON, *(BUILD / arm / "statistics.py" for arm in ARMS)]
    timed += [library(arm, alt) for arm in ARMS for alt in LAYOUTS]
    if other := {*SOURCES, *map(str, timed), *extensions()} - found.keys():
        raise ValueError(f"not from this build: {sorted(other)}")
    return found


def load(name, path):
    """A private copy of a module, from source or from a library."""
    if path.suffix == ".so":
        loader = importlib.machinery.ExtensionFileLoader(name, str(path.resolve()))
    else:
        loader = importlib.machinery.SourceFileLoader(name, str(path.resolve()))
    spec = importlib.util.spec_from_loader(name, loader)
    if spec is None:
        raise ValueError(f"no module in {path}")
    module = importlib.util.module_from_spec(spec)
    loader.exec_module(module)
    return module


def version(arm, library):
    """The statistics module of an arm, with its own copy of _statistics."""
    kept = sys.modules.get("_statistics")
    sys.modules["_statistics"] = load("_statistics", library)
    try:
        module = load(f"statistics_{arm}", BUILD / arm / "statistics.py")
    finally:
        sys.modules.pop("_statistics")
        if kept is not None:
            sys.modules["_statistics"] = kept
    helper = getattr(module, "_exact_sums", None)
    if (helper is not None) != (arm == "patch"):
        raise ValueError(f"{arm} has the wrong module")
    if helper and helper.__module__ != "_statistics":
        raise ValueError("the patched module does not use C")
    return module


def word(x):
    """Type and value, 40 bytes."""
    text = struct.pack(">d", x).hex() if type(x) is float else str(x)
    text = f"{type(x).__name__} {text}".encode()
    if len(text) > 40:
        raise ValueError(f"a long result: {text}")
    return text.ljust(40)


def compare(session, arms, label, seed, todo):
    out = Buffer(40)
    for name, kind, n, base in todo:
        data = kind(random.Random(f"{seed}-{kind.__name__}-{n}"), n)
        functions = {arm: getattr(m, name) for arm, m in arms.items()}
        functions["python"] = getattr(python_only, name, None)
        if name == "stdev":
            root = arms["stock"]._float_sqrt_of_frac
            functions["python"] = partial(python_only.stdev, root=root)
        want = word(functions["stock"](data))

        def measure(arm, reps, functions=functions, data=data):
            f, again = functions[arm], range(reps)
            begin = time.monotonic_ns()
            for _ in again:
                x = f(data)
            elapsed = time.monotonic_ns() - begin
            out.view[:] = word(x)
            return elapsed

        key = f"{name}-{kind.__name__}-{n}"
        if session is None:
            for arm in (base, "patch"):
                out.view[:] = bytes(40)
                measure(arm, 1)
                if out.view != want:
                    raise ValueError(f"{label} {key} {arm} seed {seed}: outputs differ")
        else:
            source = digest(repr(data).encode())
            session.pair(
                label, seed, key, source, want, out, base, "patch", measure, units=n
            )


def program(session, copies, alt, seed, folder, todo):
    """Whole processes. Each arm finds its two modules through PYTHONPATH."""
    env, cpu = {}, session.cpu if session else None
    for arm in ARMS:
        path = folder / f"{arm}{alt}-{seed}"
        path.mkdir()
        os.link(BUILD / arm / "statistics.py", path / "statistics.py")
        os.link(copies.path(library(arm, alt), seed), path / "_statistics.so")
        env[arm] = {"PYTHONPATH": str(path.resolve()), "PYTHONDONTWRITEBYTECODE": "1"}
        run(env[arm], code="import statistics")  # nothing of the tree is written
        code = "import statistics as s, _statistics as c; print(s.__file__, c.__file__)"
        for found in run(env[arm], code=code)[0].decode().split():
            if Path(found).parent != path.resolve():
                raise ValueError(f"{arm} runs {found}")
    for kind, n in todo:
        r = random.Random(f"{seed}-{kind.__name__}-{n}")
        text = "".join(f"{x}\n" for x in kind(r, n)).encode()
        lines = folder / "lines"
        lines.write_bytes(text)
        want, _ = run(env["stock"], lines)
        out = Buffer(len(want))
        spent = [0, 0]  # the time of all programs, and how long they waited

        def measure(arm, reps, lines=lines, out=out, spent=spent):
            waited = 0
            begin = time.monotonic_ns()
            for _ in range(reps):
                answer, wait = run(env[arm], lines, cpu)
                waited += wait
            elapsed = time.monotonic_ns() - begin
            spent[:] = spent[0] + elapsed, spent[1] + waited
            out.view[:] = answer
            return elapsed

        key = f"program-{kind.__name__}-{n}"
        if session is None:
            measure("patch", 1)
            if out.view != want:
                raise ValueError(f"{key} seed {seed}: outputs differ")
        else:
            session.pair(
                f"bench-moments{alt}", seed, key, digest(text), want, out,
                "stock", "patch", measure, units=n,
            )  # fmt: skip
            name = f"bench-moments{alt}-{key}-stock-vs-patch-s{seed}"
            session.metadata.setdefault("waits", {})[name] = spent
            if spent[1] > WAIT * spent[0]:
                session.reject(f"{name}: waited {spent[1]} of {spent[0]} ns")


def run(env, lines=os.devnull, cpu=None, code=None):
    """The output of a program, and how many ns it was ready to run but had no CPU."""
    args = ["-c", code] if code else [str(SCRIPT)]
    pin = partial(os.sched_setaffinity, 0, {cpu}) if cpu is not None else None
    with Path(lines).open("rb") as source:
        p = subprocess.Popen(
            [sys.executable, *args], stdin=source, env=env, preexec_fn=pin,  # noqa: PLW1509 (one thread)
            stdout=subprocess.PIPE, stderr=subprocess.PIPE,
        )  # fmt: skip
    # The counter is there until the process is reaped. The few bytes of output fit into the pipe.
    os.waitid(os.P_PID, p.pid, os.WEXITED | os.WNOWAIT)
    wait = int(Path(f"/proc/{p.pid}/schedstat").read_text().split()[1])
    answer, error = p.communicate()
    if p.returncode:
        raise ValueError(error.decode()[-1000:])
    return answer, wait


def drive(session, suite, todo, copies, folder):
    for alt, some in todo:
        for seed in SEEDS:
            if suite == "program":
                program(session, copies, alt, seed, folder, some)
            else:
                arms = {a: version(a, copies.path(library(a, alt), seed)) for a in ARMS}
                compare(session, arms, f"bench-moments{alt}", seed, some)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("suite", choices=("calls", "program"))
    p.add_argument("--check", action="store_true")
    p.add_argument("--out", type=Path)
    p.add_argument("--cpu", type=int)
    p.add_argument("--exploratory", action="store_true")
    p.add_argument("--part", type=int, help="see parts.py")
    a = p.parse_args()
    if a.check == bool(a.out) or (a.out and a.cpu is None):
        p.error("use --check, or --out with --cpu")
    if Path(sys.executable).resolve() != PYTHON.resolve():
        p.error(f"run it with {PYTHON}")
    if a.part is not None and not 0 <= a.part < PARTS[a.suite]:
        p.error("no such part")
    artifacts = stamp()
    todo = plan(a.suite, a.part)
    libraries = [library(arm, alt) for alt, _ in todo for arm in ARMS]
    with (
        fresh_libraries(libraries, SEEDS, directory=FRESH) as copies,
        tempfile.TemporaryDirectory(dir="build") as folder,
    ):
        session = None
        if a.out:
            place = CONTROLLER if a.suite == "program" else None
            session = Session(
                a.out, a.cpu, copies.paths, a.exploratory, controller_cpu=place
            )
            session.metadata.update(python=sys.version, artifacts=artifacts)
        drive(session, a.suite, todo, copies, Path(folder))
        if session:
            session.finish()
        else:
            print(f"{a.suite}: every result of the patch equals that of stock CPython")


if __name__ == "__main__":
    main()
