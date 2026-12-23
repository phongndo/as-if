"""Time NumPy's accumulate along an axis that is not the last, with and without
numpy_accumulate/accumulate.patch.

See accumulate-plan.md. numpy_accumulate/build.sh builds the arms. Each arm runs in a
process of its own on the measuring CPU, and only one of them works at a time. --check
compares every result without timing. parts.py runs a session part by part.
"""

import argparse
import os
import re
import subprocess
import tempfile
from pathlib import Path

from fresh import fresh_libraries
from inference_wait import InferenceWait
from trial import Buffer, Session, digest

HERE = Path(__file__).parent
BUILD = Path("build/numpy")
FILES = Path("benchmarks/numpy_accumulate")
WORKER = FILES / "worker.py"
SOURCES = "accumulate.patch", "build.sh"  # of the libraries
SEEDS = (11, 29, 47)
LAYOUTS = ("", "-alt")
ARMS = ("stock", "lanes", "register", "both")
PAIRS = (("stock", "lanes"), ("register", "both"))
PARTS = {"calls": 6, "programs": 6}
# glibc gives freed memory back to the kernel, and how often depends on the arrays that a process
# had before. Then a call faults its pages in again, which can take as long as the call itself.
# With these limits a worker takes all arrays from its heap and keeps them.
MEMORY = {
    "MALLOC_MMAP_THRESHOLD_": str(1 << 30),
    "MALLOC_TRIM_THRESHOLD_": str(1 << 32),
}
# An arm may have more than FAULTS page faults in at most FEW of the 30 blocks of a comparison
FAULTS, FEW = 64, 3
NEW_PAGES = "cumsum-new-1500x2000"  # faults on purpose
# The calls that worker.py defines
WIDE = ["1000x32", "1000x1000", "1500x2000"]
SUITES = {
    "calls": [
        "cumsum-2x1000",
        "cumsum-10x100",
        "cumsum-100x32",
        "cumsum-1000x100",
        "cumsum-365x73x144",
        "cumsum-1024x1024",
        "cumsum-new-1500x2000",
        "cumsum-20x100000",
        *(f"{f}-{s}" for f in ("cumsum", "cumprod", "cummax") for s in WIDE),
        "cumsum-f4-1000x1000",
        *(f"cumsum-{t}-{n}x32" for t in ("f4", "i8", "m8") for n in (100, 1000)),
        "kept-1000x3",
        "kept-100000x3",
        "kept-1000x31",
        "kept-last-1000x1000",
        "kept-fortran-1000x1000",
        "kept-one-100000",
        "kept-one-10",
        "kept-small-10x12",
        "kept-small-3x3",
    ],
    "programs": [
        "integral-1080p",
        "integral-1080p-u1",
        "integral-512",
        "sauvola-720p",
        "trapezoid",
        "climate",
        "nancumsum",
        "frame-cumsum",
        "frame-cumsum-narrow",
        "frame-returns",
        "frame-drawdown",
    ],
}


def plan(suite, part=None):
    """Layouts of the library with their calls: those of one part, or all."""
    calls = SUITES[suite]
    if part is None:
        return [(alt, calls) for alt in LAYOUTS]
    each = PARTS[suite] // len(LAYOUTS)
    alt, piece = divmod(part, each)
    return [(LAYOUTS[alt], calls[piece::each])]


def check_build():
    """The stamp of the build. Refuses one that the present sources did not make."""
    lines = (BUILD / "sums").read_text().splitlines()
    sums = {name: want for want, name in map(str.split, lines)}
    names = {f"numpy-{arm}{alt}.so" for arm in ARMS for alt in LAYOUTS}
    if sums.keys() != names | {*SOURCES, "register.patch"}:
        raise ValueError("run numpy_accumulate/build.sh again")
    files = [(BUILD / name, want) for name, want in sums.items()]
    files += [(HERE / FILES.name / name, sums[name]) for name in SOURCES]
    for path, want in files:
        if digest(path.read_bytes()) != want:
            raise ValueError(f"{path} changed, run numpy_accumulate/build.sh again")
    return sums


def environment(site):
    return {
        "PYTHONPATH": str(site.resolve()),
        "PYTHONDONTWRITEBYTECODE": "1",
        "OPENBLAS_NUM_THREADS": "1",
        "PATH": "/nonexistent",
        **MEMORY,
    }


def versions():
    names = "numpy", "scipy", "pandas", "xarray", "skimage"
    code = f"import sys, {', '.join(names)}; print(sys.version.split()[0]);" + "".join(
        f"print('{n}', {n}.__version__);" for n in names
    )
    command = [str(BUILD / "python"), "-c", code]
    env = environment(BUILD / "site")
    return subprocess.check_output(command, env=env, text=True).splitlines()


def package(folder, library):
    """A copy of the NumPy package made of links, with another core library."""
    built = (BUILD / "site/numpy").resolve()
    (folder / "numpy/_core").mkdir(parents=True)
    for d in (built, built / "_core"):
        for f in d.iterdir():
            if f.name != "_core" and not f.name.startswith("_multiarray_umath."):
                (folder / f.relative_to(built.parent)).symlink_to(f)
    [stock] = (built / "_core").glob("_multiarray_umath.*.so")
    (folder / "numpy/_core" / stock.name).hardlink_to(library)
    return folder


class Worker:
    def __init__(self, site):
        self.process = subprocess.Popen(
            [str(BUILD / "python"), str(WORKER)],
            env=environment(site),
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            text=True,
        )
        found = Path(self.process.stdout.readline().strip())
        if found.parents[2] != site.resolve():
            raise ValueError(f"the worker runs {found}")

    def call(self, name, seed, repeats=1):
        print(name, seed, repeats, file=self.process.stdin, flush=True)
        line = self.process.stdout.readline()
        if not re.fullmatch(r"\d+ \d+ \d+ [0-9a-f]{64}\n", line):
            raise ValueError(f"{name}: the worker answered {line!r}")
        elapsed, wait, size, words = line.split()
        return int(elapsed), int(wait), int(size), words.encode()

    def faults(self):
        """Page faults of the process until now."""
        stat = Path(f"/proc/{self.process.pid}/stat").read_text()
        fields = stat.rsplit(")", 1)[1].split()
        return int(fields[7]) + int(fields[9])

    def close(self):
        self.process.stdin.close()
        if self.process.wait(timeout=60):
            raise ValueError("a worker failed")


def settled(name, faults):
    """Whether both arms kept their memory through the blocks of a comparison."""
    return name == NEW_PAGES or all(
        sum(n > FAULTS for n in blocks) <= FEW for blocks in faults.values()
    )


def compare(session, watch, calls, arms, label, seed):
    out = Buffer(64)
    for name in calls:
        *_, size, want = arms["stock"].call(name, seed)
        source = digest(f"{name} {seed}".encode() + WORKER.read_bytes())
        for base, new in PAIRS:
            faults = {base: [], new: []}

            def measure(arm, repeats, name=name, faults=faults):
                before = arms[arm].faults()
                elapsed, wait, _, out.view[:] = arms[arm].call(name, seed, repeats)
                faults[arm].append(arms[arm].faults() - before)
                if watch:
                    watch.sample(elapsed, wait)
                return elapsed

            if session:
                stats = session.pair(
                    label, seed, name, source, want, out, base, new, measure, units=size
                )
                # The blocks come last, after the calls that check and warm up
                blocks = 9 if session.exploratory else 30
                stats["faults"] = {arm: n[-blocks:] for arm, n in faults.items()}
                session.save()
                if not settled(name, stats["faults"]):
                    raise ValueError(f"{label} {name} seed {seed}: {stats['faults']}")
                continue
            for arm in (base, new):
                measure(arm, 1)
                if out.view != want:
                    raise ValueError(f"{label} {name} {arm} seed {seed}: other results")


def drive(session, watch, todo, arms):
    for alt, calls in todo:
        for seed in SEEDS:
            label = f"bench-accumulate{alt}"
            compare(session, watch, calls, arms[alt, seed], label, seed)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("suite", choices=SUITES)
    p.add_argument("--check", action="store_true")
    p.add_argument("--part", type=int, help="see parts.py")
    p.add_argument("--out", type=Path)
    p.add_argument("--cpu", type=int)
    p.add_argument("--exploratory", action="store_true")
    a = p.parse_args()
    if a.check == bool(a.out) or (a.out and a.cpu is None):
        p.error("use --check, or --out with --cpu")
    if a.part is not None and not 0 <= a.part < PARTS[a.suite]:
        p.error("no such part")
    todo = plan(a.suite, a.part)
    build = check_build()
    python = versions()
    libraries = {
        (arm, alt): BUILD / f"numpy-{arm}{alt}.so" for alt, _ in todo for arm in ARMS
    }
    with (
        fresh_libraries(libraries.values(), SEEDS) as copies,
        tempfile.TemporaryDirectory(dir="build") as folder,
    ):
        # They start before the session and end after it, because both take CPU time
        if a.cpu is not None:
            os.sched_setaffinity(0, {a.cpu})
        arms = {
            (alt, seed): {
                arm: Worker(
                    package(
                        Path(folder) / f"{arm}{alt}-{seed}",
                        copies.path(libraries[arm, alt], seed),
                    )
                )
                for arm in ARMS
            }
            for alt, _ in todo
            for seed in SEEDS
        }
        session = Session(a.out, a.cpu, copies.paths, a.exploratory) if a.out else None
        watch = None
        if session:
            reject = session.reject
            watch = InferenceWait(
                a.cpu, lambda why: reject(f"measuring thread contention: {why}")
            )
            session.metadata.update(
                python=python,
                build=build,
                memory=MEMORY,
                artifacts={str(WORKER): digest(WORKER.read_bytes())},
            )
        drive(session, watch, todo, arms)
        if session:
            watch.finish()
            session.metadata["workers"] = {
                "elapsed_ns": watch.total,
                "wait_ns": watch.stalled,
            }
            session.finish()
        else:
            print(f"{a.suite}: the patched builds return what stock NumPy returns")
        for workers in arms.values():
            for worker in workers.values():
                worker.close()


if __name__ == "__main__":
    main()
