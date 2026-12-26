"""Time NumPy's stable argsort and its sort of bytes with and without the patches.

See argsort-plan.md. numpy_argsort/build.sh builds the arms. Each library runs in a process
of its own on the measuring CPU, and only one of them works at a time. --check compares
every result without timing. parts.py runs a session part by part.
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
BUILD = Path("build/numpy-argsort")
FILES = Path("benchmarks/numpy_argsort")
WORKER = FILES / "worker.py"
# What the libraries are made from
SOURCES = (
    "argsort.patch",
    "bytesort.patch",
    "build.sh",
    "layout.py",
    "requirements.txt",
)
SEEDS = (11, 29, 47)
LAYOUTS = ("", "-alt")
LIBRARIES = ("stock", "radix")
# glibc keeps what a worker frees, or gives back every block of 128 KiB or more
KEEP = {
    "MALLOC_MMAP_THRESHOLD_": str(1 << 30),
    "MALLOC_TRIM_THRESHOLD_": str(1 << 32),
}
GIVE = {
    "MALLOC_MMAP_THRESHOLD_": str(1 << 17),
    "MALLOC_TRIM_THRESHOLD_": str(1 << 17),
}
MEMORY = {"keep": KEEP, "give": GIVE}
# An arm may have more than FAULTS page faults in at most FEW of the blocks of a comparison
FAULTS, FEW = 64, 3
# An arm is a process and a way to sort. A process is a library and its environment.
NO_AVX512 = "X86_V4 AVX512_ICL AVX512_SPR"
PROCESSES = {
    "stock": ("stock", KEEP),
    "radix": ("radix", KEEP),
    "avx2": ("stock", {**KEEP, "NPY_DISABLE_CPU_FEATURES": NO_AVX512}),
    "new-stock": ("stock", GIVE),
    "new-radix": ("radix", GIVE),
}
ARMS = {
    "stock": ("stock", "stable"),
    "radix": ("radix", "stable"),
    "default": ("stock", "default"),
    "avx2": ("avx2", "default"),
    "polars": ("stock", "polars"),
    "existing": ("stock", "existing"),
}
PARTS = {"calls": 32, "programs": 26, "bytes": 8}
# The calls that worker.py defines
CHANGED = [
    *(f"argsort-{k}-1000000" for k in ("f8", "i8", "f4", "i4", "M8")),
    "argsort-f8-4000000",
    *(f"argsort-{k}-1000000" for k in ("few", "far", "nan")),
    *(f"argsort-{k}-100000" for k in ("f8", "i8")),
    *(f"rows-f8-{n}" for n in (512, 1000, 10_000)),
    "rows-i4-1000",
    *(f"arrays-f8-{n}" for n in (512, 1000)),
    "descending-f8-1000000",
    "lexsort-2-100000",
    "lexsort-2-1000000",
    "lexsort-3-1000000",
    "unique-index-1000000",
    "unique-inverse-100000",
]
# 8-bit integers. Their default sort changes, so the arms of the other suites do not fit
BYTES = [
    *(f"bytes-random-{n}" for n in (192, 1000, 100_000, 10_000_000)),
    *(f"bytes-sorted-{n}" for n in (192, 1000, 100_000)),
    *(f"bytes-{k}-100000" for k in ("signed", "bool", "few", "equal", "reversed")),
    "image-sort-rows",
    "image-unique-counts",
    "image-sort-columns",
]
BYTES_KEPT = [f"bytes-{k}-{n}" for k in ("random", "sorted") for n in (10, 50, 96)]
# Hardly touched by the patch, and unsteady in stock too: reported, they decide nothing
CONTROLS = ["bytes-sorted-50", "bytes-sorted-96"]
# The plan's class of nearly sorted input, on which the patch is slower
NEARLY = [
    *(f"rows-{k}-1000" for k in ("shuffled", "jitter", "swapped", "tail")),
    "rows-parts-5000",
    *(f"rows-organ-{n}" for n in (512, 1000, 5000)),
]
# Calls that get new memory from the system each time, as the first call of a program does
NEW = [
    *(f"new-argsort-{k}-1000000" for k in ("f8", "far", "sorted", "shuffled")),
    "new-lexsort-2-1000000",
    "new-rows-tail-1000",
    "new-rows-parts-5000",
]
KEPT = [  # by the patches, for timsort and quicksort
    *NEARLY,
    *(f"rows-f8-{n}" for n in (10, 50, 200, 300, 511)),
    *(f"rows-sorted-{n}" for n in (10, 50, 200, 300, 512, 1000)),
    *(f"arrays-f8-{n}" for n in (10, 200, 300)),
    *(f"arrays-sorted-{n}" for n in (10, 300, 512, 1000)),
    *(f"rows-reversed-{n}" for n in (300, 1000)),
    *(f"rows-{k}-1000" for k in ("equal", "ties", "uneven")),
    *(f"rows-halves-{n}" for n in (300, 512, 2000)),
    *(f"argsort-{k}-100000" for k in ("sorted", "reversed", "equal", "ties", "jitter")),
    *(
        f"argsort-{k}-100000"
        for k in ("swapped", "tail", "halves", "uneven", "shuffled")
    ),
    *(f"argsort-{k}-1000000" for k in ("sorted", "reversed", "shuffled")),
    "intersect1d-1000000",
    *BYTES_KEPT,
]
SUITES = {
    "calls": CHANGED + [name for name in KEPT if name not in BYTES_KEPT] + NEW,
    "bytes": BYTES + BYTES_KEPT,
    "programs": [
        "frame-group-x-1000",
        "frame-group-x-100000",
        "frame-group-x-1000000",
        "frame-x-y-1000000",
        "frame-sensor-time-1000000",
        "frame-x-1000000",
        "frame-ready-1000000",
        "frame-index-1000000",
        "roc-auc-100000",
        "roc-auc-1000000",
        "average-precision-1000000",
        "sum-duplicates-1000000",
        "kendalltau-100000",
    ],
}
# Calls whose keys are all different, so that the default argsort must give the same answer
UNSTABLE = [
    "argsort-f8-1000000",
    "argsort-i8-1000000",
    "argsort-M8-1000000",
    "argsort-f8-4000000",
    "argsort-f8-100000",
    "rows-f8-1000",
]
POLARS = ["frame-group-x-100000", "frame-group-x-1000000", "frame-x-y-1000000"]
POLARS += ["frame-sensor-time-1000000"]
# NumPy has a radix sort of bytes, which kind="stable" selects
EXISTING = [name for name in BYTES if name.startswith("bytes-")] + [
    "image-sort-rows",
    "image-sort-columns",
]


def baselines(name):
    """What the patched library is compared with in a call."""
    more = ["default", "avx2"] * (name in UNSTABLE) + ["polars"] * (name in POLARS)
    more += ["existing"] * (name in EXISTING)
    return ["stock", *more]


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
    names = {f"numpy-{arm}{alt}.so" for arm in LIBRARIES for alt in LAYOUTS}
    if sums.keys() != names | {*SOURCES, "compiler"}:
        raise ValueError("run numpy_argsort/build.sh again")
    files = [(BUILD / name, want) for name, want in sums.items()]
    files += [(HERE / FILES.name / name, sums[name]) for name in SOURCES]
    for path, want in files:
        if digest(path.read_bytes()) != want:
            raise ValueError(f"{path} changed, run numpy_argsort/build.sh again")
    return sums


def environment(site, more):
    return {
        "PYTHONPATH": str(site.resolve()),
        "PYTHONDONTWRITEBYTECODE": "1",
        "OMP_NUM_THREADS": "1",
        "OPENBLAS_NUM_THREADS": "1",
        "POLARS_MAX_THREADS": "1",
        "PATH": "/nonexistent",
        **more,
    }


def versions():
    names = "numpy", "scipy", "pandas", "sklearn", "polars"
    code = f"import sys, {', '.join(names)}; print(sys.version.split()[0]);" + "".join(
        f"print('{n}', {n}.__version__);" for n in names
    )
    command = [str(BUILD / "venv/bin/python"), "-c", code]
    env = environment(BUILD / "site", KEEP)
    lines = subprocess.check_output(command, env=env, text=True).splitlines()
    return [*lines, (BUILD / "compiler").read_text().strip()]


def package(folder, library):
    """A copy of the NumPy package made of links, with another core library."""
    built = (BUILD / "site/numpy").resolve()
    (folder / "numpy/_core").mkdir(parents=True)
    for d in (built, built / "_core"):
        for f in d.iterdir():
            if f.name != "_core" and not f.name.startswith("_multiarray_umath."):
                (folder / f.relative_to(built.parent)).symlink_to(f)
    [own] = (built / "_core").glob("_multiarray_umath.*.so")
    (folder / "numpy/_core" / own.name).hardlink_to(library)
    return folder


class Worker:
    def __init__(self, site, more):
        self.process = subprocess.Popen(
            [str(BUILD / "venv/bin/python"), str(WORKER)],
            env=environment(site, more),
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            text=True,
        )
        if self.process.stdin is None or self.process.stdout is None:
            raise RuntimeError("missing worker pipes")
        self.requests = self.process.stdin
        self.replies = self.process.stdout
        found = Path(self.replies.readline().strip())
        if found.parents[2] != site.resolve():
            raise ValueError(f"the worker runs {found}")

    def call(self, name, how, seed, repeats=1):
        print(name, how, seed, repeats, file=self.requests, flush=True)
        line = self.replies.readline()
        if not re.fullmatch(r"\d+ \d+ [0-9a-f]{64}\n", line):
            raise ValueError(f"{name}: the worker answered {line!r}")
        elapsed, wait, words = line.split()
        return int(elapsed), int(wait), words.encode()

    def faults(self):
        """Page faults of the process until now."""
        stat = Path(f"/proc/{self.process.pid}/stat").read_text()
        fields = stat.rsplit(")", 1)[1].split()
        return int(fields[7]) + int(fields[9])

    def close(self):
        self.requests.close()
        if self.process.wait(timeout=60):
            raise ValueError("a worker failed")


def settled(name, faults):
    """Whether both arms kept their memory through the blocks, or had new memory in all."""
    if name in NEW:
        return all(n > FAULTS for blocks in faults.values() for n in blocks)
    return all(sum(n > FAULTS for n in blocks) <= FEW for blocks in faults.values())


def compare(session, watch, calls, workers, label, seed):
    out = Buffer(64)
    for name in calls:
        kind = "new-" * (name in NEW)
        # Both make one call, so that their heaps stay in step
        *_, other = workers[f"{kind}radix"].call(name, "stable", seed)
        *_, want = workers[f"{kind}stock"].call(name, "stable", seed)
        if other != want:
            raise ValueError(f"{label} {name} seed {seed}: other results")
        source = digest(f"{name} {seed}".encode() + WORKER.read_bytes())
        for base in baselines(name):
            faults = {base: [], "radix": []}

            def measure(arm, repeats, name=name, kind=kind, faults=faults):
                process, how = ARMS[arm]
                worker = workers[kind + process]
                before = worker.faults()
                elapsed, wait, out.view[:] = worker.call(name, how, seed, repeats)
                faults[arm].append(worker.faults() - before)
                if watch:
                    watch.sample(elapsed, wait)
                return elapsed

            if session:
                pair = base, "radix", measure
                stats = session.pair(
                    label, seed, name, source, want, out, *pair, units=1
                )
                # The blocks come last, after the calls that check and warm up
                blocks = 9 if session.exploratory else 30
                stats["faults"] = {arm: n[-blocks:] for arm, n in faults.items()}
                session.save()
                if not settled(name, stats["faults"]):
                    raise ValueError(f"{label} {name} seed {seed}: {stats['faults']}")
                continue
            for arm in (base, "radix"):
                measure(arm, 1)
                if out.view != want:
                    raise ValueError(f"{label} {name} {arm} seed {seed}: other results")


def drive(session, watch, todo, workers):
    for alt, calls in todo:
        for seed in SEEDS:
            label = f"bench-argsort{alt}"
            compare(session, watch, calls, workers[alt, seed], label, seed)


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
        (x, alt): BUILD / f"numpy-{x}{alt}.so" for alt, _ in todo for x in LIBRARIES
    }
    with (
        fresh_libraries(libraries.values(), SEEDS) as copies,
        tempfile.TemporaryDirectory(dir="build") as folder,
    ):
        # They start before the session and end after it, because both take CPU time
        if a.cpu is not None:
            os.sched_setaffinity(0, {a.cpu})
        workers = {
            (alt, seed): {
                name: Worker(
                    package(
                        Path(folder) / f"{name}{alt}-{seed}",
                        copies.path(libraries[library, alt], seed),
                    ),
                    more,
                )
                for name, (library, more) in PROCESSES.items()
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
        drive(session, watch, todo, workers)
        if session:
            if watch is None:
                raise RuntimeError("session ended without a worker wait monitor")
            watch.finish()
            session.metadata["workers"] = {
                "elapsed_ns": watch.total,
                "wait_ns": watch.stalled,
            }
            session.finish()
        else:
            print(f"{a.suite}: the patched NumPy returns what every baseline returns")
        for each in workers.values():
            for worker in each.values():
                worker.close()


if __name__ == "__main__":
    main()
