"""Run the tracked StableHLO texts of kernels/tpu/hlo on a device and compare with the C functions.

The device gets the text of a function and of those that it calls, cut from the file, and a `main`
that calls it: nothing is traced again. The reference is the header of
the same function, compiled for the host here. Results are words, and two NaNs are equal. A lane
that a fast path leaves open must say so, and is counted.

    python3 tests/cross/tpu_hlo.py [--batches N] [--hard DIR] [--exhaustive] [--report FILE] [NAME...]

Each module also runs with one bit of one constant changed, until such a change gives a difference.
See docs/hlo.md.
"""

import argparse
import ctypes
import hashlib
import json
import os
import platform
import re
import resource
import subprocess
import sys
import tempfile
import threading
import time
from concurrent.futures import ThreadPoolExecutor
from importlib import metadata
from pathlib import Path

import jax  # ty: ignore[import-not-found]
import numpy as np  # ty: ignore[import-not-found]
from jaxlib import xla_client  # ty: ignore[import-not-found]

jax.config.update("jax_enable_x64", True)
ROOT = Path(__file__).resolve().parents[2]
WORD = {"!w": np.uint32, "!d": np.uint64, "!b": np.bool_}
FLAGS = ["-O2", "-march=native", "-ffp-contract=off", "-fno-fast-math"]

# What the arithmetic of the library means in C: the type of the result and the value.
PARTS = {
    "soft32_add": ("float", "F(0) + F(1)"), "soft32_sub": ("float", "F(0) - F(1)"),
    "soft32_mul": ("float", "F(0) * F(1)"), "soft32_div": ("float", "F(0) / F(1)"),
    "soft32_fma": ("float", "fmaf(F(0), F(1), F(2))"), "soft32_sqrt": ("float", "sqrtf(F(0))"),
    "soft32_lt": ("_Bool", "F(0) < F(1)"), "soft32_le": ("_Bool", "F(0) <= F(1)"), "soft32_eq": ("_Bool", "F(0) == F(1)"),
    "soft32_rint": ("float", "rintf(F(0))"), "soft32_floor": ("float", "floorf(F(0))"),
    "soft32_to_i32": ("uint32_t", "whole(F(0))"), "soft32_of_i32": ("float", "(float)(int32_t)U(0)"),
    "soft32_of_u32": ("float", "(float)U(0)"),
    "soft_add": ("double", "D(0) + D(1)"), "soft_sub": ("double", "D(0) - D(1)"), "soft_mul": ("double", "D(0) * D(1)"),
    "soft_div": ("double", "D(0) / D(1)"), "soft_fma": ("double", "fma(D(0), D(1), D(2))"), "soft_sqrt": ("double", "sqrt(D(0))"),
    "soft_lt": ("_Bool", "D(0) < D(1)"), "soft_le": ("_Bool", "D(0) <= D(1)"), "soft_eq": ("_Bool", "D(0) == D(1)"),
    "soft_rint": ("double", "rint(D(0))"), "soft_to_i64": ("uint64_t", "whole(D(0))"), "soft_to_i32": ("uint32_t", "whole(D(0))"),
    "soft_of_i64": ("double", "(double)(int64_t)V(0)"), "soft_of_u64": ("double", "(double)V(0)"),
    "soft_of_i32": ("double", "(double)(int32_t)U(0)"), "soft_of_u32": ("double", "(double)U(0)"),
    "soft_widen": ("double", "(double)F(0)"), "soft_narrow": ("float", "(float)D(0)"),
}  # fmt: skip
# C has no value for these on an infinity or a NaN.
FINITE = ("soft32_to_i32", "soft_to_i64", "soft_to_i32")


def found(pattern, text):
    m = re.search(pattern, text)
    if m is None:
        raise ValueError(f"no {pattern}")
    return m.groups()


class Text:
    """A function of a library file. The device gets the whole file and a `main` that calls it."""

    def __init__(self, library, label, lanes):
        if lanes:
            # The number of lanes is in the names of the types at the head of the file, and only there.
            library = re.sub(r"(?m)^(!\w+ = tensor<)\d+x", rf"\g<1>{lanes}x", library)
        self.library, self.label = library, label
        m = re.fullmatch(r"as_if_(\w+?)_cr(?:_(\d+))?", label)
        self.function, self.fuel = m.groups() if m else (label, None)
        self.name = self.function + (f".{self.fuel}" if self.fuel else "")
        arguments, results = found(
            rf"func\.func private @{label}\((.*?)\) -> \(?(.*?)\)? \{{\n", library
        )
        self.types = re.findall(r"![a-z]+", arguments), re.findall(r"![a-z]+", results)
        self.args, self.results = ([WORD[t] for t in ts] for ts in self.types)
        self.lanes = int(*found(r"!d = tensor<(\d+)xui64>", library))

    def program(self, library=None):
        ins, outs = (", ".join(ts) for ts in self.types)
        outs = outs if len(self.results) == 1 else f"({outs})"
        n = len(self.results)
        names = "%r" if n == 1 else ", ".join(f"%r#{i}" for i in range(n))
        return self.needed(library or self.library) + (
            f"\nfunc.func public @main({', '.join(f'%x{i}: {t}' for i, t in enumerate(self.types[0]))}) -> {outs} {{\n"
            f"  %r{'' if n == 1 else f':{n}'} = func.call @{self.label}({', '.join(f'%x{i}' for i in range(len(self.args)))}) : ({ins}) -> {outs}\n"
            f"  return {names} : {outs.strip('()')}\n}}\n"
        )

    def compile(self, library=None):
        device = jax.devices()[0]
        return device.client.compile_and_load(
            self.program(library),
            xla_client.DeviceList((device,)),
            xla_client.CompileOptions(),
        )

    def reached(self, library=None):
        """The spans of the functions that this one needs, in the order of the file."""
        library = library or self.library
        span = {
            m[1]: m.span()
            for m in re.finditer(
                r"^func\.func private @(\w+)\(.*?^\}\n",
                library,
                re.DOTALL | re.MULTILINE,
            )
        }
        if library is self.library:
            self.span = span
        todo, seen = [self.label], set()
        while todo:
            f = todo.pop()
            if f not in seen:
                seen.add(f)
                todo += re.findall(r"func\.call @(\w+)\(", library[slice(*span[f])])
        return sorted(span[f] for f in seen)

    def size(self):
        """The number of operations when every call is replaced by its function."""
        inside = {}

        def lines(f):
            if f not in inside:
                a, b = self.span[f]
                body = self.library[a:b]
                inside[f] = (
                    body.count("\n")
                    - 3
                    + sum(lines(g) for g in re.findall(r"func\.call @(\w+)\(", body))
                )
            return inside[f]

        return lines(self.label)

    def needed(self, library):
        """The head of the file and these functions, character for character."""
        head = library[: library.index("\nfunc.func ")]
        return head + "\n" + "\n".join(library[a:b] for a, b in self.reached(library))


def libraries(paths, lanes):
    for path in paths:
        text = path.read_text()
        for label in re.findall(r"^func\.func private @(\w+)\(", text, re.MULTILINE):
            if label.startswith("as_if_") or label in PARTS:
                yield Text(text, label, lanes)


def execute(program, columns):
    """The value and whether the lane is decided."""
    device = jax.devices()[0]
    out = program.execute_sharded([jax.device_put(c, device) for c in columns])
    out = [np.asarray(x[0]) for x in out.disassemble_into_single_device_arrays()]
    return (out[1], out[0]) if len(out) == 2 else (out[0], np.ones(len(out[0]), bool))


def reference(texts, folder):
    """The C functions as a shared library."""
    parts = [
        f"ENTRY({n}, {', '.join(PARTS[n])})\n"
        for n in sorted({t.function for t in texts} & set(PARTS))
    ]
    kinds = {
        t.function: ("D" if t.args[0] is np.uint64 else "F") + str(len(t.args))
        for t in texts
        if t.function not in PARTS
    }
    (folder / "entries.h").write_text(
        "".join(parts + [f"{k}({n})\n" for n, k in sorted(kinds.items())])
    )
    headers = {f"kernels/math64/{n}.h" for n in kinds}
    headers = {
        h if (ROOT / h).exists() else "kernels/x86_64/math_core_cr.h" for h in headers
    }
    (folder / "headers.h").write_text(
        "".join(f'#include "{h}"\n' for h in sorted(headers))
    )
    out = folder / "reference.so"
    cc = os.environ.get("CC", "cc")
    source = ROOT / "tests/cross/tpu_reference.c"
    subprocess.run(
        [
            cc,
            *FLAGS,
            "-w",
            "-shared",
            "-fPIC",
            "-pthread",
            f"-I{ROOT}",
            f"-I{folder}",
            source,
            "-lm",
            "-o",
            out,
        ],
        check=True,
    )
    version = subprocess.run(
        [cc, "--version"], capture_output=True, text=True, check=True
    ).stdout.splitlines()[0]
    return ctypes.CDLL(str(out)), f"{version} {' '.join(FLAGS)}"


def call(library, name, columns, kind):
    out = np.empty(len(columns[0]), kind)
    pointers = (ctypes.c_void_p * len(columns))(*(c.ctypes.data for c in columns))
    getattr(library, f"ref_{name}")(
        ctypes.c_long(len(out)), pointers, out.ctypes.data_as(ctypes.c_void_p)
    )
    return out


def top(x):
    """0 for a finite word, 2 for an infinity and 3 for a NaN."""
    inf, sign = (
        (np.uint32(0x7F800000), np.uint32(1 << 31))
        if x.dtype == np.uint32
        else (np.uint64(0x7FF << 52), np.uint64(1 << 63))
    )
    x = x & (sign - x.dtype.type(1))
    return np.where(x < inf, 0, np.where(x == inf, 2, 3))


def nan(x):
    return np.zeros(len(x), bool) if x.dtype == np.bool_ else top(x) == 3


def edges(kind):
    """The edges of tests/kernels/math64/check.h with their neighbors and both signs."""
    bits = 32 if kind is np.uint32 else 64
    text = (ROOT / "tests/kernels/math64/check.h").read_text()
    (row,) = found(rf"(?s)EDGES{bits}\[\] = \{{(.*?)\}};", text)
    e = np.array(
        [int(v, 0) for v in row.replace("\n", " ").split(",") if v.strip()], kind
    )
    e = np.unique(
        np.concatenate([e + kind(d) for d in (0, 1, 2)] + [e - kind(d) for d in (1, 2)])
    )
    e &= kind((1 << (bits - 1)) - 1)
    return np.unique(np.concatenate([e, e | kind(1 << (bits - 1))]))


def edge_rows(t, rng):
    e = [edges(k) for k in t.args]
    if len(e) == 1:
        return e
    if len(e) == 2:
        few = [x[rng.permutation(len(x))[:900]] for x in e]
        return [np.repeat(few[0], len(few[1])), np.tile(few[1], len(few[0]))]
    return [rng.choice(x, 1 << 19) for x in e]


def random_rows(t, n, rng):
    """A third uniform words, a third near 1, and for more than one argument a third close to the first."""
    out = []
    for i, kind in enumerate(t.args):
        bits, p, bias = (32, 23, 127) if kind is np.uint32 else (64, 52, 1023)
        x = rng.integers(0, 1 << bits, n, dtype=kind)
        near = rng.integers(bias - 60, bias + 12, n, dtype=kind) << kind(p)
        y = (x & kind((1 << (bits - 1)) | ((1 << p) - 1))) | near
        way = np.arange(n) % 3
        x = np.where(way == 0, x, y)
        if i:
            shift = rng.integers(0, 6, n, dtype=kind) << kind(p)
            x = np.where(
                way == 2,
                (out[0] ^ (x & kind((1 << (bits - 1)) | ((1 << p) - 1)))) - shift,
                x,
            )
        out.append(x)
    return out


def fill(columns, n):
    """Repeat the rows until they fill the lanes."""
    return [np.resize(c, n) for c in columns]


class Compiler:
    """Compiles programs at the same time as long as their operations add up to less than a limit.

    The host needs memory for a compilation, and 20 large ones took more than 47 GB."""

    def __init__(self, jobs, load):
        self.pool, self.limit, self.load = ThreadPoolExecutor(jobs), load, 0
        self.change = threading.Condition()

    def run(self, t, library):
        n = min(t.size(), self.limit)
        with self.change:
            self.change.wait_for(lambda: self.load + n <= self.limit)
            self.load += n
        try:
            start = time.monotonic()
            return t.compile(library), round(time.monotonic() - start, 1)
        finally:
            with self.change:
                self.load -= n
                self.change.notify_all()

    def submit(self, t, library=None):
        return self.pool.submit(self.run, t, library)


def memory():
    """The largest and the present memory of this process on the host, in GB."""
    top = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    now = Path("/proc/self/statm")
    now = (
        int(now.read_text().split()[1]) * resource.getpagesize() if now.exists() else 0
    )
    return round(top * (1 if sys.platform == "darwin" else 1024) / 1e9, 1), round(
        now / 1e9, 1
    )


class Run:
    def __init__(self, t, library, report, compiler, program):
        self.t, self.library, self.compiler = t, library, compiler
        self.row = report.setdefault(
            t.name, {"lanes": t.lanes, "operations": t.size(), "parts": {}}
        )
        self.program, self.row["compile seconds"] = program.result()
        self.digest = hashlib.sha256()

    def compare(self, columns, program=None):
        got, sure = execute(program or self.program, columns)
        want = call(self.library, self.t.function, columns, self.t.results[-1])
        if self.t.function in FINITE:
            sure = sure & (top(columns[0]) < 2)
        return got, want, sure, sure & (got != want) & ~(nan(got) & nan(want))

    def rows(self, label, columns):
        part = self.row["parts"].setdefault(
            label, {"rows": 0, "wrong": 0, "open": 0, "seconds": 0.0}
        )
        total = len(columns[0])
        for i in range(0, total, self.t.lanes):
            block = [c[i : i + self.t.lanes] for c in columns]
            count = len(block[0])
            start = time.monotonic()
            block = fill(block, self.t.lanes)
            got, want, sure, bad = self.compare(block)
            part["seconds"] = round(part["seconds"] + time.monotonic() - start, 3)
            part["rows"] += count
            part["open"] += int((~sure[:count]).sum())
            part["wrong"] += int(bad[:count].sum())
            self.digest.update(np.where(nan(got), 0, got)[:count].tobytes())
            for k in np.flatnonzero(bad[:count])[
                : max(0, 3 - len(part.get("examples", [])))
            ]:
                part.setdefault("examples", []).append(
                    [
                        *(hex(int(c[k])) for c in block),
                        "got",
                        hex(int(got[k])),
                        "want",
                        hex(int(want[k])),
                    ]
                )

    def planted(self, columns, rng, tries=30):
        """Flip one bit of a constant of the text. True if one of the first `tries` changes shows."""
        t = self.t
        before = int((~self.compare(columns)[2]).sum())
        spots = []
        for a, b in t.reached():
            for m in re.finditer(
                r"dense<(\[?)([^>]*)> : (!|tensor<\d+x)", t.library[a:b]
            ):
                spots += [
                    (w[0], a + m.start(2) + w.start())
                    for w in re.finditer(r"\w+", m[2])
                    if w[0][0].isdigit()
                ]
        found = self.row["planted: constant, bit, wrong, open"] = []
        order = rng.permutation(len(spots))[:tries]
        for some in np.split(order, range(2, len(order), 2)):
            jobs = []
            for i in some:
                word, at = spots[i]
                bit = int(rng.integers(0, max(1, int(word, 0).bit_length() - 1)))
                text = (
                    t.library[:at]
                    + hex(int(word, 0) ^ 1 << bit)
                    + t.library[at + len(word) :]
                )
                jobs.append((word, bit, self.compiler.submit(t, text)))
            for word, bit, program in jobs:
                _, _, sure, bad = self.compare(columns, program.result()[0])
                found.append([word, bit, int(bad.sum()), int((~sure).sum())])
            if any(w or o > 4 * before + 100 for *_, w, o in found):
                return True
        return False


def environment():
    device = jax.devices()[0]
    env = {
        "device": device.device_kind, "platform": device.platform, "runtime": device.client.platform_version,
        "host": f"{platform.system()} {platform.machine()}", "XLA_FLAGS": os.environ.get("XLA_FLAGS", ""),
        "LIBTPU_INIT_ARGS": os.environ.get("LIBTPU_INIT_ARGS", ""),
    }  # fmt: skip
    for package in ("jax", "jaxlib", "libtpu", "numpy"):
        try:
            env[package] = metadata.version(package)
        except metadata.PackageNotFoundError:
            env[package] = None
    return env


def fresh(args, texts):
    """Each function in a process of its own, for `args.fresh` seconds at most, and one report.

    The compiler of the TPU keeps about 1 GB of the host's memory for each program."""
    total, late, killed, failed, began = {}, [], [], [], time.monotonic()
    options = []
    for name in (
        "dir",
        "hard",
        "lanes",
        "batches",
        "patience",
        "jobs",
        "load",
        "planted",
        "seed",
    ):
        if (value := getattr(args, name)) is not None:
            options += [f"--{name}", str(value)]
    options += ["--exhaustive"] * args.exhaustive
    with tempfile.TemporaryDirectory() as tmp:
        for t in texts:
            if time.monotonic() - began > args.limit:
                late.append(t.name)
                continue
            path = Path(tmp) / f"{t.name}.json"
            command = [
                sys.executable,
                "-u",
                __file__,
                *options,
                "--report",
                str(path),
                t.name,
            ]
            try:
                run = subprocess.run(
                    command,
                    capture_output=True,
                    text=True,
                    timeout=args.fresh,
                    check=False,
                )
                code = run.returncode
                print(
                    *(x for x in run.stdout.splitlines() if x.startswith(t.name)),
                    sep="\n",
                    flush=True,
                )
            except subprocess.TimeoutExpired:
                code = "the time limit"
            one = json.loads(path.read_text()) if path.exists() else None
            if code not in (0, 1) or one is None:
                killed.append(t.name)
                print(f"{t.name:12} no result, ended with {code}", flush=True)
                continue
            if code:
                failed.append(t.name)
            total = total or {**one, "not run": {"on all inputs": []}}
            if any(one[k] != total[k] for k in ("environment", "seed", "files")):
                raise SystemExit("the runs do not belong together")
            total["modules"] |= one["modules"]
            total["not run"]["on all inputs"] += one["not run"]["on all inputs"]
            total["not run"] |= {
                "after the time limit": late,
                "without a result": killed,
            }
            if args.report:
                args.report.write_text(json.dumps(total, indent=1) + "\n")
    for why, names in {
        "after the time limit": late,
        "without a result": killed,
    }.items():
        print(f"not run, {why}:", *names or ["none"])
    print("failed:", *failed or ["none"])
    if args.report and total:
        args.report.write_text(json.dumps(total, indent=1) + "\n")
    return int(bool(failed or killed))


def main():
    ap = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    ap.add_argument("names", nargs="*")
    ap.add_argument("--dir", type=Path, default=ROOT / "kernels/tpu/hlo")
    ap.add_argument("--hard", type=Path, help="files NAME.bin of tpu_lists.py")
    ap.add_argument(
        "--lanes", type=int, help="a number of lanes other than the one of the file"
    )
    ap.add_argument("--batches", type=int, default=2)
    ap.add_argument(
        "--exhaustive",
        action="store_true",
        help="all 2^32 words of the functions of one binary32",
    )
    ap.add_argument(
        "--patience",
        type=float,
        default=1e9,
        help="seconds for all words of one function",
    )
    ap.add_argument(
        "--parts",
        action="store_true",
        help="the arithmetic of the libraries instead of the functions",
    )
    ap.add_argument(
        "-j", "--jobs", type=int, default=2, help="programs to compile at the same time"
    )
    ap.add_argument(
        "--load", type=int, default=40000, help="operations to compile at the same time"
    )
    ap.add_argument(
        "--planted", type=int, default=1 << 60, help="change no larger function"
    )
    ap.add_argument("--report", type=Path)
    ap.add_argument(
        "--limit",
        type=float,
        default=1e9,
        help="start no function after this number of seconds",
    )
    ap.add_argument(
        "--largest",
        type=int,
        default=1 << 60,
        help="leave out functions with more operations",
    )
    ap.add_argument("--seed", type=int, default=20261224)
    ap.add_argument(
        "--fresh",
        type=float,
        help="a process for each function, killed after this number of seconds",
    )
    args = ap.parse_args()
    paths = sorted(args.dir.glob("*.mlir"))
    texts = [
        t
        for t in libraries(paths, args.lanes)
        if not args.names or t.name in args.names
    ]
    if not args.names:
        texts = [t for t in texts if (t.function in PARTS) == args.parts]
    for t in texts:
        t.reached()
    texts = sorted(texts, key=Text.size)
    large = [t.name for t in texts if t.size() > args.largest]
    texts = [t for t in texts if t.size() <= args.largest]
    if not texts or (args.names and len(texts) != len(args.names)):
        raise SystemExit(f"no text for {set(args.names) - {t.name for t in texts}}")
    if args.fresh:
        return fresh(args, texts)
    report = {
        "environment": environment(),
        "seed": args.seed,
        "files": {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in paths},
        "modules": {},
    }
    failed, late, skipped, began = [], [], [], time.monotonic()
    report["not run"] = {
        "after the time limit": late,
        "too large": large,
        "on all inputs": skipped,
    }

    def save():
        if args.report:
            args.report.write_text(json.dumps(report, indent=1) + "\n")

    compiler = Compiler(args.jobs, args.load)
    with tempfile.TemporaryDirectory() as tmp:
        library, report["environment"]["reference"] = reference(texts, Path(tmp))
        print(json.dumps(report["environment"], indent=1), flush=True)
        programs = {}
        for k, t in enumerate(texts):
            if time.monotonic() - began > args.limit:
                late += [t.name for t in texts[k:]]
                break
            for i in range(k, min(k + args.jobs + 1, len(texts))):
                if i not in programs:
                    programs[i] = compiler.submit(texts[i])
            program, programs[k] = programs[k], None
            rng = np.random.Generator(np.random.PCG64([args.seed, *t.name.encode()]))
            try:
                run = Run(t, library, report["modules"], compiler, program)
                random = random_rows(t, t.lanes, rng)
                edge = edge_rows(t, rng)
                run.rows("edges", edge)
                run.rows("random", random)
                for _ in range(args.batches - 1):
                    run.rows("random", random_rows(t, t.lanes, rng))
                hard = args.hard / f"{t.function}.bin" if args.hard else None
                if hard and hard.exists():
                    words = np.fromfile(hard, "<u8").reshape(len(t.args), -1)
                    run.rows("hard", [w.astype(k) for w, k in zip(words, t.args)])
                part = run.row["parts"]["random"]
                expected = round(part["seconds"] / part["rows"] * 2**32)
                if (
                    args.exhaustive
                    and t.args == [np.uint32]
                    and expected > args.patience
                ):
                    run.row["not run on all inputs, seconds expected"] = expected
                    skipped.append(t.name)
                elif args.exhaustive and t.args == [np.uint32]:
                    for i in range(0, 1 << 32, t.lanes):
                        run.rows(
                            "all 2^32",
                            [
                                np.arange(i, i + t.lanes, dtype=np.uint64).astype(
                                    np.uint32
                                )
                            ],
                        )
                mixed = fill(
                    [
                        np.concatenate([a[: t.lanes // 2], b])
                        for a, b in zip(edge, random)
                    ],
                    t.lanes,
                )
                caught = t.size() > args.planted or run.planted(mixed, rng)
            except Exception as error:  # noqa: BLE001
                print(
                    f"{t.name:12} FAILED {type(error).__name__}: {str(error)[:600]}",
                    flush=True,
                )
                report["modules"].setdefault(t.name, {})["error"] = (
                    f"{type(error).__name__}: {str(error)[:600]}"
                )
                failed.append(t.name)
                continue
            run.row["results sha256"] = run.digest.hexdigest()
            run.row["host memory, most and now, GB"] = memory()
            parts = run.row["parts"]
            if not caught or any(p["wrong"] for p in parts.values()):
                failed.append(t.name)
            line = "; ".join(
                f"{k} {p['rows']} wrong {p['wrong']} open {p['open']} {p['seconds']}s"
                for k, p in parts.items()
            )
            last = max(
                run.row.get("planted: constant, bit, wrong, open", [[]]),
                key=lambda x: x[2:],
            )
            print(f"{t.name:12} {t.size()} operations, compiled in {run.row['compile seconds']}s; {line}; "
                  f"planted {last}{'' if caught else ' NOT CAUGHT'}; {memory()} GB", flush=True)  # fmt: skip
            for p in parts.values():
                for e in p.get("examples", []):
                    print("   ", *e)
            save()
    save()
    compiler.pool.shutdown(wait=False, cancel_futures=True)
    for why, names in report["not run"].items():
        print(f"not run, {why}:", *names or ["none"])
    print("failed:", *failed or ["none"])
    return int(bool(failed))


if __name__ == "__main__":
    sys.exit(main())
