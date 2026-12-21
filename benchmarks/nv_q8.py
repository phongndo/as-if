"""Matched raw dot comparison on the six specified Inkling captures."""

import argparse
import ctypes as ct
import hashlib
import os
import shutil
from pathlib import Path
from typing import TYPE_CHECKING

from paired_evidence import counters
from reference_import import references
from trial import Buffer, Session, command, digest

if TYPE_CHECKING:
    from tests.inference.inkling import ggml_probe, q8_ref, test_q8
    from tests.inference.inkling.state import require
else:
    with references(
        "inference/inkling",
        "ggml_probe",
        "q8_ref",
        "project",
        "state",
        "test_state",
        "controls",
        "test_q8",
    ):
        import ggml_probe
        import q8_ref
        import test_q8
        from state import require

SEEDS = {11: 12, 29: 14, 47: 17}
ROWS = 2304
LAYOUTS = ("nvq", "nvq-alt")
ARMS = ("ggml", "x86", "pack", "half", "lift")
BACKEND = "4d3ca8ed63e17340d8bd2364b5819a5e6598d50960b5c801dc86ef382a56e857"
BASE = "458a43fdf8ce14b2a6c1665cc8d044ae7e2f0d08f495a8ac78d7d9367949a78e"
DRIVER = "benchmarks/nv_q8.py"
ORACLES = (
    "q8_ref.py",
    "test_q8.py",
    "ggml_probe.py",
    "project.py",
    "state.py",
    "test_state.py",
    "controls.py",
)
LIBS = {name: Path(f"build/{name}.so") for name in LAYOUTS}
PTR = ct.c_void_p
SIZES = [ct.c_uint, ct.c_uint]
SIGNATURE = [PTR] * 5 + SIZES


def schedule():
    for seed in SEEDS:
        for projection in ("up", "down"):
            for case, copies, src, dst in (
                ("hot", 1, "ggml", "x86"),
                ("pack", 1, "ggml", "pack"),
                ("hot4", 1, "half", "lift"),
                ("stream", 64, "ggml", "x86"),
                ("stream4", 64, "half", "lift"),
            ):
                yield seed, projection, case, copies, src, dst


def fingerprint(*items):
    h = hashlib.sha256()
    for item in items:
        h.update(item)
    return h.hexdigest()


def fixtures(root):
    data, apple, amd = (
        (root / ("q8pilot." + ending)).read_bytes()
        for ending in ("batch", "apple", "amd")
    )
    for raw, expected in zip(
        (data, apple, amd), (test_q8.INPUT, *test_q8.LIBRARY), strict=True
    ):
        require(digest(raw) == expected, "unexpected physical packet")
    truth = {}
    off = 0
    for proj, (w, xs) in zip(("up", "down"), ggml_probe.batches(data), strict=True):
        n = len(xs[0]) * 34 // 128
        for seed, i in SEEDS.items():
            start = off + i * (n + 4 * ROWS)
            q = q8_ref.encode(xs[i], False)
            require(
                q
                == q8_ref.encode(xs[i], True)
                == apple[start : start + n]
                == amd[start : start + n],
                "Q8 codes",
            )
            start += n
            output = [buf[start : start + 4 * ROWS] for buf in (apple, amd)]
            require(
                q8_ref.reference(w, q) == b"".join(output), "independent integer replay"
            )
            truth[seed, proj] = w, q, output
        off += len(xs) * (n + 4 * ROWS)
    require(off == len(apple) == len(amd), "physical output length")
    return truth


def executable(name: str) -> Path:
    path = shutil.which(name)
    if not path:
        raise FileNotFoundError(f"required program unavailable: {name}")
    return Path(path)


def runtime():
    d = executable("llama-cli").resolve().parent
    cpu = d / "libggml-cpu-zen4.so"
    base = d.parent / "lib" / "libggml-base.so"
    require(
        digest(cpu.read_bytes()) == BACKEND and digest(base.read_bytes()) == BASE,
        "pinned llama.cpp libraries",
    )
    backend = ggml_probe.Library(cpu)
    return backend


def load(p, arms=ARMS):
    lib = ct.CDLL(str(p.resolve()))
    lib.measure.argtypes = [PTR, *SIGNATURE, ct.c_size_t]
    lib.measure.restype = ct.c_uint64
    lib.pack_matrix.argtypes = [PTR, PTR, ct.c_uint]
    lib.pack_matrix.restype = None
    addrs = []
    for name in arms:
        f = getattr(lib, name)
        f.argtypes = SIGNATURE
        f.restype = ct.c_size_t
        address = ct.cast(f, PTR).value
        if not address:
            raise ValueError(f"null function address: {name}")
        addrs.append(address)
    require(
        len(set(addrs)) == len(arms)
        and addrs == sorted(addrs, reverse=p.stem.endswith("-alt")),
        "object layout",
    )
    return lib


class Matrix:
    def __init__(self, lib, w, blocks, copies):
        n = len(w)
        require(n == ROWS * blocks * 9, "weight shape")
        self.raw, self.packed = (Buffer(copies * n) for _ in range(2))
        self.blocks, self.copies = blocks, copies
        self.raw.view[:n] = w
        lib.pack_matrix(self.raw.ptr, self.packed.ptr, blocks)
        for i in range(1, copies):
            for buf in (self.raw, self.packed):
                buf.view[n * i : n * (i + 1)] = buf.view[:n]
        self.identity = self.hashes()

    def hashes(self):
        return digest(self.raw.view), digest(self.packed.view)


def rotated(block, index):
    # Input and output lanes stay paired. Every shift moves an integer
    # number of 16-row tiles, so the same mapping applies after packing.
    offset = (len(block) // ROWS) * 16 * index
    return block[offset:] + block[:offset]


# Unused argument to replace with a zero-weight control, then the
# independent oracle index (0 for four lanes, 1 for eight lanes).
RAW_X86 = (2, 1)
PACKED_X86 = (1, 1)
PACKED_ARM = (1, 0)
SCALE_RAW = (
    "c_split",
    "c_late",
    "c_interleave",
    "c_raw",
    "c_scaled",
    "c_grouped",
    "g_plain",
    "g_split",
    "g_late",
    "g_interleave",
    "g_raw",
    "g_scaled",
    "g_grouped",
)
# Keep layouts explicit. In particular, the byte-lookup pass affects
# both reduction orders. An order change invalidates a paired comparison.
STREAM_RAW = (
    "g_auto",
    "c_stream",
    "g_stream",
    "g_single",
    "g_three",
    "g_cover",
    "g_first",
    "g_here",
    "g_nop",
    "g_d0",
    "g_d16",
    "g_d32",
    "g_d48",
    "g_d80",
    "g_d96",
    "g_d112",
    "g_d127",
)
BYTE_X86 = ("c_stock8", "c_auto8", "c_manual8", "g_stock8", "g_manual8")
BYTE_ARM = ("c_stock4", "c_auto4", "c_manual4", "g_stock4", "g_manual4")
ROLES = {
    **dict.fromkeys(SCALE_RAW, RAW_X86),
    **dict.fromkeys(STREAM_RAW, RAW_X86),
    **dict.fromkeys(BYTE_X86, PACKED_X86),
    **dict.fromkeys(BYTE_ARM, PACKED_ARM),
    "ggml": RAW_X86,
    "row": RAW_X86,
    "merge": RAW_X86,
    "raw": RAW_X86,
    "first2": RAW_X86,
    "second2": RAW_X86,
    "factor3": RAW_X86,
    "zero13": RAW_X86,
    "x86": PACKED_X86,
    "half": PACKED_ARM,
    "lift": PACKED_ARM,
    "pack": (None, 1),
}


def order(arms):
    require(arms and all(k in ROLES for k in arms), ("undeclared layout", arms))
    orders = {ROLES[k][1] for k in arms}
    require(len(orders) == 1, ("different accumulation orders", arms))
    return orders.pop()


def work_check(lib, matrix, arms, args, y, answer):
    """Untimed preflight before either a check or a timed pair."""
    order(arms)
    copies = matrix.copies
    require(ROWS % 16 == 0 and copies <= ROWS // 16, "rotation extent")
    n = ROWS * matrix.blocks * 9
    raw = bytes(matrix.raw.view[:n])
    tile = bytes(matrix.packed.view[:n])
    answers = [rotated(answer, i) for i in range(copies)]
    require(len(set(answers)) == copies, "indistinguishable control outputs")
    expected = b"".join(answers)
    complement = bytes(reversed(range(256)))
    for j in range(1, copies):
        span = slice(j * n, (j + 1) * n)
        matrix.raw.view[span] = rotated(raw, j)
        matrix.packed.view[span] = rotated(tile, j)
    # Each alternative encoding of the same matrix could accidentally
    # substitute for the other and produce every correct output. Supply
    # valid zero weights through the unused pointer in this preflight.
    decoy = Buffer(n * copies)
    for name in arms:
        probe = list(args)
        unused, _ = ROLES[name]
        if unused is not None:
            require(any(answer), "indistinguishable zero control")
            decoy.clear(0)
            probe[unused] = decoy.ptr
        if name == "pack":
            require(copies == 1, "one packing call")
            matrix.packed.view[:] = tile.translate(complement)
        y.view[:] = expected.translate(complement)
        count = getattr(lib, name)(*probe)
        require(
            count == ROWS * copies and y.view == expected,
            ("omitted work", name, copies),
        )
        if name == "pack":
            require(matrix.packed.view == tile, ("omitted work", name, "storage"))
    for j in range(1, copies):
        span = slice(j * n, (j + 1) * n)
        require(
            matrix.raw.view[span] == rotated(raw, j)
            and matrix.packed.view[span] == rotated(tile, j),
            "control input changed",
        )
        matrix.raw.view[span] = raw
        matrix.packed.view[span] = tile


def invoke(lib, layout, backend, truth, session=None, *, cases=None):
    expected_runs = {}
    matrix = None
    for seed, proj, case, copies, base, candidate in (
        schedule() if cases is None else cases()
    ):
        w, q, answers = truth[seed, proj]
        blocks, tail = divmod(len(q), 17)
        require(
            not tail
            and 0 < blocks <= 256
            and not blocks % 4
            and len(w) == ROWS * blocks * 9,
            "activation and weight dimensions",
        )
        # Matching extents do not imply the same weights. Zero codes
        # can even mask a wrong matrix throughout the output check.
        if (
            matrix is None
            or (matrix.blocks, matrix.copies) != (blocks, copies)
            or matrix.raw.view[: len(w)] != w
        ):
            matrix = None
            matrix = Matrix(lib, w, blocks, copies)
        x, y = Buffer(len(q)), Buffer(copies * ROWS * 4)
        x.view[:] = q
        args = (
            backend.dot,
            matrix.raw.ptr,
            matrix.packed.ptr,
            x.ptr,
            y.ptr,
            blocks,
            copies,
        )
        answer = answers[order((base, candidate))]
        work_check(lib, matrix, (base, candidate), args, y, answer)
        require(
            x.view == q and matrix.hashes() == matrix.identity,
            ("preflight input", case),
        )
        source = fingerprint(matrix.raw.view, x.view)
        expected = answer * copies
        key = f"{proj}-{case}"
        if session:

            def measure(name, reps, args=args):
                return lib.measure(getattr(lib, name), *args, reps)

            session.pair(
                layout,
                seed,
                key,
                source,
                expected,
                y,
                base,
                candidate,
                measure,
                units=copies,
            )
        else:
            for name in (base, candidate):
                y.view[:] = expected.translate(bytes(reversed(range(256))))
                require(getattr(lib, name)(*args) == ROWS * copies, ("row count", name))
                require(y.view == expected, (layout, seed, key, name))
        require(
            x.view == q and matrix.hashes() == matrix.identity, ("input modified", key)
        )
        expected_runs[f"{layout}-{key}-{base}-vs-{candidate}-s{seed}"] = (
            source,
            digest(expected),
        )
    return expected_runs


def artifacts(objects=("timer", *ARMS), extra=()):
    paths = [Path(f"build/nvq-{a}.o") for a in objects]
    paths.extend(map(Path, extra))
    paths.extend(Path("tests/inference/inkling") / p for p in ORACLES)
    paths.extend(
        map(
            Path,
            (
                "benchmarks/nv_q8.c",
                "benchmarks/nv_q8_timer.c",
                "benchmarks/nv_q8_bench.h",
                DRIVER,
                "benchmarks/nv_q8.mk",
                "benchmarks/reference_import.py",
                "benchmarks/trial.py",
                "benchmarks/nv-q8-plan.md",
                "kernels/nv_q8.h",
                "kernels/nvfp4.h",
                "kernels/x86_64/nv_q8.h",
            ),
        )
    )
    return {str(p): digest(p.read_bytes()) for p in paths} | {
        "libggml-cpu-zen4.so": BACKEND,
        "libggml-base.so": BASE,
        "capture": test_q8.INPUT,
        "apple": test_q8.LIBRARY[0],
        "amd": test_q8.LIBRARY[1],
    }


def main(
    doc=__doc__,
    libraries=LIBS,
    arms=ARMS,
    cases=schedule,
    identify=artifacts,
    *,
    prepare=None,
    gcc=False,
):
    parser = argparse.ArgumentParser(description=doc)
    parser.add_argument("--fixture", type=Path, default=Path(".local/lead/inkling"))
    parser.add_argument("--cpu", type=int, default=14, choices=[14])
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--check", action="store_true")
    action.add_argument("--layout", choices=libraries)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    require(bool(args.layout) == bool(args.out), "layout and destination")
    require(os.environ.get("OMP_NUM_THREADS") == "1", "set OMP_NUM_THREADS=1")
    os.sched_setaffinity(0, {args.cpu})
    backend = runtime()
    truth = fixtures(args.fixture)
    if prepare:
        truth = prepare(truth, backend)
    libs = {k: load(p, arms) for k, p in libraries.items()}
    provenance = identify()
    print("Both CPU orders independently verified", flush=True)
    if args.check:
        for name, lib in libs.items():
            invoke(lib, name, backend, truth, cases=cases)
            print("All raw dots and streams match", name)
        return
    name = args.layout
    session = Session(args.out, args.cpu, [libraries[name]], False)
    if gcc:
        session.metadata["gcc"] = command("gcc", "--version").splitlines()[0]
    session.metadata["artifacts"] = provenance
    expected = invoke(libs[name], name, backend, truth, session, cases=cases)
    actual = {
        k: (v["input_sha256"], v["output_sha256"])
        for k, v in session.metadata["runs"].items()
    }
    require(actual == expected, "timed observations")
    require(session.metadata["artifacts"] == identify(), "artifact drift")
    session.finish(verify=counters)


if __name__ == "__main__":
    main()
