"""Measure just prefill and just decode, including all cache writes."""

import argparse
import contextlib
import ctypes as ct
import json
import os
import struct
from pathlib import Path
from typing import TYPE_CHECKING

from paired_evidence import counters
from reference_import import references
from trial import Buffer, Session, digest

if TYPE_CHECKING:
    from tests.inference import replay, schedules
else:
    with references("inference", "replay", "schedules"):
        import replay
        import schedules

LIBS = (Path("build/bench-columns.so"), Path("build/bench-columns-alt.so"))
REFERENCE = Path("build/smol-words")
ARMS = ("rows", "separate", "guarded")
PAIRS = (("rows", "guarded"), ("rows", "separate"), ("separate", "guarded"))
P, D = 41, 8
PROJECTION_BYTES = 84_049_920


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def cases():
    replay.check_weight(replay.MODEL)
    serial = replay.run(replay.MODEL, replay.request(), REFERENCE)
    require(replay.controls(serial) == replay.TRACE_SHA256, "pinned serial trace")
    for seed, ids in (
        (11, replay.PROMPT),
        (29, schedules.tokens(P, 29)),
        (47, [33] * P),
    ):
        require(len(ids) == P, "prompt length")
        prompt = struct.pack(f"<{P}I", *ids)
        before = replay.run(replay.MODEL, replay.request(ids, 1, P), REFERENCE)
        replay.controls(before, 1, P)
        initial = replay.planes(before, 1, P)
        full = replay.run(replay.MODEL, replay.request(ids, D + 1, P + D), REFERENCE)
        replay.controls(full, D + 1, P + D)
        result = replay.planes(full, D + 1, P + D)
        require(initial["tokens"] == result["tokens"][:1], "first choice")
        require(initial["logits"] == result["logits"][: replay.VOCAB], "first scores")
        for name in ("K", "V"):
            for h in range(30 * 3):
                i = h * 64 * (P + D)
                j = h * 64 * P
                require(
                    initial[name][j : j + 64 * P] == result[name][i : i + 64 * P],
                    f"{name} changed at head {h}",
                )
        yield seed, "prefill", prompt, before, P
        source = before[:4] + before[4 * (1 + replay.VOCAB) :]
        decoded = bytes(result["tokens"][1:]) + full[4 * (D + 1 + replay.VOCAB) :]
        replay.controls(decoded, D, P + D)
        yield seed, "decode", source, decoded, D


def bindings(path):
    lib = ct.CDLL(str(path.resolve()))
    size_arg = ct.POINTER(ct.c_size_t)
    lib.prepare.argtypes = [ct.c_uint, ct.c_char_p, size_arg, size_arg]
    lib.prepare.restype = ct.c_void_p
    lib.release.argtypes = [ct.c_void_p]
    lib.release.restype = None
    lib.measure.argtypes = [
        ct.c_void_p,
        ct.c_int,
        ct.c_void_p,
        ct.c_size_t,
        ct.c_void_p,
        ct.c_size_t,
        ct.c_size_t,
    ]
    lib.measure.restype = ct.c_uint64
    return lib


@contextlib.contextmanager
def prepare(path):
    lib = bindings(path)
    with contextlib.ExitStack() as stack:
        models = {}
        for i, name in enumerate(ARMS):
            raw, packed = ct.c_size_t(), ct.c_size_t()
            handle = lib.prepare(
                i, os.fsencode(replay.MODEL), ct.byref(raw), ct.byref(packed)
            )
            require(handle, f"failure loading {name}")
            stack.callback(lib.release, handle)
            require(raw.value == packed.value == PROJECTION_BYTES, "model payload")
            models[name] = handle
        yield lib, models


def run(path, ready, case, session):
    lib, models = ready
    seed, workload, source, expected, units = case
    require(len(source) % 4 == len(expected) % 4 == 0, "unaligned extent")
    src = Buffer(len(source))
    src.view[:] = source
    dst = Buffer(len(expected) + 64)
    pad = dst.view[-64:]
    dst.view = dst.view[:-64]
    poison = expected.translate(bytes(reversed(range(256))))
    pad[:] = b"\x93" * 64
    decode = int(workload == "decode")

    words = len(expected) // 4

    def call(name, repetitions, n=words):
        ns = lib.measure(
            models[name], decode, src.ptr, len(source) // 4, dst.ptr, n, repetitions
        )
        require(src.view == source and pad == b"\x93" * 64, "modified input or overrun")
        return ns

    for name in ARMS:
        dst.view[:] = poison
        require(
            call(name, 2) == 0 and call(name, 1, len(expected) // 4 - 1) == 0,
            "timer guard",
        )
        require(dst.view == poison, "invalid call wrote output")
        require(call(name, 1) > 0, "empty call")
        require(dst.view == expected, f"{path} {name} {seed} {workload} wrong output")

    if session is None:
        print(f"{path.stem} {workload} {seed} {digest(source)} {digest(expected)}")
        return
    for a, b in PAIRS:
        session.pair(
            path.stem,
            seed,
            workload,
            digest(source),
            expected,
            dst,
            a,
            b,
            call,
            units=units,
        )


def main():
    parser = argparse.ArgumentParser()
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out", type=Path)
    mode.add_argument("--check", action="store_true")
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--link", choices=("main", "reverse"))
    args = parser.parse_args()
    if args.out is not None and (args.cpu is None or args.link is None):
        parser.error("--out requires --cpu and --link")
    if args.check and args.link:
        parser.error("--check always runs both link orders")
    fixtures = list(cases())
    require(len(fixtures) == 6, "incomplete fixture set")
    pins = Path("benchmarks/columns-reference.json")
    require(
        {f"{w}-{s}": [digest(x), digest(y)] for s, w, x, y, _ in fixtures}
        == json.loads(pins.read_bytes()),
        "reconstructed traces differ from recorded fixtures",
    )
    session = None
    libs = LIBS
    if args.out is not None:
        libs = (LIBS[int(args.link == "reverse")],)
        session = Session(args.out, args.cpu, libs, False)
        session.metadata.update(
            model=replay.WEIGHTS,
            projection_bytes={"raw": PROJECTION_BYTES, "packed": PROJECTION_BYTES},
            artifacts={
                str(p): digest(p.read_bytes())
                for p in (
                    Path("Makefile"),
                    pins,
                    *(
                        Path("benchmarks") / p
                        for p in (
                            "columns-plan.md",
                            "columns.py",
                            "columns.c",
                            "columns_timer.c",
                            "columns.h",
                            "columns.mk",
                            "paired_evidence.py",
                        )
                    ),
                    Path("benchmarks/clock.h"),
                    Path("benchmarks/trial.py"),
                    Path("benchmarks/reference_import.py"),
                    Path("tests/inference/trace.c"),
                    Path("tests/inference/replay.py"),
                    Path("tests/inference/schedules.py"),
                    Path("tests/inference/request.h"),
                    Path("kernels/x86_64/q4_columns.h"),
                    Path("kernels/x86_64/scale_down.h"),
                    *sorted(Path("kernels/x86_64").glob("llm_*.h")),
                    Path("build/rmsnorm-x86_64.o"),
                    REFERENCE,
                )
            },
        )
    for path in libs:
        with prepare(path) as ready:
            for case in fixtures:
                run(path, ready, case, session)
    if session:
        session.finish(verify=counters)


if __name__ == "__main__":
    main()
