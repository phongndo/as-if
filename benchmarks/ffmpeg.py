"""Compare complete single-threaded silenceremove graphs. See rms-plan.md."""

import argparse
import ctypes as ct
import math
import random
import struct
import sys
import wave
from array import array
from dataclasses import dataclass
from pathlib import Path

from trial import Buffer, Session, command, digest

FILES = {
    11: (
        "5703-47212-0000",
        "3f847e0d7bb4db12ae7596f7cd1c4c9c9634be1db11a0138231de0575c02e06b",
    ),
    29: (
        "3436-172162-0000",
        "498958535a777e6901b4bac1f73958360659f023d60bad7bf6428865f26f2d08",
    ),
    47: (
        "198-209-0000",
        "0598a5af8f115d4378b0328c3f11ebf546351735c086c0062ed029a337dfec0f",
    ),
}
MODES = ("stock", "direct", "cut", "channels", "combined", "trace")
LAYOUTS = ("forward", "reverse")
STOP = "stop_periods=-1:stop_duration=0.1:stop_threshold=0.01"
START = "start_periods=1:start_duration=0.02:start_threshold=0.01"
PAIR = START + ":" + STOP


@dataclass(frozen=True)
class Job:
    name: str
    data: bytes
    settings: str = STOP
    width: int = 4
    channels: int = 1
    block: int = 1024
    rate: int = 16000
    commands: bool = False

    @property
    def samples(self):
        total, rem = divmod(len(self.data), self.width * self.channels)
        if rem or not total:
            raise ValueError("invalid audio length")
        return total

    @property
    def capacity(self):
        return len(self.data) + 24 * (2 + self.samples // self.block)

    def inspect(self, result):
        """Validate the frame stream and return samples per channel."""
        n, offset = 0, 0
        while offset < len(result):
            pts, duration, count = struct.unpack_from("=qqq", result, offset)
            if count < 1 or duration < 0 or pts < 0:
                raise ValueError(
                    f"{self.name} invalid output header {pts} {duration} {count}"
                )
            n += count
            offset += 24 + count * self.channels * self.width
        if offset != len(result) or n > self.samples:
            raise ValueError(f"{self.name}: invalid number of samples: {n}")
        return n


def libpath(layout):
    return Path("build") / f"ff-{layout}.so"


def driver(layout):
    lib = ct.CDLL(str(libpath(layout).resolve()))
    run = lib.graph_run
    run.restype = ct.c_uint64
    run.argtypes = [
        ct.c_uint,
        ct.c_char_p,
        *([ct.c_int] * 5),
        ct.c_char_p,
        ct.c_int,
        ct.c_void_p,
        ct.c_size_t,
        ct.POINTER(ct.c_size_t),
        ct.POINTER(ct.c_uint64),
    ]

    def graph(job, mode, dst):
        if layout == "original" and mode != "stock":
            raise ValueError(mode)
        if layout == "negative" and mode != "naive":
            raise ValueError(mode)
        which = 1 if mode == "naive" else MODES.index(mode)
        written, trace = ct.c_size_t(), (ct.c_uint64 * 4)()
        ns = run(
            which,
            job.data,
            job.samples,
            job.width,
            job.channels,
            job.rate,
            job.block,
            job.settings.encode(),
            job.commands,
            dst.ptr,
            len(dst.view),
            ct.byref(written),
            trace,
        )
        if not ns or written.value > len(dst.view):
            raise ValueError("invalid measurement")
        return ns, written.value, tuple(trace)

    return graph


def once(graph, job, mode):
    dst = Buffer(job.capacity)
    dst.clear(0xAA)
    _, size, trace = graph(job, mode, dst)
    if dst.view[size:] != b"\xaa" * (job.capacity - size):
        raise ValueError("output suffix overwritten")
    data = bytes(dst.view[:size])
    return data, job.inspect(data), trace


def audio(seed):
    key, expected = FILES[seed]
    with wave.open(str(Path(".local/refs") / (key + ".wav"))) as src:
        if (
            src.getnchannels() != 1
            or src.getframerate() != 16000
            or src.getsampwidth() != 2
        ):
            raise ValueError("unexpected audio format")
        raw = src.readframes(src.getnframes())
    if digest(raw) != expected:
        raise ValueError(f"{key}: unexpected PCM (use make speech-fetch)")
    return [v / 32768 for v in array("h", raw)]


def speech(seed):
    data = audio(seed)
    yield Job("mono", array("f", data).tobytes())
    yield Job("double", array("d", data).tobytes(), PAIR, 8)
    stereo = array("f", (x for i, v in enumerate(data) for x in (v, data[i - 16])))
    yield Job("stereo", stereo.tobytes(), PAIR, 4, 2)


def edges():
    rng = random.Random(257)
    # Long initial silence, then alternating bursts and silence. The second
    # channel enters later to distinguish the two channel reductions.
    for width, ty in ((4, "f"), (8, "d")):
        for channels in (1, 2, 6):
            a = array(
                ty,
                (
                    rng.uniform(-0.5, 0.5) if (i - 100 * c) % 6144 >= 3072 else 0
                    for i in range(14513)
                    for c in range(channels)
                ),
            )
            for j, (settings, block, commands) in enumerate(
                [
                    ("", 257, False),
                    (START, 193, False),
                    (STOP, 512, False),
                    (PAIR, 1024, True),
                    (PAIR + ":start_mode=all:stop_mode=any", 73, False),
                    (
                        PAIR + ":start_silence=0.01:stop_silence=0.02:timestamp=copy",
                        511,
                        False,
                    ),
                    (PAIR + ":window=0", 31, False),
                    (PAIR + ":window=1", 197, False),
                    (STOP + ":detection=avg", 97, False),
                    (STOP + ":detection=dev", 149, False),
                    ("stop_periods=1:stop_duration=0.05:stop_threshold=0", 333, False),
                    (PAIR + ":window=0.008", 400, True),
                ]
            ):
                yield Job(
                    f"edge-{ty}-{channels}-{j}",
                    a.tobytes(),
                    settings,
                    width,
                    channels,
                    block,
                    commands=commands,
                )
        for block in (1, 17, 320, 321, 1023):
            tiny = math.ldexp(1.0, -74 if width == 4 else -537)
            values = [
                0.0,
                -0.0,
                tiny,
                -tiny,
                0.01,
                -0.01,
                0.75,
                math.inf,
                -math.inf,
                math.nan,
            ]
            x = array(ty, (v for v in values for _ in range(337)))
            yield Job(f"values-{ty}-{block}", x.tobytes(), STOP, width, 1, block)


def witness(graphs):
    # A single real sample puts the running sum on the disputed boundary.
    # With the incorrect threshold, the filter starts one sample early.
    data = bytes(4 * 320) + struct.pack("=If", 0x3E372DBF, 0.5)
    case = Job("witness", data, "start_periods=1:start_threshold=0.01", block=320)
    ref, n, _ = once(graphs["original"], case, "stock")
    wrong, m, _ = once(driver("negative"), case, "naive")
    if (n, m) != (1, 2) or ref[24:] != data[-4:] or wrong[24:] != data[-8:]:
        raise ValueError(f"failed to reproduce naive-square witness {n}, {m}")
    print(f"FFmpeg witness: reference emitted {n} sample; naive square emitted {m}")
    return case


def verify(graphs, job, report=False):
    expected, n, _ = once(graphs["original"], job, "stock")
    traced = None
    for layout in LAYOUTS:
        for mode in MODES:
            got, _, counts = once(graphs[layout], job, mode)
            if got != expected:
                i = next(
                    (i for i, (a, b) in enumerate(zip(got, expected)) if a != b),
                    min(len(got), len(expected)),
                )
                raise ValueError(
                    f"{job.name} {layout} {mode}: mismatch at byte {i}, "
                    f"sizes {len(got)} {len(expected)}"
                )
            if mode == "trace":
                if traced is not None and counts != traced:
                    raise ValueError("trace counts differ across layouts")
                traced = counts
    if report:
        print(
            f"{job.name} samples={job.samples}->{n} sha256={digest(job.data)}->{digest(expected)} "
            f"fallback/start/stop/frames={traced}",
            flush=True,
        )
    return expected, n, traced


def check(graphs):
    cases = [witness(graphs), *edges()]
    totals = [0] * 4
    for job in cases:
        _, _, counts = verify(graphs, job)
        totals = [x + y for x, y in zip(totals, counts)]
        if "detection=" in job.settings and any(counts):
            raise ValueError(f"unexpected specialization {job.name}")
    if not all(totals):
        raise ValueError("unexercised RMS path")
    print(f"FFmpeg: {len(cases)} controls, trace totals {totals}", flush=True)
    for seed in FILES:
        for job in speech(seed):
            print(f"seed={seed}", end=" ")
            _, n, counts = verify(graphs, job, True)
            if not 0 < n <= job.samples or counts[2] == 0:
                raise ValueError(f"{job.name} inactive")


def measure_clip(session, graphs, seed, job):
    expected, n, counts = verify(graphs, job)
    if not 0 < n <= job.samples or counts[2] == 0:
        session.reject("inactive graph")
    session.metadata["clips"][str(seed)] = {
        "speech": FILES[seed],
        "samples": job.samples,
        "width": job.width,
        "channels": job.channels,
        "block": job.block,
        "rate": job.rate,
        "settings": job.settings,
        "samples_out": n,
        "trace": counts,
        "result_bytes": len(expected),
    }
    dst = Buffer(len(expected))
    scratch = Buffer(job.capacity)
    for layout in LAYOUTS:

        def measure(mode, reps, layout=layout):
            total = 0
            for _ in range(reps):
                ns, size, trace = graphs[layout](job, mode, scratch)
                if (
                    size != len(expected)
                    or scratch.view[:size] != expected
                    or any(trace)
                ):
                    session.reject(f"output or instrumentation changed: {mode}")
                total += ns
            dst.view[:] = scratch.view[: len(expected)]
            return total

        for stock, candidate in [
            ("stock", "combined"),
            ("channels", "combined"),
            ("direct", "cut"),
            ("stock", "direct"),
            ("direct", "channels"),
        ]:
            session.pair(
                layout,
                seed,
                job.name,
                digest(job.data),
                expected,
                dst,
                stock,
                candidate,
                measure,
                units=1,
            )


def main():
    if sys.byteorder != "little":
        raise ValueError("requires little-endian PCM")
    p = argparse.ArgumentParser(description=__doc__)
    group = p.add_mutually_exclusive_group(required=True)
    group.add_argument("--check", action="store_true")
    group.add_argument("--suite", choices=["mono", "double", "stereo"])
    p.add_argument("--out", type=Path)
    p.add_argument("--cpu", type=int)
    args = p.parse_args()
    if args.suite and (args.cpu is None or args.out is None):
        p.error("timing requires --cpu and --out")
    graphs = {name: driver(name) for name in ("original", *LAYOUTS)}
    if args.check:
        check(graphs)
        return
    session = Session(args.out, args.cpu, [libpath(k) for k in graphs], False)
    session.metadata["clips"] = {}
    folder = Path("build/ffmpeg/variants")
    session.metadata["objects"] = {
        name: {
            "sha256": digest((folder / (name + ".o")).read_bytes()),
            "sizes": command("llvm-size", "-A", folder / (name + ".o")),
            "compiler": (folder / (name + ".cmd"))
            .read_text()
            .replace(str(Path.cwd()), "."),
        }
        for name in ("baseline", *MODES[1:])
    }
    for seed in FILES:
        job = next(j for j in speech(seed) if j.name == args.suite)
        measure_clip(session, graphs, seed, job)
    session.finish()


if __name__ == "__main__":
    main()
