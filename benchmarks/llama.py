"""Compare CPU inference logits on identical teacher-forced sequences."""

import argparse
import struct
import subprocess
from contextlib import contextmanager
from pathlib import Path

from trial import Buffer, Session, digest

MODEL = Path(".local/refs/smol-bf16.gguf")
WEIGHTS = "bef8c9b880a1e40adba98323a4faba8da69b7798df0af3c94a4ccddb528795ca"
BIN = Path("build")


@contextmanager
def driver(name, prompt, steps, seed, *, all_logits=False, watch=None):
    args = [BIN / name, MODEL, str(prompt), str(steps), str(seed)]
    if watch is not None:
        # The child checks this pin before loading the model and on both
        # sides of every command. The controller uses another physical core.
        args = ["taskset", "-c", str(watch.cpu), *args, str(watch.cpu)]
    with subprocess.Popen(args, stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
        stdin, stdout = proc.stdin, proc.stdout
        assert stdin is not None and stdout is not None

        def read(n):
            data = stdout.read(n)
            if len(data) != n:
                raise ValueError(f"{name} terminated early: {proc.poll()}")
            return data

        (width,) = struct.unpack("=I", read(4))
        if width != 49152:
            raise ValueError(f"unexpected vocabulary size: {width}")
        tokens = read(4 * (prompt + steps))

        def run(mode):
            command = str(mode).encode("ascii")
            if len(command) != 1:
                raise ValueError("driver expects exactly one command byte")
            stdin.write(command)
            stdin.flush()
            (elapsed,) = struct.unpack("=Q", read(8))
            if watch is not None:
                (wait,) = struct.unpack("=Q", read(8))
            data = read(4 * width * (steps + (prompt if all_logits else 1)))
            # Drain the command's entire reply before a possible rejection.
            # Otherwise the child can be blocked writing logits at wait().
            if watch is not None:
                watch.sample(elapsed, wait)
            return elapsed, data

        try:
            yield tokens, run
        finally:
            stdin.close()
            if proc.wait():
                raise RuntimeError(f"{name} failed: {proc.returncode}")


def check(prompt, steps, seed, trace):
    with driver("smol-stock", prompt, steps, seed) as (tokens, stock):
        _, expected = stock(0)
    with driver(trace, prompt, steps, seed) as (other, traced):
        if tokens != other:
            raise ValueError("different token sequences")
        for mode in (0, 1):
            _, data = traced(mode)
            if data != expected:
                i = next(i for i, (a, b) in enumerate(zip(data, expected)) if a != b)
                raise ValueError(f"seed={seed} mode={mode} differing logit byte {i}")
    print(
        f"prompt={prompt} decode={steps} seed={seed} tokens={digest(tokens)} "
        f"logits={digest(expected)} bytes={len(expected)}",
        flush=True,
    )


def time_pass(session, prompt, steps, seed):
    with driver("smol-stock", prompt, steps, seed) as (tokens, stock):
        _, expected = stock(0)
    with driver("smol-time", prompt, steps, seed) as (other, timed):
        if tokens != other:
            session.reject("different token sequences")
        dst = Buffer(len(expected))

        def measure(name, repetitions):
            total = 0
            for _ in range(repetitions):
                elapsed, data = timed(int(name != "stock"))
                if data != expected or elapsed <= 0:
                    session.reject("timed logits or timer failure")
                total += elapsed
                dst.view[:] = data
            return total

        session.pair(
            "smol",
            seed,
            f"prefill{prompt}-decode{steps}",
            digest(tokens),
            expected,
            dst,
            "stock",
            "as_if_bf16_row",
            measure,
            units=1,
        )


def main():
    p = argparse.ArgumentParser(description=__doc__)
    group = p.add_mutually_exclusive_group(required=True)
    group.add_argument("--check", action="store_true")
    group.add_argument("--out", type=Path)
    p.add_argument("--cpu", type=int)
    p.add_argument("--pair64", action="store_true", help="replay initial trace")
    args = p.parse_args()
    if not args.check and (args.cpu is None or args.pair64):
        p.error("timing requires --cpu and the frozen candidate")
    if digest(MODEL.read_bytes()) != WEIGHTS:
        raise ValueError("unexpected model")
    if not args.check:
        libraries = sorted((BIN / "llama/bin").glob("*.so"))
        session = Session(
            args.out,
            args.cpu,
            [BIN / "smol-stock", BIN / "smol-time", *libraries],
            False,
        )
        session.metadata["weights_sha256"] = WEIGHTS
    for seed in (11, 29, 47):
        for prompt, steps in ((64, 0), (16, 4)):
            if args.check:
                check(
                    prompt,
                    steps,
                    seed,
                    "smol-trace-pair64" if args.pair64 else "smol-trace",
                )
            else:
                time_pass(session, prompt, steps, seed)
    if not args.check:
        session.finish()


if __name__ == "__main__":
    main()
