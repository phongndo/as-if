"""Compare CPU inference logits on identical teacher-forced sequences."""

import argparse
from contextlib import contextmanager
from pathlib import Path
import struct
import subprocess

from trial import digest

MODEL = Path(".local/refs/smol-bf16.gguf")
WEIGHTS = "bef8c9b880a1e40adba98323a4faba8da69b7798df0af3c94a4ccddb528795ca"
BIN = Path("build")


@contextmanager
def driver(name, prompt, steps, seed):
    args = [BIN / name, MODEL, str(prompt), str(steps), str(seed)]
    with subprocess.Popen(args, stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
        def read(n):
            data = proc.stdout.read(n)
            if len(data) != n:
                raise ValueError(f"{name} terminated early: {proc.poll()}")
            return data

        width, = struct.unpack("=I", read(4))
        if width != 49152:
            raise ValueError(f"unexpected vocabulary size: {width}")
        tokens = read(4 * (prompt+steps))

        def run(mode):
            proc.stdin.write(str(mode).encode("ascii"))
            proc.stdin.flush()
            elapsed, = struct.unpack("=Q", read(8))
            return elapsed, read(4 * width * (steps+1))

        try:
            yield tokens, run
        finally:
            proc.stdin.close()
            if proc.wait():
                raise RuntimeError(f"{name} failed: {proc.returncode}")


def check(prompt, steps, seed):
    with driver("smol-stock", prompt, steps, seed) as (tokens, stock):
        _, expected = stock(0)
    with driver("smol-trace", prompt, steps, seed) as (other, traced):
        if tokens != other:
            raise ValueError("different token sequences")
        for mode in (0, 1):
            _, data = traced(mode)
            if data != expected:
                i = next(i for i, (a, b) in enumerate(zip(data, expected)) if a != b)
                raise ValueError(f"seed={seed} mode={mode} differing logit byte {i}")
    print(f"prompt={prompt} decode={steps} seed={seed} tokens={digest(tokens)} "
          f"logits={digest(expected)} bytes={len(expected)}", flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--check", action="store_true", required=True)
    p.parse_args()
    if digest(MODEL.read_bytes()) != WEIGHTS:
        raise ValueError("unexpected model")
    for seed in (11, 29, 47):
        check(16, 4, seed)
        check(64, 0, seed)


if __name__ == "__main__":
    main()
