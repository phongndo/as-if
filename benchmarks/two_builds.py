"""A screen of two builds of a Python library, on any machine that runs Python.

    python3 two_builds.py PYTHON_A PYTHON_B CELLS.py [ROUNDS]

trial.py needs Linux and a quiet host that it can check. This has no such checks, so what it
prints is a screen and not evidence. Each build runs in a process of its own, and only one of
them works at a time. The order in a round is random. The SHA-256 of every result is compared.
CELLS.py defines cells(seed), which returns a dict from names to functions without arguments
that return an array or a tuple of arrays.
"""

import argparse
import json
import random
import statistics
import subprocess
from contextlib import ExitStack

WORKER = """
import hashlib, importlib.util, json, sys, time, warnings
warnings.simplefilter("ignore")
import numpy as np
spec = importlib.util.spec_from_file_location("cells", sys.argv[1])
if spec is None or spec.loader is None:
    raise ImportError(f"no cells loader at {sys.argv[1]}")
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)
table = module.cells(11)
print(json.dumps([np.__version__, list(table)]), flush=True)
def words(result):
    found = hashlib.sha256()
    for x in result if isinstance(result, tuple) else (result,):
        x = np.asarray(x)
        found.update(f"{x.dtype} {x.shape} ".encode() + x.tobytes())
    return found.hexdigest()
for line in sys.stdin:
    name, repetitions = json.loads(line)
    call = table[name]
    begin = time.perf_counter_ns()
    for _ in range(repetitions):
        result = call()
    elapsed = time.perf_counter_ns() - begin
    print(json.dumps([elapsed, words(result)]), flush=True)
"""


def pipes(worker: subprocess.Popen[str]):
    if worker.stdin is None or worker.stdout is None:
        raise RuntimeError("missing worker pipes")
    return worker.stdin, worker.stdout


def ask(worker, name, repetitions):
    send, receive = pipes(worker)
    send.write(json.dumps([name, repetitions]) + "\n")
    send.flush()
    return json.loads(receive.readline())


def compare(workers, name, rounds):
    hashes = set()
    repetitions = 1
    while True:
        samples = [ask(w, name, repetitions) for w in workers]
        hashes.update(digest for _, digest in samples)
        fastest = min(elapsed for elapsed, _ in samples)
        if fastest >= 2_000_000:
            break
        repetitions *= min(64, max(2, 2_400_000 // max(fastest, 1)))
    rng, times, ratios = random.Random(name), ([], []), []
    for _ in range(rounds):
        now = [0, 0]
        for side in rng.sample((0, 1), 2):
            now[side], sha = ask(workers[side], name, repetitions)
            hashes.add(sha)
            times[side].append(now[side] / repetitions / 1000)
        ratios.append(now[0] / now[1])
    return [statistics.median(x) for x in (*times, ratios)], len(hashes) == 1


def screen(workers, rounds):
    (one, names), (two, others) = (json.loads(pipes(w)[1].readline()) for w in workers)
    if not names:
        raise SystemExit("no cells to compare")
    if names != others:
        raise SystemExit("the builds have other cells")
    print(f"NumPy {one} and {two}, {rounds} rounds, times in us")
    wrong = 0
    for name in names:
        (old, new, gain), same = compare(workers, name, rounds)
        print(
            f"{name:34} {old:12.2f} {new:12.2f} {gain:7.2f}x"
            + ("" if same else "  OTHER BYTES"),
            flush=True,
        )
        wrong += not same
    if wrong:
        raise SystemExit(f"{wrong} cells with other bytes")


def main():
    parser = argparse.ArgumentParser(description="Screen cells in two Python builds.")
    parser.add_argument("pythons", nargs=2)
    parser.add_argument("cells")
    parser.add_argument("rounds", nargs="?", type=int, default=12)
    args = parser.parse_args()
    if args.rounds < 1:
        parser.error("rounds must be positive")
    pipe = subprocess.PIPE
    with ExitStack() as stack:
        workers = [
            stack.enter_context(
                subprocess.Popen(
                    [python, "-B", "-c", WORKER, args.cells],
                    stdin=pipe,
                    stdout=pipe,
                    text=True,
                )
            )
            for python in args.pythons
        ]
        screen(workers, args.rounds)
    for python, worker in zip(args.pythons, workers, strict=True):
        if worker.returncode:
            raise SystemExit(f"{python} exited with {worker.returncode}")


if __name__ == "__main__":
    main()
