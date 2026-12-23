"""A screen of two builds of a Python library, on any machine that runs Python.

    python3 two_builds.py PYTHON_A PYTHON_B CELLS.py [ROUNDS]

trial.py needs Linux and a quiet host that it can check. This has no such checks, so what it
prints is a screen and not evidence. Each build runs in a process of its own, and only one of
them works at a time. The order in a round is random. The SHA-256 of every result is compared.
CELLS.py defines cells(seed), which returns a dict from names to functions without arguments
that return an array or a tuple of arrays.
"""

import json
import random
import statistics
import subprocess
import sys

WORKER = """
import hashlib, importlib.util, json, sys, time, warnings
warnings.simplefilter("ignore")
import numpy as np
spec = importlib.util.spec_from_file_location("cells", sys.argv[1])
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


def ask(worker, name, repetitions):
    worker.stdin.write(json.dumps([name, repetitions]) + "\n")
    worker.stdin.flush()
    return json.loads(worker.stdout.readline())


def compare(workers, name, rounds):
    repetitions = 1
    while True:
        fastest = min(ask(w, name, repetitions)[0] for w in workers)
        if fastest >= 2_000_000:
            break
        repetitions *= min(64, max(2, 2_400_000 // max(fastest, 1)))
    rng, times, ratios, hashes = random.Random(name), ([], []), [], set()
    for _ in range(rounds):
        now = [0, 0]
        for side in rng.sample((0, 1), 2):
            now[side], sha = ask(workers[side], name, repetitions)
            hashes.add(sha)
            times[side].append(now[side] / repetitions / 1000)
        ratios.append(now[0] / now[1])
    return [statistics.median(x) for x in (*times, ratios)], len(hashes) == 1


def main():
    pythons, cells = sys.argv[1:3], sys.argv[3]
    rounds = int(sys.argv[4]) if len(sys.argv) > 4 else 12
    pipe = subprocess.PIPE
    workers = [
        subprocess.Popen(
            [python, "-B", "-c", WORKER, cells], stdin=pipe, stdout=pipe, text=True
        )
        for python in pythons
    ]
    (one, names), (two, others) = (json.loads(w.stdout.readline()) for w in workers)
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
    for worker in workers:
        worker.stdin.close()
        worker.wait()
    if wrong:
        raise SystemExit(f"{wrong} cells with other bytes")


if __name__ == "__main__":
    main()
