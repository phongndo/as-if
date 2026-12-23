"""Time whole runs of llama-quantize: the scale search in lanes against stock llama.cpp.

See gguf-quant-plan.md. The programs come from benchmarks/gguf_quant/build.sh. A cell is one file type with
one number of threads. In each of its 30 blocks every arm runs once, and all files must have one SHA-256.
For the primary cells half of the blocks run programs with the second link order.
parts.py runs a cell in parts. --check runs one block of every cell without a session.
No run starts unless every program and source is the one that build.sh recorded at its end.
"""

import argparse
import csv
import gzip
import json
import os
import random
import shutil
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from llama_batch_time import PLACES, Host
from trial import digest

# Last, because other studies have a driver here and a test there with the same name
sys.path.append(str(Path(__file__).resolve().parents[1] / "tests/kernels"))
import gguf_quant
from gguf_quant import MATRIX, MODEL, sha256

BUILD = Path("build/gguf-quant")
MODELS = Path(".local/refs")  # files or links with these names
SEEDS = (11, 29, 47)
BLOCKS = 30
STOCK, NEW, CLONES, STOCK_CLANG = "stock-gcc", "lanes-gcc", "clones-gcc", "stock-clang"
ARMS = (STOCK, NEW, CLONES, STOCK_CLANG)
# File type and options, threads, arms, blocks in a part of about 20 to 30 seconds. Most important first.
# MATRIX is the importance matrix. With --pure every matrix gets the same type.
CELLS = {
    "q4_k_m": (("Q4_K_M",), 8, ARMS, 1),
    "q4_k_m-matrix": (("Q4_K_M", "--imatrix", MATRIX[0]), 8, (STOCK, NEW), 1),
    "q5_k_m": (("Q5_K_M",), 8, (STOCK, NEW), 2),
    "q6_k": (("Q6_K",), 8, (STOCK, NEW), 2),
    "q3_k-pure": (("Q3_K_S", "--pure"), 8, (STOCK, NEW), 3),
    "q4_k_m-16": (("Q4_K_M",), 16, (STOCK, NEW), 3),
}
PRIMARY = ("q4_k_m", "q4_k_m-matrix")
CONTROL = "q3_k-pure"  # never calls a function of the patch
TRAP, TRAPPED = "trap-gcc", 99  # a program that ends with this code if a run calls one
ORDERS = ("", "-second")  # link orders, as build.sh names them
PARTS = {cell: BLOCKS // row[3] for cell, row in CELLS.items()}


def plan(cell, part):
    """Block, seed, link order and order of the arms for each block of a part."""
    size = CELLS[cell][3]
    for block in range(size * part, size * (part + 1)):
        seed, arms = SEEDS[block % len(SEEDS)], list(CELLS[cell][2])
        random.Random(f"{seed}:{cell}:{block}").shuffle(arms)
        # For each seed five blocks of its ten in each link order
        link = ORDERS[block // len(SEEDS) % 2 if cell in PRIMARY else 0]
        yield block, seed, link, arms


def signature(cell, part):
    return digest(repr((cell, CELLS[cell], list(plan(cell, part)))).encode())


def resident(path):
    """Bytes of a file in the page cache."""
    out = subprocess.check_output(["fincore", "-b", "-n", "-o", "RES", path], text=True)
    return int(out.strip() or 0)


def missing(path):
    return resident(path) < path.stat().st_size


def inputs():
    """Hash the model and the matrix if one has changed since the last time or is not in the page cache."""
    stamp = BUILD / "inputs.json"
    known = json.loads(stamp.read_text()) if stamp.exists() else {}
    for name, want in (MODEL, MATRIX):
        path = MODELS / name
        now = [path.stat().st_size, path.stat().st_mtime_ns]
        if known.get(name) != now or missing(path):
            if (found := sha256(path)) != want:
                raise ValueError(f"{name}: {found}")
            known[name] = now
    stamp.write_text(json.dumps(known))


def warm(pool):
    """Before a run, read an input again if a part of it has left the page cache. How many were read."""
    again = 0
    for name, sha in (MODEL, MATRIX):
        path = MODELS / name
        for _ in range(5):
            if not missing(path):
                break
            if pool.submit(sha256, path).result() != sha:
                raise ValueError(f"{name} has changed")
            again += 1
        if missing(path):
            raise ValueError(f"{name} does not stay in the page cache")
    return again


def quantize(program, cell, out, ends=0):
    """One run of the whole tool: nanoseconds until it ends, and of its CPUs. Another exit code than ENDS is an error."""
    (kind, *options), threads, *_ = CELLS[cell]
    options = [MODELS / o if o == MATRIX[0] else o for o in options]
    model = MODELS / MODEL[0]
    cpus = ",".join(map(str, PLACES[threads][0]))
    start = time.perf_counter_ns()
    p = subprocess.Popen(
        ["taskset", "-c", cpus, program, *options, model, out, kind, str(threads)],
        stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
    )  # fmt: skip
    _, status, usage = os.wait4(p.pid, 0)
    end = time.perf_counter_ns()
    p.returncode = os.waitstatus_to_exitcode(status)
    if p.returncode != ends:
        raise ValueError(f"{program} {cell}: exit code {p.returncode}")
    return end - start, int((usage.ru_utime + usage.ru_stime) * 1e9)


def measure(cell, blocks, copies, session):
    rows, again, out = [], 0, copies / "out.gguf"
    # Hashing runs on a CPU of the workers, so that it is no foreign load
    pin = (0, {PLACES[CELLS[cell][1]][0][0]})
    with ThreadPoolExecutor(1, initializer=os.sched_setaffinity, initargs=pin) as pool:
        for block, seed, link, arms in blocks:
            for arm in arms:
                again += warm(pool)
                ns, cpu = quantize(copies / (arm + link), cell, out)
                sha = pool.submit(sha256, out).result()
                out.unlink()
                rows.append({"block": block, "seed": seed, "link": link, "arm": arm, "ns": ns, "cpu_ns": cpu, "sha256": sha})  # fmt: skip
                if sha != rows[0]["sha256"]:
                    raise ValueError(f"{cell} {arm}: another file")
                if session:
                    session.monitor()
    return rows, again


def unreached(copies):
    """Show that the control calls no function of the patch: the trap writes its file, and ends in another cell."""
    out = copies / "out.gguf"
    shutil.copy(BUILD / TRAP / "llama-quantize", copies / TRAP)
    quantize(copies / TRAP, PRIMARY[0], out, ends=TRAPPED)
    quantize(copies / TRAP, CONTROL, out)
    sha = sha256(out)
    out.unlink()
    return sha


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("cell", choices=CELLS, nargs="?")
    p.add_argument("--part", type=int, help="see parts.py")
    p.add_argument("--check", action="store_true")
    p.add_argument("--out", type=Path)
    p.add_argument("--exploratory", action="store_true", help="also in a changed tree")
    a = p.parse_args()
    if a.check == bool(a.out) or (a.out and (a.cell is None or a.part is None)):
        p.error("use --check, or a cell with --out and --part")
    if a.part is not None and not 0 <= a.part < PARTS[a.cell]:
        p.error("no such part")
    built = gguf_quant.up_to_date(BUILD)
    inputs()
    copies = BUILD / "fresh"
    for cell in [a.cell] if a.cell else CELLS:
        blocks, session = list(plan(cell, a.part or 0)), None
        shutil.rmtree(copies, ignore_errors=True)
        copies.mkdir()
        # The programs are the same in every part, so the first one shows it for all
        control = unreached(copies) if cell == CONTROL and not a.part else None
        if a.out:
            programs = [BUILD / (arm + link) / "llama-quantize" for link in ORDERS for arm in ARMS]  # fmt: skip
            session = Host(a.out, CELLS[cell][1], programs, a.exploratory)
            session.metadata.update(cell=cell, part=a.part, plan=signature(cell, a.part),
                                    model_sha256=MODEL[1], matrix_sha256=MATRIX[1], artifacts=built)  # fmt: skip
            if control:
                session.metadata["control_sha256"] = control
        try:
            for name in {arm + link for _, _, link, arms in blocks for arm in arms}:
                shutil.copy(BUILD / name / "llama-quantize", copies / name)
            rows, again = measure(
                cell, blocks if session else blocks[:1], copies, session
            )
            if control not in (None, rows[0]["sha256"]):
                raise ValueError("the control's trap wrote another file")
        except ValueError as error:
            if session:
                session.reject(str(error))
            raise
        finally:
            shutil.rmtree(copies, ignore_errors=True)
        if session:
            with gzip.open(a.out / f"{cell}.csv.gz", "wt", newline="", encoding="utf-8") as f:  # fmt: skip
                w = csv.DictWriter(f, fieldnames=rows[0].keys())
                w.writeheader()
                w.writerows(rows)
            session.metadata["runs"][cell] = {"output_sha256": rows[0]["sha256"]}
            session.metadata["inputs_read_again"] = again
            session.finish()
        else:
            print(f"{cell}: {len(rows)} files, one SHA-256, no measurement", flush=True)


if __name__ == "__main__":
    main()
