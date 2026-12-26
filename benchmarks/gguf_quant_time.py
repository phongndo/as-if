"""Time whole runs of llama-quantize: the scale search in lanes against stock llama.cpp.

See gguf-quant-plan.md, and gguf-quant-iq-plan.md for the IQ types. The programs come from benchmarks/gguf_quant/release.sh, those
of the IQ study from build.sh and iq/build.sh in the same folder. A cell is one file type with
one number of threads. In each of its 30 blocks every arm runs once, and all files must have one SHA-256.
For the primary cells half of the blocks run programs with the second link order.
parts.py runs a cell in parts. --check runs one block of every cell without a session, with --iq of the IQ cells.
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
from typing import TYPE_CHECKING

from llama_batch_time import PLACES, Host
from trial import digest

# Last, because other studies have a driver here and a test there with the same name
if TYPE_CHECKING:
    from tests.kernels import gguf_quant, gguf_quant_iq
    from tests.kernels.gguf_quant import MATRIX, MODEL, sha256
else:
    sys.path.append(str(Path(__file__).resolve().parents[1] / "tests/kernels"))
    import gguf_quant
    import gguf_quant_iq
    from gguf_quant import MATRIX, MODEL, sha256

BUILD = Path("build/gguf-quant")
MODELS = Path(".local/refs")  # files or links with these names
SEEDS = (11, 29, 47)
BLOCKS = 30
STOCK, NEW, CLONES, STOCK_CLANG = "stock-gcc", "lanes-gcc", "clones-gcc", "stock-clang"
ARMS = (STOCK, NEW, CLONES, STOCK_CLANG)
# File type and options, threads, arms, blocks in a part of about 20 to 30 seconds. Most important first.
# MATRIX is the importance matrix. With --pure every matrix gets the same type.
CELLS: dict[str, tuple[tuple[str, ...], int, tuple[str, ...], int]] = {
    "q4_k_m": (("Q4_K_M",), 8, ARMS, 1),
    "q4_k_m-matrix": (("Q4_K_M", "--imatrix", MATRIX[0]), 8, (STOCK, NEW), 1),
    "q5_k_m": (("Q5_K_M",), 8, (STOCK, NEW), 2),
    "q6_k": (("Q6_K",), 8, (STOCK, NEW), 2),
    "q3_k-pure": (("Q3_K_S", "--pure"), 8, (STOCK, NEW), 3),
    "q4_k_m-16": (("Q4_K_M",), 16, (STOCK, NEW), 3),
}
# The IQ types. The patch for them goes on top of the other one, so the baseline is stock with that patch, and with
# AVX2 copies, because that is the faster of the two. The model is a quarter of MODEL, so that a block fits into a part.
IQ_STOCK, IQ_NEW, IQ_CLONES = "clones-gcc", "iq-lanes-gcc", "iq-clones-gcc"
IQ_ARMS = (IQ_STOCK, IQ_NEW, IQ_CLONES)
QUARTER = (
    "quarter.gguf",
    "0ffb23c18276865d6dd952e7ef42065dc24e8be512d5e36f4e823bf41c2fb0eb",
)
IQ_CELLS = {
    "iq3_xxs-matrix": (("IQ3_XXS", "--imatrix", MATRIX[0]), 8, IQ_ARMS, 2),
    "iq3_s-matrix": (("IQ3_S", "--imatrix", MATRIX[0]), 8, IQ_ARMS, 2),
    "iq2_s-matrix": (("IQ2_S", "--imatrix", MATRIX[0]), 8, IQ_ARMS, 2),
}
K_CELLS = tuple(CELLS)
CELLS |= IQ_CELLS
IQ_PRIMARY = ("iq3_xxs-matrix", "iq3_s-matrix")
PRIMARY = ("q4_k_m", "q4_k_m-matrix", *IQ_PRIMARY)
CONTROL = "q3_k-pure"  # never calls a function of the patch
TRAP, TRAPPED = "trap-gcc", 99  # a program that ends with this code if a run calls one
ORDERS = ("", "-second")  # link orders, as build.sh names them
PARTS = {cell: BLOCKS // row[3] for cell, row in CELLS.items()}


def baseline(cell):
    return CELLS[cell][2][0]


def inputs_of(cell):
    """The model and the importance matrix of a cell, each with its SHA-256."""
    return (QUARTER if cell in IQ_CELLS else MODEL, MATRIX)


def place(name):
    """The quarter is made here, the other files are fetched."""
    return BUILD / name if name == QUARTER[0] else MODELS / name


def programs_of(cell):
    """All programs of the study that a cell belongs to."""
    return [
        arm + link for link in ORDERS for arm in (IQ_ARMS if cell in IQ_CELLS else ARMS)
    ]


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


def make_quarter():
    """Seven of the 28 layers and a quarter of the token embedding."""
    to = BUILD / QUARTER[0]
    if not to.exists():
        part = to.with_suffix(".part")
        gguf_quant.cut(MODELS / MODEL[0], part, layers=7, rows=37_984)
        part.rename(to)


def inputs(files=(MODEL, MATRIX)):
    """Hash the model and the matrix if one has changed since the last time or is not in the page cache."""
    stamp = BUILD / "inputs.json"
    known = json.loads(stamp.read_text()) if stamp.exists() else {}
    for name, want in files:
        path = place(name)
        now = [path.stat().st_size, path.stat().st_mtime_ns]
        if known.get(name) != now or missing(path):
            if (found := sha256(path)) != want:
                raise ValueError(f"{name}: {found}")
            known[name] = now
    stamp.write_text(json.dumps(known))


def warm(pool, files=None):
    """Before a run, read an input again if a part of it has left the page cache. How many were read."""
    again = 0
    for name, sha in files or (MODEL, MATRIX):
        path = place(name)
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
    model = place(inputs_of(cell)[0][0])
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
                again += warm(pool, inputs_of(cell))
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
    p.add_argument(
        "--iq", action="store_true", help="the IQ cells, with --check and no cell"
    )
    p.add_argument("--out", type=Path)
    p.add_argument("--exploratory", action="store_true", help="also in a changed tree")
    a = p.parse_args()
    if a.check == bool(a.out) or (a.out and (a.cell is None or a.part is None)):
        p.error("use --check, or a cell with --out and --part")
    if a.part is not None and not 0 <= a.part < PARTS[a.cell]:
        p.error("no such part")
    cells = [a.cell] if a.cell else IQ_CELLS if a.iq else K_CELLS
    iq = any(c in IQ_CELLS for c in cells)
    built = (gguf_quant_iq if iq else gguf_quant).up_to_date(BUILD)
    if iq:
        make_quarter()
    inputs(inputs_of(next(iter(cells))))
    copies = BUILD / "fresh"
    for cell in cells:
        blocks, session = list(plan(cell, a.part or 0)), None
        shutil.rmtree(copies, ignore_errors=True)
        copies.mkdir()
        # The programs are the same in every part, so the first one shows it for all
        control = unreached(copies) if cell == CONTROL and not a.part else None
        if a.out:
            programs = [BUILD / name / "llama-quantize" for name in programs_of(cell)]
            session = Host(a.out, CELLS[cell][1], programs, a.exploratory)
            session.metadata.update(cell=cell, part=a.part, plan=signature(cell, a.part),
                                    model_sha256=inputs_of(cell)[0][1], matrix_sha256=MATRIX[1], artifacts=built)  # fmt: skip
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
