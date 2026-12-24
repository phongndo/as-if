"""Check the lane searches for the IQ types, benchmarks/gguf_quant/iq: llama-quantize must write stock's bytes.

kernel   whole rows against the stock file, by bits, for every patch, with GCC and with Clang. Where stock stops
         with an error the patched file must stop too.
defects  plants an error in a patch, one at a time. The kernel check must fail each time.
objects  the AVX2 copies are there, no copy holds a fused multiply-add, and copies for x86-64-v3 are refused.
files    whole files of a small model for every file type with IQ matrices, with 1 and 16 threads, from every arm.
         --save writes the record that benchmarks/gguf_quant_evidence.py reads, after each type. A second run goes on
         from there if the programs and the inputs are the same.
sanitizer  the kernel check in small, with every patched file built to stop at undefined behaviour. Then a signed overflow
         planted in each of the two functions of the patch, which must be reported.

All need the output of benchmarks/gguf_quant/build.sh and then of benchmarks/gguf_quant/iq/build.sh, by default build/gguf-quant.
Before any check, up_to_date shows that the programs under test are the new ones: their hashes are those of the record that
the build wrote last, no two programs are equal, and only the patched ones hold the functions of the patch. Without that a failed
build could compare stock with itself and pass.

The programs have the options that Nix's compilers add, see the plan. The code that these checks compile has those of a release.
"""

import argparse
import json
import re
import signal
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import gguf_quant
from gguf_quant import (
    COMPILERS,
    FLAGS,
    MATRIX,
    MODEL,
    ROOT,
    THREADS,
    compiled,
    run,
    sha256,
)

HARNESS = Path(__file__).with_suffix(".c")
SOURCES = gguf_quant.SOURCES / "iq"
PATCHES = ("iq-lanes", "iq-clones")
BASELINES = {"iq-lanes": "lanes", "iq-clones": "clones"}
NEW = tuple(f"{p}-{cc}" for cc in COMPILERS for p in PATCHES)
ARMS = (*gguf_quant.ARMS, *NEW)
# Functions that only the patched file has
FUNCTIONS = ("iq2_scale_search", "iq3_scale_search")
# File type, and whether llama-quantize accepts it without an importance matrix. Then it is checked both ways
TYPES = {
    "IQ1_S": False, "IQ1_M": False, "IQ2_XXS": False, "IQ2_XS": False, "IQ2_S": False, "IQ2_M": False, "Q2_K_S": False,
    "IQ3_XXS": False, "IQ3_XS": False, "IQ3_S": True, "IQ3_M": True,
}  # fmt: skip
CELLS = tuple(t + m for t, free in TYPES.items() for m in (("", "-matrix") if free else ("-matrix",)))  # fmt: skip
# Name, patch, text in the patched file, replacement, how often the text occurs
DEFECTS = (
    ("a tie takes the later neighbour", "iq-lanes", "const int32_t better = -(d2 < best_d2[l]);", "const int32_t better = -(d2 <= best_d2[l]);", 2),
    ("the last neighbour skipped", "iq-lanes", "best[l] = 0; }\n    for (int j = 1; j <= num_neighbors; ++j)", "best[l] = 0; }\n    for (int j = 1; j < num_neighbors + (num_neighbors == 1); ++j)", 1),
    ("sum of 4 in another order", "iq-lanes", "t0[l] + t1[l] + t2[l] + t3[l];", "(t0[l] + t1[l]) + (t2[l] + t3[l]);", 1),
    ("sum of 8 in another order", "iq-lanes", "t4[l] + t5[l] + t6[l] + t7[l];", "t4[l] + t5[l] + (t6[l] + t7[l]);", 1),
    ("error in another order", "iq-lanes", "t[c] = w[i]*diff*diff;", "t[c] = w[i]*(diff*diff);", 1),
    ("error of another scale", "iq-lanes", "const float diff = s[c]*j - x[i];", "const float diff = s[c ? c - 1 : 0]*j - x[i];", 1),
    ("errors of the group before", "iq-lanes", "bool have_terms = false;", "bool have_terms = k > 0;", 1),
    ("a run over two points", "iq-lanes", "c1 < c0 + IQ_LANES && u[c1] == u[c0]", "c1 < c0 + IQ_LANES && (u[c1] & 0xff) == (u[c0] & 0xff)", 1),
    ("level above the largest", "iq-lanes", "level = level > nq - 1 ? nq - 1 : level;", "level = level > nq ? nq : level;", 1),
    ("level below zero", "iq-lanes", "level = level < 0      ? 0      : level;", "level = level < 0 ? 1 : level;", 1),
    ("large values do not wrap", "iq-lanes", "int32_t level = (b[c] & 0x007fffff) - 0x00400000;", "int32_t level = v[c] - 12582912.f >= nq ? nq - 1 : v[c] - 12582912.f <= 0 ? 0 : (b[c] & 0x007fffff) - 0x00400000;", 1),
    ("half rounds up", "iq-lanes", "0.5f*(id[c]*x[i] - 1) + 12582912.f", "floorf(0.5f*(id[c]*x[i] - 1) + 0.5f) + 12582912.f", 1),
    ("sum of x*q in another order", "iq-lanes", "weight[i]*xval[i]*q[i][c0 + l];", "weight[i]*(xval[i]*q[i][c0 + l]);", 1),
    ("sum of q*q in another order", "iq-lanes", "weight[i]*q[i][c0 + l]*q[i][c0 + l];", "weight[i]*(q[i][c0 + l]*q[i][c0 + l]);", 1),
    ("an equal scale accepted", "iq-lanes", "sumqx[c]*sumqx[c] > best*sumq2[c]", "sumqx[c]*sumqx[c] >= best*sumq2[c]", 1),
    ("the best computed another way", "iq-lanes", "best = *scale*sumqx[c];", "best = sumqx[c]*sumqx[c]/sumq2[c];", 1),
    ("a scale without weight accepted", "iq-lanes", "if (sumq2[c] > 0 && ", "if (", 1),
    ("on-grid bit of another scale", "iq-lanes", "(on_grid[k] >> ibest) & 1", "(on_grid[k] >> (ibest ? ibest - 1 : 0)) & 1", 1),
    ("one scale less", "iq-lanes", "for (int c = 0; c < nc; ++c) {\n        if", "for (int c = 0; c < nc - 1; ++c) {\n        if", 1),
    ("last search: a tie takes the later", "iq-lanes", "if (d2 < best_d2) {", "if (d2 <= best_d2) {", 1),
    ("last search: error in another order", "iq-lanes", "term[IQ_ROW*q + i] = weight[i]*diff*diff;", "term[IQ_ROW*q + i] = weight[i]*(diff*diff);", 1),
    ("last search: sum in another order", "iq-lanes", "for (int i = 1; i < ng; ++i) d2 += term[r[i] + i];", "for (int i = ng - 1; i > 0; --i) d2 += term[r[i] + i];", 1),
)  # fmt: skip


def sources():
    """The committed files that the programs are built from, with their hashes."""
    return {f"iq/{p.name}": sha256(p) for p in (SOURCES / "build.sh", *SOURCES.glob("*.patch"))}  # fmt: skip


def functions(path):
    """The names of the functions in a program, without the suffixes that compilers add to copies."""
    out = subprocess.check_output(["nm", path], text=True)
    return {w[-1].split(".")[0] for w in map(str.split, out.splitlines()) if w[-2:-1] and w[-2] in "tTiW"}  # fmt: skip


def really_new(programs, names=functions):
    """Stop unless the patched programs differ from the others. PROGRAMS has the path and the SHA-256 for each arm."""
    seen = {}
    for arm, (path, sha) in programs.items():
        if sha in seen:
            raise ValueError(f"{arm} and {seen[sha]} are the same program")
        seen[sha] = arm
        there = [f for f in FUNCTIONS if f in names(path)]
        if there != (list(FUNCTIONS) if arm.startswith("iq-") else []):
            raise ValueError(
                f"{arm} has {there or 'none'} of the functions of the patch"
            )


def up_to_date(built):
    """The records of both build scripts, and a proof that the programs under test are the new ones."""
    found = gguf_quant.up_to_date(built, release=False)
    new = {}
    for cc in COMPILERS:
        stamp = built / f"built-iq-{cc}.txt"
        if not stamp.exists():
            raise ValueError(f"no {stamp}: run iq/build.sh to its end")
        for sha, name in (line.split("  ", 1) for line in stamp.read_text().splitlines()):  # fmt: skip
            if new.setdefault(name, sha) != sha:
                raise ValueError(f"{name}: the compilers built different sources")
            if not name.startswith("iq/") and sha256(built / name) != sha:
                raise ValueError(f"{name} is not the file that iq/build.sh saw")
    if {name: sha for name, sha in new.items() if name.startswith("iq/")} != sources():
        raise ValueError("a source has changed since the build: run iq/build.sh")
    both = found | new
    names = [arm + link for arm in ARMS for link in ("", "-second")]
    really_new({n: (built / n / "llama-quantize", both[f"{n}/llama-quantize"]) for n in names})  # fmt: skip
    for patch, base in BASELINES.items():
        if both[f"src/{patch}/ggml-quants.c"] == both[f"src/{base}/ggml-quants.c"]:
            raise ValueError(f"{patch}: the patch changes nothing")
    return both


def openmp(compiler, t):
    """The flags for OpenMP if this compiler has it. The build uses it then, and it changes how the loops are compiled."""
    probe = Path(t, "omp.c")
    probe.write_text("#include <omp.h>\nint main(void) { return omp_get_max_threads() < 1; }\n")  # fmt: skip
    code, _ = run(compiler, "-fopenmp", probe, "-o", Path(t, "omp"))
    return ("-fopenmp", "-DGGML_USE_OPENMP") if code == 0 else ()


def harness(built, compiler, source, to, more, stock):
    ggml = built / "pristine/ggml"
    compiled(compiler, *FLAGS, *more, "-w", f'-DSOURCE="{source}"', f"-I{ggml}/src", f"-I{ggml}/include", HARNESS, stock, "-o", to, "-lm")  # fmt: skip
    return to


def stock_object(built, compiler, to, more):
    """The stock file with a prefix on every name that it defines. It must not hold a function of the patch."""
    ggml = built / "pristine/ggml"
    compiled(compiler, *FLAGS, *more, "-w", f"-I{ggml}/src", f"-I{ggml}/include", "-c", ggml / "src/ggml-quants.c", "-o", to)  # fmt: skip
    out = subprocess.check_output(["nm", "--defined-only", "-g", to], text=True)
    table = to.with_suffix(".names")
    table.write_text("".join(f"{n} stock_{n}\n" for n in (line.split()[-1] for line in out.splitlines())))  # fmt: skip
    compiled("objcopy", f"--redefine-syms={table}", to)
    if any(f in functions(to) for f in FUNCTIONS):
        raise ValueError("the stock object holds the patch")
    return to


def kernel(built, a):
    with tempfile.TemporaryDirectory(dir=built) as t:
        for cc in COMPILERS:
            more = openmp(cc, t)
            stock = stock_object(built, cc, Path(t, f"{cc}.o"), more)
            for patch in PATCHES:
                source = built / f"src/{patch}/ggml-quants.c"
                program = harness(built, cc, source, Path(t, f"{patch}-{cc}"), more, stock)  # fmt: skip
                print(f"{patch}, {cc} {' '.join(more) or 'without OpenMP'}", flush=True)
                for seed in range(1, a.seeds + 1):
                    code, out = run(program, "rows", seed, a.rounds)
                    print("  " + out.replace("\n", "\n  "), flush=True)
                    if code:
                        raise SystemExit(f"bits differ, or a crash: code {code}")


def defects(built, a):
    def plant(numbered):
        i, (name, patch, old, new, times) = numbered
        text = (built / f"src/{patch}/ggml-quants.c").read_text()
        if text.count(old) != times:
            raise ValueError(f"{name}: {text.count(old)} places")
        source = Path(t, f"{i}.c")
        source.write_text(text.replace(old, new))
        program = harness(built, "gcc", source, Path(t, str(i)), more, stock)
        code, out = run(program, "rows", 7, a.rounds)
        # A wrong level can lead outside the tables. The clean source does not crash, so that is the defect's work
        answers = {0: "", 1: "caught", -signal.SIGSEGV: "caught, the program crashes"}
        if code not in answers:
            raise ValueError(f"{name}: no answer, code {code}\n{out}")
        return name, answers[code]

    low, high = a.part or (0, len(DEFECTS))
    missed = []
    with tempfile.TemporaryDirectory(dir=built) as t, ThreadPoolExecutor(a.jobs) as pool:  # fmt: skip
        more = openmp("gcc", t)
        stock = stock_object(built, "gcc", Path(t, "stock.o"), more)
        # Nothing planted: the check must pass, or it would "catch" anything
        source = built / "src/iq-lanes/ggml-quants.c"
        clean = harness(built, "gcc", source, Path(t, "clean"), more, stock)
        code, out = run(clean, "rows", 7, a.rounds)
        if code:
            raise SystemExit(f"nothing planted, and the bits differ\n{out}")
        print("nothing planted: equal", flush=True)
        for name, caught in pool.map(plant, list(enumerate(DEFECTS))[low:high]):
            print(f"{name}: {caught or 'MISSED'}", flush=True)
            missed += [] if caught else [name]
    if missed:
        raise SystemExit("not caught: " + ", ".join(missed))
    print(f"{len(DEFECTS[low:high])} of {len(DEFECTS)} planted defects, all caught")


def sanitizer(built, a):
    # A tenth, as in the K check, is too few: stock and the patch stop at most inputs with NaN, and a kind of input without any block fails the check
    modes = [("rows", 5, a.rounds // 2)]
    with tempfile.TemporaryDirectory(dir=built) as t:
        for cc in COMPILERS:
            more = openmp(cc, t)
            stock = stock_object(built, cc, Path(t, f"{cc}.o"), more)
            more += gguf_quant.SANITIZE
            for patch in PATCHES:
                source = built / f"src/{patch}/ggml-quants.c"
                program = harness(built, cc, source, Path(t, f"{patch}-{cc}"), more, stock)  # fmt: skip
                if found := gguf_quant.reported(program, modes):
                    raise SystemExit(f"{patch}, {cc}: {found}")
                print(f"{patch}, {cc}: no undefined behaviour reported", flush=True)
            text = (built / "src/iq-lanes/ggml-quants.c").read_text()
            for name in FUNCTIONS:
                heads = re.findall(rf"^QK_CLONES static void {name}\([^;{{]*\{{\n", text, re.MULTILINE)  # fmt: skip
                if len(heads) != 1:
                    raise ValueError(f"{name}: {len(heads)} places")
                source = Path(t, f"{name}.c")
                source.write_text(text.replace(heads[0], heads[0] + gguf_quant.OVERFLOW))  # fmt: skip
                program = harness(built, cc, source, Path(t, f"{name}-{cc}"), more, stock)  # fmt: skip
                found = gguf_quant.reported(program, modes)
                if "signed integer overflow" not in (found or ""):
                    raise SystemExit(f"{cc}: the overflow planted in {name} is not reported: {found}")  # fmt: skip
                print(f"{cc}, planted in {name}: {found}", flush=True)


def copies(path):
    """The searches in a binary: instructions with 256-bit registers and fused ones for each copy."""
    text = subprocess.check_output(["objdump", "-d", "--no-show-raw-insn", path], text=True)  # fmt: skip
    found, name = {}, ""
    for line in text.splitlines():
        if head := re.fullmatch(r"[0-9a-f]+ <(.+)>:", line):
            name = head[1]
        elif re.match(r"iq\d?_scale_search", name):
            wide, fused = found.get(name, (0, 0))
            found[name] = (wide + ("%ymm" in line), fused + bool(re.search(r"\tvfn?m(add|sub)", line)))  # fmt: skip
    return found


def objects(built, a):
    ggml, source = built / "pristine/ggml", built / "src/iq-clones/ggml-quants.c"
    old, wrong = '"default", "avx2"', '"default", "arch=x86-64-v3"'
    if source.read_text().count(old) != 1:
        raise SystemExit("another attribute than expected")
    with tempfile.TemporaryDirectory(dir=built) as t:
        v3 = Path(t, "v3.c")
        v3.write_text(source.read_text().replace(old, wrong))
        for cc in COMPILERS:
            found = copies(built / f"iq-clones-{cc}/llama-quantize")
            avx2 = {n: v for n, v in found.items() if ".avx2" in n}
            if len(avx2) < 2 or not all(wide for wide, _ in avx2.values()):
                raise SystemExit(f"{cc}: expected AVX2 copies of both searches, found {found}")  # fmt: skip
            if any(fused for _, fused in found.values()):
                raise SystemExit(f"{cc}: fused operations in {found}")
            print(f"{cc}: {len(found)} functions, {len(avx2)} for AVX2, none with a fused operation", flush=True)  # fmt: skip
            to = Path(t, f"{cc}.o")
            compiled(cc, *FLAGS, *openmp(cc, t), "-w", f"-I{ggml}/src", f"-I{ggml}/include", "-c", v3, "-o", to)  # fmt: skip
            bad = sum(fused for _, fused in copies(to).values())
            if not bad:
                raise SystemExit(f"{cc}: the check does not see the fused operations of copies for x86-64-v3")  # fmt: skip
            print(f"{cc} with copies for x86-64-v3: {bad} fused operations, refused", flush=True)  # fmt: skip


def resumed(record, path):
    """RECORD with the types that an earlier run with the same programs and inputs has saved at PATH."""
    if path and path.exists():
        old = json.loads(path.read_text())
        if old | {"files": {}} == record:
            return old
    return record


def files(built, a):
    for name, want in (MODEL, MATRIX):
        if sha256(a.models / name) != want:
            raise ValueError(f"{name}: another file")
    record = {"model": MODEL[1], "matrix": MATRIX[1], "programs": {}, "files": {}}
    failed = []
    with tempfile.TemporaryDirectory(dir=built) as t:
        small = Path(t, "small.gguf")
        gguf_quant.cut(a.models / MODEL[0], small, layers=1)
        record["small"] = sha256(small)
        for arm in ARMS:
            record["programs"][arm] = sha256(built / arm / "llama-quantize")
        record = resumed(record, a.save)
        for cell in CELLS:
            if cell in record["files"]:
                print(f"{cell}: in the record", flush=True)
                continue
            kind = cell.removesuffix("-matrix")
            options = () if cell == kind else ("--imatrix", a.models / MATRIX[0])

            def whole(arm, threads, kind=kind, options=options):
                out = Path(t, f"{arm}-{threads}.gguf")
                code, text = run(built / arm / "llama-quantize", *options, small, out, kind, threads)  # fmt: skip
                if code:
                    raise ValueError(f"{arm} {kind}: {text[-500:]}")
                sha = sha256(out)
                out.unlink()
                return sha

            found = {}
            for threads in THREADS:
                with ThreadPoolExecutor(a.jobs if threads == 1 else 1) as pool:
                    shas = pool.map(lambda arm, n=threads: whole(arm, n), ARMS)
                    found |= {f"{arm}-{threads}": sha for arm, sha in zip(ARMS, shas, strict=True)}  # fmt: skip
            same = len(set(found.values())) == 1
            print(f"{cell}: {len(found)} files, {'one SHA-256' if same else 'THEY DIFFER'}", flush=True)  # fmt: skip
            if not same:
                failed.append(cell)
                continue
            record["files"][cell] = found
            if a.save:
                a.save.write_text(json.dumps(record, indent=1) + "\n")
    if failed:
        raise SystemExit("files differ: " + ", ".join(failed))
    if len({next(iter(v.values())) for v in record["files"].values()}) != len(CELLS):
        raise SystemExit("two types gave one file, so the check shows nothing")


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)  # fmt: skip
    suites = {"kernel": kernel, "defects": defects, "objects": objects, "files": files, "sanitizer": sanitizer}  # fmt: skip
    p.add_argument("suite", choices=suites)
    p.add_argument("--built", type=Path, default=ROOT / "build/gguf-quant")
    p.add_argument("--models", type=Path, default=ROOT / ".local/refs")
    p.add_argument("--rounds", type=int, default=100, help="matrices per class, type and seed")  # fmt: skip
    p.add_argument("--seeds", type=int, default=2)
    p.add_argument("--jobs", type=int, default=2, help="defects, or runs with one thread, at once")  # fmt: skip
    p.add_argument("--part", type=int, nargs=2, metavar=("FROM", "TO"), help="only these defects")  # fmt: skip
    p.add_argument("--save", type=Path, metavar="JSON", help="write the record of files")  # fmt: skip
    a = p.parse_args()
    up_to_date(a.built)
    suites[a.suite](a.built.resolve(), a)


if __name__ == "__main__":
    sys.exit(main())
