"""Check the lane searches of benchmarks/gguf_quant: llama-quantize must write stock's bytes.

kernel   rounding for every number in its range, each search against the scalar one, and whole rows against
         the stock file, by bits. For every patch, with GCC and with Clang.
defects  plants an error in a patch, one at a time. The kernel check must fail each time.
objects  no copy of a lane search for AVX2 holds a fused multiply-add, neither in an object nor in the programs.
         The check must fail on an object with copies for x86-64-v3, whose target has fused operations, and with GCC
         also on one built with -mfma. Clang builds its copies without that flag. --plain names compilers for targets
         without ifunc, such as musl or MinGW. There the patch must give no copies.
files    whole files of a small model for every K type, with and without an importance matrix, with 1 and 16
         threads, from every arm. Then a NaN and an infinity in the model and a NaN
         in the importance matrix, which every arm must refuse without a usable file. --save writes the record that benchmarks/gguf_quant_evidence.py reads.
sanitizer  the kernel check in small, with every patched file built to stop at undefined behaviour. Then a signed overflow
         planted in each of the two functions of the patch, which must be reported.

All need the output of benchmarks/gguf_quant/release.sh, by default build/gguf-quant. The small model is cut from
the model of the plan: two layers and the first 4,096 rows of the token embedding.
All code that these checks compile has the options of a release too, because the compilers of Nix can define signed overflow.
"""

import argparse
import hashlib
import json
import math
import os
import re
import shlex
import struct
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
# Last, because benchmarks has a folder with the name of this file
sys.path.append(str(ROOT / "benchmarks"))
import release_build  # ty: ignore[import-not-found]

HARNESS = Path(__file__).with_suffix(".c")
SOURCES = ROOT / "benchmarks/gguf_quant"
PATCHES = ("lanes", "clones")
COMPILERS = ("gcc", "clang")
ARMS = tuple(f"{arm}-{cc}" for cc in COMPILERS for arm in ("stock", *PATCHES))
TYPES = (
    "Q2_K",
    "Q3_K_S",
    "Q3_K_M",
    "Q3_K_L",
    "Q4_K_S",
    "Q4_K_M",
    "Q5_K_S",
    "Q5_K_M",
    "Q6_K",
)
THREADS = (1, 16)
MODEL = (
    "Qwen3-1.7B-BF16.gguf",
    "3412cc86f04dd7b49cb5fe05249690a95d643ee0f1f980cd5e777a8f40eb37f9",
)
MATRIX = (
    "qwen3-1.7b.imatrix.dat",
    "e85aa84d17c17a4d9d3add356d675c9cdcadd7a7bf5871580a92e266df0da803",
)
# llama.cpp's own flags for ggml-quants.c in a release build. ggml-base gets no flag for the CPU.
PLAIN = ("-O3", "-DNDEBUG", "-std=gnu11", "-fPIC", "-D_GNU_SOURCE", "-D_XOPEN_SOURCE=600")  # fmt: skip
FLAGS = (*PLAIN, *release_build.FLAGS.split())
# What release.sh adds to the record of build.sh when the programs have the code of a release
RELEASE = (SOURCES / "release.sh", SOURCES.parent / "release_build.py")
SANITIZE = ("-fsanitize=undefined", "-fno-sanitize-recover=undefined", "-g")
# The first line of both functions of the patch, and a signed overflow that no compiler can foresee
FIRST = "    lanes_f x["
OVERFLOW = "    { static volatile int big = 0x7fffffff; big = big + 1; }\n"
# Name, patch, text in the patched file, replacement
DEFECTS = (
    ("a tie takes the later candidate", "lanes", "(error[k] < best[k])", "(error[k] <= best[k])"),
    ("a candidate without a solution", "lanes", "(D[k] > 0) & ", ""),
    ("the best minimum is not kept", "lanes", "min[k]         = better ? this_min[k]   : min[k];", ""),
    ("all lanes take the minimum of the first", "lanes", "better ? this_min[k]   : min[k]", "better ? this_min[0]   : min[k]"),
    ("error in another order", "lanes", "sum[k] += w[i][k]*(use_mad ? fabsf(diff) : diff*diff);", "sum[k] += use_mad ? w[i][k]*fabsf(diff) : w[i][k]*diff*diff;"),
    ("a positive minimum", "lanes", "= m > 0 ? s0 : s;", "= s;"),
    ("no wrap of large values", "lanes", "if (!guarded) FOR_LANES out_of_range +=", "if (0) FOR_LANES out_of_range +="),
    ("levels above the largest", "lanes", "v = v < nmax ? v : nmax;", ""),
    ("one candidate less", "lanes", "is <= nstep; ++is) { // -1", "is < nstep; ++is) { // -1"),
    ("numerator in another order", "lanes", "iscale[k] = (rmin + rdelta*is + nmax)/", "iscale[k] = (rmin + (rdelta*is + nmax))/"),
    ("scale of a constant block", "lanes", "scales[k] = flat[k] ? 0 : scale[k];", "scales[k] = scale[k];"),
    ("levels from another minimum", "lanes", "best_min[k]    = better ? min[k]        : best_min[k];", ""),
    ("levels of the start not marked", "lanes", "guarded && !first[k] ?", "guarded ?"),
    ("lanes of a pair swapped", "lanes", "y[i][k] = x[k*n + i];", "y[i][k] = x[(k ^ 1)*n + i];"),
    ("largest magnitude: the last of two", "lanes", "max[k]  = ax > amax[k] ?", "max[k]  = ax >= amax[k] ?"),
    ("the best of make_qx_quants stays", "lanes", "best[k]        = better ? scale[k]*sumlx[k] ", "best[k]        = is == -10 ? scale[k]*sumlx[k] "),
    ("a tie in make_qx_quants", "lanes", "sumlx[k]*sumlx[k] > best[k]*suml2[k]", "sumlx[k]*sumlx[k] >= best[k]*suml2[k]"),
    ("an infinite value", "lanes", "infinite += !(amax[k] <= FLT_MAX);", "infinite += 0;"),
    ("all levels zero", "lanes", "(suml2[k] != 0 ? s : 0)", "s"),
    ("a tiny block", "lanes", "amax[k] < GROUP_MAX_EPS", "amax[k] == 0"),
    ("weights of the first half", "lanes", "x + 16*j, weight + 16*j, L + 16*j, scales + j, mins + j", "x + 16*j, weight, L + 16*j, scales + j, mins + j"),
    ("fused products", "clones", 'target_clones("default", "avx2")', 'target_clones("default", "arch=x86-64-v3")'),
)  # fmt: skip


def sources(release=True):
    """The committed files that the programs are built from, with their hashes. RELEASE says if they must have the options of a
    release. Those of the K study must, and those of the IQ study must not, because it was measured before."""
    files = (SOURCES / "build.sh", *SOURCES.glob("*.patch"), *(RELEASE if release else ()))  # fmt: skip
    return {p.name: sha256(p) for p in files}


def up_to_date(built, release=True):
    """What the build wrote last: the hashes of its sources and of all that it built. An error if one is another now."""
    found = {}
    for cc in COMPILERS:
        stamp = built / f"built-{cc}.txt"
        if not stamp.exists():
            raise ValueError(f"no {stamp}: run {'release' if release else 'build'}.sh to its end")  # fmt: skip
        for sha, name in (
            line.split("  ", 1) for line in stamp.read_text().splitlines()
        ):
            if found.setdefault(name, sha) != sha:
                raise ValueError(f"{name}: the compilers built different sources")
            if "/" in name and sha256(built / name) != sha:
                raise ValueError(f"{name} is not the file that build.sh made")
    if any(p.name in found for p in RELEASE) != release:
        raise ValueError(f"the programs were {'not ' if release else ''}built by release.sh")  # fmt: skip
    if {n: sha for n, sha in found.items() if "/" not in n} != sources(release):
        raise ValueError("a source has changed since the build: build again")
    return found


def run(*command, **options):
    p = subprocess.run(
        list(map(str, command)), capture_output=True, text=True, check=False, **options
    )
    return p.returncode, (p.stdout + p.stderr[-2000:]).strip()


def compiled(*command):
    env = {k: v for k, v in os.environ.items() if k != "NIX_ENFORCE_NO_NATIVE"}
    # Empty, because without this variable the compilers of Nix take their own list
    code, out = run(*command, env=env | {"NIX_HARDENING_ENABLE": ""})
    if code:
        raise ValueError(f"{command[0]}: {out}")


def stock_object(built, compiler, to):
    """The stock file with a prefix on every name that it defines."""
    ggml = built / "pristine/ggml"
    compiled(
        compiler,
        *FLAGS,
        "-w",
        f"-I{ggml}/src",
        f"-I{ggml}/include",
        "-c",
        ggml / "src/ggml-quants.c",
        "-o",
        to,
    )
    names = subprocess.check_output(["nm", "--defined-only", "-g", to], text=True)
    table = to.with_suffix(".names")
    table.write_text(
        "".join(
            f"{n} stock_{n}\n"
            for n in (line.split()[-1] for line in names.splitlines())
        )
    )
    compiled("objcopy", f"--redefine-syms={table}", to)
    return to


def harness(built, compiler, stock, source, to, *more):
    ggml = built / "pristine/ggml"
    compiled(
        compiler,
        *FLAGS,
        *more,
        "-w",
        f'-DSOURCE="{source}"',
        f"-I{ggml}/src",
        f"-I{ggml}/include",
        HARNESS,
        stock,
        "-o",
        to,
        "-lm",
    )
    return to


def kernel(built, a):
    with tempfile.TemporaryDirectory(dir=built) as t:
        for cc in COMPILERS:
            stock = stock_object(built, cc, Path(t, f"{cc}.o"))
            for i, patch in enumerate(PATCHES):
                program = harness(
                    built,
                    cc,
                    stock,
                    built / f"src/{patch}/ggml-quants.c",
                    Path(t, f"{patch}-{cc}"),
                )
                print(f"{patch}, {cc}", flush=True)
                modes: list[tuple] = [("round",)] if i == 0 else []
                modes += [
                    (m, s, n)
                    for s in range(1, a.seeds + 1)
                    for m, n in (("search", a.trials), ("rows", a.rounds))
                ]
                for mode in modes:
                    code, out = run(program, *mode)
                    print("  " + out.replace("\n", "\n  "), flush=True)
                    if code:
                        raise SystemExit("bits differ")


def defects(built, a):
    def plant(numbered):
        i, (name, patch, old, new) = numbered
        text = (built / f"src/{patch}/ggml-quants.c").read_text()
        if text.count(old) != 1:
            raise ValueError(f"{name}: {text.count(old)} places")
        source = Path(t, f"{i}.c")
        source.write_text(text.replace(old, new))
        program = harness(built, "gcc", stock, source, Path(t, str(i)))
        found = {
            m: run(program, m, 7, n)
            for m, n in (("search", a.trials), ("rows", a.rounds))
        }
        return (
            name,
            [m for m, (code, _) in found.items() if code == 1],
            [m for m, (code, _) in found.items() if code not in (0, 1)],
        )

    missed = []
    with (
        tempfile.TemporaryDirectory(dir=built) as t,
        ThreadPoolExecutor(a.jobs) as pool,
    ):
        stock = stock_object(built, "gcc", Path(t, "stock.o"))
        for name, found, broken in pool.map(plant, enumerate(DEFECTS)):
            print(
                f"{name}: {'caught by ' + ' and '.join(found) if found else 'MISSED'}",
                flush=True,
            )
            if broken:
                raise ValueError(f"{name}: no answer from {broken}")
            missed += [] if found else [name]
    if missed:
        raise SystemExit("not caught: " + ", ".join(missed))
    print(f"{len(DEFECTS)} planted defects caught")


def reported(program, modes):
    """Run the checks until one stops at undefined behaviour, and return its report, or None. Another failure is an error."""
    for mode in modes:
        code, out = run(program, *mode)
        if "runtime error" in out:
            line = next(x for x in out.splitlines() if "runtime error" in x)
            return re.sub(r"^\S*/", "", line)
        if code:
            raise ValueError(f"{program.name} {mode[0]}: code {code} without a report\n{out}")  # fmt: skip
    return None


def sanitizer(built, a):
    modes = (("search", 5, a.trials // 10), ("rows", 5, a.rounds // 10))
    with tempfile.TemporaryDirectory(dir=built) as t:
        for cc in COMPILERS:
            stock = stock_object(built, cc, Path(t, f"{cc}.o"))
            for patch in PATCHES:
                source = built / f"src/{patch}/ggml-quants.c"
                program = harness(built, cc, stock, source, Path(t, f"{patch}-{cc}"), *SANITIZE)  # fmt: skip
                if found := reported(program, modes):
                    raise SystemExit(f"{patch}, {cc}: {found}")
                print(f"{patch}, {cc}: no undefined behaviour reported", flush=True)
            first, *rest = (built / "src/lanes/ggml-quants.c").read_text().split(FIRST)
            if len(rest) != 2:
                raise ValueError(f"{len(rest)} functions of the patch")
            for i in range(2):
                marks = [OVERFLOW * (i == j) + FIRST for j in range(2)]
                source = Path(t, f"planted-{i}.c")
                source.write_text(first + marks[0] + rest[0] + marks[1] + rest[1])
                program = harness(built, cc, stock, source, Path(t, f"planted-{i}-{cc}"), *SANITIZE)  # fmt: skip
                found = reported(program, modes)
                if "signed integer overflow" not in (found or ""):
                    raise SystemExit(f"{cc}: the overflow planted in function {i + 1} is not reported: {found}")  # fmt: skip
                print(f"{cc}, planted in function {i + 1}: {found}", flush=True)


def copies(path):
    """The lane searches in a binary: instructions with 256-bit registers and fused ones for each copy."""
    text = subprocess.check_output(
        ["objdump", "-d", "--no-show-raw-insn", path], text=True
    )
    found, name = {}, ""
    for line in text.splitlines():
        if head := re.fullmatch(r"[0-9a-f]+ <(.+)>:", line):
            name = head[1]
        elif "quants_lanes" in name:
            wide, fused = found.get(name, (0, 0))
            found[name] = (
                wide + ("%ymm" in line),
                fused + bool(re.search(r"\tvfn?m(add|sub)", line)),
            )
    return found


def objects(built, a):
    ggml, source = built / "pristine/ggml", built / "src/clones/ggml-quants.c"

    def build(compiler, to, *more, source=source, flags=FLAGS):
        compiled(
            *compiler,
            *flags,
            *more,
            "-w",
            f"-I{ggml}/src",
            f"-I{ggml}/include",
            "-c",
            source,
            "-o",
            to,
        )
        return copies(to)

    with tempfile.TemporaryDirectory(dir=built) as t:
        for cc in COMPILERS:
            for what, found in (
                ("object", build([cc], Path(t, f"{cc}.o"))),
                ("program", copies(built / f"clones-{cc}/llama-quantize")),
            ):
                avx2 = {n: v for n, v in found.items() if ".avx2" in n}
                if len(avx2) < 2 or not all(wide for wide, _ in avx2.values()):
                    raise SystemExit(
                        f"{cc} {what}: expected AVX2 copies of both searches, found {found}"
                    )
                if any(fused for _, fused in found.values()):
                    raise SystemExit(f"{cc} {what}: fused operations in {found}")
                print(
                    f"{cc} {what}: {len(found)} functions, {len(avx2)} for AVX2, none with a fused operation",
                    flush=True,
                )
            v3 = Path(t, "v3.c")
            avx2, wrong = '"default", "avx2"', '"default", "arch=x86-64-v3"'
            if source.read_text().count(avx2) != 1:
                raise SystemExit("another attribute than expected")
            v3.write_text(source.read_text().replace(avx2, wrong))
            for what, must, found in (
                (
                    "copies for x86-64-v3",
                    True,
                    build([cc], Path(t, f"{cc}-v3.o"), source=v3),
                ),
                ("-mfma", cc == "gcc", build([cc], Path(t, f"{cc}-fma.o"), "-mfma")),
            ):
                bad = sum(fused for _, fused in found.values())
                if must and not bad:
                    raise SystemExit(
                        f"{cc}: the check does not see the fused operations of {what}"
                    )
                print(
                    f"{cc} with {what}: {bad} fused operations, {'refused' if bad else 'allowed'}",
                    flush=True,
                )
        for i, compiler in enumerate(map(shlex.split, a.plain)):
            # MinGW does not know every option of a release
            found = build(compiler, Path(t, f"plain-{i}.o"), flags=PLAIN)
            symbols = subprocess.check_output(
                ["nm", Path(t, f"plain-{i}.o")], text=True
            )
            if (
                not found
                or any(wide for wide, _ in found.values())
                or re.search(r" i |\.avx2|resolver", symbols)
            ):
                raise SystemExit(
                    f"{compiler[0]}: expected only plain functions, found {found}"
                )
            print(
                f"{Path(compiler[0]).name}: {len(found)} plain functions, no copies",
                flush=True,
            )


def sha256(path):
    with open(path, "rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def cut(path, to, layers=2, rows=4096):
    """The first layers and rows of the embedding as a GGUF file. The payload is copied.
    Returns the place of a weight in the middle of the first tensor of each type."""
    sizes = {0: 1, 1: 1, 2: 2, 3: 2, 4: 4, 5: 4, 6: 4, 7: 1, 10: 8, 11: 8, 12: 8}
    with open(path, "rb") as f:

        def number(kind):
            return struct.unpack(f"<{kind}", f.read(struct.calcsize(kind)))[0]

        def text():
            return f.read(number("Q"))

        def skip(kind):
            if kind == 8:
                text()
            elif kind == 9:
                inner, n = number("I"), number("Q")
                if inner == 8:
                    for _ in range(n):
                        text()
                else:
                    f.seek(sizes[inner] * n, 1)
            else:
                f.seek(sizes[kind], 1)

        if f.read(4) != b"GGUF" or number("I") != 3:
            raise ValueError("not a GGUF file of version 3")
        tensors, pairs = number("Q"), number("Q")
        start = f.tell()
        blocks = None
        for _ in range(pairs):
            key, kind = text(), number("I")
            if key.endswith(b".block_count"):
                blocks = f.tell() - start
            if key == b"general.alignment":
                raise ValueError("another alignment")
            skip(kind)
        if blocks is None:
            raise ValueError("no number of layers")
        length = f.tell() - start
        f.seek(start)
        meta = bytearray(f.read(length))
        struct.pack_into("<I", meta, blocks, layers)
        kept, offset = [], 0
        for _ in range(tensors):
            name = text()
            shape = [number("Q") for _ in range(number("I"))]
            kind, at = number("I"), number("Q")
            parts = name.split(b".")
            if parts[0] == b"blk" and int(parts[1]) >= layers:
                continue
            if name == b"token_embd.weight":
                shape[1] = rows
            size = {0: 4, 30: 2}[kind]
            for n in shape:
                size *= n
            kept.append((name, shape, kind, at, offset, size))
            offset += -(-size // 32) * 32
        data = -(-f.tell() // 32) * 32
        info = b"".join(
            struct.pack("<Q", len(name))
            + name
            + struct.pack(f"<I{len(shape)}QIQ", len(shape), *shape, kind, to_at)
            for name, shape, kind, _, to_at, _ in kept
        )
        head = b"GGUF" + struct.pack("<IQQ", 3, len(kept), pairs) + meta + info
        with open(to, "wb") as g:
            g.write(head + bytes(-len(head) % 32))
            for _, _, _, at, _, size in kept:
                f.seek(data + at)
                g.write(f.read(size) + bytes(-size % 32))
    start, places = -(-len(head) // 32) * 32, {}
    for _, _, kind, _, at, size in kept:
        places.setdefault(kind, start + at + size // 8 * 4)
    return places


def refuse(built, matrix, small, places, t):
    """Blocks with a NaN can differ from stock's, see gguf_quant.c. So no program may let one reach the search.
    One NaN and one infinity in a BF16 matrix and in an F32 norm of the small model, and a NaN in the importance matrix."""
    out, data, wrong = t / "x.gguf", small.read_bytes(), []
    for kind, name in ((30, "BF16"), (0, "F32")):
        for what, word in (("a NaN", 0x7FC12345), ("an infinity", 0x7F800000)):
            planted = bytearray(data)
            size = 2 if kind == 30 else 4
            planted[places[kind] : places[kind] + size] = struct.pack("<I", word)[
                -size:
            ]
            model = t / f"{kind}-{word}.gguf"
            model.write_bytes(planted)
            wrong.append((f"{what} in {name}", model, (), "has invalid data"))
    planted = bytearray(matrix.read_bytes())
    length = struct.unpack_from("<i", planted, 4)[0]
    # Number of entries, length of a name, the name, number of calls, number of values, values
    struct.pack_into("<f", planted, 16 + length, math.nan)
    bad = t / "nan.dat"
    bad.write_bytes(planted)
    wrong.append(("a NaN in the importance matrix", small, ("--imatrix", bad), "non-finite value"))  # fmt: skip
    # The same command must work without the planted value
    wrong.append(("nothing planted", small, ("--imatrix", matrix), ""))
    for what, model, options, says in wrong:
        for arm in ARMS:
            out.unlink(missing_ok=True)
            code, text = run(built / arm / "llama-quantize", *options, model, out, "Q6_K", 4)  # fmt: skip
            usable = out.exists() and out.read_bytes()[:4] == b"GGUF"
            if (code == 0) != (not says) or usable != (not says) or says not in text:
                raise SystemExit(f"{arm}, {what}: exit code {code}, usable file: {usable}\n{text[-500:]}")  # fmt: skip
        print(f"{what}: {'refused' if says else 'accepted'} by all {len(ARMS)} programs", flush=True)  # fmt: skip


def files(built, a):
    for name, want in (MODEL, MATRIX):
        if sha256(a.models / name) != want:
            raise ValueError(f"{name}: another file")
    record = {"model": MODEL[1], "matrix": MATRIX[1], "programs": {}, "files": {}}
    failed = []
    with tempfile.TemporaryDirectory(dir=built) as t:
        small = Path(t, "small.gguf")
        places = cut(a.models / MODEL[0], small)
        record["small"] = sha256(small)
        for arm in ARMS:
            record["programs"][arm] = sha256(built / arm / "llama-quantize")
        for kind in TYPES:
            for matrix in (False, True):
                options = ("--imatrix", a.models / MATRIX[0]) if matrix else ()

                def whole(arm, threads, kind=kind, options=options):
                    out = Path(t, f"{arm}-{threads}.gguf")
                    code, text = run(
                        built / arm / "llama-quantize",
                        *options,
                        small,
                        out,
                        kind,
                        threads,
                    )
                    if code:
                        raise ValueError(f"{arm} {kind}: {text[-500:]}")
                    sha = sha256(out)
                    out.unlink()
                    return sha

                found = {}
                for threads in THREADS:
                    with ThreadPoolExecutor(a.jobs if threads == 1 else 1) as pool:
                        shas = pool.map(lambda arm, n=threads: whole(arm, n), ARMS)
                        found |= {
                            f"{arm}-{threads}": sha
                            for arm, sha in zip(ARMS, shas, strict=True)
                        }
                cell = kind + ("-matrix" if matrix else "")
                record["files"][cell] = found
                same = len(set(found.values())) == 1
                print(
                    f"{cell}: {len(found)} files, {'one SHA-256' if same else 'THEY DIFFER'}",
                    flush=True,
                )
                failed += [] if same else [cell]
        refuse(built, a.models / MATRIX[0], small, places, Path(t))
    if failed:
        raise SystemExit("files differ: " + ", ".join(failed))
    if len({next(iter(v.values())) for v in record["files"].values()}) != len(
        record["files"]
    ):
        raise SystemExit("two types gave one file, so the check shows nothing")
    if a.save:
        a.save.write_text(json.dumps(record, indent=1) + "\n")


def main():
    p = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    suites = {"kernel": kernel, "defects": defects, "objects": objects, "files": files, "sanitizer": sanitizer}  # fmt: skip
    p.add_argument("suite", choices=suites)
    p.add_argument("--built", type=Path, default=ROOT / "build/gguf-quant")
    p.add_argument("--models", type=Path, default=ROOT / ".local/refs")
    p.add_argument(
        "--trials",
        type=int,
        default=100_000,
        help="groups of 8 sub-blocks per call and seed",
    )
    p.add_argument(
        "--rounds", type=int, default=100, help="matrices per class and seed"
    )
    p.add_argument("--seeds", type=int, default=2)
    p.add_argument(
        "--jobs", type=int, default=2, help="defects, or runs with one thread, at once"
    )
    p.add_argument(
        "--plain",
        nargs="*",
        default=[],
        metavar="CC",
        help="compilers with their options, for objects",
    )
    p.add_argument(
        "--save", type=Path, metavar="JSON", help="write the record of files"
    )
    a = p.parse_args()
    up_to_date(a.built)
    suites[a.suite](a.built.resolve(), a)


if __name__ == "__main__":
    sys.exit(main())
