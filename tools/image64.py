"""Build the machine code that the Lean proofs are about, and compare the two.

  python3 -B tools/image64.py build --arch x86|arm64    build/math64_image/<arch>/
  python3 -B tools/image64.py lean  --arch x86|arm64    write the bytes to AsIf/<ISA>/Image64.lean
  python3 -B tools/image64.py check --arch x86|arm64    compare them with a new build in memory
  python3 -B tools/image64.py forms --arch x86|arm64    list the forms of instructions
  python3 -B tools/image64.py boundary --arch x86|arm64 list the registers of arguments and results
  python3 -B tools/image64.py calls --arch x86|arm64    write them to AsIf/<ISA>/Calls64.lean

The functions are the 38 in kernels/math64. With `--width 32` they are the 101 in
kernels/x86_64/math_core_cr.h, and 64 is 32 in the names of the files. With `--width leaf` they are
those in kernels/leaf_image/library.c, the files are build/leaf_image and ImageLeaf.lean, and the
library for arm64 also has kernels/aarch64/bf16.S. `--width loop` is the same for the loops over
arrays in kernels/loop_image/library.c, and `--width quant` for the checks of quantized weights in
kernels/quant_image/library.c. `--width tile` is the AVX-512 tile of kernels/x86_64/q4_columns.h, only
for x86, with the flags of benchmarks/columns.mk. Its Lean file also has the bytes of each function as
a list, for the machine in AsIf/X86/ISA. `--width ndimage` is the uniform filter for groups of lines
in kernels/ndimage_image/library.c, with the flags of SciPy's release build. These five have no file
with the calls.

`x86` is a shared object for x86-64 Linux with AVX, FMA, BMI1, BMI2 and LZCNT. `arm64` is a dynamic
library for macOS on Apple silicon. Any host of the development shell compiles both object files.
The GNU linker makes the first library, so that needs Linux, and the linker of Apple the second one.

`check` fails if one of these differs:
- two new builds, one of them from a copy of the sources in another directory, as whole files;
- the bytes of the text and of the constants in the Lean file, and the place of each function;
- the same bytes in the memory of this process after it loaded the library, if the host can;
- the list of functions: boundary.h, the headers and the library have to name the same ones;
- the imports, which are calloc, free and abort in three slots for binary64 and none for the other
  images, and no other relocation.

The proofs take the bytes from the Lean file. So what is trusted here is only that the library which
runs has the bytes that `check` compared. The compiler, the linker and `functions.json` are not.
"""

import argparse
import ctypes
import hashlib
import json
import math
import os
import platform
import re
import shutil
import struct
import subprocess
import sys
import tempfile
from bisect import bisect_right
from collections import defaultdict
from dataclasses import dataclass, field
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CLANG = "23.1.5"

# The language: as the proofs of the C code need it.
FLAGS = [
    "-std=c11", "-ffp-contract=off", "-fno-math-errno", "-nostdlibinc",
    "-Wall", "-Wextra", "-Werror", "-Wno-unused-function", "-Wno-ignored-attributes",
]  # fmt: skip
# The machine code: few forms of instructions, calls that return, no calls of `memset` or `memcpy`.
FLAGS += [
    "-O2", "-fPIC", "-fvisibility=hidden", "-ffunction-sections", "-fomit-frame-pointer",
    "-fno-vectorize", "-fno-slp-vectorize", "-mllvm", "-disable-loop-idiom-all", "-fno-jump-tables",
    "-fno-optimize-sibling-calls", "-fno-stack-protector", "-fno-asynchronous-unwind-tables",
    "-fno-unwind-tables",
]  # fmt: skip


# The machine code of the tile: the flags of benchmarks/columns.mk, and nothing of the system.
TILE = [
    "-std=c11", "-Wall", "-Wextra", "-Werror", "-O3", "-fno-fast-math", "-ffp-contract=off",
    "-fno-lto", "-march=znver5", "-mprefer-vector-width=512", "-fPIC", "-nostdlibinc",
    "-fvisibility=hidden", "-ffunction-sections", "-fomit-frame-pointer", "-fcf-protection=none",
    "-fno-stack-protector", "-fno-asynchronous-unwind-tables", "-fno-unwind-tables",
    "--target=x86_64-unknown-linux-gnu",
]  # fmt: skip
# The machine code of the filter: the flags of SciPy's release build, and flags for the layout.
SCIPY = [
    "-std=c17", "-O3", "-DNDEBUG", "-fPIC", "-Wall", "-Wextra", "-Werror", "-nostdlibinc",
    "-fvisibility=hidden", "-ffunction-sections", "-fno-asynchronous-unwind-tables",
    "-fno-unwind-tables",
]  # fmt: skip


def feature(*names):
    return [
        word
        for name in names
        for word in ("-Xclang", "-target-feature", "-Xclang", name)
    ]


@dataclass(frozen=True)
class Machine:
    """What the images of one machine have in common."""

    flags: list[str]
    suffix: str
    part: str
    title: str
    host: tuple[str, str]
    prefix: str
    padding: bytes


ARCHES = {
    "x86": Machine(
        # No AVX2, so no 256-bit integers. The first feature turns off a test before each division
        # that takes a shorter one for small numbers, the second one 256-bit copies.
        flags=[
            "--target=x86_64-unknown-linux-gnu",
            "-fcf-protection=none",
            "-mno-red-zone",
            "-falign-loops=1",
            "-mavx",
            "-mfma",
            "-mbmi",
            "-mbmi2",
            "-mlzcnt",
            *feature("-idivq-to-divl", "+slow-unaligned-mem-32"),
        ],
        suffix=".so",
        part="X86",
        title="x86-64 Linux",
        host=("Linux", "x86_64"),
        prefix="",
        padding=b"\xcc",
    ),
    "arm64": Machine(
        # `generic` leaves out the padding inside of functions that Clang adds for Apple's cores.
        flags=[
            "--target=arm64-apple-macos14",
            "-mcpu=generic",
            "-falign-functions=4",
        ],
        suffix=".dylib",
        part="AArch64",
        title="macOS on Apple silicon",
        host=("Darwin", "arm64"),
        prefix="_",
        padding=bytes.fromhex("000020d4"),  # brk #0
    ),
}


# `headers` are the files with the functions, and `uses` other files that the build reads. `pieces`
# are static functions of these that library.c keeps out of line. `loops` says which loops Clang may
# copy, and `more` has flags for the x86 image. The tables of binary32 are many, and some are used
# only as numbers in the code, so each one gets a section that the linker can drop. `assembly` is
# only for arm64. `flags` has the flags for each machine in place of all others. `lists` says whether
# the Lean file also has the bytes of each function as a list, and `constants` whether the image for
# x86 has any. `names` are the functions to look for in `headers`.
@dataclass(frozen=True)
class Functions:
    """What the images of one set of functions have in common."""

    source: Path
    library: str
    step: str
    name: str
    headers: Path
    origin: str
    public: str
    anchor: str
    uses: list[Path] = field(default_factory=list)
    imports: tuple[str, ...] = ()
    own: tuple[str, ...] = ()
    define: list[str] = field(default_factory=list)
    more: list[str] = field(default_factory=list)
    script: Path | None = None
    assembly: dict[str, Path] = field(default_factory=dict)
    pieces: dict[str, Path] = field(default_factory=dict)
    loops: tuple[str, ...] = ("-fno-unroll-loops",)
    flags: dict[str, list[str]] | None = None
    lists: bool = False
    constants: bool = True
    names: str = r"as_?if_\w+"


WIDTHS = {
    64: Functions(
        source=Path("kernels/math64_image"),
        library="libas_if_math64",
        step="asif_m64_",
        name="binary64",
        headers=Path("kernels/math64"),
        origin="the headers in\n`kernels/math64`",
        imports=("calloc", "free", "abort"),
        own=("__udivti3", "__umodti3"),
        public="as_if_*_cr",
        anchor="as_if_exp_cr",
    ),
    32: Functions(
        source=Path("kernels/math32_image"),
        library="libas_if_math32",
        step="asif_m32_",
        name="binary32",
        headers=Path("kernels/x86_64/math_core_cr.h"),
        origin="the header\n`kernels/x86_64/math_core_cr.h`",
        public="as_if_*_cr",
        anchor="as_if_expf_cr",
        more=["-fdata-sections"],
    ),
    "leaf": Functions(
        source=Path("kernels/leaf_image"),
        library="libas_if_leaf",
        step="asif_leaf_",
        name="leaf functions",
        headers=Path("kernels/leaf_image/library.c"),
        uses=[
            Path("kernels/square_mean.h"),
            Path("kernels/observed_scale.h"),
            Path("kernels/math32_image/x86.ld"),
            Path("kernels/aarch64/bf16.S"),
        ],
        origin="the files\nthat it includes",
        public="as_if_*",
        anchor="as_if_mean_guard_leaf",
        define=["-DAS_IF_MEAN_PORTABLE"],
        script=Path("kernels/math32_image/x86.ld"),
        assembly={"as_if_bf16": Path("kernels/aarch64/bf16.S")},
    ),
    "loop": Functions(
        source=Path("kernels/loop_image"),
        library="libas_if_loop",
        step="asif_loop_",
        name="loops over arrays",
        headers=Path("kernels/loop_image/library.c"),
        uses=[
            Path("kernels/square_mean.h"),
            Path("kernels/observed_scale.h"),
            Path("kernels/math32_image/x86.ld"),
        ],
        origin="the files\nthat it includes",
        public="as_if_*",
        anchor="as_if_uniform_group",
        define=["-DAS_IF_MEAN_PORTABLE"],
        script=Path("kernels/math32_image/x86.ld"),
        pieces=dict.fromkeys(
            ("as_if_mean_serial_sum", "as_if_mean_tree", "as_if_mean_apply"),
            Path("kernels/square_mean.h"),
        ),
        # A loop with a constant count of 8 or 16 is unrolled in full, so that no array of the C code
        # is on the stack with an index. No other loop is.
        loops=(
            "-mllvm",
            "-unroll-runtime=false",
            "-mllvm",
            "-unroll-allow-partial=false",
            "-mllvm",
            "-unroll-threshold=4000",
        ),
    ),
    "quant": Functions(
        source=Path("kernels/quant_image"),
        library="libas_if_quant",
        step="asif_quant_",
        name="checks of quantized weights",
        headers=Path("kernels/quant_image/library.c"),
        uses=[
            Path("kernels/x86_64/llm_quantdot.h"),
            Path("kernels/math32_image/x86.ld"),
        ],
        origin="the file\nthat it includes",
        public="as_if_*",
        anchor="as_if_nearest_int",
        # Not the flags of the other images for x86. With those Clang uses `popcnt` here, and without
        # that `blsr`. The executor of the proofs does not know `blsr`, and it did not know `popcnt`
        # when these proofs were made. So a theorem is about this build, and not about one for
        # x86-64-v3 or with the flags of benchmarks/columns.mk.
        more=["-mno-popcnt", "-mno-bmi", "-mno-bmi2"],
        script=Path("kernels/math32_image/x86.ld"),
    ),
    "tile": Functions(
        source=Path("kernels/tile_image"),
        library="libas_if_tile",
        step="asif_tile_",
        name="the Q4 tile",
        headers=Path("kernels/tile_image/library.c"),
        uses=[
            Path("kernels/x86_64/llm_quantdot.h"),
            Path("kernels/x86_64/q4_columns.h"),
            Path("kernels/math32_image/x86.ld"),
        ],
        origin="the files\nthat it includes",
        public="as_if_*",
        anchor="as_if_q4_tile1_fused",
        script=Path("kernels/math32_image/x86.ld"),
        flags={"x86": TILE},
        lists=True,
    ),
    "ndimage": Functions(
        source=Path("kernels/ndimage_image"),
        library="libas_if_ndimage",
        step="asif_ndimage_",
        name="the uniform filter of SciPy",
        headers=Path("kernels/ndimage_image/library.c"),
        origin="the file\nthat it includes",
        public="_uniform_filter_*",
        anchor="_uniform_filter_groups",
        flags={
            "x86": [
                *SCIPY,
                "-fcf-protection=none",
                "--target=x86_64-unknown-linux-gnu",
            ],
            "arm64": [*SCIPY, "--target=arm64-apple-macos14"],
        },
        constants=False,
        names="_uniform_filter_groups?",
    ),
}


class Target:
    """One of the images: the functions of one width on one machine."""

    def __init__(self, arch, width=64):
        self.arch, self.width = arch, width
        machine, functions = ARCHES[arch], WIDTHS[width]
        if functions.flags and arch not in functions.flags:
            raise SystemExit(f"{functions.name}: not for {arch}")
        self.source, self.step = functions.source, functions.step
        self.headers, self.origin = functions.headers, functions.origin
        self.uses, self.imports = functions.uses, functions.imports
        self.assembly = functions.assembly if arch == "arm64" else {}
        self.pieces = functions.pieces
        self.own = (*functions.own, *self.assembly, *self.pieces)
        self.public, self.anchor = functions.public, functions.anchor
        self.script = functions.script or self.source / "x86.ld"
        self.flags = [*FLAGS, "-isystem", self.source / "sys", *machine.flags]
        self.flags += [*functions.loops, *functions.define]
        self.flags += functions.more if arch == "x86" else []
        if functions.flags:
            self.flags = [*functions.flags[arch], "-isystem", self.source / "sys"]
        self.lists, self.constants = functions.lists, functions.constants
        self.names = functions.names
        self.triple = machine.flags[:1]
        self.library = functions.library + machine.suffix
        module = f"Image{str(width).capitalize()}"
        self.lean = Path(f"AsIf/{machine.part}/{module}.lean")
        self.space = f"AsIf.{machine.part}.{module}"
        self.title, self.prefix = machine.title, machine.prefix
        self.padding = machine.padding
        self.loads = (platform.system(), platform.machine()) == machine.host
        self.directory = ROOT / "build" / self.source.name / arch
        self.name = f"{arch}, {functions.name}"
        # Whether a Lean file has the registers of each function.
        self.calls = isinstance(width, int)

    def __str__(self):
        return self.name


class Difference(Exception):
    """Two things that have to be equal are not."""


def run(command, **options):
    command = [str(word) for word in command]
    done = subprocess.run(
        command, capture_output=True, text=True, check=False, **options
    )
    if done.returncode:
        raise SystemExit(f"{' '.join(command)}\n{done.stdout}{done.stderr}")
    return done.stdout


def clean():
    """The environment without the variables that a Nix shell passes to its compiler and linker."""
    return {
        k: v for k, v in os.environ.items() if not k.startswith(("NIX_", "SOURCE_DATE"))
    }


def sure(match):
    """A match that has to exist."""
    if match is None:
        raise ValueError("a pattern does not match")
    return match


def compiler():
    """Clang itself, and not the script around it that adds flags."""
    text = run(["clang", "--version"])
    found = sure(re.search(r"clang version (\S+)", text))[1]
    if found != CLANG:
        raise SystemExit(f"Clang {found} instead of {CLANG}")
    directory = sure(re.search(r"^InstalledDir: (.*)$", text, re.MULTILINE))[1]
    return Path(directory) / "clang"


def linker():
    """The same for the linker."""
    for directory in os.environ["PATH"].split(":"):
        path = Path(directory) / "ld"
        if path.is_file() and path.read_bytes()[:2] != b"#!":
            return path
    raise SystemExit("no linker in the path")


def compile_object(target, output, root=ROOT, extra=()):
    source = target.source / "library.c"
    command = [compiler(), *target.flags, *extra, "-c", source, "-o", output]
    run(command, cwd=root, env=clean())


def assemble(target, directory, root=ROOT):
    """The object files of the assembly in the image."""
    objects = []
    for name, source in target.assembly.items():
        objects.append(directory / f"{name}.o")
        command = [compiler(), *target.triple, "-c", source, "-o", objects[-1]]
        run(command, cwd=root, env=clean())
    return objects


def link(target, objects, output, root=ROOT):
    """The library `output` from object files. Its name is part of a Mach-O file."""
    if target.arch == "x86":
        command = [
            linker(), "-shared", "-Bsymbolic", "-z", "now", "-z", "relro", "-z", "noexecstack",
            "--hash-style=gnu", "--build-id=none", "--gc-sections", "--fatal-warnings",
            "--no-ld-generated-unwind-info", "-T", root / target.script,
            "-soname", output.name,
        ]  # fmt: skip
    else:
        command = [
            linker(), "-dylib", "-arch", "arm64", "-platform_version", "macos", "14.0", "14.0",
            "-dead_strip", "-no_compact_unwind", "-exported_symbol", f"_{target.public}",
            "-install_name", f"@rpath/{output.name}",
            "-syslibroot", os.environ["SDKROOT"], "-lSystem",
        ]  # fmt: skip
    run([*command, *objects, "-o", output], env=clean())


# The library, read without any tool.


class Image:
    """The parts of a linked library. An address counts from the start of the file in memory."""

    def __init__(self, target, path):
        self.target, self.path, self.data = target, Path(path), Path(path).read_bytes()
        self.sections, self.symbols, self.relocated, self.segments = {}, {}, {}, []
        (self.elf if target.arch == "x86" else self.macho)()
        self.text = self.sections["text"]
        self.rodata = self.sections["rodata"]
        starts = sorted(set(self.symbols.values()))
        self.end = self.symbols.pop(f"{target.step}end", None)
        self.functions, self.tables = {}, {}
        for name, address in sorted(self.symbols.items(), key=lambda item: item[1]):
            for kind, (start, size) in (
                (self.functions, self.text),
                (self.tables, self.rodata),
            ):
                if start <= address < start + size:
                    after = starts[bisect_right(starts, address) :] + [start + size]
                    kind[name] = (
                        address,
                        self.sizes.get(name, min(after[0], start + size) - address),
                    )

    def bytes(self, address, size):
        return self.data[address : address + size]

    def text_of(self, offset):
        return self.data[offset : self.data.index(b"\0", offset)].decode()

    def elf(self):
        data = self.data
        if data[:6] != b"\x7fELF\2\1" or struct.unpack_from("<HH", data, 16) != (3, 62):
            raise Difference(f"{self.path} is not a shared object for x86-64")
        phoff, shoff = struct.unpack_from("<QQ", data, 32)
        phsize, phnum, shsize, shnum, shstr = struct.unpack_from("<5H", data, 54)
        heads = [
            struct.unpack_from("<IIQQQQIIQQ", data, shoff + i * shsize)
            for i in range(shnum)
        ]
        names = [self.text_of(heads[shstr][4] + head[0]) for head in heads]
        for name, head in zip(names, heads):
            if head[2] & 2:
                if head[3] != head[4] and name in (".text", ".rodata"):
                    raise Difference(
                        f"{name}: its address is not its offset in the file"
                    )
                self.sections[name.lstrip(".")] = (head[3], head[5])
        expected = {"gnu.hash", "dynsym", "dynstr", "text", "rodata", "dynamic"}
        expected |= {"rela.dyn", "slots"} if self.target.imports else set()
        if not self.target.constants:
            # As for arm64: an empty part at the end of the text.
            expected.remove("rodata")
        if set(self.sections) != expected:
            raise Difference(f"unexpected sections: {sorted(self.sections)}")
        self.sections.setdefault("rodata", (sum(self.sections["text"]), 0))
        for i in range(phnum):
            kind, flags, offset, address, _, _, size, _ = struct.unpack_from(
                "<IIQQQQQQ", data, phoff + i * phsize
            )
            if kind == 0x6474E552:
                self.sealed = (address, size)
            elif kind == 1:
                self.segments.append(
                    (
                        address,
                        size,
                        "".join("rwx"[2 - b] for b in (2, 1, 0) if flags >> b & 1),
                    )
                )
        for address, size, mode in self.segments:
            last = address + size
            if "w" in mode and (self.sealed != (address, size) or last % 4096):
                raise Difference("the loader does not make all data read only")
        self.sizes = {}
        tables = {}
        for i, head in enumerate(heads):
            if head[1] in (2, 11):
                tables[i] = []
                for at in range(head[4], head[4] + head[5], 24):
                    name, info, _, index, value, size = struct.unpack_from(
                        "<IBBHQQ", data, at
                    )
                    name = self.text_of(heads[head[6]][4] + name)
                    tables[i].append(name)
                    if index and info & 15 in (1, 2):
                        self.symbols[name], self.sizes[name] = value, size
        for i, head in enumerate(heads):
            if head[1] in (4, 9):
                if head[1] == 9:
                    raise Difference("a relocation without an addend")
                for at in range(head[4], head[4] + head[5], 24):
                    offset, info, addend = struct.unpack_from("<QQq", data, at)
                    # R_X86_64_64
                    if info & 0xFFFFFFFF != 1 or addend:
                        raise Difference(f"unexpected relocation at {offset:#x}")
                    self.relocated[offset] = tables[head[6]][info >> 32]

    def macho(self):
        data = self.data
        magic, cpu, _, kind, count, _, _, _ = struct.unpack_from("<8I", data, 0)
        if (magic, cpu, kind) != (0xFEEDFACF, 0x100000C, 6):
            raise Difference(f"{self.path} is not a dynamic library for arm64")
        self.sizes = {}
        at, constants, names, fixups = 32, [], [], None
        for _ in range(count):
            command, size = struct.unpack_from("<II", data, at)
            if command == 0x19:
                segment = data[at + 8 : at + 24].rstrip(b"\0").decode()
                address, length, offset, _, _, protection, sections, _ = (
                    struct.unpack_from("<QQQQiiII", data, at + 24)
                )
                self.segments.append(
                    (
                        address,
                        length,
                        "".join("rwx"[b] for b in range(3) if protection >> b & 1),
                    )
                )
                for i in range(sections):
                    entry = at + 72 + 80 * i
                    name = data[entry : entry + 16].rstrip(b"\0").decode()
                    where, length, offset = struct.unpack_from("<QQI", data, entry + 32)
                    names.append(f"{segment},{name}")
                    if where != offset:
                        raise Difference(
                            f"{name}: its address is not its offset in the file"
                        )
                    if (segment, name) == ("__TEXT", "__text"):
                        self.sections["text"] = (where, length)
                    elif segment == "__TEXT":
                        constants.append((where, where + length))
                    else:
                        self.sections["slots"] = (where, length)
            elif command == 2:
                offset, number, strings, _ = struct.unpack_from("<4I", data, at + 8)
                for i in range(number):
                    name, kind, _, _, value = struct.unpack_from(
                        "<IBBHQ", data, offset + 16 * i
                    )
                    if kind & 0xE == 0xE and not kind & 0xE0:
                        self.symbols[self.text_of(strings + name)[1:]] = value
            elif command == 0x80000034:
                fixups = struct.unpack_from("<I", data, at + 8)[0]
            at += size
        expected = {
            "__TEXT,__text",
            "__TEXT,__const",
            "__TEXT,__literal8",
            "__TEXT,__literal16",
        }
        slots = {"__DATA_CONST,__const"} if self.target.imports else set()
        if set(names) - expected != slots:
            raise Difference(f"unexpected sections: {names}")
        # Without constants the part is empty, at the end of the text.
        constants = constants or [(sum(self.sections["text"]),) * 2]
        start = min(first for first, _ in constants)
        self.sections["rodata"] = (start, max(last for _, last in constants) - start)
        if fixups is None:
            return
        # The chain of fixups: one page of slots, and each slot names an import.
        _, starts, imports, symbols, number, layout, _ = struct.unpack_from(
            "<7I", data, fixups
        )
        if layout != 1:
            raise Difference("unexpected layout of the imports")
        found = []
        for i in range(number):
            word = struct.unpack_from("<I", data, fixups + imports + 4 * i)[0]
            found.append(self.text_of(fixups + symbols + (word >> 9))[1:])
        base = fixups + starts
        for i in range(struct.unpack_from("<I", data, base)[0]):
            offset = struct.unpack_from("<I", data, base + 4 + 4 * i)[0]
            if not offset:
                continue
            _, page, form, segment, _, pages = struct.unpack_from(
                "<IHHQIH", data, base + offset
            )
            for j in range(pages):
                first = struct.unpack_from("<H", data, base + offset + 22 + 2 * j)[0]
                if first == 0xFFFF:
                    continue
                where = segment + j * page + first
                while True:
                    word = struct.unpack_from("<Q", data, where)[0]
                    if form != 6 or not word >> 63 or word >> 24 & 0xFF:
                        raise Difference(f"unexpected fixup at {where:#x}")
                    self.relocated[where] = found[word & 0xFFFFFF]
                    if not word >> 51 & 0xFFF:
                        break
                    where += 4 * (word >> 51 & 0xFFF)


# What the sources say.


def headers(target, root=ROOT):
    """The files with the sources of the functions."""
    path = root / target.headers
    return sorted(path.glob("*.h")) if path.is_dir() else [path]


def helpers(target, root=ROOT):
    """The functions of the headers, with the header and the line of each."""
    found = {}
    for path in headers(target, root):
        text = path.read_text()
        for match in re.finditer(
            rf"^(?:static inline )?\w[^;{{=]*?\b({target.names})\([^{{;]*?\)\s\{{",
            text,
            re.MULTILINE,
        ):
            line = text.count("\n", 0, match.start()) + 1
            found[match[1]] = f"{path.relative_to(root)}:{line}"
    # library.c turns some functions with results behind pointers into `<name>_regs`.
    for name in boundary(target, root):
        if name.endswith("_regs") and name.removesuffix("_regs") in found:
            found[name] = found[name.removesuffix("_regs")]
    return found


def boundary(target, root=ROOT):
    """The functions that boundary.h keeps out of line."""
    text = re.sub(
        r"/\*.*?\*/",
        "",
        (root / target.source / "boundary.h").read_text(),
        flags=re.DOTALL,
    )
    return re.findall(
        r"^ASIF_(?:M\d\d|LEAF|LOOP|QUANT|TILE|NDIMAGE)_(?:STEP|MANY|TIE|PUBLIC) [^;(]*?\b(\w+)\(",
        text,
        re.MULTILINE,
    )


def inspect(image):
    """Stop if the library has anything else than the functions, the constants and three slots."""
    target = image.target
    known, wanted = helpers(target), boundary(target)
    if len(set(wanted)) != len(wanted) or set(wanted) - set(known):
        raise Difference(
            f"boundary.h: {sorted(set(wanted) - set(known)) or 'a name twice'}"
        )
    public = {name for name in known if name.startswith("as_if_")}
    if public - set(wanted):
        raise Difference(f"boundary.h lacks {sorted(public - set(wanted))}")
    names = set(wanted) | set(target.own)
    if names != set(image.functions):
        raise Difference(
            f"functions of the library: {sorted(names ^ set(image.functions))}"
        )
    actual = {image.symbols.get(f"{target.step}slot_{n}"): n for n in target.imports}
    size = image.sections.get("slots", (0, 0))[1]
    if image.relocated != actual or size != 8 * len(actual):
        raise Difference(f"relocations: {image.relocated}")
    end = 0
    for name, (start, size) in image.functions.items():
        if start < end or size <= 0:
            raise Difference(f"{name} overlaps the function before it")
        padding = image.bytes(end, start - end) if end else b""
        if padding.strip(b"\xcc"):
            raise Difference(f"code between two functions before {name}")
        end = start + size
    # A decoder may look at the 16 bytes from any instruction on.
    padding, unit = (
        image.bytes(end, sum(image.text) - end),
        target.padding,
    )
    if len(padding) < 16 or padding != unit * (len(padding) // len(unit)):
        raise Difference("no padding behind the last function")
    for part, allowed in (
        (image.text, "rx"),
        (image.rodata, "rx" if target.arch == "arm64" else "r"),
    ):
        if not part[1]:
            continue
        [mode] = [
            m
            for a, n, m in image.segments
            if a <= part[0] and part[0] + part[1] <= a + n
        ]
        if mode != allowed:
            raise Difference(f"a segment is {mode} and not {allowed}")


# The disassembly. No proof and no check depends on it.


def disassemble(image):
    """Address, bytes, mnemonic and operands of every instruction, by function."""
    text = run(["llvm-objdump", "-d", "--print-imm-hex", image.path])
    code, name = defaultdict(list), None
    for line in text.splitlines():
        if match := re.match(r"^[0-9a-f]+ <(.*)>:$", line):
            name = match[1][len(image.target.prefix) :]
        elif match := re.match(
            r"^\s*([0-9a-f]+): ((?:[0-9a-f]{2}\s)+|[0-9a-f]{8}\s)\s*(.*)$", line
        ):
            address = int(match[1], 16)
            start, size = image.functions.get(name, (0, 0))
            if address < start + size:
                words = re.split(r"\s+[#;]\s", match[3], maxsplit=1)[0].split(None, 1)
                operands = words[1].strip() if len(words) > 1 else ""
                code[name].append(
                    (address, "".join(match[2].split()), words[0], operands)
                )
    return code, text


def operands_of(text):
    parts, depth, part = [], 0, ""
    for letter in text:
        depth += (letter in "([{") - (letter in ")]}")
        if letter == "," and depth == 0:
            parts.append(part.strip())
            part = ""
        else:
            part += letter
    return parts + [part.strip()] if part.strip() else parts


REGISTERS = [
    "rax", "rbx", "rcx", "rdx", "rsi", "rdi", "rbp", "rsp", "r8", "r9", "r10", "r11",
    "r12", "r13", "r14", "r15",
]  # fmt: skip


def kind_x86(text):
    if text.startswith("$"):
        return "imm"
    if match := re.fullmatch(r"(\*?)%(\w+)", text):
        name = match[2]
        if name in REGISTERS:
            return match[1] + "r64"
        for pattern, kind in (
            (r"cl", "cl"),
            (r"e..|r\d+d", "r32"),
            (r"r\d+b|[abcd]l|[sd]il|[sb]pl", "r8"),
            (r"r\d+w|[abcd]x|[sd]i|[sb]p", "r16"),
            (r"xmm\d+", "xmm"),
            (r"ymm\d+", "ymm"),
            (r"zmm\d+", "zmm"),
        ):
            if re.fullmatch(pattern, name):
                return kind
    if text.endswith("{1to16}"):
        return kind_x86(text.removesuffix("{1to16}")) + "{1to16}"
    memory = r"(\*?)(-?0x[0-9a-f]+)?\((%\w+)?(?:,(%\w+)(?:,(\d))?)?\)"
    if match := re.fullmatch(memory, text):
        star, shift, base, index, scale = match.groups()
        if base == "%rip":
            return star + "[rip+disp32]"
        parts = ["base"] if base else []
        parts += [f"index*{scale or 1}"] if index else []
        if shift:
            parts.append("disp8" if base and -128 <= int(shift, 16) < 128 else "disp32")
        return f"{star}[{'+'.join(parts)}]"
    return "rel" if re.match(r"0x[0-9a-f]+ <", text) else "?" + text


def kind_arm64(text):
    if text.startswith("#"):
        return "imm"
    if match := re.fullmatch(r"([us]xt[bhwx]|lsl|lsr|asr|ror|msl)( #\w+)?", text):
        return match[1] + ("#" if match[2] else "")
    if match := re.fullmatch(r"([xwdsqhb])(\d+|zr)", text):
        return match[0] if match[2] == "zr" else match[1]
    if text in ("sp", "wsp"):
        return text
    if match := re.fullmatch(r"v\d+(\.\w+)?(\[\d+\])?", text):
        return "v" + (match[1] or "") + ("[i]" if match[2] else "")
    if match := re.fullmatch(r"\[(.*)\](!?)", text):
        return (
            "["
            + ",".join(kind_arm64(part) for part in operands_of(match[1]))
            + "]"
            + match[2]
        )
    if text in [
        "eq",
        "ne",
        "hs",
        "lo",
        "mi",
        "pl",
        "vs",
        "vc",
        "hi",
        "ls",
        "ge",
        "lt",
        "gt",
        "le",
        "al",
    ]:
        return "cond"
    return "rel" if re.match(r"0x[0-9a-f]+", text) else "?" + text


def forms(image):
    """The distinct mnemonics with their kinds of operands."""
    code, _ = disassemble(image)
    kind = kind_x86 if image.target.arch == "x86" else kind_arm64
    found = defaultdict(list)
    for name, body in code.items():
        for _, raw, mnemonic, operands in body:
            kinds = " , ".join(kind(part) for part in operands_of(operands))
            if image.target.arch == "x86" and raw.startswith("62"):
                # The text does not say whether a distance is one byte, times the width, or four.
                kinds = re.sub(r"\+disp(8|32)\b(?<!rip.disp32)", "+disp", kinds)
            key = (mnemonic, kinds)
            found[key].append((name, raw, f"{mnemonic} {operands}".strip()))
    count = sum(map(len, code.values()))
    lines = [
        f"# {count} instructions, {len({key[0] for key in found})} mnemonics,",
        f"# {len(found)} forms, {len(code)} functions, from {image.path.name}.",
        "# Columns, separated by tabs: mnemonic (llvm-objdump, AT&T order for x86: sources first),",
        "# kinds of the operands, count, first encoding (bytes in memory order for x86, the word of",
        "# 32 bits for arm64), its text, and the functions.",
    ]
    for key, uses in sorted(found.items()):
        names = " ".join(
            sorted({name.removeprefix(image.target.step) for name, _, _ in uses})
        )
        lines.append("\t".join([*key, str(len(uses)), uses[0][1], uses[0][2], names]))
    return "\n".join(lines) + "\n"


# How many bytes an instruction reads at an address. `leaq` only forms the address.
READS = {
    "leaq": None,
    "callq": 8,
    "vbroadcastss": 4,
    "vmovd": 4,
    "vmovq": 8,
    "vmovddup": 8,
}
for width, letter in ((4, "s"), (8, "d")):
    scalar = [
        f"v{name}s{letter}"
        for name in ["mov", "add", "sub", "mul", "div", "ucomi", "sqrt"]
    ]
    scalar += [
        f"vf{sign}{form}s{letter}"
        for sign in ("madd", "msub", "nmadd", "nmsub")
        for form in (132, 213, 231)
    ]
    READS |= dict.fromkeys(scalar, width)
    READS |= {
        f"v{name}p{letter}": 16 for name in ["mova", "and", "xor", "or", "sub", "blend"]
    }
READS |= dict.fromkeys(["vpand", "vpxor", "vpunpckldq", "vbroadcasti32x4"], 16)


def reads(image, body):
    """The addresses of constants and slots that a function forms or reads, with the width of a
    direct access, or None for the address of a table."""
    found = []
    for at, raw, mnemonic, operands in body:
        if image.target.arch == "x86":
            if match := re.search(r"(-?0x[0-9a-f]+)\(%rip\)", operands):
                if mnemonic not in READS:
                    raise Difference(f"unknown width of {mnemonic}")
                address = at + len(raw) // 2 + int(match[1], 16)
                found.append((address, READS[mnemonic]))
        elif mnemonic == "adrp":
            raise Difference("the linker left an address in two parts")
        elif match := re.fullmatch(r"([a-z])\d+, 0x([0-9a-f]+)(?: <.*)?", operands):
            if mnemonic not in ("adr", "ldr"):
                continue
            width = {"w": 4, "x": 8, "s": 4, "d": 8, "q": 16}[match[1]]
            found.append((int(match[2], 16), None if mnemonic == "adr" else width))
    return found


def declared(target):
    """The sizes of the tables of words, from the headers. A Mach-O file has no sizes."""
    found = {}
    pattern = r"^static const uint(32|64)_t (\w+)((?:\[\d+\])*) ="
    for path in headers(target):
        for bits, name, counts in re.findall(pattern, path.read_text(), re.MULTILINE):
            found[name] = (
                int(bits) // 8 * math.prod(map(int, re.findall(r"\d+", counts)))
            )
    return found


def shape(body):
    """The loops of a function, as pairs of the first address and the address of the jump back, and
    the number of paths from its entry to an exit that take no jump back."""
    after = {at: at + len(raw) // 2 for at, raw, _, _ in body}
    follow = {}
    for at, _, mnemonic, operands in body:
        target = re.search(r"\b0x([0-9a-f]+)(?: <|$)", operands)
        jump = re.match(r"j|b$|b\.|cbn?z|tbn?z", mnemonic)
        follow[at] = [int(target[1], 16)] if jump and target else []
        if mnemonic not in ("jmp", "b", "retq", "ret") and after[at] in after:
            follow[at].append(after[at])
    # A depth-first walk: an edge to an address that is still open closes a loop.
    loops, paths, open_ = set(), {}, set()
    stack = [(body[0][0], iter(follow[body[0][0]]))]
    open_.add(body[0][0])
    while stack:
        at, rest = stack[-1]
        for to in rest:
            if to in open_:
                loops.add((to, at))
            elif to not in paths:
                open_.add(to)
                stack.append((to, iter(follow[to])))
                break
        else:
            forward = [paths[to] for to in follow[at] if (to, at) not in loops]
            paths[at] = sum(forward) if forward else 1
            open_.remove(at)
            stack.pop()
    return sorted(loops), paths[body[0][0]]


def describe(image):
    """What the authors of the proofs want to know about each function."""
    target = image.target
    code, listing = disassemble(image)
    known, result = helpers(target), []
    names = {start: name for name, (start, _) in image.functions.items()}
    slots = image.relocated
    tables, sizes = {}, declared(target)
    for name, (start, size) in image.tables.items():
        tables[name] = (start, sizes.get(name, size))
        if size != tables[name][1] and (image.sizes or size < tables[name][1]):
            raise Difference(f"{name} has {size} bytes and not {tables[name][1]}")
    marks = {address for body in code.values() for address, _ in reads(image, body)}
    marks |= {start for start, _ in tables.values()} | {sum(image.rodata)}
    marks = sorted(marks)
    for name, (start, size) in image.functions.items():
        body, calls, branches, constants = code[name], [], 0, {}
        loops, paths = shape(body)
        for address, _, mnemonic, operands in body:
            jump = re.match(r"j|b$|b\.|cbn?z|tbn?z", mnemonic)
            place = re.search(r"\b0x([0-9a-f]+)(?: <|$)", operands)
            if mnemonic in ("callq", "bl") and place:
                calls.append(names[int(place[1], 16)])
            elif jump and place:
                to = int(place[1], 16)
                if not start <= to < start + size:
                    raise Difference(f"{name} jumps to {to:#x}")
                branches += mnemonic not in ("jmp", "b")
            elif jump:
                raise Difference(f"{name}: an indirect jump")
        for address, width in reads(image, body):
            if address in slots:
                calls.append(slots[address])
                continue
            for table, (first, length) in tables.items():
                if first <= address < first + length:
                    constants[first] = {"name": table, "offset": first, "size": length}
                    break
            else:
                # A constant without a name. Clang makes `c ? a : b` for two constants a load from a
                # pair of them, and a table inside of a function has no name either. Such a table
                # ends at the next constant that a function reads.
                width = (
                    width or next(place for place in marks if place > address) - address
                )
                constants[address] = {
                    "offset": address,
                    "size": width,
                    "bytes": image.bytes(address, width).hex(),
                }
        result.append(
            {
                "name": name,
                "source": known.get(name)
                or str(
                    (target.assembly | target.pieces).get(
                        name, f"{target.source}/library.c"
                    )
                ),
                "offset": start,
                "size": size,
                "instructions": len(body),
                "branches": branches,
                "paths": paths,
                "loops": [{"head": head, "back": back} for head, back in loops],
                "calls": sorted(set(calls)),
                "constants": [constants[key] for key in sorted(constants)],
            }
        )
    layout = {
        "arch": target.arch,
        "library": image.path.name,
        "sha256": hashlib.sha256(image.data).hexdigest(),
        "text": dict(zip(("offset", "size"), image.text)),
        "rodata": dict(zip(("offset", "size"), image.rodata)),
        "slots": {name: address for address, name in sorted(image.relocated.items())},
        "tables": {n: {"offset": a, "size": s} for n, (a, s) in tables.items()},
    }
    return {**layout, "functions": result}, listing


# The Lean file.


def number(data):
    """The bytes as one number, with the lowest address in the lowest byte."""
    return f"0x{int.from_bytes(data, 'little'):0{2 * len(data)}x}"


def lean_name(name):
    """The name of a function in Lean, which takes one with `_` in front for an internal one. The names
    of the runtime library of Clang stay as they are."""
    return name if name.startswith("__") else name.removeprefix("_")


def lean(image):
    target = image.target
    first, second = target.origin.split("\n")
    lines = [
        f"/-! Written by `tools/image64.py` from `{target.source}/library.c` and {first}",
        f"{second}. Do not edit.",
        "",
        f"The machine code of the image for {target.title}. An offset counts from the address",
        "where the image is loaded. `text` holds all code as one number, with the byte at `textOffset` in",
        "the lowest 8 bits, and `rodata` holds the constants in the same way. `tools/image64.py check`",
        "compares both with the library, on disk and in memory. -/",
        "",
        f"namespace {target.space}",
        "",
        "/-- All code, with the padding between the functions and 16 bytes or more behind the last one. -/",
        f"def textOffset : Nat := {image.text[0]:#x}",
        f"def textSize : Nat := {image.text[1]:#x}",
        f"def text : Nat :=\n  {number(image.bytes(*image.text))}",
    ]
    if image.relocated:
        lines += [
            "",
            "/-- The words of 64 bits with the addresses of the three imports. The loader fills them. -/",
        ]
    lines += [
        f"def {n}Slot : Nat := {a:#x}" for a, n in sorted(image.relocated.items())
    ]
    lines += [
        "",
        "/-- The constants. -/",
        f"def rodataOffset : Nat := {image.rodata[0]:#x}",
        f"def rodataSize : Nat := {image.rodata[1]:#x}",
        f"def rodata : Nat :=\n  {number(image.bytes(*image.rodata))}",
        "",
        "/-! The offsets of the tables in the image. -/",
        "",
    ]
    lines += [
        f"def {name}.offset : Nat := {start:#x}"
        for name, (start, _) in image.tables.items()
    ]
    lines += ["", "/-! The place of each function. -/", ""]
    for name, (start, size) in image.functions.items():
        name = lean_name(name)
        lines += [
            f"def {name}.offset : Nat := {start:#x}",
            f"def {name}.size : Nat := {size:#x}",
        ]
    if target.lists:
        lines += [
            "",
            "/-! The same code of each function, and all constants, as lists of bytes. -/",
        ]
        places = image.functions | {"rodata": image.rodata}
        for name, place in places.items():
            words = [f"0x{byte:02x}" for byte in image.bytes(*place)]
            rows = [", ".join(words[i : i + 16]) for i in range(0, len(words), 16)]
            body = ",\n    ".join(rows)
            lines += ["", f"def {name}.bytes : List (BitVec 8) :=", f"  [ {body} ]"]
    return "\n".join([*lines, "", f"end {target.space}", ""])


def compare_lean(image, path):
    """Compare the numbers in the Lean file with the library, and then the rest of the file."""
    text = path.read_text()
    found = re.findall(r"^def (\S+) : Nat :=\s+(0x[0-9a-f]+)$", text, re.MULTILINE)
    values = {name: int(value, 16) for name, value in found}
    if len(values) != len(found):
        raise Difference(f"{path}: a name twice")
    for name, place in image.functions.items():
        found = (values.get(f"{lean_name(name)}.{part}") for part in ("offset", "size"))
        if tuple(found) != place:
            raise Difference(f"{path}: {name} has another place or size in the library")
    for name, place in (("text", image.text), ("rodata", image.rodata)):
        if (values.get(f"{name}Offset"), values.get(f"{name}Size")) != place:
            raise Difference(f"{path}: {name} has another place or size in the library")
        ours, theirs = (
            image.bytes(*place),
            values[name].to_bytes(place[1] + 1, "little")[:-1],
        )
        if ours != theirs or values[name] >> 8 * place[1]:
            at = next(
                (i for i, (a, b) in enumerate(zip(ours, theirs)) if a != b), place[1]
            )
            raise Difference(
                f"{path}: the {name} differs from the library at offset {place[0] + at:#x}"
            )
    if text != lean(image):
        raise Difference(f"{path} differs from what `lean` writes")


def calls_of(image):
    """The path and the text of the Lean file with the calls. This compiles."""
    import image64_calls

    path = ROOT / str(image.target.lean).replace("Image", "Calls")
    return path, image64_calls.calls(image, image64_calls.boundary(image.target))


def compare_calls(image, path=None):
    tracked, text = calls_of(image)
    path = path or tracked
    if path.read_text() != text:
        raise Difference(f"{path} differs from what `calls` writes")


def protection(address):
    """How this process may use the memory at an address, such as "r-x"."""
    if platform.system() == "Linux":
        for line in Path("/proc/self/maps").read_text().splitlines():
            first, last = (int(word, 16) for word in line.split()[0].split("-"))
            if first <= address < last:
                return line.split()[1][:3]
        return "---"
    system = ctypes.CDLL(None)
    where, size = ctypes.c_uint64(address), ctypes.c_uint64()
    info, count, thing = (ctypes.c_int * 9)(), ctypes.c_uint32(9), ctypes.c_uint32()
    task = ctypes.c_uint32.in_dll(system, "mach_task_self_")
    places = [ctypes.byref(where), ctypes.byref(size), 9, info, ctypes.byref(count)]
    if (
        system.mach_vm_region(task, *places, ctypes.byref(thing))
        or where.value > address
    ):
        return "---"
    return "".join("rwx"[b] if info[0] >> b & 1 else "-" for b in range(3))


def compare_memory(image, path=None):
    """Load the library `path` into this process and compare its memory with the image."""
    if not image.target.loads:
        return False
    library = ctypes.CDLL(str(Path(path or image.path).resolve()))
    anchor = image.target.anchor
    base = (
        ctypes.cast(getattr(library, anchor), ctypes.c_void_p).value
        - image.symbols[anchor]
    )
    for name, (start, size) in (("text", image.text), ("constants", image.rodata)):
        loaded, stored = ctypes.string_at(base + start, size), image.bytes(start, size)
        if loaded != stored:
            at = next(i for i, (a, b) in enumerate(zip(loaded, stored)) if a != b)
            raise Difference(f"the {name} in memory differ at offset {start + at:#x}")
    process = ctypes.CDLL(None)
    for address, name in image.relocated.items():
        slot = ctypes.c_void_p.from_address(base + address).value
        if slot != ctypes.cast(getattr(process, name), ctypes.c_void_p).value:
            raise Difference(f"the slot of {name} holds another address")
    code, constant = "r-x", "r-x" if image.target.arch == "arm64" else "r--"
    slots = [(address, "r--") for address in image.relocated]
    ends = [(image.text, code)] + [(image.rodata, constant)] * bool(image.rodata[1])
    for at, wanted in slots + [(p, m) for (a, n), m in ends for p in (a, a + n - 1)]:
        if (found := protection(base + at)) != wanted:
            raise Difference(f"the memory at {at:#x} is {found} and not {wanted}")
    return True


# The commands.


def make(target, where, root=ROOT, extra=(), objects=None):
    where.mkdir(parents=True, exist_ok=True)
    if objects is None:
        objects = where / "library.o"
        compile_object(target, objects, root, extra)
    library = where / target.library
    # The end mark in library.c has to be the last function.
    link(target, [*assemble(target, where, root), objects], library, root)
    return Image(target, library)


def build(target, objects=None):
    image = make(target, target.directory, objects=objects)
    inspect(image)
    facts, listing = describe(image)
    (target.directory / "library.dis").write_text(listing)
    (target.directory / "functions.json").write_text(json.dumps(facts, indent=1) + "\n")
    return image


def check(target, lean_file=None, library=None, extra=()):
    """Raise Difference unless everything agrees."""
    with tempfile.TemporaryDirectory() as scratch:
        if library:
            image = Image(target, library)
        else:
            image = make(target, Path(scratch) / "first", extra=extra)
            copy = Path(scratch) / "second place" / "copy"
            shutil.copytree(ROOT / target.source, copy / target.source)
            for path in [*headers(target), *(ROOT / path for path in target.uses)]:
                (copy / path.relative_to(ROOT)).parent.mkdir(
                    parents=True, exist_ok=True
                )
                shutil.copy(path, copy / path.relative_to(ROOT))
            again = make(target, copy / "build", copy, extra)
            if image.data != again.data:
                raise Difference("two builds differ")
        inspect(image)
        compare_lean(image, lean_file or ROOT / target.lean)
        if target.calls and not library:
            compare_calls(image)
        loaded = compare_memory(image)
        digest = hashlib.sha256(image.data).hexdigest()
    built = "a given library" if library else "two equal builds"
    if target.calls:
        built += ", calls NOT checked" if library else ", the calls"
    memory = (
        "and its memory agree"
        if loaded
        else "agree. The host cannot load it: memory NOT checked"
    )
    print(
        f"{target}: {len(image.functions)} functions, {built}, the Lean file {memory}. {digest}"
    )


def width(text):
    """The value of the option `--width`."""
    return int(text) if text.isdigit() else text


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument(
        "command",
        choices=("object", "build", "lean", "check", "forms", "boundary", "calls"),
    )
    parser.add_argument("--arch", choices=sorted(ARCHES), required=True)
    parser.add_argument("--width", type=width, choices=list(WIDTHS), default=64)
    parser.add_argument(
        "--object", type=Path, help="build: link this object file, from another host"
    )
    parser.add_argument(
        "--library", type=Path, help="check: this library and no new build"
    )
    parser.add_argument(
        "--lean", type=Path, help="check: this file and not the tracked one"
    )
    parser.add_argument(
        "--output", type=Path, help="the other commands: where to write"
    )
    options = parser.parse_args()
    target = Target(options.arch, options.width)
    if options.command == "object":
        output = options.output or target.directory / "library.o"
        output.parent.mkdir(parents=True, exist_ok=True)
        compile_object(target, output.resolve())
        print(hashlib.sha256(output.read_bytes()).hexdigest(), output)
    elif options.command == "check":
        try:
            check(target, options.lean, options.library)
        except Difference as problem:
            sys.exit(f"{target}: {problem}")
    elif options.command == "build":
        image = build(target, options.object)
        print(f"{image.path}: {hashlib.sha256(image.data).hexdigest()}")
    elif options.command == "boundary":
        import image64_calls

        text = image64_calls.written(image64_calls.boundary(target), target.arch)
        options.output.write_text(text) if options.output else print(text, end="")
    else:
        image = Image(target, target.directory / target.library)
        if options.command == "lean":
            (options.output or ROOT / target.lean).write_text(lean(image))
        elif options.command == "calls":
            path, text = calls_of(image)
            (options.output or path).write_text(text)
        else:
            text = forms(image)
            options.output.write_text(text) if options.output else print(text, end="")


if __name__ == "__main__":
    main()
