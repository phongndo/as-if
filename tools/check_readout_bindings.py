"""Bind AsIf.X86.Dot.Act SwiGLU constants to pinned libggml-cpu.so ELF .rodata
and bind readout tensor offsets/shapes/dtypes directly to the pinned GGUF header."""

import argparse
import hashlib
import json
import os
import struct
import subprocess
import sys
from pathlib import Path
from typing import TYPE_CHECKING

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "benchmarks"))

if TYPE_CHECKING:
    from benchmarks.greedy import require
    from benchmarks.llama import MODEL, WEIGHTS
    from benchmarks.readout import NORM_OFFSETS, OFFSETS, K, M
else:
    from greedy import require
    from llama import MODEL, WEIGHTS
    from readout import NORM_OFFSETS, OFFSETS, K, M

DEFAULT_LIB = ROOT / "build/llama/bin/libggml-cpu.so"

SYMBOL = "ggml_vec_swiglu_f32"
BODY_VA = 0xD3840
BODY_SIZE = 494
BODY_SHA256 = "fb1fd2dc564b90e56cc02695f5b13a152dd58c3f59aa6db3a47d72a52dff9f6e"

# In instruction order from llvm-objdump -M intel --disassemble-symbols=ggml_vec_swiglu_f32.
# The whole-body pin fixes instruction boundaries, control flow and register uses.
# Only these 13 unmasked prologue broadcasts are reflected. The masked infinity
# broadcast on the exceptional path and the scalar expf tail are out of scope.
BROADCASTS = {
    0: 0xCB400000,  # negative magic, subtracted in vfmsub231ps
    1: 0x3FB8AA3B,  # log2(e)
    2: 0xBF317200,  # -ln2_hi
    3: 0xB5BFBE8E,  # -ln2_lo
    7: 0x43400000,  # scale bound
    8: 0x3C072010,  # c5
    9: 0x3D2B9F17,  # c4
    10: 0x3E2AAF33,  # c3
    11: 0x3EFFFEDB,  # c2
    12: 0x3F800000,  # one
    13: 0x3F7FFFF6,  # c1
    5: 0x80000000,  # sign bit
    6: 0x7FFFFFFF7FFFFFFF,  # two magnitude masks
}


def elf_info(raw: bytes):
    # Let LLVM read exactly the bytes used for the range and digest checks.
    result = subprocess.run(
        [
            "llvm-readobj",
            "--elf-output-style=JSON",
            "--file-header",
            "--program-headers",
            "--sections",
            "--symbols",
            "--dyn-symbols",
            "--dynamic-table",
            "-",
        ],
        input=raw,
        check=False,
        capture_output=True,
    )
    if result.returncode or result.stderr:
        raise ValueError(
            f"ELF reader diagnostic: {result.stderr.decode(errors='replace')}"
        )
    [info] = json.loads(result.stdout)
    header = info["ElfHeader"]
    require(
        raw[:16] == b"\x7fELF\x02\x01\x01" + bytes(9)
        and info["FileSummary"]["Format"] == "elf64-x86-64"
        and header["Type"] == "SharedObject (0x3)"
        and header["Ident"]["DataEncoding"]["Value"] == 1
        and header["Machine"]["Value"] == 62
        and header["Ident"]["FileVersion"] == header["Version"] == 1
        and header["HeaderSize"] == header["SectionHeaderEntrySize"] == 64
        and header["ProgramHeaderOffset"] == 64
        and header["ProgramHeaderEntrySize"] == 56
        and header["Flags"]["Value"] == header["Entry"] == 0,
        "expected little-endian x86-64 shared library",
    )
    return info


def mapped_sections(raw: bytes, info):
    headers = [h["ProgramHeader"] for h in info["ProgramHeaders"]]
    loads = [p for p in headers if p["Type"]["Name"] == "PT_LOAD"]
    # The pinned build has four page-disjoint loads, in this order.
    require([p["Flags"]["Value"] for p in loads] == [4, 5, 4, 6], "PT_LOAD flags")
    end = file_end = 0
    for p in loads:
        va, off = p["VirtualAddress"], p["Offset"]
        require(
            p["Alignment"] == 4096
            and va % 4096 == off % 4096
            and end <= va
            and file_end <= off
            and 0 < p["FileSize"] <= p["MemSize"]
            and off + p["FileSize"] <= len(raw)
            and va + p["MemSize"] < 2**64,
            "invalid or overlapping PT_LOAD",
        )
        end = (va + p["MemSize"] + 4095) & ~4095
        file_end = off + p["FileSize"]

    sections = {}
    for item in info["Sections"]:
        s = item["Section"]
        name = s["Name"]["Name"]
        require(name not in sections, f"ambiguous section {name}")
        sections[name] = s

    def mapped(name, kind, flags, index):
        require(name in sections, f"missing {name} section")
        s, p = sections[name], loads[index]
        delta = s["Address"] - p["VirtualAddress"]
        require(
            s["Type"]["Name"] == kind
            and s["Flags"]["Value"] == flags
            and 0 <= delta < delta + s["Size"] <= p["FileSize"]
            and s["Offset"] == p["Offset"] + delta,
            f"invalid {name} mapping",
        )
        return s

    text = mapped(".text", "SHT_PROGBITS", 6, 1)
    rodata = mapped(".rodata", "SHT_PROGBITS", 2, 2)
    dynsym = mapped(".dynsym", "SHT_DYNSYM", 2, 0)
    dynstr = mapped(".dynstr", "SHT_STRTAB", 2, 0)
    dynamic = mapped(".dynamic", "SHT_DYNAMIC", 3, 3)
    [ph] = [p for p in headers if p["Type"]["Name"] == "PT_DYNAMIC"]
    require(
        ph["Flags"]["Value"] == 6
        and ph["Offset"] == dynamic["Offset"]
        and ph["VirtualAddress"] == dynamic["Address"]
        and ph["FileSize"] == ph["MemSize"] == dynamic["Size"],
        "inconsistent PT_DYNAMIC",
    )
    # Check the dynamic tags against the section table.
    # Reject other encodings, extra tags, duplicate pointers or text relocations.
    entries = info["DynamicSection"]
    require(
        " ".join(e["Type"] for e in entries)
        == (
            "NEEDED NEEDED NEEDED NEEDED NEEDED SONAME RUNPATH INIT FINI "
            "INIT_ARRAY INIT_ARRAYSZ FINI_ARRAY FINI_ARRAYSZ GNU_HASH STRTAB "
            "SYMTAB STRSZ SYMENT PLTGOT PLTRELSZ PLTREL JMPREL RELA RELASZ "
            "RELAENT FLAGS FLAGS_1 VERNEED VERNEEDNUM VERSYM RELACOUNT NULL"
        ),
        "uncalibrated dynamic table",
    )
    tags = {e["Type"]: e["Value"] for e in entries}
    require(
        tags["SYMTAB"] == dynsym["Address"]
        and tags["STRTAB"] == dynstr["Address"]
        and tags["STRSZ"] == dynstr["Size"]
        and dynsym["Link"] == dynstr["Index"]
        and tags["SYMENT"] == dynsym["EntrySize"] == 24
        and tags["RELAENT"] == 24
        and tags["PLTREL"] == 7
        and tags["RELACOUNT"] == 35
        and tags["FLAGS"] == 8,
        "inconsistent dynamic table",
    )
    require(
        {
            name
            for name, s in sections.items()
            if s["Type"]["Name"] in ("SHT_REL", "SHT_RELA", "SHT_RELR")
        }
        == {".rela.dyn", ".rela.plt"},
        "unexpected relocation tables",
    )
    writable = loads[3]
    first = writable["VirtualAddress"]
    last = first + writable["FileSize"]
    for name, flags, addr, size in (
        (".rela.dyn", 2, "RELA", "RELASZ"),
        (".rela.plt", 0x42, "JMPREL", "PLTRELSZ"),
    ):
        s = mapped(name, "SHT_RELA", flags, 0)
        require(
            tags[addr] == s["Address"]
            and tags[size] == s["Size"]
            and s["Size"] % 24 == 0
            and s["EntrySize"] == 24
            and s["Link"] == dynsym["Index"]
            and s["Info"] == (0 if name == ".rela.dyn" else sections[".got"]["Index"])
            and (name != ".rela.dyn" or tags["RELACOUNT"] * 24 <= s["Size"]),
            f"inconsistent {name}",
        )
        data = raw[s["Offset"] : s["Offset"] + s["Size"]]
        for i, (target, relocation, _) in enumerate(struct.iter_unpack("<QQq", data)):
            # R_X86_64_64, GLOB_DAT, JUMP_SLOT, RELATIVE and TLSDESC.
            kind = relocation & 0xFFFFFFFF
            width = 16 if kind == 36 else 8
            require(
                kind in (1, 6, 7, 8, 36)
                and (kind == 7) == (name == ".rela.plt")
                and (kind == 8) == (name == ".rela.dyn" and i < tags["RELACOUNT"])
                and first <= target <= last - width,
                f"unexpected relocation {kind} at {target:#x}",
            )
    return text, rodata


def activation_words(raw: bytes):
    info = elf_info(raw)
    text, rodata = mapped_sections(raw, info)
    for table in ("Symbols", "DynamicSymbols"):
        [sym] = [
            s["Symbol"] for s in info[table] if s["Symbol"]["Name"]["Name"] == SYMBOL
        ]
        require(
            sym["Type"]["Name"] == "Function"
            and sym["Binding"]["Name"] == "Global"
            and sym["Other"]["Value"] == 0
            and sym["Section"]["Value"] == text["Index"]
            and sym["Value"] == BODY_VA
            and sym["Size"] == BODY_SIZE,
            f"unexpected {SYMBOL} in {table}",
        )

    def read(section, va, size):
        start = va - section["Address"]
        require(0 <= start < start + size <= section["Size"], f"bad range {va:#x}")
        pos = section["Offset"] + start
        return raw[pos : pos + size]

    code = read(text, BODY_VA, BODY_SIZE)
    digest = hashlib.sha256(code).hexdigest()
    require(digest == BODY_SHA256, f"changed {SYMBOL} body, SHA-256 {digest}")
    words = {}
    for i, (reg, expected) in enumerate(BROADCASTS.items()):
        pos = 0x28 + i * 10
        # Exact unmasked EVEX.512.{66.0F38}.W0/W1 vbroadcastss/sd,
        # ModRM mod=00, r/m=101 (RIP relative), destination zmm0..15.
        wide = reg == 6
        prefix = bytes(
            [
                0x62,
                0xF2 if reg < 8 else 0x72,
                0xFD if wide else 0x7D,
                0x48,
                0x19 if wide else 0x18,
                5 + 8 * (reg % 8),
            ]
        )
        require(code[pos : pos + 6] == prefix, f"expected broadcast to zmm{reg}")
        (disp,) = struct.unpack_from("<i", code, pos + 6)
        target = BODY_VA + pos + 10 + disp
        value = int.from_bytes(read(rodata, target, 8 if wide else 4), "little")
        require(value == expected, f"wrong zmm{reg} word at {target:#x}: {value:#x}")
        words[reg] = value
    return words


def certificate(words):
    # Definitional equations check the operand positions, including c5/c4 and
    # c3/c2 order. The sign and magnitude masks are representation identities.
    # These are not proofs of the machine instructions or the exceptional path.
    registers = "\n".join(f"def z{r} : Nat := {v:#x}" for r, v in words.items())
    return (
        """import Lean
import AsIf.X86.Activation
open AsIf AsIf.X86.Dot
namespace CheckReadoutActivation

"""
        + registers
        + """

theorem masks : z5 = AsIf.Format.binary32.sign ∧
    z6 = (z5 - 1) * (2^32 + 1) := by decide +kernel

theorem sub (x y : Nat) : Act.sub x y = Act.add x (y ^^^ z5) := rfl

theorem exponent (x : Nat) :
    Act.exponent x = Act.sub (Act.ma x z1 (z0 ^^^ z5)) (z0 ^^^ z5) := rfl

theorem scale (y n : Nat) : Act.scale y n = (do
    let f := AsIf.Format.binary32
    guard (y < f.inf ∧ n % f.sign ≤ z7)
    let k := Grid.value f.n (n % f.sign)
    let e := k / 2^f.q
    guard (e * 2^f.q = k)
    let v := Grid.value f.n y
    return if n < f.sign then Grid.round f 1 (v*2^e) else Grid.round f (2^e) v) := rfl

theorem poly (x : Nat) : Act.poly x = (
    let n := Act.exponent x
    let b := Act.ma n z3 (Act.ma n z2 x)
    let u := Act.mul b b
    let p := Act.ma b z8 z9
    let q := Act.ma b z10 z11
    let r := Act.ma b z13 z12
    Act.scale (Act.ma u (Act.ma u p q) r) n) := by
  unfold Act.poly z2 z3 z8 z9 z10 z11 z12 z13
  with_reducible rfl

theorem swiglu (up gate : Nat) : Act.swiglu up gate = (do
    guard (up % z5 < 0x7f800000 ∧ up < 2^32 ∧ gate % z5 < 0x7f800000 ∧ gate < 2^32)
    let e ← Act.poly (Act.sub 0 gate)
    return Act.mul (Division.divide .binary32 0xffc00000 gate (Act.add e z12)) up) := rfl

run_cmd do
  for decl in [``masks, ``sub, ``exponent, ``scale, ``poly, ``swiglu] do
    for ax in ← Lean.collectAxioms decl do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "unexpected axiom in {decl}: {ax}"

end CheckReadoutActivation
"""
    )


def check_elf_activation(lib_path: Path):
    words = activation_words(lib_path.read_bytes())
    module = "CheckReadoutActivation"
    build = ROOT / "build"
    build.mkdir(exist_ok=True)
    proof = build / f"{module}.lean"
    proof.write_text(certificate(words), encoding="utf-8")
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    # Keep direct invocations correct after an edit to Activation.lean too.
    subprocess.run(
        ["lake", "build", "AsIf.X86.Activation"], cwd=ROOT, env=env, check=True
    )
    subprocess.run(
        [
            "lake",
            "env",
            "lean",
            "-DwarningAsError=true",
            "-R",
            build,
            "-o",
            proof.with_suffix(".olean"),
            proof,
        ],
        cwd=ROOT,
        env=env,
        check=True,
    )
    prefix = subprocess.check_output(
        ["lean", "--print-prefix"], cwd=ROOT, text=True
    ).strip()
    subprocess.run(
        [
            "lake",
            "env",
            Path(prefix) / "bin/leanchecker",
            "--fresh",
            "--verbose",
            module,
        ],
        cwd=ROOT,
        env=dict(env, LEAN_PATH=str(build)),
        check=True,
    )
    print(
        f"ELF binding PASS: {lib_path.name} {SYMBOL} ({BODY_SIZE} B, SHA-256 {BODY_SHA256}): "
        f"{len(words)} .rodata prologue broadcasts, Lean operand and mask checks"
    )


def read_gguf_string(f):
    (n,) = struct.unpack("<Q", f.read(8))
    return f.read(n).decode("utf-8")


def skip_gguf_value(f, vtype):
    fixed = {0: 1, 1: 1, 2: 2, 3: 2, 4: 4, 5: 4, 6: 4, 7: 1, 10: 8, 11: 8, 12: 8}
    if vtype in fixed:
        f.read(fixed[vtype])
    elif vtype == 8:
        read_gguf_string(f)
    elif vtype == 9:
        et, count = struct.unpack("<IQ", f.read(12))
        for _ in range(count):
            skip_gguf_value(f, et)
    else:
        raise ValueError(f"unknown GGUF metadata type {vtype}")


def check_gguf_offsets(model_path: Path):
    data = model_path.read_bytes()
    require(hashlib.sha256(data).hexdigest() == WEIGHTS, "GGUF model SHA-256 mismatch")
    from io import BytesIO

    f = BytesIO(data)
    require(f.read(4) == b"GGUF", "not a GGUF file")
    version, n_tensors, n_kv = struct.unpack("<IQQ", f.read(20))
    require(version == 3, f"unexpected GGUF version {version}")
    alignment = 32
    for _ in range(n_kv):
        key = read_gguf_string(f)
        (vtype,) = struct.unpack("<I", f.read(4))
        if key == "general.alignment" and vtype == 4:
            (alignment,) = struct.unpack("<I", f.read(4))
        else:
            skip_gguf_value(f, vtype)
    tensors = {}
    for _ in range(n_tensors):
        name = read_gguf_string(f)
        (ndims,) = struct.unpack("<I", f.read(4))
        dims = struct.unpack(f"<{ndims}Q", f.read(8 * ndims))
        dtype, rel_off = struct.unpack("<IQ", f.read(12))
        tensors[name] = (dims, dtype, rel_off)
    pos = f.tell()
    data_offset = ((pos + alignment - 1) // alignment) * alignment

    expected_bf16 = [
        ("blk.29.ffn_up.weight", (K[0], M[0]), OFFSETS[0]),
        ("blk.29.ffn_gate.weight", (K[1], M[1]), OFFSETS[1]),
        ("blk.29.ffn_down.weight", (K[2], M[2]), OFFSETS[2]),
        ("token_embd.weight", (K[3], M[3]), OFFSETS[3]),
    ]
    expected_f32 = [
        ("blk.29.ffn_norm.weight", (576,), NORM_OFFSETS[0]),
        ("output_norm.weight", (576,), NORM_OFFSETS[1]),
    ]
    for name, dims, want_off in expected_bf16:
        require(name in tensors, f"missing tensor {name}")
        got_dims, dtype, rel_off = tensors[name]
        require(
            got_dims == dims and dtype == 30, f"{name}: dims={got_dims} dtype={dtype}"
        )
        require(
            data_offset + rel_off == want_off,
            f"{name}: offset {data_offset + rel_off} != {want_off}",
        )
    for name, dims, want_off in expected_f32:
        require(name in tensors, f"missing tensor {name}")
        got_dims, dtype, rel_off = tensors[name]
        require(
            got_dims == dims and dtype == 0, f"{name}: dims={got_dims} dtype={dtype}"
        )
        require(
            data_offset + rel_off == want_off,
            f"{name}: offset {data_offset + rel_off} != {want_off}",
        )

    print(
        f"GGUF binding PASS: {model_path.name} (v{version}, {n_tensors} tensors, "
        f"data_offset={data_offset}): all 6 readout tensor offsets & shapes verified"
    )


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lib", type=Path, default=DEFAULT_LIB)
    p.add_argument("--model", type=Path, default=MODEL)
    p.add_argument("--elf-only", action="store_true", help="skip the GGUF check")
    args = p.parse_args()
    check_elf_activation(args.lib)
    if not args.elf_only:
        check_gguf_offsets(args.model)


if __name__ == "__main__":
    main()
