"""Bind AsIf.X86.Dot.Act SwiGLU constants to pinned libggml-cpu.so ELF .rodata
and bind readout tensor offsets/shapes/dtypes directly to the pinned GGUF header."""

import argparse
import hashlib
import json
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

# Expected SwiGLU constants proved in AsIf/X86/Activation.lean and loaded via
# RIP-relative vbroadcastss/vbroadcastsd in ggml_vec_swiglu_f32 prologue.
EXPECTED_ACT_CONSTS = {
    0xCB400000: ("-magic (-0x4b400000)", 4),
    0x3FB8AA3B: ("log2(e)", 4),
    0xBF317200: ("-ln2_hi", 4),
    0xB5BFBE8E: ("-ln2_lo", 4),
    0x43400000: ("scale bound (192.0f)", 4),
    0x3C072010: ("poly c5", 4),
    0x3D2B9F17: ("poly c4", 4),
    0x3E2AAF33: ("poly c3", 4),
    0x3EFFFEDB: ("poly c2", 4),
    0x3F7FFFF6: ("poly c1", 4),
    0x3F800000: ("1.0f", 4),
    0x80000000: ("sign mask", 4),
    0x7FFFFFFF7FFFFFFF: ("abs mask", 8),
}


def check_elf_activation(lib_path: Path):
    raw = lib_path.read_bytes()
    [info] = json.loads(
        subprocess.check_output(
            [
                "llvm-readobj",
                "--elf-output-style=JSON",
                "--symbols",
                "--sections",
                str(lib_path),
            ]
        )
    )
    require(info["FileSummary"]["Format"] == "elf64-x86-64", "expected ELF64 x86-64")
    secs = [s["Section"] for s in info["Sections"]]
    [sym] = [
        s["Symbol"]
        for s in info["Symbols"]
        if s["Symbol"]["Name"]["Name"] == "ggml_vec_swiglu_f32"
    ]
    text_sec = secs[sym["Section"]["Value"]]
    fn_va = sym["Value"]
    fn_size = sym["Size"]
    fn_off = text_sec["Offset"] + (fn_va - text_sec["Address"])
    code = raw[fn_off : fn_off + fn_size]

    def read_vaddr(addr, size):
        for s in secs:
            va, sz, off = s["Address"], s["Size"], s["Offset"]
            if va <= addr and addr + size <= va + sz:
                return raw[off + (addr - va) : off + (addr - va) + size]
        raise ValueError(f"unmapped vaddr {hex(addr)}")

    # Parse all RIP-relative EVEX vbroadcastss (0x62 .. 0x18 modrm=00xxx101 disp32)
    # and vbroadcastsd (0x62 .. 0x19 modrm=00xxx101 disp32) in ggml_vec_swiglu_f32.
    found = {}
    i = 0
    while i + 10 <= len(code):
        if (
            code[i] == 0x62
            and code[i + 4] in (0x18, 0x19)
            and (code[i + 5] & 0xC7) == 0x05
        ):
            size = 4 if code[i + 4] == 0x18 else 8
            (disp,) = struct.unpack_from("<i", code, i + 6)
            target = fn_va + i + 10 + disp
            val = int.from_bytes(read_vaddr(target, size), "little")
            found[val] = (target, size)
            i += 10
        else:
            i += 1

    # Also cross-check against AsIf/X86/Activation.lean source literals
    act_src = (ROOT / "AsIf/X86/Activation.lean").read_text(encoding="utf-8")
    for val, (desc, size) in EXPECTED_ACT_CONSTS.items():
        require(
            val in found and found[val][1] == size,
            f"missing ELF constant {desc} ({hex(val)}) in ggml_vec_swiglu_f32",
        )
        if val not in (0xCB400000, 0x7FFFFFFF7FFFFFFF):
            require(
                f"{val:#x}" in act_src,
                f"constant {hex(val)} absent from Activation.lean",
            )
        elif val == 0xCB400000:
            require("0x4b400000" in act_src, "0x4b400000 absent from Activation.lean")

    print(
        f"ELF binding PASS: {lib_path.name} ggml_vec_swiglu_f32 ({fn_size} B, "
        f"SHA-256 {hashlib.sha256(code).hexdigest()[:16]}…): "
        f"all {len(EXPECTED_ACT_CONSTS)} constants matched .rodata & Activation.lean"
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
    args = p.parse_args()
    check_elf_activation(args.lib)
    check_gguf_offsets(args.model)


if __name__ == "__main__":
    main()
