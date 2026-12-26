"""Match Lean code bytes against an ELF object and optional linked images.

This is a test of *which* bytes were proved. The ELF reader, loader, and
binary's own report of its mapped text are outside the Lean proof.
"""

import argparse
import ctypes
import hashlib
import json
import re
import subprocess
from pathlib import Path

ARCH_ELF = {
    "X86": "elf64-x86-64",
    "AArch64": "elf64-littleaarch64",
    "RISCV": "elf64-littleriscv",
}


def text(path, name, expected_format="elf64-x86-64", *, linked=False):
    [info] = json.loads(
        subprocess.check_output(
            [
                "llvm-readobj",
                "--elf-output-style=JSON",
                "--file-header",
                "--program-headers",
                "--symbols",
                "--sections",
                "--relocations",
                "--expand-relocs",
                path,
            ]
        )
    )
    if info["FileSummary"]["Format"] != expected_format:
        raise ValueError(
            f"{path}: expected {expected_format}, got {info['FileSummary']['Format']}"
        )
    allowed = (
        {"Executable (0x2)", "SharedObject (0x3)"} if linked else {"Relocatable (0x1)"}
    )
    if info["ElfHeader"]["Type"] not in allowed:
        raise ValueError(f"{path}: wrong ELF type for {name}")
    [sym] = [
        s["Symbol"] for s in info["Symbols"] if s["Symbol"]["Name"]["Name"] == name
    ]
    section = info["Sections"][sym["Section"]["Value"]]["Section"]
    start = sym["Value"] - section["Address"]
    end = start + sym["Size"]
    if not (
        sym["Type"]["Name"] == "Function"
        and section["Name"]["Name"] == ".text"
        and section["Type"]["Name"] == "SHT_PROGBITS"
        and section["Flags"]["Value"] == 6
        and 0 <= start < end <= section["Size"]
    ):
        raise ValueError(f"{path}: invalid .text symbol {name}")
    if linked:
        # The loader maps segments. A section header can point to other
        # file bytes, to an NX segment or to a zero-filled tail instead.
        loads = []
        for entry in info["ProgramHeaders"]:
            segment = entry["ProgramHeader"]
            if segment["Type"]["Name"] != "PT_LOAD":
                continue
            delta = sym["Value"] - segment["VirtualAddress"]
            limit = delta + sym["Size"]
            if delta < segment["MemSize"] and limit > 0:
                loads.append(
                    segment["Flags"]["Value"] == 5
                    and 0 <= delta < limit <= segment["FileSize"] <= segment["MemSize"]
                    and segment["Offset"] + delta == section["Offset"] + start
                )
        if loads != [True]:
            raise ValueError(f"{path}: invalid load mapping for {name}")
    for group in info["Relocations"]:
        reloc_section = info["Sections"][group["SectionIndex"]]["Section"]
        # Reject relocations targeting this input section, or dynamic
        # relocations anywhere in executable .text (including before symbol).
        for rel in group["Relocs"]:
            offset = rel["Relocation"]["Offset"] - section["Address"]
            if (
                reloc_section["Info"] == section["Index"]
                or 0 <= offset < section["Size"]
            ):
                raise ValueError(f"{path}: relocation in .text")
    with path.open("rb") as f:
        f.seek(section["Offset"] + start)
        data = f.read(sym["Size"])
    if len(data) != sym["Size"]:
        raise ValueError(f"{path}: truncated symbol")
    return data


def check_library(path, name, expected_format, data):
    """Check the ELF mapping and the bytes dlsym returns for this library.

    The row study separately checks the defining file, virtual address,
    executable mapping and dispatch of every timed entry in its own process.
    """
    if text(path, name, expected_format, linked=True) != data:
        raise ValueError(f"{path}: linked {name} differs from object")
    lib = ctypes.CDLL(str(path.resolve(strict=True)))
    symbol = getattr(lib, name)
    if ctypes.string_at(symbol, len(data)) != data:
        raise ValueError(f"{path}: mapped {name} differs from object")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("constant", help="fully qualified Lean name below AsIf.X86")
    p.add_argument("symbol")
    p.add_argument("object", type=Path)
    p.add_argument("executables", type=Path, nargs="*")
    p.add_argument(
        "--shared",
        type=Path,
        action="append",
        default=[],
        help="load a shared library and compare the resolved symbol in memory",
    )
    args = p.parse_args()
    m = re.fullmatch(r"AsIf\.(X86|AArch64|RISCV)(?:\.[a-zA-Z]\w*)+", args.constant)
    if not m:
        p.error("expected an AsIf.{X86,AArch64,RISCV} code constant")
    if not re.fullmatch(r"[a-zA-Z_]\w*", args.symbol):
        p.error("expected an ELF symbol")
    expected_fmt = ARCH_ELF[m.group(1)]
    data = text(args.object, args.symbol, expected_fmt)
    for exe in args.executables:
        if text(exe, args.symbol, expected_fmt, linked=True) != data:
            raise ValueError(f"{exe}: linked {args.symbol} differs from object")
        live = subprocess.check_output([exe.resolve(), "--text", args.symbol])
        if live != data:
            raise ValueError(f"{exe}: mapped {args.symbol} differs from object")
    for path in args.shared:
        check_library(path, args.symbol, expected_fmt, data)
    proof = Path("build") / f"Text_{args.symbol}.lean"
    proof.write_text(
        f"import AsIf\nexample : {args.constant} = {list(data)} := by decide +kernel\n",
        encoding="utf-8",
    )
    subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", proof], check=True)
    print(
        f"{args.symbol}: {len(data)} bytes, SHA-256 {hashlib.sha256(data).hexdigest()}"
        f" (Lean, {args.object}, {len(args.executables) + len(args.shared)} linked + mapped)"
    )


if __name__ == "__main__":
    main()
