"""Match a Lean Code constant against a built ELF object and optional executables.

This is a test of *which* bytes were proved. The ELF reader, loader, and
binary's own report of its mapped text are outside the Lean proof.
"""

import argparse
import hashlib
import json
import re
import subprocess
from pathlib import Path


def text(path, name):
    [info] = json.loads(subprocess.check_output([
        "llvm-readobj", "--elf-output-style=JSON", "--symbols", "--sections",
        "--relocations", "--expand-relocs", path,
    ]))
    if info["FileSummary"]["Format"] != "elf64-x86-64":
        raise ValueError(f"{path}: expected ELF64 x86-64")
    [sym] = [s["Symbol"] for s in info["Symbols"] if s["Symbol"]["Name"]["Name"] == name]
    section = info["Sections"][sym["Section"]["Value"]]["Section"]
    start = sym["Value"] - section["Address"]
    end = start + sym["Size"]
    if not (sym["Type"]["Name"] == "Function" and section["Name"]["Name"] == ".text"
            and section["Flags"]["Value"] & 6 == 6 and 0 <= start < end <= section["Size"]):
        raise ValueError(f"{path}: invalid .text symbol {name}")
    for group in info["Relocations"]:
        reloc_section = info["Sections"][group["SectionIndex"]]["Section"]
        # Reject relocations targeting this input section, or dynamic
        # relocations anywhere in executable .text (including before symbol).
        for rel in group["Relocs"]:
            offset = rel["Relocation"]["Offset"] - section["Address"]
            if reloc_section["Info"] == section["Index"] or 0 <= offset < section["Size"]:
                raise ValueError(f"{path}: relocation in .text")
    with path.open("rb") as f:
        f.seek(section["Offset"] + start)
        data = f.read(sym["Size"])
    if len(data) != sym["Size"]:
        raise ValueError(f"{path}: truncated symbol")
    return data


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("constant", help="fully qualified Lean name below AsIf.X86")
    p.add_argument("symbol")
    p.add_argument("object", type=Path)
    p.add_argument("executables", type=Path, nargs="*")
    args = p.parse_args()
    if not re.fullmatch(r"AsIf\.X86(?:\.[a-zA-Z]\w*)+", args.constant):
        p.error("expected an AsIf.X86 code constant")
    if not re.fullmatch(r"[a-zA-Z_]\w*", args.symbol):
        p.error("expected an ELF symbol")
    data = text(args.object, args.symbol)
    for exe in args.executables:
        if text(exe, args.symbol) != data:
            raise ValueError(f"{exe}: linked {args.symbol} differs from object")
        live = subprocess.check_output([exe.resolve(), "--text", args.symbol])
        if live != data:
            raise ValueError(f"{exe}: mapped {args.symbol} differs from object")
    proof = Path("build") / f"Text_{args.symbol}.lean"
    proof.write_text(
        f"import AsIf\nexample : {args.constant} = {list(data)} := by decide +kernel\n",
        encoding="utf-8",
    )
    subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", proof], check=True)
    print(f"{args.symbol}: {len(data)} bytes, SHA-256 {hashlib.sha256(data).hexdigest()}"
          f" (Lean, {args.object}, {len(args.executables)} linked + mapped)")


if __name__ == "__main__":
    main()
