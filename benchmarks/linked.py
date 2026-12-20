"""Compare symbols called through ctypes with the linked ELF and live .text."""

import ctypes as ct
import json
import subprocess
from pathlib import Path

from record import require
from trial import digest


def mapped(path, lib, public, local=()):
    """For a small Linux shared object with an unmodified executable .text."""
    path = path.resolve()
    [info] = json.loads(
        subprocess.check_output(
            ["llvm-readobj", "--elf-output-style=JSON", "--symbols", "--sections", path]
        )
    )
    require(info["FileSummary"]["Format"] == "elf64-x86-64", "expected x86-64 ELF")
    [sec] = [
        x["Section"]
        for x in info["Sections"]
        if x["Section"]["Name"]["Name"] == ".text"
    ]
    require(sec["Flags"]["Value"] & 7 == 6, "expected executable, read-only text")
    lo, file_off, size = sec["Address"], sec["Offset"], sec["Size"]
    with path.open("rb") as f:
        f.seek(file_off)
        raw = f.read(size)
    require(len(raw) == size > 0, "empty or truncated text")
    starts = []
    for line in Path("/proc/self/maps").read_text().splitlines():
        parts = line.split(maxsplit=5)
        if len(parts) != 6 or parts[5] != str(path) or parts[1] != "r-xp":
            continue
        start, end = (int(addr, 16) for addr in parts[0].split("-"))
        delta = file_off - int(parts[2], 16)
        if 0 <= delta and start + delta + size <= end:
            starts.append(start + delta)
    [live] = starts
    require(ct.string_at(live, size) == raw, f"{path.name} mapped bytes")
    symbols = {}
    names = set(public) | set(local)
    for entry in info["Symbols"]:
        sym = entry["Symbol"]
        name = sym["Name"]["Name"]
        if name not in names:
            continue
        pos, length = sym["Value"] - lo, sym["Size"]
        require(
            name not in symbols
            and sym["Type"]["Name"] == "Function"
            and sym["Section"]["Value"] == sec["Index"]
            and 0 <= pos < pos + length <= size,
            f"unexpected symbol {name}",
        )
        if name in public:
            require(
                ct.cast(getattr(lib, name), ct.c_void_p).value == live + pos,
                f"wrong library or interposed symbol {name}",
            )
        symbols[name] = [lo + pos, length, digest(raw[pos : pos + length])]
    require(names == symbols.keys(), "missing symbol")
    return {"text": digest(raw), "bytes": size, "symbols": symbols}
