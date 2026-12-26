"""Bind a linked SciPy uniform-filter call to AsIf.X86.Ndimage.UniformGroups.

Only inspect_helper uses LLVM and the live Linux loader. Offline replay checks
the normalized ranges and the direct edges at the recorded LLVM boundaries.
The study must pin the record and whole DSO hash and count actual calls.
"""

import ctypes as ct
import json
import os
import re
import struct
import subprocess
from itertools import combinations
from pathlib import Path
from typing import TYPE_CHECKING

if TYPE_CHECKING or __package__ == "benchmarks.scipy_ndimage":
    from benchmarks import row_dispatch as elf
else:
    import row_dispatch as elf

INIT = "PyInit__nd_image"
CALLER = "NI_UniformFilter1D"
HELPER = "_uniform_filter_groups"
SECTION = ".asif_uniform"
LEAN = Path(__file__).resolve().parents[2] / "AsIf/X86/ImageNdimage.lean"
PAGE, BODY, SIZE = 4096, 850, 880
PREFIXES = bytes.fromhex("26 2e 36 3e 64 65 66 67 f0 f2 f3") + bytes(range(0x40, 0x50))
require = elf._require


def _image() -> bytes:
    source = LEAN.read_text()

    def number(name):
        (value,) = re.findall(
            rf"^def {re.escape(name)} : Nat :=\s*(0x[0-9a-f]+)$", source, re.MULTILINE
        )
        return int(value, 16)

    require(
        number("textOffset") == number("uniform_filter_groups.offset") == PAGE
        and number("uniform_filter_groups.size") == BODY
        and number("textSize") == SIZE
        and number("rodataSize") == 0,
        "unexpected Lean image layout",
    )
    text = number("text").to_bytes(SIZE, "little")
    require(text[BODY:] == b"\xcc" * (SIZE - BODY), "Lean padding")
    return text


def _edges(ranges: dict, widths: str) -> list[int]:
    """Count E8 rel32 instructions, never byte matches inside other instructions."""
    caller, target = ranges[CALLER], ranges[HELPER]["vaddr"]
    code = bytes.fromhex(caller["bytes"])
    require(
        isinstance(widths, str) and re.fullmatch("[1-9a-f]+", widths),
        "instruction widths",
    )
    offset, calls = 0, []
    for digit in widths:
        size = int(digit, 16)
        require(offset + size <= len(code), "truncated caller")
        instruction = code[offset : offset + size]
        if instruction.lstrip(PREFIXES).startswith(b"\xe8"):
            require(size == 5 and instruction[0] == 0xE8, "expected plain rel32 call")
            dest = elf._rel32(code, caller["vaddr"], offset)
            if target <= dest < target + SIZE:
                require(dest == target, "call inside helper")
                calls.append(caller["vaddr"] + offset)
        offset += size
    require(offset == len(code), "incomplete caller")
    # Clang can specialize the enclosing loop. Every direct site must be
    # accounted for, with the same entry point in the checked image.
    require(bool(calls), "missing direct call to helper")
    return calls


def check_helper(record: dict) -> None:
    """Validate a JSON receipt without using a loader, a DSO or LLVM."""
    require(
        isinstance(record, dict)
        and record.keys() == {"sha256", "size", "ranges", "widths", "calls"},
        "helper record fields",
    )
    sha, length, ranges = record["sha256"], record["size"], record["ranges"]
    require(isinstance(sha, str) and re.fullmatch("[0-9a-f]{64}", sha), "library hash")
    require(
        elf._natural(length)
        and isinstance(ranges, dict)
        and ranges.keys() == {INIT, CALLER, HELPER},
        "library ranges",
    )
    for name, part in ranges.items():
        elf._check_range(part, code=name != INIT)
        va, off, filesz, memsz = part["segment"]
        require(va + memsz <= 2**47 and off + filesz <= length, "segment bounds")
    for a, b in combinations(ranges.values(), 2):
        for key, start, span in (("vaddr", 0, 3), ("offset", 1, 2)):
            require(
                elf._disjoint(a[key], a["size"], b[key], b["size"]),
                "overlapping symbols",
            )
            x, y = a["segment"], b["segment"]
            require(
                x == y or elf._disjoint(x[start], x[span], y[start], y[span]),
                "overlapping segments",
            )
    helper = ranges[HELPER]
    require(
        helper["vaddr"] >= PAGE and helper["vaddr"] % PAGE == 0, "helper page alignment"
    )
    require(
        helper["size"] == SIZE and helper["bytes"] == _image().hex(),
        "Lean helper image",
    )
    require(
        type(record["calls"]) is list
        and all(elf._natural(pc) for pc in record["calls"])
        and record["calls"] == _edges(ranges, record["widths"]),
        "helper call site",
    )


def _llvm(raw: bytes, *command: str) -> bytes:
    # Both readers consume exactly the bytes whose digest goes into the record.
    result = subprocess.run([*command, "-"], input=raw, capture_output=True, check=True)
    require(
        not result.stderr,
        f"{command[0]} diagnostic: {result.stderr.decode(errors='replace')}",
    )
    return result.stdout


def _widths(raw: bytes, caller: dict) -> str:
    listing = _llvm(
        raw,
        "llvm-objdump",
        "-d",
        "--disassemble-zeroes",
        f"--disassemble-symbols={CALLER}",
    ).decode()
    start, code = caller["vaddr"], bytes.fromhex(caller["bytes"])
    widths, at = [], 0
    for line in listing.splitlines():
        match = re.match(r"^\s*([0-9a-f]+):\s+((?:[0-9a-f]{2}\s)+)\s*(.*)$", line)
        if not match or not start <= (pc := int(match[1], 16)) < start + len(code):
            continue
        data = bytes.fromhex(match[2])
        require(
            pc == start + at
            and data == code[at : at + len(data)]
            and 1 <= len(data) <= 15
            and match[3]
            and "<unknown>" not in match[3],
            "incomplete or inconsistent disassembly",
        )
        if data[0] == 0xE8:
            require(match[3].split()[0] in ("call", "callq"), "expected rel32 call")
        widths.append(f"{len(data):x}")
        at += len(data)
    require(at == len(code), "incomplete disassembly")
    return "".join(widths)


def _load(loads: list, va: int, size: int) -> dict:
    found = [
        p
        for p in loads
        if p["VirtualAddress"] < va + size and va < p["VirtualAddress"] + p["MemSize"]
    ]
    require(len(found) == 1, "missing or overlapping ELF load")
    load = found[0]
    require(
        0 <= va - load["VirtualAddress"] <= load["MemSize"] - size, "split ELF load"
    )
    return load


def _relocations(raw: bytes, info: dict, sections: list, loads: list) -> None:
    """The wrapper uses ELF64 RELA. Only data may receive loader writes."""
    tags = {}
    for entry in info["DynamicSection"]:
        key = entry["Type"]
        require(key == "NEEDED" or key not in tags, "duplicate dynamic tag")
        tags[key] = entry["Value"]
    require(
        not {"TEXTREL", "REL", "RELR"} & tags.keys() and not tags.get("FLAGS", 0) & 4,
        "unexpected relocation format",
    )
    sections = [s for s in sections if s["Type"]["Name"].startswith("SHT_REL")]
    tables = {s["Name"]["Name"]: s for s in sections}
    require(
        len(sections) == 2
        and all(s["Type"]["Name"] == "SHT_RELA" for s in sections)
        and tables.keys() == {".rela.dyn", ".rela.plt"}
        and tags.get("PLTREL") == 7
        and tags.get("RELAENT") == 24,
        "expected ELF64 RELA tables",
    )
    for name, addr, n in (
        (".rela.dyn", "RELA", "RELASZ"),
        (".rela.plt", "JMPREL", "PLTRELSZ"),
    ):
        s = tables[name]
        va, off, size = s["Address"], s["Offset"], s["Size"]
        p = _load(loads, va, size)
        require(
            va == tags.get(addr)
            and size == tags.get(n)
            and s["EntrySize"] == 24
            and va - p["VirtualAddress"] == off - p["Offset"]
            and off + size <= p["Offset"] + p["FileSize"] <= len(raw)
            and size % 24 == 0,
            "inconsistent relocation table",
        )
        for target, rel, _ in struct.iter_unpack("<QQq", raw[off : off + size]):
            kind = rel & 0xFFFFFFFF
            require(
                kind in (1, 6, 7, 8, 16, 17, 18, 36, 37)
                and _load(loads, target, 16 if kind == 36 else 8)["Flags"]["Value"]
                == 6,
                "unexpected relocation target",
            )


def _linked(raw: bytes) -> tuple[dict, set[str]]:
    (info,) = json.loads(
        _llvm(
            raw,
            "llvm-readobj",
            "--elf-output-style=JSON",
            "--file-header",
            "--program-headers",
            "--sections",
            "--symbols",
            "--dyn-symbols",
            "--dynamic-table",
        )
    )
    require(
        info["FileSummary"]["Format"] == "elf64-x86-64"
        and info["ElfHeader"]["Type"] == "SharedObject (0x3)",
        "expected x86-64 DSO",
    )
    loads = [
        p["ProgramHeader"]
        for p in info["ProgramHeaders"]
        if p["ProgramHeader"]["Type"]["Name"] == "PT_LOAD"
    ]
    sections = [s["Section"] for s in info["Sections"]]
    _relocations(raw, info, sections, loads)
    ranges, public = {}, set()
    for name in (INIT, CALLER, HELPER):
        (symbol,) = [
            x["Symbol"] for x in info["Symbols"] if x["Symbol"]["Name"]["Name"] == name
        ]
        label = SECTION if name == HELPER else ".text"
        (s,) = [x for x in sections if x["Name"]["Name"] == label]
        va, size = symbol["Value"], symbol["Size"]
        begin = va - s["Address"]
        require(
            symbol["Type"]["Name"] == "Function"
            and symbol["Section"]["Value"] == s["Index"]
            and s["Type"]["Name"] == "SHT_PROGBITS"
            and s["Flags"]["Value"] == 6
            and 0 <= begin < begin + size <= s["Size"],
            f"invalid {name} section",
        )
        if name == HELPER:
            require(begin == 0 and size == BODY and s["Size"] == SIZE, "helper extent")
            size = SIZE
        p = _load(loads, va, size)
        require(p["Flags"]["Value"] == 5, "non-executable or writable code")
        offset = s["Offset"] + begin
        data = raw[offset : offset + size]
        part = {
            "vaddr": va,
            "offset": offset,
            "size": size,
            "sha256": elf._digest(data),
            "segment": [
                p[k] for k in ("VirtualAddress", "Offset", "FileSize", "MemSize")
            ],
        }
        if name != INIT:
            part["bytes"] = data.hex()
        ranges[name] = part
        exports = [
            x["Symbol"]
            for x in info["DynamicSymbols"]
            if x["Symbol"]["Name"]["Name"] == name
        ]
        if exports:
            (export,) = exports
            require(
                all(
                    export[k] == symbol[k] for k in ("Value", "Size", "Type", "Section")
                ),
                f"inconsistent export {name}",
            )
            public.add(name)
    require(INIT in public, "missing extension entry")
    widths = _widths(raw, ranges[CALLER])
    record = {
        "sha256": elf._digest(raw),
        "size": len(raw),
        "ranges": ranges,
        "widths": widths,
        "calls": _edges(ranges, widths),
    }
    check_helper(record)
    require(raw.count(_image()[:BODY]) == 1, "duplicate helper body")
    return record, public


def inspect_helper(path: Path, library: ct.CDLL) -> dict:
    """Inspect this fresh copy, already loaded by the caller. No addresses escape."""
    path = path.resolve(strict=True)
    stat = path.stat()
    record, public = _linked(path.read_bytes())
    pointers = {n: ct.cast(getattr(library, n), ct.c_void_p).value or 0 for n in public}
    base = pointers[INIT] - record["ranges"][INIT]["vaddr"]
    require(base > 0 and base % PAGE == 0, "invalid load base")
    maps = elf._maps()
    for name, part in record["ranges"].items():
        address = base + part["vaddr"]
        size = part["size"]
        require(
            address + size <= 2**47 and pointers.get(name, address) == address,
            "unexpected symbol address",
        )
        m = elf._mapping(maps, address, size)
        elf._backing(m, stat)
        require(
            m.perms == "r-xp" and m.offset + address - m.start == part["offset"],
            "incorrect mapped range",
        )
        require(
            not any(
                "w" in w.perms
                and (w.device, w.inode) == (m.device, m.inode)
                and not elf._disjoint(w.offset, w.end - w.start, part["offset"], size)
                for w in maps
            ),
            "writable alias",
        )
        # Read only after establishing the entire range's identity and permissions.
        # A concurrent unmap produces a failed read instead of a pointer dereference.
        with open("/proc/self/mem", "rb", buffering=0) as memory:
            data = os.pread(memory.fileno(), size, address)
        require(elf._digest(data) == part["sha256"], "mapped bytes differ")
    require(
        os.path.samestat(stat, path.stat())
        and elf._digest(path.read_bytes()) == record["sha256"],
        "library changed",
    )
    return record
