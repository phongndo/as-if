"""Connect the emulated image, object theorem and single-instruction controls."""

import json
import re
import subprocess
from collections import defaultdict
from pathlib import Path
from typing import NamedTuple

from tools import check_text, leaf_contracts

ARCH = {"riscv64": "RISCV", "aarch64": "AArch64"}
INSTRUCTION = re.compile(r"^\s*([0-9a-f]+): ([0-9a-f]+)\s+(\S+)\s*(.*)$")


class Site(NamedTuple):
    address: int
    offset: int
    opcode: str
    operands: str


def planned(arch, sources, labels):
    rows = {
        name: row
        for name, row in leaf_contracts.read(Path.cwd()).items()
        if leaf_contracts.ARCH[row.source.parent.name] == ARCH[arch]
    }
    by_source = {}
    for source in sources:
        for name in re.findall(
            r"^[ \t]*\.type\s+(as_if_\w+),\s*[@%]function\b",
            source.read_text(),
            re.MULTILINE,
        ):
            if name in by_source:
                raise ValueError(f"duplicate symbol {name}")
            by_source[name] = source
    if set(sources) != set(by_source.values()) or by_source != {
        name: row.source for name, row in rows.items()
    }:
        raise ValueError(f"{arch}: leaf symbols or assembly sources changed")
    if len(labels) != len(rows) or set(labels) != set(rows):
        raise ValueError(f"{arch}: need a distinct driver label per symbol")
    return rows


def instructions(exe, *args):
    output = subprocess.check_output(["llvm-objdump", "-d", *args, exe], text=True)
    for line in output.splitlines():
        if match := INSTRUCTION.fullmatch(line):
            address, word, op, operands = match.groups()
            yield int(address, 16), bytes.fromhex(word)[::-1], op, operands


def locate(exe, objects, rows, jobs, swap):
    """Match each source edit, in order, to the decoded opcode inside its symbol."""
    [info] = json.loads(
        subprocess.check_output(
            ["llvm-readobj", "--elf-output-style=JSON", "--sections", "--symbols", exe]
        )
    )
    symbols = {s["Symbol"]["Name"]["Name"]: s["Symbol"] for s in info["Symbols"]}
    edits = defaultdict(list)
    for job in jobs:
        edits[job.symbol].append(job)
    disassembly = list(instructions(exe))
    image = exe.read_bytes()
    sites = {}
    for name, row in rows.items():
        fmt = check_text.ARCH_ELF[leaf_contracts.ARCH[row.source.parent.name]]
        code = check_text.text(exe, name, fmt, linked=True)
        row.check_code(name, code)
        if check_text.text(objects[row.source], name, fmt) != code:
            raise ValueError(f"{name}: linked and object bytes differ")
        # check_text has validated the symbol and load mapping. Keep the
        # offsets to compare the *whole* binary after each edit, including
        # the driver, padding, symbol tables and other leaves with equal code.
        symbol = symbols[name]
        section = info["Sections"][symbol["Section"]["Value"]]["Section"]
        base = symbol["Value"]
        offset = section["Offset"] + base - section["Address"]
        if image[offset : offset + len(code)] != code:
            raise ValueError(f"{name}: changed file offset")
        eligible = [
            x for x in disassembly if base <= x[0] < base + len(code) and x[2] in swap
        ]
        for job, (addr, word, opcode, operands) in zip(
            edits[name], eligible, strict=True
        ):
            pos = offset + addr - base
            if (
                job.opcode != opcode
                or len(word) != 4
                or code[addr - base : addr - base + 4] != word
                or pos in sites
            ):
                raise ValueError(f"{name}: unexpected instruction at {addr:#x}")
            sites[pos] = (job, Site(addr, pos, swap[opcode], operands))
    if len(sites) != len(jobs):
        raise ValueError("incomplete set of instruction changes")
    return image, list(sites.values())


def verify_edit(before, after, site, decoded):
    start = site.offset
    end = start + 4
    if (
        not 0 <= start < end <= len(before)
        or before[:start] != after[:start]
        or before[end:] != after[end:]
        or len(after) != len(before)
        or before[start:end] == after[start:end]
    ):
        raise ValueError(
            f"expected exactly one instruction change at {site.address:#x}"
        )
    if decoded != [(site.address, after[start:end], site.opcode, site.operands)]:
        raise ValueError(f"unexpected replacement at {site.address:#x}: {decoded}")


def check_edit(image, exe, site):
    decoded = list(
        instructions(
            exe, f"--start-address={site.address}", f"--stop-address={site.address + 4}"
        )
    )
    verify_edit(image, exe.read_bytes(), site, decoded)


def check_truncated(before, identity, after):
    def norm(path):
        return check_text.text(
            path, "as_if_hypotf_lt_rvv", check_text.ARCH_ELF["RISCV"], linked=True
        )

    code = norm(before)
    # Insert one instruction between the final mask store and compressed ret.
    a = code[:-2] + bytes.fromhex("130505008280")
    b = code[:-2] + bytes.fromhex("3335a0008280")
    if (
        not code.endswith(bytes.fromhex("8280"))
        or norm(identity) != a
        or norm(after) != b
    ):
        raise ValueError("expected only the norm return to change")
    image = identity.read_bytes()
    if image.count(a) != 1 or image.replace(a, b) != after.read_bytes():
        raise ValueError("another byte changed in the return control")
