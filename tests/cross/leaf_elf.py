"""Read the static ELF64 layout emitted by LLD for the archived cross probes."""

import re
import struct
from typing import NamedTuple


class Leaf(NamedTuple):
    address: int
    offset: int
    code: bytes


def _disjoint(spans, limit=2**64):
    end = 0
    for start, size in sorted((a, n) for a, n in spans if n):
        if start < end or start + size > limit:
            raise ValueError("overlapping or invalid ELF ranges")
        end = start + size


def _name(table, index):
    return table[index : table.index(b"\0", index)].decode("ascii")


def symbols(data: bytes, arch: str) -> dict[str, Leaf]:
    def read(offset, size):
        if offset + size > len(data):
            raise ValueError("truncated ELF image")
        return data[offset : offset + size]

    ident, kind, machine, version, entry, ph, sh, flags, eh, pe, pn, se, sn, names = (
        struct.unpack("<16sHHIQQQIHHHHHH", read(0, 64))
    )
    if (
        ident != b"\x7fELF\x02\x01\x01" + bytes(9)
        or (kind, version, eh, pe, se) != (2, 1, 64, 56, 64)
        or (machine, flags) != {"riscv64": (243, 5), "aarch64": (183, 0)}.get(arch)
        or not 0 < names < sn
    ):
        raise ValueError("unexpected ELF header")

    sections = list(struct.iter_unpack("<IIQQQQIIQQ", read(sh, sn * se)))
    if sections[names][1] != 3 or any(s[1] in (4, 6, 9, 11, 19) for s in sections):
        raise ValueError("invalid section names or dynamic/relocation sections")
    strings = read(*sections[names][4:6])
    indices = {_name(strings, s[0]): i for i, s in enumerate(sections)}
    if len(indices) != sn or not {".text", ".symtab", ".strtab"} <= indices.keys():
        raise ValueError("missing or duplicate ELF section")
    text = indices[".text"]
    _, kind, attrs, base, off, length, *_ = sections[text]
    if (kind, attrs, base) != (1, 6, entry):  # PROGBITS, ALLOC | EXECINSTR
        raise ValueError("invalid .text section")
    headers = [(0, eh), (ph, pn * pe), (sh, sn * se)]
    _disjoint(headers + [s[4:6] for s in sections if s[1] != 8], len(data))
    _disjoint((s[3], s[5]) for s in sections if s[2] & 2)

    # Only .text occupies the executable PT_LOAD in these images.
    loads = []
    page = 4096 if arch == "riscv64" else 65536
    for tag, mode, pos, addr, _, size, mem, align in struct.iter_unpack(
        "<IIQQQQQQ", read(ph, pn * pe)
    ):
        if tag in (2, 3) or pos + size > len(data) or size > mem:
            raise ValueError("invalid or dynamic ELF segment")
        if tag == 1:
            if align != page or (pos - addr) % page:
                raise ValueError("invalid load mapping")
            loads.append((mode, pos, addr, size, mem))
    _disjoint((a - a % page, n + a % page) for _, _, a, _, n in loads)
    _disjoint((pos, size) for _, pos, _, size, _ in loads)
    if [p for p in loads if p[0] & 1] != [(5, off, base, length, length)]:
        raise ValueError("expected one RX mapping of .text")

    _, kind, _, _, pos, size, link, _, _, stride = sections[indices[".symtab"]]
    if (kind, stride, link) != (2, 24, indices[".strtab"]) or size % 24:
        raise ValueError("invalid ELF symbol table")
    if sections[link][1] != 3:
        raise ValueError("invalid ELF string table")
    strings = read(*sections[link][4:6])
    leaves = {}
    functions = []
    entries = struct.iter_unpack("<IBBHQQ", read(pos, size))
    for index, info, other, section, addr, n in entries:
        name = _name(strings, index)
        if info & 15 != 2:  # AArch64 also exports zero-sized _end labels.
            if n and (section == text or name.startswith("as_if_")):
                raise ValueError(f"data in place of a function {name}")
            continue
        if section != text or not name or not base <= addr < addr + n <= base + length:
            raise ValueError(f"invalid .text function {name}")
        functions.append((addr, n))
        if name.startswith("as_if_"):
            valid = re.fullmatch("as_if_[a-z0-9_]+", name)
            if name in leaves or (info, other) != (0x12, 0) or not valid:
                raise ValueError(f"invalid or duplicate leaf {name}")
            offset = off + addr - base
            leaves[name] = Leaf(addr, offset, read(offset, n))
    _disjoint(functions)
    if not leaves:
        raise ValueError("no ELF leaves")
    return leaves
