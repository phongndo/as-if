"""List the functions and tables of a library that a patch changes, by their machine code and data.

usage: python3 changed.py OLD NEW
OLD and NEW are folders with the x86-64 objects of two builds. Prints the functions that are not
the same in both, also those that only one of them has, and the same for tables and other variables that have
a first value. All others run the same instructions with the same constants and call the same names, and only their
place differs. A virtual call needs no care then: its table is unchanged or listed, and so is the function.
"""

import struct
import sys
from collections import defaultdict
from pathlib import Path

# Kinds of relocations, and the bytes that they fill in
WORD, PC32, PLT32 = 1, 2, 4
WIDTH = {1: 8, 24: 8, 35: 0, 36: 8} | dict.fromkeys(
    (PC32, PLT32, 9, 10, 11, 19, 20, 21, 22, 23, 26, 34, 41, 42), 4
)
VARIABLE, FUNCTION, OF_THREAD = 1, 2, 6
MERGED, STRINGS = 0x10, 0x20  # flags of sections
WEAK, UNIQUE = 2, 10
CALLS = {0xE8, 0xE9, *range(0x80, 0x90)}  # call, jmp, and the second byte of jcc


def text(data, at):
    return data[at : data.index(b"\0", at)].decode()


class Object:
    """The functions and variables of a relocatable file: their bytes, and what these refer to."""

    def __init__(self, path):
        raw = path.read_bytes()
        kind = struct.unpack_from("<2H", raw, 16)
        if raw[:6] != b"\x7fELF\x02\x01" or kind != (1, 62):
            raise ValueError(f"{path} is no x86-64 object")
        [at] = struct.unpack_from("<Q", raw, 40)
        count, names = struct.unpack_from("<2H", raw, 60)
        if not count:
            raise ValueError(f"{path} has too many sections")
        heads = [
            struct.unpack_from("<2I4Q2I2Q", raw, at + 64 * i) for i in range(count)
        ]
        self.data = [b"" if h[1] == 8 else raw[h[4] : h[4] + h[5]] for h in heads]
        self.names = [text(self.data[names], h[0]) for h in heads]
        self.sizes = [h[9] for h in heads]
        self.flags = [h[2] for h in heads]
        [table] = [i for i, h in enumerate(heads) if h[1] == 2]
        strings = self.data[heads[table][6]]
        self.symbols = [
            (text(strings, name), info & 15, section, value, size)
            for name, info, _, section, value, size in struct.iter_unpack(
                "<IBBHQQ", self.data[table]
            )
        ]
        self.links = {
            h[7]: sorted(
                (offset, info & 0xFFFFFFFF, info >> 32, addend)
                for offset, info, addend in struct.iter_unpack("<QQq", self.data[i])
            )
            for i, h in enumerate(heads)
            if h[1] == 4
        }
        self.weak = {
            text(strings, name)
            for name, info, *_ in struct.iter_unpack("<IBBHQQ", self.data[table])
            if info >> 4 in (WEAK, UNIQUE)
        }
        self.places = defaultdict(list)
        for symbol in self.symbols:
            if symbol[1] in (VARIABLE, FUNCTION) and symbol[4]:
                self.places[symbol[2]].append(symbol)
        self.found = defaultdict(
            list
        )  # static functions of two files in one may share a name
        for symbol in self.symbols:
            # A table that the compiler made, CSWTCH.9 for example, counts where it is used.
            made = "." in symbol[0] and symbol[1] == VARIABLE
            if symbol in self.places[symbol[2]] and not made:
                self.found[symbol[0]].append(self.piece(*symbol))

    def inside(self, section, offset, kind):
        """The function or variable at a place, and the offset in it."""
        for name, what, _, start, size in self.places[section]:
            if what == kind and start <= offset < start + size:
                return name, start, size
        return None

    def refer(self, section, offset, caller):
        """What a reference without a name leads to. Something new, equal to nothing, if unknown."""
        name, data = self.names[section], self.data[section]
        if name.startswith(".text"):
            found = self.inside(section, offset, FUNCTION)
            return (found[0], offset - found[1]) if found else object()
        size = self.sizes[section]
        if self.flags[section] & STRINGS and size == 1:
            return data[offset : data.index(b"\0", offset)]
        if self.flags[section] & MERGED:  # the whole entry, and the place in it
            at = offset % size
            return data[offset - at : offset - at + size], at
        if found := self.inside(section, offset, VARIABLE):
            variable, start, size = found
            linked = any(
                start <= r[0] < start + size for r in self.links.get(section, ())
            )
            if not name.startswith(".rodata"):
                return variable, offset - start
            # The compiler numbers its own tables, so their name says nothing.
            return object() if linked else (data[start : start + size], offset - start)
        # A table of jumps: distances to places of the same function
        links = {where: rest for where, *rest in self.links.get(section, ())}
        if name == ".data.rel.ro.local":
            # One or two pointers that an instruction loads. Longer tables have names.
            pair = [links[at] for at in (offset, offset + 8) if at in links]
            return tuple(self.lead(*link, caller) for link in pair) or object()
        found = []
        while (at := 4 * len(found)) + offset in links:
            kind, symbol, addend = links[offset + at]
            _, _, code, value, _ = self.symbols[symbol]
            target = self.inside(code, value + addend - at, FUNCTION)
            if kind != PC32 or not target or target[0].partition(".")[0] != caller:
                break
            found.append((target[0], value + addend - at - target[1]))
        return tuple(found) if found else object()

    def lead(self, kind, symbol, addend, caller):
        """Where a relocation leads: a name, or what is in that place if the compiler made up the name."""
        name, what, where, value, _ = self.symbols[symbol]
        table = 0 < where < len(self.names) and self.names[where].startswith(".rodata")
        if (
            not 0 < where < len(self.names)
            or what in (FUNCTION, OF_THREAD)
            or (what == VARIABLE and not table)
        ):
            return name, addend
        if kind in (PC32, PLT32):  # seen from the end of the four bytes
            return self.refer(where, value + addend + 4, caller)
        if kind == WORD:
            return self.refer(where, value + addend, caller)
        return (name, addend) if name and what == VARIABLE else object()

    def piece(self, name, what, section, start, size):
        code, refers = bytearray(self.data[section][start : start + size]), []
        if not code:  # variables that start as zeros
            return size, refers
        for offset, kind, symbol, addend in self.links.get(section, ()):
            if start <= offset < start + size:
                at = offset - start
                code[at : at + WIDTH[kind]] = bytes(WIDTH[kind])
                to = self.lead(kind, symbol, addend, name.partition(".")[0])
                refers.append((at, kind, to))
        if what != FUNCTION:
            return bytes(code), refers
        # The assembler itself resolves a call, a jump or lea for another function of the same section.
        linked = {r[0] - 1 for r in refers}
        starts = {s[3]: s[0] for s in self.places[section] if s[1] == FUNCTION}
        for at in range(size - 4):
            lea = at and code[at - 1] == 0x8D and code[at] & 0xC7 == 5
            if at in linked or not (lea or code[at] in CALLS):
                continue
            [far] = struct.unpack_from("<i", code, at + 1)
            target = starts.get(start + at + 5 + far)
            if target not in (None, name):
                code[at + 1 : at + 5] = bytes(4)
                refers.append((at + 1, PLT32, (target, -4)))
        return bytes(code), refers


def differ(old, new):
    """The functions and variables of two objects that are not the same."""
    if old.read_bytes() == new.read_bytes():
        return set()
    a, b = Object(old).found, Object(new).found
    return {name for name in a.keys() | b.keys() if a.get(name) != b.get(name)}


def changed(old, new):
    files = [{p.relative_to(f): p for p in f.rglob("*.o")} for f in (old, new)]
    if not files[0] or files[0].keys() - files[1].keys():
        raise ValueError("objects are missing")
    found, known = set(), set()
    for name, path in files[0].items():
        found |= differ(path, files[1][name])
        known |= Object(path).found.keys()
    for name in files[1].keys() - files[0].keys():
        # Of an inline function that several files have, the linker keeps the first copy, and
        # build.sh links new files last.
        more = Object(files[1][name])
        found |= more.found.keys() - (more.weak & known)
    return sorted(found)


if __name__ == "__main__":
    print(*changed(*map(Path, sys.argv[1:])), sep="\n")
