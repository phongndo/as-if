"""Find the functions of an extension that a patch leaves alone, by their machine code.

usage: python3 unchanged.py OLD NEW SOURCE
OLD and NEW are folders with the x86-64 objects of two builds, and SOURCE is the C file with the
table of methods. Prints the methods whose code is the same in both, with the code of every
function that they can call. So a call of such a method runs the same instructions, and only
their place differs.
"""

import re
import struct
import sys
from pathlib import Path

# Kinds of relocations and the bytes that they fill in. The last five find a variable of a thread.
PC32, PLT32 = 2, 4
WIDTH = {
    1: 8,
    PC32: 4,
    PLT32: 4,
    9: 4,
    10: 4,
    11: 4,
    41: 4,
    42: 4,
    19: 4,
    20: 4,
    21: 4,
    34: 4,
    35: 0,
}
VARIABLE, FUNCTION, OF_THREAD = 1, 2, 6
CALLS = {0xE8, 0xE9, *range(0x80, 0x90)}  # call, jmp, and the second byte of jcc


def text(data, at):
    return data[at : data.index(b"\0", at)].decode()


class Object:
    """The functions of a relocatable file: their bytes, and what these refer to."""

    def __init__(self, path):
        raw = path.read_bytes()
        if raw[:6] != b"\x7fELF\x02\x01" or struct.unpack_from("<2H", raw, 16) != (
            1,
            62,
        ):
            raise ValueError(f"{path} is no x86-64 object")
        [at] = struct.unpack_from("<Q", raw, 40)
        count, names = struct.unpack_from("<2H", raw, 60)
        heads = [
            struct.unpack_from("<2I4Q2I2Q", raw, at + 64 * i) for i in range(count)
        ]
        self.data = [b"" if h[1] == 8 else raw[h[4] : h[4] + h[5]] for h in heads]
        self.names = [text(self.data[names], h[0]) for h in heads]
        self.sizes = [h[9] for h in heads]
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
        self.places = [s for s in self.symbols if s[1] == FUNCTION and s[2]]
        self.starts = {(s[2], s[3]): s[0] for s in self.places}
        self.functions = {s[0]: self.function(*s) for s in self.places}

    def inside(self, section, offset):
        """The function at a place in the code, and the offset in it."""
        for name, _, where, start, size in self.places:
            if where == section and start <= offset < start + size:
                return name, offset - start
        raise ValueError(f"no function at {self.names[section]}+{offset}")

    def variable(self, section, offset):
        """A variable or table with a name, its first value, and the strings and functions in it."""
        for name, what, where, start, size in self.symbols:
            if what == VARIABLE and where == section and start <= offset < start + size:
                break
        else:
            return None
        links = []
        for at, kind, symbol, addend in self.links.get(section, ()):
            if not start <= at < start + size:
                continue
            target, what, where, value, _ = self.symbols[symbol]
            if what == FUNCTION or not where:
                links.append((at - start, kind, target, addend))
            elif self.names[where].startswith(".rodata.str"):
                links.append((at - start, kind, text(self.data[where], value + addend)))
            else:
                raise ValueError(f"{name} refers to {self.names[where]}")
        # The compiler numbers its own tables.
        own = "" if self.names[section].startswith(".rodata") else name
        return own, offset - start, self.data[section][start : start + size], links

    def constant(self, section, offset, caller):
        """The value that the code reads, or the targets of a table of jumps."""
        name, data = self.names[section], self.data[section]
        if name.startswith(".rodata.str"):
            return text(data, offset)
        size = self.sizes[section]
        if name.startswith(".rodata.cst"):  # the whole entry, and the place in it
            at = offset % size
            return data[offset - at : offset - at + size], at
        if found := self.variable(section, offset):
            return found
        links = {where: rest for where, *rest in self.links.get(section, ())}
        found = []
        while (offset + 4 * len(found)) in links:
            at = 4 * len(found)
            kind, symbol, addend = links[offset + at]
            _, _, code, value, _ = self.symbols[symbol]
            target = self.inside(code, value + addend - at)
            if kind != PC32 or target[0].partition(".")[0] != caller:
                break
            found.append(target)
        if not found:
            raise ValueError(f"{caller} reads {name}+{offset}")
        return found

    def function(self, name, _kind, section, start, size):
        code = bytearray(self.data[section][start : start + size])
        refers = []
        for offset, kind, symbol, addend in self.links.get(section, ()):
            if not start <= offset < start + size:
                continue
            at = offset - start
            code[at : at + WIDTH[kind]] = bytes(WIDTH[kind])
            target, what, where, value, _ = self.symbols[symbol]
            if what in (FUNCTION, OF_THREAD) or not where:  # it has a name of its own
                refers.append((at, kind, target, addend))
                continue
            if kind not in (PC32, PLT32):
                refers.append((at, kind, object(), 0))  # equals nothing
                continue
            place = value + addend + 4
            if self.names[where].startswith(".text"):
                refers.append((at, kind, *self.inside(where, place)))
                continue
            try:
                data = self.constant(where, place, name.partition(".")[0])
            except ValueError:
                data = object()
            refers.append((at, kind, (data,), 0))
        # The assembler itself resolves a call or jump to a static function of the same file.
        linked = {r[0] - 1 for r in refers}
        for at in range(size - 4):
            if at in linked or code[at] not in CALLS:
                continue
            [far] = struct.unpack_from("<i", code, at + 1)
            target = self.starts.get((section, start + at + 5 + far))
            if target not in (None, name):
                code[at + 1 : at + 5] = bytes(4)
                refers.append((at + 1, PLT32, target, -4))
        return bytes(code), refers


def load(folder):
    found = {}
    for path in sorted(folder.glob("*.o")):
        for name, function in Object(path).functions.items():
            if name in found:
                raise ValueError(f"two functions {name}")
            found[name] = function
    if not found:
        raise ValueError(f"no objects in {folder}")
    return found


def reached(functions, entry):
    """The functions of the extension that a call of the entry point can run."""
    found, todo = set(), [entry]
    while todo:
        name = todo.pop()
        if name in found or name not in functions:
            continue
        found.add(name)
        todo += [r[2] for r in functions[name][1] if isinstance(r[2], str)]
    return found


def methods(source):
    """The C function behind each method."""
    found = re.findall(r'\{"(\w+)",\s*\(PyCFunction\)(\w+),', source)
    if not found:
        raise ValueError("no table of methods")
    return dict(found)


def unchanged(old, new, methods):
    """Those methods that run the same code in both."""
    for entry in methods.values():
        if entry not in old or entry not in new:
            raise ValueError(f"no function {entry}")
    return [
        name
        for name, entry in sorted(methods.items())
        if (names := reached(old, entry)) == reached(new, entry)
        and all(old[n] == new[n] for n in names)
    ]


if __name__ == "__main__":
    old, new, source = map(Path, sys.argv[1:])
    print(*unchanged(load(old), load(new), methods(source.read_text())), sep="\n")
