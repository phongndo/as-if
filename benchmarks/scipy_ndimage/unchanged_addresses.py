"""The methods of an extension that a patch leaves alone, with every address in their machine code.

usage: python3 unchanged_addresses.py OLD NEW SOURCE
unchanged.py does the same, but guesses where an instruction ends and what it refers to. So it
missed changes behind short jumps, addresses of static functions, tables of pointers, constants of
an instruction with a byte after the address, and variables of other files. The archived sessions
of ndimage-lines.md pin that file, so this one replaces its reading of the code. Every instruction
comes from llvm-objdump, and whatever this does not understand counts as changed. Another objdump,
or an object with functions but no listing, is an error. A pointer that
the program itself stores while it runs is not followed, and an address just outside of a table is
taken for one of its neighbor.
"""

import re
import struct
import subprocess
import sys
from pathlib import Path

import unchanged
from unchanged import FUNCTION, OF_THREAD, VARIABLE, WIDTH

# These relocations count from the place of the four bytes, and the processor from the end of the
# instruction. Those of ABSOLUTE do not count from the code.
RELATIVE, ABSOLUTE = {2, 4, 9, 19, 20, 34, 41, 42}, {1, 10, 11}
LINE = re.compile(r"\s*([0-9a-f]+): ((?:[0-9a-f]{2} )*[0-9a-f]{2})\s*(.*)")
JUMPS = r"(?:^|\s)(?:call\w*|j\w+|loop\w*|xbegin)"
ANY_JUMP, JUMP = (
    re.compile(JUMPS + r"(?:\s|$)"),
    re.compile(JUMPS + r"\s+0x([0-9a-f]+)(?:\s|$)"),
)
MEMORY = re.compile(r"\(%[re]ip\).*# 0x([0-9a-f]+)(?:\s|$)")


def instructions(path):
    """The end, the bytes and the text of every instruction, by section and address."""

    def run(*options):
        command = ["llvm-objdump", *options]
        done = subprocess.run(command, check=True, capture_output=True, text=True)
        return done.stdout

    if "LLVM version" not in run("--version"):
        raise ValueError("llvm-objdump is not that of LLVM")
    text, found = run("-d", "-z", path), {}
    for line in text.splitlines():
        if m := re.fullmatch(r"Disassembly of section (.+):", line):
            if m[1] in found:
                raise ValueError(f"{path} has two sections {m[1]}")
            code = found[m[1]] = {}
        elif m := LINE.match(line):
            raw = bytes.fromhex(m[2])
            code[int(m[1], 16)] = int(m[1], 16) + len(raw), raw, m[3]
    return found


def distance(raw, text, end):
    """Where an instruction that the assembler has finished holds a distance, its width and goal."""
    if m := JUMP.search(text):
        far = int(m[1], 16)
        for width in (4, 1):
            if (
                len(raw) > width
                and int.from_bytes(raw[-width:], "little", signed=True) == far - end
            ):
                return len(raw) - width, width, far
        raise ValueError(f"no distance in {text}")
    if ANY_JUMP.search(text) and "*" not in text:
        raise ValueError(f"no goal in {text}")
    if m := MEMORY.search(text):
        far = int(m[1], 16)
        want = struct.pack("<i", far - end)
        after = [n for n in (0, 1, 2, 4) if raw[: len(raw) - n].endswith(want)]
        if len(after) != 1:
            raise ValueError(f"no distance in {text}")
        return len(raw) - after[0] - 4, 4, far
    if re.search("%[re]ip", text):
        raise ValueError(f"no goal in {text}")
    return None


def strings(found):
    """Every string in nested tuples and lists. Those that name nothing do no harm."""
    if isinstance(found, str):
        return [found]
    if isinstance(found, (tuple, list)):
        return [s for part in found for s in strings(part)]
    return []


class Object(unchanged.Object):
    def __init__(self, path):
        self.code = instructions(path)
        super().__init__(path)
        functions = any(s[1] == FUNCTION and s[2] and s[4] for s in self.symbols)
        if functions and not any(self.code.values()):
            raise ValueError(f"llvm-objdump lists no instruction of {path}")
        self.variables = [
            (s[0], self.first(*s))
            for s in self.symbols
            if s[1] in (VARIABLE, OF_THREAD) and s[2]
        ]

    def variable(self, section, offset):
        """As before, and with the sizes: the first bytes of a variable full of zeros are not kept."""
        sizes = [
            s[4]
            for s in self.symbols
            if s[1] == VARIABLE and s[2] == section and s[3] <= offset < s[3] + s[4]
        ]
        found = super().variable(section, offset)
        return found and (*found, sizes)

    def first(self, _name, what, section, start, size):
        """The value of a variable at the start of the program, with what it points to."""
        if section >= len(self.data):  # in no section of this file
            return object()  # equals nothing
        if what == VARIABLE:
            try:
                return self.variable(section, start) or object()
            except ValueError:
                return object()
        if any(start <= x[0] < start + size for x in self.links.get(section, ())):
            return object()
        return size, self.data[section][start : start + size]

    def goal(self, link, end, caller):
        """What a relocation in the code refers to, and the offset in it."""
        offset, kind, symbol, addend = link
        name, what, where, value, _ = self.symbols[symbol]
        if kind in RELATIVE:
            addend += end - offset
        if what == FUNCTION or not where:  # Its name leads to its code or its value.
            return name, addend
        if what == OF_THREAD:
            return (name, self.first(*self.symbols[symbol])), addend
        if kind not in RELATIVE | ABSOLUTE:
            raise ValueError(f"{caller} has a relocation {kind}")
        if self.names[where].startswith(".text"):
            return self.inside(where, value + addend)
        return (self.constant(where, value + addend, caller),), 0

    def function(self, name, _kind, section, start, size):
        """The code without the addresses, and what these refer to."""
        code, refers, at = self.data[section][start : start + size], [], start
        code, caller = bytearray(code), name.partition(".")[0]
        listed = self.code.get(self.names[section], {})
        links = [x for x in self.links.get(section, ()) if 0 <= x[0] - start < size]
        try:
            while at < start + size:
                end, raw, text = listed[at]
                own = [x for x in links if at <= x[0] < end]
                for link in own:
                    place, width = link[0] - start, WIDTH[link[1]]
                    code[place : place + width] = bytes(width)
                    refers.append((place, link[1], *self.goal(link, end, caller)))
                found = None if own else distance(raw, text, end)
                if found and not start <= found[2] < start + size:
                    place, width = at - start + found[0], found[1]
                    code[place : place + width] = bytes(width)
                    refers.append((place, width, *self.inside(section, found[2])))
                at = end
        except (LookupError, ValueError):
            at = None
        if at != start + size or not size:  # not understood, so it equals nothing
            refers.append((0, None, object(), 0))
        for place, how, goal, _ in [r for r in refers if isinstance(r[2], tuple)]:
            refers += [(place, how, s, 0) for s in strings(goal)]
        return bytes(code), refers


def load(folder):
    """The functions of a module and its variables, by name."""
    found, values = {}, {}
    for path in sorted(folder.glob("*.o")):
        one = Object(path)
        for name, function in one.functions.items():
            if name in found:
                raise ValueError(f"two functions {name}")
            found[name] = function
        for name, first in one.variables:
            values.setdefault(name, []).append(first)
    if not found:
        raise ValueError(f"no objects in {folder}")
    for (
        name,
        every,
    ) in values.items():  # static ones of other files too, if the name is equal
        if name in found:
            raise ValueError(f"{name} is a function and a variable")
        found[name] = every, [(0, None, s, 0) for s in strings(every)]
    return found


def listed(old, new, source):
    """The methods that run the same code in the objects of both folders."""
    return unchanged.unchanged(load(old), load(new), unchanged.methods(source))


if __name__ == "__main__":
    old, new, source = map(Path, sys.argv[1:])
    print(*listed(old, new, source.read_text()), sep="\n")
