"""Compare the machine code of the images for Apple silicon with object files, without a Mac.

  python3 -B tools/image64_object.py                 all images for arm64
  python3 -B tools/image64_object.py --width loop    one of them

`tools/image64.py check --arch arm64` builds the whole library, and that needs the linker of Apple.
Clang alone makes the object files on any host of the development shell. This compares each function
of the Lean file, word by word, with the function of the same name in the object files.

The linker fills in the words with a relocation. For these the instruction is compared, and its
target:
- a call has to go to the function that the relocation names, by the addresses in Lean;
- the address of a constant is one pair of instructions, `adrp` with `add` or `ldr`. The linker
  makes `adr` or a load from an address out of it, and `nop` out of the other one. The registers
  have to be the same, the address has to be the one of this constant in Lean, and all bytes of the
  constant have to be there. No byte of the constants may be left over;
- the address of a slot has to be the one that Lean names after the imported function.

So this takes the places of the functions and of the constants from Lean. What it does not cover:
that the linker puts them there, the padding, the imports, and the library that a program loads.

The object files also have functions that every caller has inlined. The linker removes them, so they
are not in Lean. This follows the relocations from the exported functions, as `-dead_strip` does. A
function that is left has to be in Lean, and the other way around.

It also fails if a function has another size, if a function has no word to compare, and at each
relocation that has another form than those above. Each run plants defects: one changed bit in the
text of each Lean file, in the target of a call, in an address and in a constant, a relocation of
another kind, a function without code, and nothing at all. All of them have to fail.
"""

import argparse
import fnmatch
import re
import struct
import sys
import tempfile
from bisect import bisect_right
from pathlib import Path
from typing import NamedTuple

import image64
from image64 import ROOT, WIDTHS, Difference, Target

IMAGES = [w for w, f in WIDTHS.items() if not f.flags or "arm64" in f.flags]
CALL, PAGE, REST, ADDEND = 2, 3, 4, 10
NOP = 0xD503201F
# A load through a register, and the same load from an address: `ldr x0` and `ldr d0`.
LOADS = {0xF9400000: 0x58, 0xFD400000: 0x5C}


class Lean(NamedTuple):
    """A Lean file: for each function its offset and its words, the places of all that has a name,
    and the constants with their offset."""

    functions: dict
    places: dict
    first: int
    constants: bytes


class Objects(NamedTuple):
    """Object files: for each function its words and its relocations by the number of the word, for
    each constant its bytes, for each symbol the symbols that it refers to, and those that the C
    source marks as used."""

    functions: dict
    constants: dict
    refers: dict
    used: set


def words(data):
    return [value for (value,) in struct.iter_unpack("<I", data)]


def signed(value, bits):
    return value - (value >> bits - 1 << bits)


def in_lean(text):
    found = re.findall(r"^def (\S+) : Nat :=\s+0x([0-9a-f]+)$", text, re.MULTILINE)
    values = {name: int(value, 16) for name, value in found}
    first, size = values["textOffset"], values["textSize"]
    code = values["text"].to_bytes(size, "little")
    functions = {}
    for name in values:
        if name.endswith(".size"):
            name = name.removesuffix(".size")
            offset, length = values[f"{name}.offset"], values[f"{name}.size"]
            if not first <= offset <= offset + length <= first + size:
                raise Difference(f"{name} is not inside of the text")
            at = offset - first
            functions[name] = offset, words(code[at : at + length])
    places = {n: v for n, v in values.items() if n.endswith((".offset", "Slot"))}
    constants = values["rodata"].to_bytes(values["rodataSize"], "little")
    return Lean(functions, places, values["rodataOffset"], constants)


def read(path, objects):
    """Add a Mach-O object file to `objects`. The names have a `_`."""
    data = path.read_bytes()
    magic, cpu, _, kind, count = struct.unpack_from("<5I", data)
    if (magic, cpu, kind) != (0xFEEDFACF, 0x100000C, 1):
        raise Difference(f"{path} is not an object file for arm64")
    at, sections, symbols = 32, [], []
    for _ in range(count):
        command, size = struct.unpack_from("<2I", data, at)
        if command == 0x19:
            for i in range(struct.unpack_from("<I", data, at + 64)[0]):
                entry = struct.unpack_from("<16s16s2Q4I", data, at + 72 + 80 * i)
                sections.append((entry[0].rstrip(b"\0"), *entry[2:]))
        elif command == 2:
            table, number, strings, _ = struct.unpack_from("<4I", data, at + 8)
            for i in range(number):
                name, *entry = struct.unpack_from("<IBBHQ", data, table + 16 * i)
                end = data.index(b"\0", strings + name)
                symbols.append((data[strings + name : end].decode(), *entry))
        at += size
    # N_NO_DEAD_STRIP, for a symbol of this file.
    objects.used.update(n for n, k, _, flags, _ in symbols if flags & 0x20 and k & 0xE)
    for place, section in enumerate(sections, 1):
        name, address, size, offset, _, relocations, number = section
        # The linker gets `-no_compact_unwind`, and what it holds keeps no function alive.
        if name == b"__compact_unwind":
            continue
        # The assembler has labels of its own, such as `ltmp0`, at the places of others.
        starts = {
            value - address: name
            for name, kind, where, _, value in symbols
            if kind & 0xE == 0xE and not kind & 0xE0 and where == place
            if not name.startswith("ltmp")
        }
        order, moved = sorted(starts), {start: {} for start in starts}
        # The addend stands in front of the relocation for the same place that it belongs to.
        addend = None
        for i in range(number):
            where, word = struct.unpack_from("<iI", data, relocations + 8 * i)
            kind, length = word >> 28, word >> 25 & 3
            inside = bisect_right(order, where) - 1
            strange = where < 0 or inside < 0 or where != (addend or (where,))[0]
            if kind == ADDEND and not addend and not strange:
                addend = where, signed(word & 0xFFFFFF, 24)
                continue
            to = symbols[word & 0xFFFFFF][0] if word >> 27 & 1 else "ltmp"
            start = order[inside]
            step = where - start
            if name == b"__text":
                strange |= step % 4 != 0 or length != 2 or step // 4 in moved[start]
                strange |= word >> 24 & 1 != (kind in (CALL, PAGE))
            else:
                # The address of an import, in a slot of its own.
                strange |= (kind, length, step, addend) != (0, 3, 0, None)
            if strange or to.startswith("ltmp"):
                raise Difference(f"{path}: unexpected relocation at {where:#x}")
            moved[start][step // 4] = kind, to, addend[1] if addend else 0
            objects.refers.setdefault(starts[start], set()).add(to)
            addend = None
        if addend:
            raise Difference(f"{path}: an addend without a relocation")
        for start, end in zip(order, [*order[1:], size]):
            block = data[offset + start : offset + end]
            if name == b"__text":
                objects.functions[starts[start]] = words(block), moved[start]
            else:
                objects.constants[starts[start]] = block


def kept(target, objects):
    """The functions that `-dead_strip` leaves: the exported ones, those with the mark, and those
    that they refer to, themselves or through others."""
    exported = fnmatch.filter(objects.functions, f"_{target.public}")
    found, todo = set(), [*objects.used, *exported]
    while todo:
        name = todo.pop()
        if name not in found:
            found.add(name)
            todo += objects.refers.get(name, ())
    return {name: code for name, code in objects.functions.items() if name in found}


def short(name):
    return image64.lean_name(name.removeprefix("_"))


def constant(lean, objects, symbol, place, seen):
    """What is wrong with the constant `symbol` at `place`, or None. `seen` gets its bytes."""
    if symbol in objects.refers:
        [name] = objects.refers[symbol]
        slot = lean.places.get(f"{name.removeprefix('_')}Slot")
        return None if slot == place else f"not the slot for {name}"
    if lean.places.get(f"{short(symbol)}.offset", place) != place:
        return f"not the place of {symbol}"
    ours = objects.constants[symbol]
    at = place - lean.first
    if at < 0 or lean.constants[at : at + len(ours)] != ours:
        return f"not the bytes of {symbol}"
    seen.update(range(at, at + len(ours)))
    return None


def linked(lean, objects, offset, ours, theirs, moved, seen):
    """The words with a relocation: how many are calls, how many belong to an address, and for each
    wrong one its number and the reason."""
    calls, pages, addresses, wrong = 0, {}, 0, []
    for i, (kind, symbol, addend) in sorted(moved.items()):
        word, model = ours[i], theirs[i]
        if kind == CALL and not addend and model == 0x94000000:
            calls += 1
            to = offset + 4 * i + 4 * signed(word & 0x3FFFFFF, 26)
            if word >> 26 != model >> 26:
                wrong.append((i, "not a call"))
            elif lean.places.get(f"{short(symbol)}.offset") != to:
                wrong.append((i, f"a call of {to:#x} and not of {symbol}"))
        elif kind == PAGE and model & 0xFFFFFFE0 == 0x90000000:
            if (register := model & 31) in pages:
                wrong.append((i, "a second address in the same register"))
            pages[register] = i, symbol, addend
        elif kind == REST and model >> 10 & 0xFFF == 0:
            # The other half of the pair is the last `adrp` to this register.
            j, *other = pages.pop(model >> 5 & 31, (i, None, 0))
            addresses += 2
            first, load, register = ours[j], LOADS.get(model & 0xFFC00000), model & 31
            if other != [symbol, addend]:
                wrong.append((i, "no first half of the address"))
                continue
            if load:
                same = first == NOP and word >> 24 == load and word & 31 == register
                place = offset + 4 * i + 4 * signed(word >> 5 & 0x7FFFF, 19)
            else:
                same = model & 0xFFC00000 == 0x91000000 and model >> 5 & 31 == register
                same = (
                    same and word == NOP and first & 0x9F00001F == 0x10000000 | register
                )
                step = (first >> 5 & 0x7FFFF) << 2 | first >> 29 & 3
                place = offset + 4 * j + signed(step, 21)
            if not same:
                wrong.append((i, f"not the instructions for the address of {symbol}"))
            elif problem := constant(lean, objects, symbol, place - addend, seen):
                wrong.append((i, f"{place:#x}: {problem}"))
        else:
            wrong.append((i, f"unexpected relocation to {symbol}"))
    wrong += [(i, "no second half of the address") for i, *_ in pages.values()]
    return calls, addresses, wrong


def compare(lean, objects, code):
    """How many words are equal, how many are calls and how many belong to the address of a
    constant. Any difference raises Difference, and so does a constant that nothing refers to."""
    if lean.functions.keys() != code.keys():
        only = (
            sorted(lean.functions.keys() - code),
            sorted(code.keys() - lean.functions),
        )
        raise Difference(f"no code in the object: {only[0]}, not in Lean: {only[1]}")
    counts, wrong, seen = [0, 0, 0], [], set()
    for name, (offset, ours) in lean.functions.items():
        theirs, moved = code[name]
        if len(ours) != len(theirs):
            sizes = f"{4 * len(ours)} and {4 * len(theirs)} bytes"
            raise Difference(f"{name}: {sizes} in Lean and in the object")
        if len(moved) == len(ours):
            raise Difference(f"{name}: no word to compare")
        calls, addresses, bad = linked(lean, objects, offset, ours, theirs, moved, seen)
        for i, (a, b) in enumerate(zip(ours, theirs)):
            if i not in moved and a != b:
                bad.append((i, f"{a:08x} in Lean, {b:08x} in the object"))
        equal = sum(
            a == b for i, (a, b) in enumerate(zip(ours, theirs)) if i not in moved
        )
        if not bad and equal + calls + addresses != len(ours):
            raise Difference(f"{name}: a word was not compared")
        counts = [n + m for n, m in zip(counts, (equal, calls, addresses))]
        wrong += [
            f"{name} + {4 * i:#x}, offset {offset + 4 * i:#x}: {w}" for i, w in bad
        ]
    if wrong:
        raise Difference(f"{len(wrong)} words differ: {'; '.join(wrong[:20])}")
    if not counts[0]:
        raise Difference("nothing to compare")
    if rest := sorted(set(range(len(lean.constants))) - seen):
        place = f"{len(rest)} bytes of the constants, the first at {lean.first + rest[0]:#x}"
        raise Difference(f"no code refers to {place}")
    return counts


def refused(what, wanted, lean, objects, code):
    """The comparison has to fail with a message that holds `wanted`."""
    try:
        compare(lean, objects, code)
    except Difference as problem:
        if wanted in str(problem):
            print(f"  refused: {what}: {problem}")
            return
        raise SystemExit(f"{what}: refused for another reason: {problem}") from None
    raise SystemExit(f"NOT refused: {what}")


def flipped(text, name, at, bit):
    """The Lean file with one changed bit in the number `name`, in the byte at the offset `at`."""
    number = image64.sure(
        re.search(rf"^def {name} : Nat :=\s+0x(\w+)$", text, re.MULTILINE)
    )
    first = int(
        image64.sure(
            re.search(rf"^def {name}Offset : Nat := (\w+)$", text, re.MULTILINE)
        )[1],
        16,
    )
    digit = number.end(1) - 1 - 2 * (at - first) - bit // 4
    return text[:digit] + f"{int(text[digit], 16) ^ 1 << bit % 4:x}" + text[digit + 1 :]


def controls(text, objects, code):
    lean = in_lean(text)

    def plant(what, i, name, bit=0):
        at = lean.functions[name][0] + 4 * i
        bad = in_lean(flipped(text, "text", at + bit // 8, bit % 8))
        refused(what, f"1 words differ: {name} + {4 * i:#x}, ", bad, objects, code)

    name = max(lean.functions, key=lambda name: len(lean.functions[name][1]))
    size, moved = len(lean.functions[name][1]), code[name][1]
    plant("one bit", next(i for i in range(size // 2, size) if i not in moved), name)
    # The middle one of the calls, and of the addresses of constants that are no slots.
    calls, addresses = [], []
    for name, (_, moved) in code.items():
        calls += [(i, name) for i, m in moved.items() if m[0] == CALL]
        addresses += [
            (i, name, m[1])
            for i, m in moved.items()
            if m[0] == REST and m[1] not in objects.refers
        ]
    if calls:
        i, name = calls[len(calls) // 2]
        plant("one bit in the target of a call", i, name)
        theirs, moved = code[name]
        strange = code | {name: (theirs, moved | {i: (9, *moved[i][1:])})}
        refused(
            "a relocation of another kind",
            "unexpected relocation",
            lean,
            objects,
            strange,
        )
    if addresses:
        i, name, symbol = addresses[len(addresses) // 2]
        offset, ours = lean.functions[name]
        # A step of 8 bytes, in `ldr` or in the `adr` in front of the `nop`.
        j = (
            i
            if ours[i] != NOP
            else max(j for j, m in code[name][1].items() if j < i and m[0] == PAGE)
        )
        bad = in_lean(flipped(text, "text", offset + 4 * j, 6))
        refused("one bit in an address", f": {name} + {4 * i:#x}, ", bad, objects, code)
        place = lean.places.get(f"{short(symbol)}.offset")
        place = lean.first if place is None else place
        bad = in_lean(flipped(text, "rodata", place, 0))
        refused("one bit in a constant", ": not the bytes of ", bad, objects, code)
    name = max(lean.functions, key=lambda name: len(lean.functions[name][1]))
    less = {other: code[other] for other in code if other != name}
    refused(
        "a function without code", f"in the object: ['{name}']", lean, objects, less
    )
    refused(
        "no function", "nothing to compare", lean._replace(functions={}), objects, {}
    )


def check(target):
    text = (ROOT / target.lean).read_text()
    objects = Objects({}, {}, {}, set())
    with tempfile.TemporaryDirectory() as scratch:
        library = Path(scratch) / "library.o"
        image64.compile_object(target, library)
        for path in [*image64.assemble(target, Path(scratch)), library]:
            read(path, objects)
    found = kept(target, objects)
    # The mark behind the last function, which image64.py also leaves out.
    for each in objects.functions, found:
        each.pop(f"_{target.step}end", None)
    code = {short(name): found[name] for name in found}
    gone = sorted(
        name.removeprefix("_") for name in objects.functions.keys() - found.keys()
    )
    lean = in_lean(text)
    equal, calls, addresses = compare(lean, objects, code)
    print(
        f"{target}: {len(lean.functions)} functions, {equal} words as in the object file, "
        f"{calls} calls of the same functions, {addresses} words for the addresses of the same "
        f"constants, all {len(lean.constants)} bytes of the constants"
    )
    if gone:
        print(f"  no caller left, so the linker removes {len(gone)}: {', '.join(gone)}")
    controls(text, objects, code)


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--width", type=image64.width, choices=IMAGES)
    options = parser.parse_args()
    failed = False
    for width in IMAGES if options.width is None else [options.width]:
        target = Target("arm64", width)
        try:
            check(target)
        except Difference as problem:
            print(f"{target}: {problem}", file=sys.stderr)
            failed = True
    sys.exit(failed)


if __name__ == "__main__":
    main()
