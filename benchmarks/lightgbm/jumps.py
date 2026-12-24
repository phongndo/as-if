"""Look for jumps on the data in the walk of blocks.patch: jumps.py OBJDUMP OBJECT

A row goes left or right almost at random, so a jump there costs more than the rest of the walk. The
source leaves the choice to an index, but a compiler may still make a jump of it. This reads the
x86-64 machine code of the two copies of the walk for trees without categories. In their innermost
loops it follows the result of each comparison through the registers, up to the flags of a jump.
"""

import re
import subprocess
import sys

WALK = re.compile(r"^[0-9a-f]+ <.*Descend<(?:false|true), false>.*>:$")
LINE = re.compile(r"^ *([0-9a-f]+):\s+(\S+)\s*(.*)$")
ORDER = re.compile(r"v?u?comisd")
MASK = re.compile(r"v?cmp\w*[sp]d")
JUMP = re.compile(r"j(?!mp)[a-z]+")
COPY = re.compile(r"v?mov\w*|lea|v?cvt\w*")
REGISTER = re.compile(
    r"%(?:[er]?([abcd])[xlh]|[er]?(si|di|bp|sp)l?|(r\d+)[bwd]?|[xyz](mm\d+))"
)
OPERANDS = re.compile(r"(?:[^,(]|\([^)]*\))+")


def walks(text):
    """The instructions of each copy: address, name, operands."""
    found, here = [], None
    for line in text.splitlines():
        if line.endswith(">:"):
            here = [] if WALK.match(line) else None
            if here is not None:
                found.append(here)
        elif here is not None and (m := LINE.match(line)):
            here.append((int(m[1], 16), m[2], m[3]))
    return found


def loops(code):
    """The innermost loops, from the target of a jump back to the jump."""
    back = []
    for at, name, operands in code:
        if JUMP.fullmatch(name) or name == "jmp":
            to = re.match(r"[0-9a-f]+", operands)
            if to and int(to[0], 16) <= at:
                back.append((int(to[0], 16), at))
    return [
        (a, b)
        for a, b in back
        if not any((c, d) != (a, b) and a <= c and d <= b for c, d in back)
    ]


def registers(operand):
    return {next(filter(None, m.groups())) for m in REGISTER.finditer(operand)}


def choices(body):
    """Addresses of the jumps in a piece of code that depend on a comparison of numbers in it."""
    found, marked, flags = [], set(), False
    for at, name, operands in body:
        *sources, last = OPERANDS.findall(operands) or [""]
        into = set() if "(" in last else registers(last)
        read = set().union(*map(registers, sources), registers(last) - into)
        if JUMP.fullmatch(name):
            if flags:
                found.append(at)
            continue
        if ORDER.fullmatch(name):
            flags = True
            continue
        if name in ("cmp", "test") or name[:-1] in ("cmp", "test"):
            flags = bool((read | into) & marked)
            continue
        if MASK.fullmatch(name):
            data = True
        elif name.startswith("set"):
            data = flags
        elif name.startswith("cmov"):
            data = flags or bool((read | into) & marked)
        elif "xor" in name and sources[-1:] == [last]:
            data = flags = False  # a zero
        elif COPY.fullmatch(name):
            data = bool(read & marked)
        else:  # arithmetic reads its last operand too
            data = bool((read | into) & marked)
            if name != "not" and not any("mm" in x for x in into):
                flags = data
        marked = marked | into if data else marked - into
    return found


def data_jumps(code):
    """How many innermost loops compare numbers, and the jumps in them that depend on the outcome."""
    found, count = set(), 0
    for first, last in loops(code):
        body = [i for i in code if first <= i[0] <= last]
        if any(ORDER.fullmatch(i[1]) or MASK.fullmatch(i[1]) for i in body):
            count += 1
            found.update(choices(body))
    return count, sorted(found)


def main():
    objdump, path = sys.argv[1:]
    text = subprocess.run(
        [objdump, "-d", "-C", "--no-show-raw-insn", path],
        check=True,
        capture_output=True,
        text=True,
    ).stdout
    results = [data_jumps(code) for code in walks(text)]
    jumps = [f"{at:x}" for _, found in results for at in found]
    print(
        f"{len(results)} copies, {sum(n for n, _ in results)} loops, "
        f"{len(jumps)} jumps on the data {jumps}"
    )
    if len(results) < 2 or any(count == 0 for count, _ in results):
        sys.exit("the walk was not found")
    if jumps:
        sys.exit("the compiler made a jump of a choice in the walk")


if __name__ == "__main__":
    main()
