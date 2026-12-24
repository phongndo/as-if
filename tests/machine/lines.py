"""Change one instruction of a loop image and require the theorem about its function to fail.

Run from the repository root in the pinned shell. It builds the modules of the theorems first:

    python3 -B tests/machine/lines.py [--arch x86|arm64] [--jobs N] [--timeout S] [--list]
                                      [FUNCTION ...]

The bytes are those of AsIf/X86/ImageLoop.lean and AsIf/AArch64/ImageLoop.lean, and the theorem about
a function is AsIf.X86.Lines.FUNCTION.right or AsIf.AArch64.Lines.FUNCTION.right. For each function
the first case changes nothing, and the theorem must pass. Each other case is one of CHANGES below:
one instruction becomes another one of the same length, and the theorem must fail.

The three modules between the image and the theorem are compiled again in a private directory, with
links to the other built modules, as in bytes.py. A change counts as found only if the module read
the new bytes and the theorem or a part of its proof is missing. If Lean gives up at a limit, the
case is LIMIT, and this is unknown and not a defect found.

These are chosen changes and not a sample. A failure shows that the proof needs the instruction. It
does not show that the changed code is wrong.

The status is 0 if all cases end as they must, 1 if one does not, and else 2 if one is unknown.
"""

import argparse
import sys
import tempfile
from collections import Counter
from concurrent.futures import ThreadPoolExecutor

import bytes as machine

# The offset, the bytes in the order of the memory, and what the instruction becomes.
CHANGES = {
    "x86": {
        "UniformLine": [
            (0x1EA5, "4883fa02", "4883fa03", "cmp rdx, 2: 3"),
            (0x1EC6, "c5fb1154ce08", "c5fb1154ce10", "a result goes to [rsi+8*rcx+16]"),
            (0x1EB9, "c5eb5c14cf", "c5eb5c14ce", "a load from [rsi+8*rcx], not rdi"),
        ],
        "UniformGroup": [
            (0x1D0A, "0f858dfdffff", "0f848dfdffff", "jne: je"),
            (
                0x1CEC,
                "c5f35c4c0f78",
                "c5f35c4c0f70",
                "a load from [rdi+rcx+112], not 120",
            ),
            (0x1CF6, "c5835ec8", "c58359c8", "vdivsd: vmulsd"),
        ],
        "CorrelateLine": [
            (0x1D9F, "7865", "7965", "js: jns"),
            (0x1DAA, "488b4910", "488b4908", "size1 in place of size2"),
            (0x1D94, "4883c3f8", "4883c3f0", "add rbx, -8: -16"),
        ],
        "CorrelateGroup": [
            (0x15E0, "4d0f44d9", "4d0f45d9", "cmove: cmovne"),
            (0x1630, "c5fb114e38", "c5fb114e30", "a result goes to [rsi+48], not 56"),
            (0x1749, "c4412b585500", "c4412b585508", "a load from [r13+8], not r13"),
        ],
    },
    "arm64": {
        "UniformLine": [
            (0x3B24, "5f0800f1", "5f0c00f1", "cmp x2, #2: #3"),
            (0x3B38, "29200091", "29400091", "add x9, x1, #8: #16"),
            (0x3B40, "038440fc", "030441fc", "x0 moves by 16, not 8"),
        ],
        "UniformGroup": [
            (0x3960, "41f2ff54", "40f2ff54", "b.ne: b.eq"),
            (0x3958, "3443601e", "1443601e", "d24 in place of d25"),
            (0x36AC, "1a6d7d6d", "1a6d7c6d", "a load from [x8-0x40], not -0x30"),
        ],
        "CorrelateLine": [
            (0x3A04, "2a04f837", "2a04f836", "tbnz: tbz"),
            (0x3A0C, "6b0840f9", "6b0440f9", "size1 in place of size2"),
            (0x39E8, "ad210091", "ad410091", "add x13, x13, #8: #16"),
        ],
        "CorrelateGroup": [
            (0x34C4, "592b7c1e", "593b7c1e", "fadd d25, d26, d28: fsub"),
            (0x33D8, "4f019f9a", "4f119f9a", "csel for eq: ne"),
            (0x34AC, "7b70416d", "7b70426d", "a load from [x3+0x20], not 0x10"),
        ],
    },
}


def patch(image, change):
    """The source of the image with the change."""
    at, old, new, _ = change
    old, new = (int.from_bytes(bytes.fromhex(x), "little") for x in (old, new))
    size, shift = len(change[1]) // 2, 8 * (at - image.offset["text"])
    if len(change[1]) != len(change[2]) or not image.has("text", at + size - 1):
        raise machine.Unknown(f"{at:#x} is not a place for the change")
    digits = image.digits("text")
    if int(digits, 16) >> shift & (1 << 8 * size) - 1 != old:
        raise machine.Unknown(f"other bytes than {change[1]} are at {at:#x}")
    value = int(digits, 16) ^ (old ^ new) << shift
    return image.source.replace(f"0x{digits}\n", f"0x{value:x}\n")


def build(names):
    """Whether the modules build. The unchanged ones are then not what lean-beam saved."""
    command = [sys.executable, "-B", "tools/lean_build.py", *names]
    done = machine.execute(command)
    if done.returncode:
        print(f"the modules do not build:\n{(done.stdout + done.stderr)[-2000:]}")
    return not done.returncode


def failures(source, errors, name):
    """The first error of each declaration up to the theorem. The other errors of a declaration can
    follow from its first one."""
    begin = machine.re.compile(rf"(?:@\[.*\] *)?(?:{machine.COMMANDS})\b")
    goal = machine.re.compile(
        rf"(?:@\[.*\] *)?theorem {machine.re.escape(name.rpartition('.')[2])}\b"
    )
    lines = source.splitlines()
    last = max((i for i, line in enumerate(lines) if goal.match(line)), default=0)
    first = {}
    for e in errors:
        at = e["pos"]["line"] - 1
        while at and not begin.match(lines[at]):
            at -= 1
        first.setdefault(at, e)
    return [first[at] for at in sorted(first) if at <= last]


def run(arch, image, function, change, timeout):
    """Whether the theorem fails, and what was seen."""
    isa = machine.ISA[arch][0]
    module, name = (f"AsIf.{isa}.Lines.{function}{x}" for x in ("", ".right"))
    again, rest = machine.between(image.module, module)
    if again != [image.module, f"AsIf.{isa}.Lines.Image", module]:
        raise machine.Unknown(f"other modules than expected: {' '.join(again)}")
    at, size = (change[0], len(change[1]) // 2) if change else (image.offset["text"], 1)
    look = f"AsIf.{isa}.Lines.text.piece {at} {size}"
    want = change[2] if change else f"{image.byte('text', at):02x}"
    with tempfile.TemporaryDirectory() as work:
        build = machine.Build(work, rest, timeout)
        for m in again:
            source = machine.read(m)
            if m == image.module and change:
                source = patch(image, change)
            if m == module:
                source += machine.LOOK.replace("BYTE", look).replace("NAME", name)
            errors, said = build.lean(m, source)
            if errors and (m != module or machine.MISSING.search(errors[0]["data"])):
                raise machine.Unknown(f"{m}: {machine.brief(errors[0]['data'])}")
    lines = "\n".join(said).splitlines()
    seen = [int(s.split()[1]) for s in lines if s.startswith("byte ")]
    if seen != [int.from_bytes(bytes.fromhex(want), "little")]:
        raise machine.Unknown(f"the module read {seen} at {at:#x} and not {want}")
    if not any(s.startswith("looked at ") for s in lines):
        raise machine.Unknown(f"nothing is known about {name}")
    if not errors:
        lost = [s for s in lines if s.startswith("lost ")]
        axioms = [s for s in said if s.startswith(f"'{name}' depends on axioms: ")]
        used = (
            axioms[0].partition("[")[2].strip("]\n").replace(",", " ").split()
            if axioms
            else []
        )
        if lost or not set(used) <= machine.AXIOMS:
            raise machine.Unknown(f"no error, but {lost} and the axioms {used}")
        return False, "proved"
    own = failures(source, errors, name)
    for e in own:
        if machine.GIVEN_UP.search(e["data"]):
            raise machine.Limit(machine.place(module, source, e))
    if not own or not any(s.startswith("lost ") for s in lines):
        raise machine.Unknown(f"an error, but {name} is there")
    return True, machine.place(module, source, own[0])


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("functions", nargs="*", help="default: all")
    parser.add_argument("--arch", choices=CHANGES, help="default: both")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument(
        "--timeout", type=float, default=600, help="seconds for one module"
    )
    parser.add_argument("--list", action="store_true", help="only print the changes")
    args = parser.parse_args()
    todo = []
    for arch in [args.arch] if args.arch else CHANGES:
        isa = machine.ISA[arch][0]
        unknown = set(args.functions) - set(CHANGES[arch])
        if unknown:
            parser.error(f"no changes for {' '.join(sorted(unknown))}")
        for function in args.functions or CHANGES[arch]:
            todo += [(arch, isa, function, c) for c in (None, *CHANGES[arch][function])]
    if args.list:
        for arch, _, function, change in todo:
            if change:
                print(f"{arch} {function} {change[0]:#x}: {change[3]}")
        return 0
    if not build(list(dict.fromkeys(f"AsIf.{isa}.Lines.{f}" for _, isa, f, _ in todo))):
        return 2
    images = {}
    for arch, isa, _, _ in todo:
        if arch not in images:
            images[arch] = LoopImage(arch, isa)

    def attempt(case):
        arch, _, function, change = case
        try:
            failed, seen = run(arch, images[arch], function, change, args.timeout)
            word = "found" if failed else "passes"
            if failed != bool(change):
                word = "WRONG"
        except machine.Unknown as e:
            word, seen = "LIMIT" if isinstance(e, machine.Limit) else "UNKNOWN", str(e)
        what = f"{change[0]:#x}, {change[3]}" if change else "no change"
        return word, f"{arch} {function}: {word}: {what}: {seen}"

    count = Counter()
    with ThreadPoolExecutor(args.jobs) as pool:
        for word, line in pool.map(attempt, todo):
            print(line, flush=True)
            count[word] += 1
    unknown = count["UNKNOWN"] + count["LIMIT"]
    print(
        f"{count['found']} changes found, {count['passes']} controls pass, {count['WRONG']} do not "
        f"end as they must, {unknown} are unknown, {count['LIMIT']} of them at a limit of Lean"
    )
    return 1 if count["WRONG"] else 2 if unknown else 0


class LoopImage(machine.Image):
    """The Lean file of an image of loops."""

    def __init__(self, arch, isa):
        self.module = f"AsIf.{isa}.ImageLoop"
        self.source = machine.read(self.module)
        self.offset, self.size = {}, {}
        for name, value in machine.re.findall(
            r"^def (\w+) : Nat := (0x[0-9a-f]+)$", self.source, machine.re.MULTILINE
        ):
            if name.endswith("Offset"):
                self.offset[name[:-6]] = int(value, 16)
            elif name.endswith("Size"):
                self.size[name[:-4]] = int(value, 16)


if __name__ == "__main__":
    sys.exit(main())
