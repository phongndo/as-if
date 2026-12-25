"""Change one instruction of a loop image and require the theorem about its function to fail.

Run from the repository root in the pinned shell. It builds the modules of the theorems first:

    python3 -B tests/machine/lines.py [--arch x86|arm64] [--jobs N] [--timeout S] [--list]
                                      [FUNCTION ...]

The bytes are those of AsIf/X86/ImageLoop.lean and AsIf/AArch64/ImageLoop.lean, and the theorem
about a function is AsIf.X86.Lines.FUNCTION.right or AsIf.AArch64.Lines.FUNCTION.right.
UniformGroups is a function of ImageNdimage.lean, and its theorem has Ndimage in place of Lines.
For each function the first case changes nothing, and the theorem must pass. Each other case is one
of CHANGES below: one instruction becomes another one of the same length, and the theorem must
fail.

The modules from the image to the theorem are compiled again in a private directory, with links to
the other built modules, as in bytes.py. For RmsRows these are also the modules of the functions
that it calls, which must pass. A change counts as found only if the module read the new bytes and
the theorem or a part of its proof is missing. If Lean gives up at a limit, the case is LIMIT, and
this is unknown and not a defect found. If the executor of AsIf/Machine/Sym.lean stops in the
changed code and not in the unchanged one, the case is refused: no proof can get past such a place,
so this is not a defect found either.

These are chosen changes and not a sample. A failure shows that the proof needs the instruction. It
does not show that the changed code is wrong.

The status is 0 if all cases end as they must, 1 if one does not, and else 2 if one is unknown or
refused.
"""

import argparse
import sys
import tempfile
from collections import Counter
from concurrent.futures import ThreadPoolExecutor

import bytes as machine

# The image of a function, the module that makes it a program, and the namespace of both theorem and
# program.
IMAGES = {"UniformGroups": ("ImageNdimage", "Lines.Ndimage", "Ndimage")}
LOOP = ("ImageLoop", "Lines.Image", "Lines")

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
            (0x1DE6, "c4817b100cda", "c4817b100cd9", "a load from [r9+8*r11], not r10"),
            (0x1E62, "4883c3f8", "4883c3f0", "add rbx, -8: -16"),
        ],
        "CorrelateGroup": [
            (0x15E0, "4d0f44d9", "4d0f45d9", "cmove: cmovne"),
            (0x1630, "c5fb114e38", "c5fb114e30", "a result goes to [rsi+48], not 56"),
            (0x1749, "c4412b585500", "c4412b585508", "a load from [r13+8], not r13"),
            (0x17E0, "4983ec80", "4983ec90", "the next term is 112 bytes on, not 128"),
            (0x18A6, "c4412b5c5500", "c4412b5c5508", "a load from [r13+8], not r13"),
        ],
        "UniformGroups": [
            (0x1000, "4883fa10", "4883fa11", "cmp rdx, 16: 17"),
            (0x101A, "4c035710", "4c035708", "buffer_lines in place of line_length"),
            (0x1038, "f2490f2ac0", "f2480f2ac1", "the divisor is length, not the size"),
            (0x1083, "0f8fbe020000", "0f8dbe020000", "jg: jge"),
            (0x10C6, "66410f58c9", "66410f5cc9", "addpd: subpd"),
            (0x1212, "66470f114c2690", "66470f114c26a0", "results go 16 bytes behind"),
            (0x1227, "66450f5cca", "66450f58ca", "subpd: addpd"),
            (0x1335, "4983ec80", "4983ec90", "the next row is 112 bytes on, not 128"),
        ],
        "CorrColumns": [
            (0x1EE3, "7e42", "7c42", "jle: jl"),
            (0x1EF9, "c5eb58d4", "c5eb5cd4", "vaddsd: vsubsd"),
            (0x1F02, "c5fb111cc1", "c5fb111cc2", "the distance goes to rdx, not rcx"),
        ],
        "CorrCross": [
            (0x2008, "0f8f46ffffff", "0f8d46ffffff", "jg: jge"),
            (0x1FF5, "4c8d6004", "4c8d6005", "lea r12, [rax+4]: 5"),
            (0x2034, "4983cd03", "4983cd02", "or r13, 3: 2"),
        ],
        "CorrLanes": [
            (0x20E6, "4d01f9", "4d01f1", "add r9, r15: r14"),
            (0x2104, "74dd", "75dd", "je: jne"),
            (
                0x2176,
                "c4a163589cee00020000",
                "c4a163589cee08020000",
                "a load 8 bytes further on",
            ),
        ],
        "SerialSum": [
            (0x1023, "75e7", "74e7", "jne: je"),
            (0x1019, "c5fb58c1", "c5fb5cc1", "vaddsd: vsubsd"),
            (0x100C, "c5fa100c8f", "c5fa100c8e", "a load from [rsi+4*rcx], not rdi"),
        ],
        "Apply": [
            (0x15AC, "75ee", "74ee", "jne: je"),
            (0x159C, "c5fa590c8f", "c5fa590c8e", "a factor from [rsi+4*rcx], not rdi"),
            (
                0x15A1,
                "c5fa110c8e",
                "c5fa110c8f",
                "a result goes to [rdi+4*rcx], not rsi",
            ),
        ],
        "Tree": [
            (0x1040, "488d477c", "488d4778", "lea rax, [rdi+124]: 120"),
            (0x1485, "83f91f", "83f91e", "cmp ecx, 31: 30"),
            (0x1138, "c53b58c0", "c53b5cc0", "vaddsd: vsubsd"),
            (0x1546, "83e0e0", "83e0f0", "and eax, -32: -16"),
        ],
        "RmsRows": [
            (0x2256, "c5f82ec1", "c5f82ec0", "vucomiss of xmm0 with itself, not xmm1"),
            (0x2275, "c5fb5ec1", "c5fb59c1", "vdivsd: vmulsd"),
            (0x228B, "c5fa104c240c", "c5fa104c2408", "epsilon from [rsp+8], not 12"),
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
            (0x3A68, "e18540fc", "e10541fc", "x15 moves by 16, not 8"),
            (0x3AE0, "ad210091", "ad410091", "add x13, x13, #8: #16"),
        ],
        "CorrelateGroup": [
            (0x34C4, "592b7c1e", "593b7c1e", "fadd d25, d26, d28: fsub"),
            (0x33D8, "4f019f9a", "4f119f9a", "csel for eq: ne"),
            (0x34AC, "7b70416d", "7b70426d", "a load from [x3+0x20], not 0x10"),
            (0x3538, "765c406d", "765c416d", "a load from [x3+0x10], not x3"),
            (0x35D4, "7b70416d", "7b70426d", "a load from [x3+0x20], not 0x10"),
        ],
        "UniformGroups": [
            (0x3DE4, "5f4000f1", "5f4400f1", "cmp x2, #16: #17"),
            (0x3DFC, "080840f9", "080440f9", "buffer_lines in place of line_length"),
            (0x3E20, "8000629e", "6000629e", "the divisor is length, not the size"),
            (0x3E64, "6cfcff54", "6afcff54", "b.gt: b.ge"),
            (0x3EA0, "21d4714e", "21d4f14e", "fadd v1.2d: fsub"),
            (0x3F50, "31d6f34e", "31d6734e", "fsub v17.2d: fadd"),
            (0x3F68, "31c83cad", "31483dad", "results go 16 bytes behind"),
            (0x3FE0, "10020291", "10c20191", "the next row is 112 bytes on, not 128"),
        ],
        "CorrColumns": [
            (0x3B60, "bf0400f1", "bf0800f1", "cmp x5, #1: #2"),
            (0x3B84, "4228641e", "4238641e", "fadd d2, d2, d4: fsub"),
            (0x3B94, "818400fc", "810401fc", "x4 moves by 16, not 8"),
        ],
        "CorrCross": [
            (0x3C3C, "ccfbff54", "cafbff54", "b.gt: b.ge"),
            (0x3C30, "0d110091", "0d150091", "add x13, x8, #4: #5"),
            (0x3BF4, "618500fc", "610501fc", "x11 moves by 16, not 8"),
        ],
        "CorrLanes": [
            (0x3D3C, "838040fd", "838440fd", "a load from [x4+0x108], not 0x100"),
            (0x3DC0, "84200091", "84400091", "add x4, x4, #8: #16"),
            (0x3D0C, "ad010f8b", "ad01098b", "add x13, x13, x15: x9"),
        ],
        "SerialSum": [
            (0x2F34, "61ffff54", "60ffff54", "b.ne: b.eq"),
            (0x2F20, "014440bc", "018440bc", "x0 moves by 8, not 4"),
            (0x2F24, "080500f1", "080900f1", "subs x8, x8, #1: #2"),
        ],
        "Apply": [
            (0x33AC, "81ffff54", "80ffff54", "b.ne: b.eq"),
            (0x339C, "014440bc", "018440bc", "x0 moves by 8, not 4"),
            (0x33A8, "214400bc", "218400bc", "x1 moves by 8, not 4"),
        ],
        "Tree": [
            (0x2F60, "08000191", "08100191", "add x8, x0, #64: #68"),
            (0x2FDC, "3f7d0071", "3f790071", "cmp w9, #31: #30"),
            (0x30DC, "0415432d", "0495432d", "two loads from [x8+0x1c], not 0x18"),
            (0x32EC, "29681b12", "296c1c12", "and w9, w1, #0xffffffe0: #0xfffffff0"),
        ],
        "RmsRows": [
            (0x3E4C, "0020211e", "0020201e", "fcmp of s0 with itself, not s1"),
            (0x3E6C, "0018611e", "0008611e", "fdiv: fmul"),
            (0x3E7C, "0141201e", "2141201e", "epsilon from s9, not s8"),
        ],
    },
}


def where(isa, function):
    """The image of a function, the module that makes it a program, and the namespace."""
    return tuple(f"AsIf.{isa}.{x}" for x in IMAGES.get(function, LOOP))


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
    module, name = f"AsIf.{isa}.Lines.{function}", f"{image.space}.{function}.right"
    again, rest = machine.between(image.module, module)
    if again[:2] != [image.module, image.program] or again[-1] != module:
        raise machine.Unknown(f"other modules than expected: {' '.join(again)}")
    at, size = (change[0], len(change[1]) // 2) if change else (image.offset["text"], 1)
    look = f"{image.space}.text.piece {at} {size}"
    want = change[2] if change else f"{image.byte('text', at):02x}"
    stops = []
    with tempfile.TemporaryDirectory() as work:
        build = machine.Build(work, rest, timeout)
        for m in again:
            source = machine.read(m)
            if m == image.module and change:
                source = patch(image, change)
            own = len(source.splitlines())
            programs = machine.PROGRAMS.search(source)
            if programs:
                source += machine.STOPS
            if m == module:
                source += machine.LOOK.replace("BYTE", look).replace("NAME", name)
            errors, said = build.lean(m, source)
            if errors and (m != module or machine.MISSING.search(errors[0]["data"])):
                raise machine.Unknown(f"{m}: {machine.brief(errors[0]['data'])}")
            for e in errors:
                if e["pos"]["line"] > own:
                    raise machine.Unknown(
                        f"a line behind {m}: {machine.brief(e['data'])}"
                    )
            if programs:
                stops += machine.stopped(errors, said)
    if not change:
        image.stops[function] = {*stops}
    if function not in image.stops:
        raise machine.Unknown("the unchanged case has not run")
    stops = [s for s in stops if s not in image.stops[function]]
    lines = "\n".join(said).splitlines()
    seen = [int(s.split()[1]) for s in lines if s.startswith("byte ")]
    if seen != [int.from_bytes(bytes.fromhex(want), "little")]:
        raise machine.Unknown(f"the module read {seen} at {at:#x} and not {want}")
    if not any(s.startswith("looked at ") for s in lines):
        raise machine.Unknown(f"nothing is known about {name}")
    lost = [s for s in lines if s.startswith("lost ")]
    axioms = [s for s in said if s.startswith(f"'{name}' depends on axioms: ")]
    # If the kernel refuses a theorem because a part of its proof is missing, Lean goes on with the
    # theorem as an axiom.
    used = (
        axioms[0].partition("[")[2].strip("]\n").replace(",", " ").split()
        if axioms
        else []
    )
    holds = not lost and set(used) <= machine.AXIOMS
    if not errors:
        if not holds:
            raise machine.Unknown(f"no error, but {lost} and the axioms {used}")
        return False, "proved"
    machine.refuse(stops)
    own = failures(source, errors, name)
    for e in own:
        if machine.GIVEN_UP.search(e["data"]):
            raise machine.Limit(machine.place(module, source, e))
    if not own or holds:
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
    for _, isa, function, _ in todo:
        names = where(isa, function)
        if names not in images:
            images[names] = LoopImage(*names)

    def attempt(case):
        arch, isa, function, change = case
        try:
            failed, seen = run(
                arch, images[where(isa, function)], function, change, args.timeout
            )
            word = "found" if failed else "passes"
            if failed != bool(change):
                word = "WRONG"
        except machine.Unknown as e:
            kinds = {machine.Limit: "LIMIT", machine.Refused: "refused"}
            word, seen = kinds.get(type(e), "UNKNOWN"), str(e)
        what = f"{change[0]:#x}, {change[3]}" if change else "no change"
        return word, f"{arch} {function}: {word}: {what}: {seen}"

    count = Counter()
    # The unchanged cases first: they say where the executor stops without a change.
    first = [case for case in todo if not case[3]]
    with ThreadPoolExecutor(args.jobs) as pool:
        for part in (first, [case for case in todo if case[3]]):
            for word, line in pool.map(attempt, part):
                print(line, flush=True)
                count[word] += 1
    unknown = count["UNKNOWN"] + count["LIMIT"]
    print(
        f"{count['found']} changes found, {count['passes']} controls pass, {count['WRONG']} do not "
        f"end as they must, {count['refused']} are refused, {unknown} are unknown, {count['LIMIT']} "
        f"of them at a limit of Lean"
    )
    return 1 if count["WRONG"] else 2 if unknown or count["refused"] else 0


class LoopImage(machine.Image):
    """The Lean file of an image of loops."""

    def __init__(self, module, program, space):
        self.module, self.program, self.space = module, program, space
        self.source = machine.read(self.module)
        self.offset, self.size = {}, {}
        # For each function the places where the executor stops without a change.
        self.stops = {}
        for name, value in machine.re.findall(
            r"^def (\w+) : Nat := (0x[0-9a-f]+)$", self.source, machine.re.MULTILINE
        ):
            if name.endswith("Offset"):
                self.offset[name[:-6]] = int(value, 16)
            elif name.endswith("Size"):
                self.size[name[:-4]] = int(value, 16)


if __name__ == "__main__":
    sys.exit(main())
