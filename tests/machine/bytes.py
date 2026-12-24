"""Change one byte of a frozen image and require the theorem about a function to fail.

Run from the repository root in the pinned shell. It builds the modules of the functions first:

    python3 -B tests/machine/bytes.py [--arch x86|arm64] [--jobs N] [--timeout S]
                                      [--every | --sample N [--seed S]]
                                      [--text OFFSET] [--rodata OFFSET] [--mask BITS]
                                      [FUNCTION ...]

The bytes are those of AsIf/X86/Image64.lean and AsIf/AArch64/Image64.lean. Each case changes one
byte, but the first one changes nothing. The new byte has the lowest bit inverted.

    same      the theorem must pass
    code      a byte of an instruction of the function: the theorem must fail
    slot      a byte of the instruction that loads the address of calloc, free or abort, so that it
              loads from somewhere else: it must fail
    table     the first byte of a table that the function takes the address of: it must fail
    constant  the first byte of a constant that the function loads: it must fail
    other     a byte of the code of a function that the proofs do not name: it must pass
    unread    a byte of a table that the proofs do not name: it must pass

`code` looks at the bytes where the change gives another instruction of the same length. It takes
the middle one, and up to seven other ones as long as the result is unknown. A function without a
slot, a table or a constant does not have that case, and the output says so.

With --every the cases in the middle are all bytes of the function and all bytes of the constants
and tables that it reads. With --sample they are N of these bytes, each with a random new value. A
function that is called has its own theorem and its own bytes, so name it too.

A changed function can be the same function. If the theorem still passes, the case is `equal` only
if LLVM prints the same instructions for the old and the new bytes, or if the change is in EQUAL
below with the reason that a person has found. Every other one is WRONG.

All modules between the image and the theorem are compiled again in a private directory, with links
to the other built modules. The checkout is not changed. The module with the theorem also prints the
changed byte and what the kernel has of the theorem. So a change counts as found only if that module
read the new byte, and if the theorem or a part of its proof is missing or is `sorryAx` or an axiom.
If a declaration of an earlier module fails, that module is compiled without it. A limit of time,
depth or memory is LIMIT, and a missing file or another failure of the test is UNKNOWN. Both are
unknown and not a defect found. `#print axioms` is not enough here: it says that a theorem has no
axioms if Lean gave up its proof as a whole and the kernel never got it.

A failure shows that the proof needs the byte. It does not show that the changed code is wrong.

The status is 0 if all cases end as they must, 1 if one does not, and else 2 if one is unknown.
"""

import argparse
import json
import os
import random
import re
import subprocess
import sys
import tempfile
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import NamedTuple

ROOT = Path(__file__).resolve().parents[2]
BUILT = ROOT / ".lake/build/lib/lean"
ISA = {"x86": ("X86", "X64"), "arm64": ("AArch64", "A64")}
FIRST = ["asif_m64_normalize", "asif_m64_cbrt_search", "asif_m64_cbrt_guess"]
# Theorems that do not have the form `X64.Fn E Ab (.. Calls64.NAME)`, or that with `Fn₀` or `HFn`.
OTHERS = {"asif_m64_cbrt_search": ("CbrtSearch", "CbrtSearch.implements")}
# Changes of an instruction that leave all that a caller can use as it is, with the reason. A key
# has the offset, the old and the new byte, so that an entry ends with the image that it is about.
EQUAL = {
    "x86": {
        (0x1040, 0x50, 0x51): "push rcx for push rax, which only aligns the stack",
        (0x1047, 0x58, 0x59): "pop rcx for pop rax: free has no result, and a call "
        "keeps neither of them",
    },
    "arm64": {
        (0x1FED, 0x02, 0x03): "bit 51 of x8, which the next bfxil overwrites",
        (0x4D4B, 0xAA, 0xAB): "adds for mov x8, x0, and the flags are not read",
        (0x4D4F, 0xAA, 0xAB): "adds for mov x0, xzr, and the flags are not read",
    },
}
LLVM = {
    "x86": ["--triple=x86_64-linux", "--mcpu=x86-64-v4"],
    "arm64": ["--triple=arm64-apple-macos", "--mcpu=apple-m1"],
}
COMMANDS = "theorem|def|abbrev|instance|example|lift_program|machine_literal"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
GIVEN_UP = re.compile(
    r"maximum number of heartbeats|maximum recursion depth|deep recursion|timeout|timed out|"
    r"out of memory|memory limit|stack overflow|interrupted",
    re.IGNORECASE,
)
MISSING = re.compile(
    r"object file|unknown module|no such file|failed to read|bad import", re.IGNORECASE
)


class Unknown(Exception):
    """Nothing is known about the case."""


class Limit(Unknown):
    """Lean gave up."""


class Case(NamedTuple):
    name: str
    chunk: str = ""  # text or rodata, or nothing for no change
    offset: int = 0
    fails: bool = False  # whether the theorem must fail
    note: str = ""
    mask: int = 1  # the bits to invert
    more: tuple = ()  # the cases to try as long as the result is unknown


class Image:
    """The Lean file of an image."""

    def __init__(self, arch):
        self.module = f"AsIf.{ISA[arch][0]}.Image64"
        self.source = read(self.module)
        self.offset, self.size, self.functions, self.tables = {}, {}, {}, {}
        self.slots = {}  # the names at the addresses that the loader fills in
        for name, field, value in re.findall(
            r"^def (?:(\w+)\.)?(\w+) : Nat := (0x[0-9a-f]+)$", self.source, re.MULTILINE
        ):
            if name and field == "size":
                self.functions[name] = (self.tables.pop(name), int(value, 16))
            elif name and field == "offset":
                self.tables[name] = int(value, 16)
            elif not name and field.endswith("Slot"):
                self.slots[int(value, 16)] = field[:-4]
            elif not name and field.endswith("Offset"):
                self.offset[field[:-6]] = int(value, 16)
            elif not name and field.endswith("Size"):
                self.size[field[:-4]] = int(value, 16)

    def has(self, chunk, offset):
        return 0 <= offset - self.offset[chunk] < self.size[chunk]

    def table(self, offset):
        """The number of bytes of the table at an offset: that of its list in Lean."""
        for name, at in self.tables.items():
            for file in sorted((ROOT / "AsIf/Math64/Source").glob("*.lean")):
                start = rf"^def {name} : List W64 := \[([^\]]*)\]"
                found = re.search(start, file.read_text(), re.MULTILINE)
                if at == offset and found:
                    return 8 * found[1].count("#64")
        raise Unknown(f"the size of the table at {offset:#x}")

    def code(self, function, case=None):
        """The bytes of a function, with a change."""
        start, size = self.functions[function]
        code = [self.byte("text", start + k) for k in range(size)]
        if case:
            code[case.offset - start] ^= case.mask
        return code

    def digits(self, chunk):
        found = re.findall(
            rf"^def {chunk} : Nat :=\s+0x([0-9a-f]+)$", self.source, re.MULTILINE
        )
        if len(found) != 1:
            raise Unknown(f"{len(found)} definitions of {chunk} in {self.module}")
        return found[0]

    def byte(self, chunk, offset):
        shift = 8 * (offset - self.offset[chunk])
        return int(self.digits(chunk), 16) >> shift & 255

    def change(self, chunk, offset, mask):
        """The source with one byte changed, and the old and the new byte."""
        if not self.has(chunk, offset):
            raise Unknown(f"{offset:#x} is not in {chunk}")
        old = self.digits(chunk)
        new = int(old, 16) ^ (mask << 8 * (offset - self.offset[chunk]))
        source = self.source.replace(f"0x{old}\n", f"0x{new:x}\n")
        if source == self.source:
            raise Unknown("the image did not change")
        byte = self.byte(chunk, offset)
        return source, byte, byte ^ mask


def path(module):
    return ROOT / (module.replace(".", "/") + ".lean")


def read(module):
    try:
        return path(module).read_text()
    except FileNotFoundError:
        raise Unknown(f"{path(module).relative_to(ROOT)} is missing") from None


def execute(command, **options):
    """The finished process, with its output."""
    try:
        return subprocess.run(
            command, cwd=ROOT, capture_output=True, text=True, check=False, **options
        )
    except FileNotFoundError:
        raise Unknown(f"{command[0]} is not there") from None


def imports(module):
    pattern = r"^(?:public )?import (?:all )?(AsIf\.\S+)"
    return re.findall(pattern, read(module), re.MULTILINE)


def order(module):
    """The module and all that it imports, with the imports first."""
    done = []

    def visit(m):
        if m not in done:
            for x in imports(m):
                visit(x)
            done.append(m)

    visit(module)
    return done


def between(image, module):
    """The modules that depend on the image, in the order of the imports, and the other ones."""
    new, old = [], []
    for m in order(module):
        (new if m == image or set(imports(m)) & set(new) else old).append(m)
    return new, old


def theorem(arch, function):
    """The module and the name of the theorem about a function."""
    isa, short = ISA[arch]
    space = f"AsIf.{isa}.Machine64"
    if function in OTHERS:
        module, name = OTHERS[function]
        return f"AsIf.{isa}.Math64.{module}", f"{space}.{name}"
    found = []
    for file in sorted((ROOT / f"AsIf/{isa}/Math64").glob("*.lean")):
        for name, says in re.findall(
            r"^theorem (\S+)(.*?):=\s", file.read_text(), re.MULTILINE | re.DOTALL
        ):
            about = re.findall(
                rf"{short}\.H?Fn₀? E Ab \([^()]*\bCalls64\.(\w+)\)", says
            )
            if about and about[-1] == function:
                found.append((f"AsIf.{isa}.Math64.{file.stem}", f"{space}.{name}"))
    if len(found) != 1:
        raise Unknown(f"{len(found)} theorems about {function} for {arch}")
    return found[0]


class Build:
    """A private directory with links to the built modules `old`."""

    def __init__(self, name, old, timeout):
        self.work, self.timeout = Path(name).resolve(), timeout
        for m in old:
            files = list(
                (BUILT / m.replace(".", "/")).parent.glob(m.split(".")[-1] + ".olean*")
            )
            if not files:
                raise Unknown(f"{m} is not built")
            for x in files:
                to = self.work / "lib" / x.relative_to(BUILT)
                to.parent.mkdir(parents=True, exist_ok=True)
                to.symlink_to(x)

    def lean(self, module, source):
        """The status and the messages of one module."""
        file = self.work / "src" / (module.replace(".", "/") + ".lean")
        olean = self.work / "lib" / (module.replace(".", "/") + ".olean")
        for x in (file, olean):
            x.parent.mkdir(parents=True, exist_ok=True)
        file.write_text(source)
        root = f"--root={self.work / 'src'}"
        try:
            r = execute(
                ["lean", "--json", root, "-DwarningAsError=true", "-o", olean, file],
                env=dict(os.environ, LEAN_PATH=str(self.work / "lib")),
                timeout=self.timeout,
            )
        except subprocess.TimeoutExpired:
            raise Unknown(f"{module} took more than {self.timeout} s") from None
        try:
            messages = [
                json.loads(line) for line in r.stdout.splitlines() if line.strip()
            ]
        except ValueError:
            messages = None
        if r.returncode not in (0, 1) or messages is None or r.stderr.strip():
            raise Unknown(
                f"lean on {module}: status {r.returncode}, {(r.stderr + r.stdout)[:200]}"
            )
        errors = [m for m in messages if m["severity"] == "error"]
        if bool(errors) != bool(r.returncode):
            raise Unknown(
                f"lean on {module}: status {r.returncode} with {len(errors)} errors"
            )
        return errors, [m["data"] for m in messages if m["severity"] == "information"]


def declaration(source, line):
    """The command at a line."""
    above = "\n".join(source.splitlines()[:line])
    above = re.findall(rf"^(?:@\[.*?\]\s*)?((?:{COMMANDS})\b.*)", above, re.MULTILINE)
    return " ".join(above[-1].split()[:2]) if above else "the start of the file"


# `lost` is printed for each constant behind the theorem that the kernel does not have or that is
# `sorryAx`. Imported constants are complete, since their modules had no error.
LOOK = """
#eval IO.println s!"byte {BYTE}"
open Lean in
#eval show MetaM Unit from do
  let env := (← getEnv)
  let mut todo := [`NAME]
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let c := todo.head!
    todo := todo.tail!
    if seen.contains c then continue
    seen := seen.insert c
    if c == ``sorryAx then IO.println "lost sorryAx"
    if (env.getModuleIdxFor? c).isSome then continue
    match env.checked.get.find? c with
    | none => IO.println s!"lost {c}"
    | some i =>
      let value := match i with
        | .thmInfo t => t.value.getUsedConstants
        | .defnInfo t => t.value.getUsedConstants
        | .opaqueInfo t => t.value.getUsedConstants
        | _ => #[]
      todo := i.type.getUsedConstants.toList ++ value.toList ++ todo
  IO.println s!"looked at {seen.size}"
#print axioms NAME
"""


def run(arch, image, module, name, case, timeout):
    """Whether the theorem fails, and what was seen."""
    old = new = None
    changed = image.source
    if case.chunk:
        changed, old, new = image.change(case.chunk, case.offset, case.mask)
    again, rest = between(image.module, module)
    if image.module not in again:
        raise Unknown(f"{module} does not import {image.module}")
    chunk = case.chunk or "text"
    offset = case.offset if case.chunk else image.offset["text"]
    before, given_up = [], False
    look = f"AsIf.Machine.{ISA[arch][1]}.{chunk}.piece {offset} 1"
    with tempfile.TemporaryDirectory() as work:
        build = Build(work, rest, timeout)
        for m in again:
            source = changed if m == image.module else read(m)
            if m == module:
                source += LOOK.replace("BYTE", look).replace("NAME", name)
            errors, said = build.lean(m, source)
            if errors and MISSING.search(errors[0]["data"]):
                raise Unknown(f"{m}: {brief(errors[0]['data'])}")
            if errors and m != module:
                # Go on without the declarations that fail. What needs them is lost.
                given_up |= any(GIVEN_UP.search(e["data"]) for e in errors)
                before += [place(m, source, e) for e in errors]
                errors, said = build.lean(m, without(source, errors))
                if errors:
                    raise Unknown(f"{m}, once more: {brief(errors[0]['data'])}")
    if given_up or errors and GIVEN_UP.search(errors[0]["data"]):
        raise Limit((before + [place(module, source, e) for e in errors])[0])
    # Only the module of the theorem is left.
    byte = [int(s.split()[1]) for s in said if s.startswith("byte ")]
    if len(byte) != 1 or (case.chunk and byte[0] != new):
        raise Unknown(f"the module read {byte} at {offset:#x} and not {new}")
    lines = "\n".join(said).splitlines()
    if not any(s.startswith("looked at ") for s in lines):
        raise Unknown(f"nothing is known about {name}")
    lost = [s for s in lines if s.startswith("lost ")]
    axioms = [s for s in said if s.startswith(f"'{name}' depends on axioms: ")]
    used = set(re.findall(r"[\w.]+", axioms[0].partition(": ")[2])) if axioms else set()
    holds = not lost and used <= AXIOMS
    what = f"{case.chunk} {case.offset:#x} {old:02x}->{new:02x}: " if case.chunk else ""
    if not errors and not holds and not before:
        raise Unknown(f"no error, but {lost} and the axioms {sorted(used)}")
    seen = [place(module, source, e) for e in errors[:1]] or before[:1]
    if holds:
        elsewhere = f", with an error elsewhere: {seen[0]}" if seen else ""
        return False, f"{what}proved{elsewhere}"
    return True, f"{what}{seen[0]}"


def place(module, source, error):
    line = error["pos"]["line"]
    file = path(module).relative_to(ROOT)
    return f"{file}:{line}, {declaration(source, line)}: {brief(error['data'])}"


def without(source, errors):
    """The source, where the errors of the declarations that have one do not count."""
    lines = source.splitlines()
    starts = set()
    for error in errors:
        at = error["pos"]["line"] - 1
        while at and not re.match(rf"(?:@\[.*\] *)?(?:{COMMANDS})\b", lines[at]):
            at -= 1
        if at and lines[at - 1].endswith("-/"):
            at -= 1
            while not lines[at].startswith("/--"):
                at -= 1
        starts.add(at)
    for at in sorted(starts, reverse=True):
        lines.insert(at, "#guard_msgs (drop error) in")
    return "\n".join(lines) + "\n"


def brief(text):
    return " ".join(text.split())[:160]


def explain(arch, image, function, case):
    """Why the function is the same after a change, or nothing."""
    old = image.byte(case.chunk, case.offset)
    known = EQUAL[arch].get((case.offset, old, old ^ case.mask))
    if known or case.chunk != "text":
        return known
    listings = []
    for code in (image.code(function), image.code(function, case)):
        text = " ".join(f"{x:#04x}" for x in code)
        r = execute(["llvm-mc", "--disassemble", *LLVM[arch]], input=text)
        if r.returncode:
            return None
        listings.append((r.stdout, "warning" in r.stderr))
    if listings[0] != listings[1] or listings[0][1]:
        return None
    return "LLVM prints the same instructions"


PROBE = """import AsIf.Machine.Config
open AsIf.Machine AsIf.Machine.Sym
def config : Cfg := {short}.cfg [] ({short}.call {start} [] [])
def flat (s : String) : String :=
  " ".intercalate ((s.splitToList Char.isWhitespace).filter (· ≠ ""))
def show' : Option Insn → String
  | none => "none"
  | some i => s!"{{i.size}}|{{flat (reprStr i.flow)}}|{{flat (reprStr i.body)}}|" ++
    "; ".intercalate (i.body.map Diag.showMicro)
def changed (off : Nat) : Cfg :=
  {{ config with code := {{ config.code with
    data := config.code.data ^^^ (1 <<< (8 * (off - config.code.off))) }} }}
#eval show IO Unit from do
  for k in List.range {size} do
    let off := {start} + k
    match config.insn off with
    | none => pure ()
    | some i =>
      IO.println s!"{{off}}|{{off}}|{{show' (some i)}}"
      for j in List.range i.size do
        IO.println s!"{{off}}|{{off + j}}|~{{show' ((changed (off + j)).insn off)}}"
"""


def probe(arch, image, function, timeout):
    """What the decoder of the proofs says about the code of a function: for each instruction that a
    path can reach its text, and for each of its bytes the text after the change."""
    start, size = image.functions[function]
    again, rest = between(image.module, "AsIf.Machine.Config")
    source = PROBE.format(short=ISA[arch][1], start=start, size=size)
    with tempfile.TemporaryDirectory() as work:
        build = Build(work, rest + again, timeout)
        errors, said = build.lean("Probe", source)
    if errors:
        raise Unknown(f"the list of instructions: {brief(errors[0]['data'])}")
    insn, after = {}, {}
    for line in "\n".join(said).splitlines():
        at, byte, *fields = line.split("|", 5)
        if fields[0].startswith("~"):
            after[int(at), int(byte)] = [fields[0][1:], *fields[1:]]
        else:
            insn[int(at)] = fields
    reached, todo = set(), [start]
    while todo:
        at = todo.pop()
        if at in reached or at not in insn:
            continue
        reached.add(at)
        length, flow, body, _ = insn[at]
        behind = at + int(length)
        jump = re.search(r"Flow\.jump (\d+)", flow)
        # A call keeps the address behind it.
        if (
            "Flow.next" in flow
            or "Flow.branch" in flow
            or f"Exp.image {behind})" in body
        ):
            todo.append(behind)
        if jump:
            todo.append(int(jump[1]))
        if "Flow.branch" in flow:
            todo.append(int(re.findall(r"\d+", flow)[-1]))
        if "Flow.goto" in flow:
            todo += [int(x) for x in re.findall(r"Exp\.image (\d+)", flow)]
    # The instructions that begin inside of another one are not on a path.
    after = {byte: (at, new) for (at, byte), new in after.items() if at in reached}
    return {k: insn[k] for k in reached}, after


def cases(arch, image, function, module, args):
    """The cases of a function, and notes about those that it does not have."""
    out, notes = [Case("same")], []
    if args.text is not None or args.rodata is not None:
        for chunk, at in (("text", args.text), ("rodata", args.rodata)):
            if at is not None:
                out.append(Case(f"given {chunk}", chunk, at, True, mask=args.mask))
        return out, notes
    insn, after = probe(arch, image, function, args.timeout)
    # What the function reads: the constants with their sizes, and where a table begins.
    loads, places, slots = {}, set(), {}
    pattern = r"Micro\.load \d+ (\d+) \(\S*Exp\.image (\d+)\)"
    for _, _, body, _ in insn.values():
        here = {int(at): int(n) for n, at in re.findall(pattern, body)}
        for at, n in here.items():
            loads[at] = max(n, loads.get(at, 0))
        places |= {int(x) for x in re.findall(r"Exp\.image (\d+)", body)} - set(here)
    loads = {k: n for k, n in sorted(loads.items()) if image.has("rodata", k)}
    places = {k: image.table(k) for k in sorted(places) if image.has("rodata", k)}
    for byte, (at, new) in sorted(after.items()):
        if new[0] != insn[at][0]:  # another length, or no instruction
            continue
        old, there = (re.findall(pattern, x[2]) for x in (insn[at], new))
        for (_, a), (_, b) in zip(old, there, strict=False):
            if int(a) in image.slots and a != b:
                slots.setdefault(image.slots[int(a)], byte)
    for name, found in (("slot", slots), ("table", places), ("constant", loads)):
        if not found:
            notes.append(f"no {name} in its instructions, so no such case")
    if args.every or args.sample:
        start, size = image.functions[function]
        whole = [Case("code", "text", start + k, True) for k in range(size)]
        for name, found in (("table", places), ("constant", loads)):
            whole += [
                Case(name, "rodata", at + k, True)
                for at, n in found.items()
                for k in range(n)
            ]
        if args.sample:
            draw = random.Random(f"{args.seed} {arch} {function}")
            count = min(args.sample, 255 * len(whole))
            picked = sorted(draw.sample(range(255 * len(whole)), count))
            out += [whole[k // 255]._replace(mask=k % 255 + 1) for k in picked]
            notes.append(f"{count} of {255 * len(whole)} changes, seed {args.seed}")
        else:
            out += whole
            notes.append(f"all {len(whole)} bytes, one change each")
    else:
        good = []
        for byte, (at, new) in sorted(after.items()):
            old = insn[at]
            value = image.byte("text", byte)
            known = (byte, value, value ^ 1) in EQUAL[arch]
            if new[0] == old[0] and new[1:3] != old[1:3] and not known:
                says = [(x[3] or x[1])[:70] for x in (old, new)]
                note = f"{says[0]}  ->  {says[1]}"
                good.append(Case("code", "text", byte, True, note))
        if good:
            tries = (len(good) * k // 8 for k in (4, 2, 6, 1, 3, 5, 7, 0))
            first, *more = dict.fromkeys(good[k] for k in tries)
            out.append(first._replace(more=tuple(more)))
        else:
            notes.append("no change gives another instruction of the same length")
        for name, byte in slots.items():
            out.append(Case("slot", "text", byte, True, f"that of {name}"))
        for name, found in (("table", places), ("constant", loads)):
            out += [Case(name, "rodata", at, True) for at in list(found)[:1]]
    # The modules with the proofs. The lists of all functions do not count.
    lists = {image.module, image.module.replace("Image64", "Calls64")}
    proofs = [m for m in between(image.module, module)[0] if m not in lists]
    text = "\n".join(read(m) for m in proofs)
    named = set(re.findall(r"\w+", text))
    start = image.functions[function][0]
    free = [f for f in image.functions if f not in named and f != function]
    if free:
        f = min(free, key=lambda f: abs(image.functions[f][0] - start))
        at, size = image.functions[f]
        out.append(Case("other", "text", at + size // 2, False, f"in {f}"))
    else:
        notes.append("no function that the proofs do not name")
    free = [
        t
        for t in image.tables
        if t not in named
        and image.has("rodata", image.tables[t])
        and image.tables[t] not in {*loads, *places}
    ]
    if free:
        out.append(
            Case("unread", "rodata", image.tables[free[0]], False, f"in {free[0]}")
        )
    else:
        notes.append("no table that the proofs do not name")
    return out, notes


def test(arch, function, args):
    """Run the cases of a function. The result has the words that were printed for them."""
    print(f"{arch} {function}", flush=True)
    try:
        image = Image(arch)
        if function not in image.functions:
            raise Unknown(f"no function {function} in {image.module}")
        module, name = theorem(arch, function)
        # This drops what lean-beam saved, so the unchanged modules are what Lake builds.
        if execute([sys.executable, "-B", "tools/lean_build.py", module]).returncode:
            raise Unknown(f"{module} does not build")
        chosen, notes = cases(arch, image, function, module, args)
    except Unknown as e:
        print(f"  UNKNOWN: {e}", flush=True)
        return ["UNKNOWN"]
    print(f"  theorem {name}", flush=True)
    for note in notes:
        print(f"  {note}", flush=True)

    def attempt(case):
        tries = []
        for c in (case, *case.more):
            try:
                failed, seen = run(arch, image, module, name, c, args.timeout)
                why = None
                if c.fails and not failed:
                    why = explain(arch, image, function, c)
                word = "found" if failed else "equal" if why else "passes"
                if failed != c.fails and not why:
                    word = "WRONG"
                seen += f" ({why or c.note})" if why or c.note else ""
            except Unknown as e:
                failed, seen = None, f"{c.chunk} {c.offset:#x} ^{c.mask:02x}: {e}"
                word = "LIMIT" if isinstance(e, Limit) else "UNKNOWN"
            tries.append((c, word, seen))
            if failed is not None:
                break
        return tries

    words = []
    with ThreadPoolExecutor(args.jobs) as pool:
        for tries in pool.map(attempt, chosen):
            for case, word, seen in tries:
                print(f"  {case.name}: {word}: {seen}", flush=True)
            words.append(word)
    return words


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("functions", nargs="*", help=f"default: {' '.join(FIRST)}")
    parser.add_argument("--arch", choices=ISA, help="default: both")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument(
        "--timeout", type=float, default=600, help="seconds for one module"
    )
    parser.add_argument("--every", action="store_true", help="each byte, one change")
    parser.add_argument("--sample", type=int, help="this number of random changes")
    parser.add_argument("--seed", type=int, default=1, help="for --sample")
    parser.add_argument("--text", type=lambda s: int(s, 0), help="only this code byte")
    parser.add_argument(
        "--rodata", type=lambda s: int(s, 0), help="only this byte of the constants"
    )
    parser.add_argument(
        "--mask", type=lambda s: int(s, 0), default=1, help="the bits to invert there"
    )
    args = parser.parse_args()
    words = []
    for arch in [args.arch] if args.arch else ISA:
        for function in args.functions or FIRST:
            words += test(arch, function, args)
    count = Counter(words)
    bad, unknown = count["WRONG"], count["UNKNOWN"] + count["LIMIT"]
    print(
        f"{len(words) - bad - unknown} cases end as they must: {count['found']} found, "
        f"{count['equal']} equal, {count['passes']} pass; {bad} do not; {unknown} are unknown, "
        f"{count['LIMIT']} of them at a limit of Lean"
    )
    return 1 if bad else 2 if unknown else 0


if __name__ == "__main__":
    sys.exit(main())
