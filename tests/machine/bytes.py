"""Change one byte of a frozen image and require the theorem about a function to fail.

Run from the repository root in the pinned shell. It builds the modules of the functions first:

    python3 -B tests/machine/bytes.py [--arch x86|arm64] [--jobs N] [--timeout S]
                                      [--every [--part K/N] | --sample N [--seed S]]
                                      [--text OFFSET] [--rodata OFFSET] [--mask BITS]
                                      [--theorems] [FUNCTION ...]

The bytes are those of AsIf/X86/Image64.lean and AsIf/AArch64/Image64.lean. Each case changes one
byte, but the first one changes nothing. The new byte has the lowest bit inverted, but not for
`slot`.

    same      the theorem must pass
    code      a byte of an instruction of the function: the theorem must fail
    slot      a byte of the instruction that loads the address of calloc, free or abort, so that it
              loads that of another one of them: it must fail
    table     a byte of a table that the function takes the address of: it must fail
    constant  a byte of a constant that the function loads: it must fail
    other     a byte of the code of a function that the proofs do not name: it must pass
    unread    a byte of a table that the proofs do not name: it must pass
    no rule   the first byte of the code whose change gives no instruction that the decoder of the
              proofs knows: the result must be `refused`

`code` looks at the bytes where the change gives another instruction of the same length, and takes
the middle one. `slot` takes the first change of one byte after which the instruction only loads
from another slot, so that the code calls for example free and not calloc. With any other address
the executor would stop. If no byte can do this for a slot, the output says `not tried`, and its
last line counts it. `table` and `constant` take the first byte. After a reported Lean limit or
an executor refusal, up to seven alternatives are tried. The summary counts these separately.
A timeout, missing file or other test failure ends the case as UNKNOWN. A
function without a slot, a table or a constant does not have that case, and the output says so.

With --every the cases in the middle are all bytes of the function and all bytes of the constants
and tables that it reads, or a part of them with --part. With --sample they are N of these bytes,
each with a random new value. A function that is called has its own theorem and its own bytes, so
name it too.

A changed function can be the same function. If the theorem still passes, the case is `equal` only
if LLVM prints the same instructions for the old and the new bytes, or instructions that SAME below
takes for the same, or if the change is in EQUAL below with the reason that a person has found.
Every other one is WRONG.

Without a FUNCTION it takes those in FIRST below, which --help prints: three functions that
as_if_cbrt_cr calls, one that calls the C library, which is asif_m64_limbs for x86 and asif_m64_free
for arm64, and a sample of the public functions with a slow path. The list has a slot, a table and a
constant for each machine. asif_m64_limbs, as_if_log2_cr and as_if_powf_cr are not in the one for
arm64, since a case of theirs is refused or unknown there. All other functions of the images have to
be named.

A function can have more than one theorem: one with a hypothesis for each function that it calls,
and one without them that uses the first. The test takes the one whose proof has the program, that
is, the result of the executor for the bytes of the function. Lean finds it in the proofs. The other
theorems are printed as `behind it`. For a public function the output names the theorem that real/
uses for the statement about real numbers. The test requires that this is the first one or uses it.
The function is UNKNOWN if this is not so, if no proof has the program, or if two have it.

--theorems changes nothing. It looks for the theorem of each FUNCTION, or of all functions of the
images, and the status is 1 if one is not found.

All modules between the image and the theorem are compiled again in a private directory, with links
to the other built modules. The checkout is not changed. The module with the theorem also prints the
changed byte and what the kernel has of the theorem. So a change counts as found only if that module
read the new byte, and if the theorem or a part of its proof is missing or is `sorryAx` or an axiom.
If a declaration of an earlier module fails, that module is compiled without it. `#print axioms` is
not enough here: it says that a theorem has no axioms if Lean gave up its proof as a whole and the
kernel never got it.

If Lean or the executor gives up at a limit of steps, depth, memory or the size of a number, the
case is LIMIT. For this the first error of each declaration up to the theorem decides. If a file is
missing, a module takes too long or the test fails in another way, the case is UNKNOWN. Both are
unknown and not a defect found. The script knows a limit by its message. So it first compiles a few
made-up proofs that stop at a limit and two of false theorems, and ends with status 2 if it takes
one for the other. A limit that Lean does not report counts as a failure.

The proofs run a program that the executor makes from the bytes. If the decoder has no rule for the
changed instruction, or if the executor cannot go on for another reason, the program has a place
where it stops, and no proof can get past it. Such a case is `refused`. The theorem fails for it
too, but only because the changed code is outside of what the executor knows. So it says less than
`found`, and it is counted apart. A place where the program of the frozen bytes stops too does not
count.

The whole messages of Lean for each case go into a log, with the hashes of all files that the
theorem needs. --log gives its name. Without it the log is a new file in build/machine-bytes, and
the first line of the output names it.

A failure shows that the proof needs the byte. It does not show that the changed code is wrong.

The status is 0 if all cases end as they must, 1 if one does not, and else 2 if one is unknown or
refused.
"""

import argparse
import hashlib
import itertools
import json
import os
import random
import re
import subprocess
import sys
import tempfile
import time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import NamedTuple

ROOT = Path(__file__).resolve().parents[2]
BUILT = ROOT / ".lake/build/lib/lean"
ISA = {"x86": ("X86", "X64"), "arm64": ("AArch64", "A64")}
COMMON = [
    "asif_m64_normalize",
    "asif_m64_cbrt_search",
    "asif_m64_cbrt_guess",
    "as_if_exp_cr",
    "as_if_sinpi_cr",
]
# Three functions for x86 are not in the list for arm64, and they do not pass there. The case
# `constant` of as_if_log2_cr and as_if_powf_cr is unknown: all four tries stop at Lean's limit on
# exponents. The case `slot` of asif_m64_limbs is refused: no change of one byte replaces calloc,
# and with calloc or free in place of abort the program runs on into the next function, where the
# executor stops.
FIRST = {
    "x86": [*COMMON, "asif_m64_limbs", "as_if_log2_cr", "as_if_powf_cr"],
    "arm64": [*COMMON, "asif_m64_free", "as_if_log_cr"],
}
# Changes of an instruction that leave all that a caller can use as it is, with the reason. A key
# has the offset, the old and the new byte, so that an entry ends with the image that it is about.
EQUAL = {
    "x86": {
        (0x1040, 0x50, 0x51): "push rcx for push rax, which only aligns the stack",
        (0x1047, 0x58, 0x59): "pop rcx for pop rax: free has no result, and a call "
        "keeps neither of them",
        # add rcx, r15; add rcx, rax becomes add rax, r15; add rcx, rax. Then rcx goes to xmm0.
        (0x40D6, 0xF9, 0xF8): "the same sum in rcx, and rax is not a result",
        (0x759F, 0x50, 0x51): "push rcx for push rax, which only aligns the stack",
        (0x762C, 0x00, 0x01): "bit 16 of the mask: the next shl by 51 drops that bit",
        (0x762D, 0x00, 0x01): "bit 24 of the mask: the next shl by 51 drops that bit",
        # xor edx, edx becomes xor dl, dl, which keeps the other bits of rdx. The code comes here
        # only if abs(x) is less than 2^53, and then the cmovbe that follows writes all of rdx.
        (0x7898, 0x31, 0x30): "the next cmovbe always writes rdx before it is read",
        # The kind in edi is 0x5e000004 and not 4. The source compares it only with `kind > 3`,
        # `== 0`, `== 2` and `== 3`.
        (0x7EC0, 0x00, 0x5E): "each kind above 3 is tanh for hyper_near",
    },
    "arm64": {
        (0x1FED, 0x02, 0x03): "bit 51 of x8, which the next bfxil overwrites",
        (0x4D4B, 0xAA, 0xAB): "adds for mov x8, x0, and the flags are not read",
        (0x4D4F, 0xAA, 0xAB): "adds for mov x0, xzr, and the flags are not read",
        (0x4DC0, 0x3F, 0x3E): "subs x30 for cmp, and the end loads x30 from the stack",
        # The branch to the end now skips ldp x29, x30, [sp, #32].
        (0x4DCC, 0x2E, 0x2F): "nothing on this path writes x29 or x30",
        (0x4E2C, 0x7F, 0x7E): "subs x30 for cmp, and the end loads x30 from the stack",
        (0x4E30, 0x9F, 0x9E): "sbcs x30 for sbcs xzr, and the end loads x30 again",
        (0x4E58, 0x7F, 0x7E): "subs x30 for cmp, and the end loads x30 from the stack",
        (0x4E5C, 0x1F, 0x1E): "sbcs x30 for sbcs xzr, and the end loads x30 again",
        (0x4E67, 0xAA, 0xAB): "adds for mov x0, x19, and the flags are not read",
        (0x7314, 0x1F, 0x10): "subs x16 for cmp, and nothing reads x16",
        (0x84C3, 0xAA, 0xAB): "adds for mov x19, x5, and the flags are not read",
    },
}
# Instructions with the same result, as LLVM prints them, and the reason. The rules do not apply to
# a line with a brace, since a mask has a bit for each number and the size of a number matters then.
SAME = {
    "x86": (
        r"^(\tv?(?:andn?|x?or|mov[au])p)s(\t[^{\n]*)$",
        r"\1d\2",
        "the ps and pd forms of a copy or a bitwise operation have the same result",
    ),
    "arm64": (
        r"^\torr\t(\w+), (\w+), \2$",
        r"\tmov\t\1, \2",
        "orr of a register with itself is a copy",
    ),
}
LLVM = {
    "x86": ["--triple=x86_64-linux", "--mcpu=x86-64-v4"],
    "arm64": ["--triple=arm64-apple-macos", "--mcpu=apple-m1"],
}
COMMANDS = "theorem|def|abbrev|instance|example|lift_program|lift_loops|machine_literal"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
# The messages of a limit: of Lean and its tactics, and "no fuel left" of the executor. Lean has
# limits without a message too, such as the depth of simp for side conditions.
GIVEN_UP = re.compile(
    r"maximum number of|maximum recursion depth|deep recursion|recursion depth exceeded|timeout|"
    r"timed out|interrupted|out of memory|memory limit|excessive memory|stack overflow|"
    r"exceeds (?:the )?threshold|reaching the thresholds?|exceeds maximum offset|too many comb|"
    r"(?:recursion|round|resource|specialization) limit|no fuel left",
    re.IGNORECASE,
)
# A proof of each theorem up to `wrong` stops at another limit. The other two are false.
LIMITS = """
def up : Nat → Nat
  | 0 => 0
  | n + 1 => up n + 1
theorem up_succ (n : Nat) : up (n + 1) = up n + 1 := rfl
theorem steps : up 50 + 0 = 50 := by simp (maxSteps := 5) only [up_succ, Nat.add_zero]
set_option maxRecDepth 60 in
theorem depth : up 200 = 200 := by decide
set_option maxHeartbeats 1 in
theorem heartbeats : up 90 + up 80 = 170 := by simp [up]
theorem exponent (n : Nat) (h : n = 2 ^ 1000) : n % 2 = 0 := by simp [h]
theorem shift (n : Nat) (h : n = 1 <<< 100000) : n % 2 = 0 := by simp [h]
theorem instances (f : Nat → Nat) (h : ∀ n, f n = f (n + 1)) : f 0 = f 100 := by grind
theorem wrong : up 3 = 4 := by decide
theorem wrong_too : up 3 = 4 := by simp [up]
"""
# With warnings as errors a linter can speak first. That says nothing about the proof.
LINTER = re.compile(r"This linter can be disabled with")
MISSING = re.compile(
    r"object file|unknown module|no such file|failed to read|bad import", re.IGNORECASE
)


class Unknown(Exception):
    """Nothing is known about the case."""


class Limit(Unknown):
    """Lean gave up."""


class Refused(Unknown):
    """The executor stops in the changed code, so the proof says nothing about it."""


class Case(NamedTuple):
    name: str
    chunk: str = ""  # text or rodata, or nothing for no change
    offset: int = 0
    fails: bool = False  # whether the theorem must fail
    note: str = ""
    mask: int = 1  # the bits to invert
    more: tuple = ()  # alternatives after a Lean limit or an executor refusal
    rule: bool = True  # whether the decoder knows the changed instruction


class Image:
    """The Lean file of an image."""

    def __init__(self, arch, bits=64):
        self.module = f"AsIf.{ISA[arch][0]}.Image{bits}"
        self.source = read(self.module)
        self.offset, self.size, self.functions, self.tables = {}, {}, {}, {}
        self.slots = {}  # the names at the addresses that the loader fills in
        self.stops = set()  # where the programs of the unchanged bytes stop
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


def parse_worker_args(parser: argparse.ArgumentParser) -> argparse.Namespace:
    """Share the job's Lean budget across independent proof attempts."""
    parser.add_argument(
        "--jobs",
        type=int,
        default=2,
        help="parallel cases (default 2, capped by LEAN_NUM_THREADS when set)",
    )
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    try:
        budget = int(os.environ.get("LEAN_NUM_THREADS", str(args.jobs)))
    except ValueError:
        budget = 0
    if budget < 1:
        parser.error("LEAN_NUM_THREADS must be a positive integer")
    args.jobs = min(args.jobs, budget)
    return args


def worker_env(lib: Path | None = None) -> dict[str, str]:
    """Each case gets one thread. Preparatory Lake builds keep the parent budget."""
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    if lib is not None:
        env["LEAN_PATH"] = str(lib)
    return env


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


# This prints `about` for each theorem about the code at OFFSET that is in MODULES or that such a
# theorem uses: its name, its module, whether its proof has the program, and those of the other ones
# that it uses. A proof has the program if it uses a theorem without a hypothesis that says what the
# executor returns for a configuration that starts at OFFSET. `lift_program` and `machine_literal`
# make such theorems. Another theorem about code is not opened for that.
FIND = """
open Lean Meta AsIf.Machine
/-- The entry of the code that a theorem is about, or 0 if it is about any code. -/
def entry (c : Name) : MetaM (Option Nat) := do
  let some (.thmInfo t) := (← getEnv).find? c | return none
  let heads := [`Fn, `Fn₀, `HFn, `HFn₀].map (`AsIf.Machine.SHORT ++ ·)
  if c.isInternalDetail || !heads.any t.type.getForallBody.isAppOf then return none
  let (_, _, r) ← forallMetaTelescope t.type
  let some kind := (← whnf (← inferType r.appArg!)).getAppFn.constName? | return some 0
  let id ← whnf <| mkApp (mkConst ``Sym.Call.id) (mkApp (mkConst (kind ++ `call)) r.appArg!)
  return some ((← evalNat id).getD 0)
def used (c : Name) : MetaM (Array Name) := do
  match (← getEnv).find? c with
  | some (.thmInfo t) => return t.type.getUsedConstants ++ t.value.getUsedConstants
  | some (.defnInfo t) => return t.type.getUsedConstants ++ t.value.getUsedConstants
  | _ => return #[]
def parts : Expr → List Expr
  | e@(.app f x) => e :: parts f ++ parts x
  | .mdata _ e => parts e
  | _ => []
def executes (c : Name) : MetaM Bool := do
  let env ← getEnv
  let some (.thmInfo t) := env.find? c | return false
  if t.type.isForall then return false
  let mut said := t.type.getUsedConstants
  if let some (.inductInfo i) := t.type.getAppFn.constName?.bind env.find? then
    for k in i.ctors do
      if let some k := env.find? k then said := said ++ k.type.getUsedConstants
  unless said.any fun x => x == ``Sym.Cfg.prog || x == ``Sym.run do return false
  (parts t.type).anyM fun e => do
    let .app _ x := e | return false
    unless (← whnf (← inferType x)).isConstOf ``Sym.Cfg do return false
    return (← evalNat (← whnf (mkApp (mkConst ``Sym.Cfg.entry) x))) == some OFFSET
/-- What a proof uses. If `own`, theorems about code are in the list, but not what they use. -/
def reach (start : Name) (own : Bool) : MetaM NameSet := do
  let mut seen : NameSet := {}
  let mut todo := (← used start).toList
  repeat
    let c :: rest := todo | break
    todo := rest
    if seen.contains c || !(`AsIf).isPrefixOf (privateToUserName c) then continue
    seen := seen.insert c
    unless own && (← entry c).isSome do todo := (← used c).toList ++ todo
  return seen
#eval show MetaM Unit from do
  let env ← getEnv
  let mut todo := []
  for m in [MODULES] do
    let some i := env.getModuleIdx? m | throwError "{m} is not there"
    for c in env.header.moduleData[i]!.constNames do
      if (← entry c) == some OFFSET then todo := c :: todo
  let mut found : List (Name × Bool) := []
  repeat
    let c :: rest := todo | break
    todo := rest
    if found.any (·.1 == c) then continue
    let own := (← reach c true).toList
    found := (c, ← own.anyM executes) :: found
    todo := (← own.filterM fun d => return (← entry d) == some OFFSET) ++ todo
  for (c, program) in found.reverse do
    let all ← reach c false
    let module := (env.getModuleIdxFor? c).map (env.header.moduleNames[·]!)
    let uses := (found.map (·.1)).filter all.contains
    IO.println s!"about {c} {module.getD .anonymous} {program} {uses}"
"""


def modules(arch, function=None):
    """The modules with a theorem that names a function, or any function."""
    isa, out = ISA[arch][0], []
    for file in sorted((ROOT / f"AsIf/{isa}/Math64").glob("*.lean")):
        said = re.findall(
            r"^theorem (.*?):=\s", file.read_text(), re.MULTILINE | re.DOTALL
        )
        if any(re.search(rf"\b(Calls|Image)64\.{function or ''}", s) for s in said):
            out.append(f"AsIf.{isa}.Math64.{file.stem}")
    return out


def build(names):
    """Build modules, so that the unchanged ones are not what lean-beam saved."""
    if execute([sys.executable, "-B", "tools/lean_build.py", *names]).returncode:
        raise Unknown(f"{' '.join(names)} do not build")


def reals(arch, function):
    """The names that the theorems of real/ about a function use, and their files."""
    isa, out = ISA[arch][0], {}
    for file in sorted((ROOT / "real/AsIfReal/Machine").glob("*.lean")):
        for part in re.split(r"^(?=theorem )", file.read_text(), flags=re.MULTILINE)[
            1:
        ]:
            if re.search(rf"\b{isa}\.Calls64\.{function}\b", part):
                for name in re.findall(rf"\b{isa}\.Machine64\.([\w.]+)", part):
                    out[f"AsIf.{isa}.Machine64.{name}"] = file.relative_to(ROOT)
    return out


def theorem(arch, image, function, timeout, ready=False):
    """The module and the name of the theorem about a function whose proof has the program, and what
    to say about it and the others. With `ready` the modules are built."""
    names = modules(arch, rf"{function}\b")
    if not names:
        raise Unknown(f"no theorem names {function} for {arch}")
    if not ready:
        build(names)
    source = "".join(f"import {m}\n" for m in names) + FIND
    for word, by in (
        ("SHORT", ISA[arch][1]),
        ("MODULES", ", ".join(f"`{m}" for m in names)),
        ("OFFSET", str(image.functions[function][0])),
    ):
        source = source.replace(word, by)
    with tempfile.TemporaryDirectory() as work:
        built = dict.fromkeys(m for x in names for m in order(x))
        errors, said = Build(work, built, timeout).lean("Find", source)
    if errors:
        raise Unknown(f"the theorems about {function}: {brief(errors[0]['data'])}")
    found = re.findall(
        r"^about (\S+) (\S+) (true|false) \[(.*)\]$", "\n".join(said), re.MULTILINE
    )
    own = [(module, name) for name, module, program, _ in found if program == "true"]
    if len(own) != 1:
        names = " ".join(name for _, name in own) or " ".join(x[0] for x in found)
        raise Unknown(f"{len(own)} theorems with the program of {function}: {names}")
    module, name = own[0]
    real, notes = reals(arch, function), []
    last = {x[0] for x in found} & {*real}
    if real and not last:
        raise Unknown(f"real/ has {' '.join(real)}, but not a theorem about {function}")
    for other, _, _, uses in found:
        said = [f"{real[other]} uses this one"] if other in last else []
        if other != name and name not in uses.split(", "):
            if other in last:
                raise Unknown(f"{other}, which {real[other]} uses, does not use {name}")
            said.append(f"it does not use {name}")
        if other != name or said:
            word = "theorem" if other == name else "behind it:"
            notes.append(f"{word} {other}" + (f" ({', '.join(said)})" if said else ""))
    if name not in last:
        notes.insert(0, f"theorem {name}")
    return module, name, notes


class Build:
    """A private directory with links to the built modules `old`. All messages go to `record`."""

    def __init__(self, name, old, timeout, record=None):
        self.work, self.timeout = Path(name).resolve(), timeout
        self.record = [] if record is None else record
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
                ["lean", "--json", root, "-DwarningAsError=true"] + ["-o", olean, file],
                env=worker_env(self.work / "lib"),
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
        for m in messages:
            at = f"{m['pos']['line']}:{m['pos']['column']}"
            self.record.append(f"{module}:{at}: {m['severity']}: {m['data']}")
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


# For each program that the executor gave to a module: `goes`, or `stops` and where. The reason
# comes from a second run of the executor, which has a text for each place. Without a text only the
# places are printed. A program is a constant of type Prog, and P.eq has the term behind it.
STOPS = """
open Lean Meta in
#eval show MetaM Unit from do
  let own := (← getEnv).constants.foldStage2 (fun l n i => l.push (n, i)) #[]
  for (n, i) in own do
    unless i.type.isConstOf ``AsIf.Machine.Sym.Prog do continue
    let some value := i.value? | continue
    let ends ← IO.mkRef (#[] : Array Nat)
    value.forEach fun e => do
      if e.isAppOfArity ``AsIf.Machine.Sym.Prog.fail 1 then
        let off := match e.appArg! with
          | .lit (.natVal k) => k
          | k => k.nat?.getD 0
        ends.modify (·.push off)
    let places := ((← ends.get).toList.eraseDups.map AsIf.Machine.Sym.Diag.hex)
    if places.isEmpty then
      IO.println s!"goes {n}"
      continue
    let mut text := ""
    for (_, j) in own do
      let some (_, l, r) := j.type.eq? | continue
      unless r.isConstOf n && text.isEmpty do continue
      text ← try
        match l.getAppFnArgs with
        | (``AsIf.Machine.Sym.Cfg.prog, #[c, tags, fuel]) =>
          AsIf.Machine.Sym.evalAs String (mkConst ``String)
            (mkApp3 (mkConst ``AsIf.Machine.Sym.Diag.report) c tags fuel)
        | (``AsIf.Machine.Sym.run, #[c, fuel, off, st]) =>
          let again := mkApp4 (mkConst ``AsIf.Machine.Sym.Diag.run) c fuel off st
          let texts ← mkAppM ``List.map #[mkApp (mkConst ``AsIf.Machine.Sym.Diag.reason) c,
            mkApp (mkConst ``AsIf.Machine.Sym.Diag.fails) again]
          AsIf.Machine.Sym.evalAs String (mkConst ``String)
            (← mkAppM ``String.intercalate #[mkStrLit " ", texts])
        | _ => pure ""
      catch _ => pure ""
    let words := (text.splitToList Char.isWhitespace).filter (· ≠ "")
    IO.println s!"stops {n} at {" ".intercalate places} - {" ".intercalate words}"
"""
KEPT = {}  # the hash of each module that is in the log
PROGRAMS = re.compile(r"^(?:lift_program|lift_loops|machine_literal)\b", re.MULTILINE)


def stopped(errors, said):
    """Where the executor stops, for a module that was compiled with STOPS behind its source: the
    lines of STOPS, and the text of a command that adds no program because the executor stops."""
    out = []
    for e in errors:
        found = re.search(r"the executor stops\b(.*)", e["data"], re.DOTALL)
        if found:
            out.append(" ".join(found[1].split()))
    lines = [
        s for s in "\n".join(said).splitlines() if s.startswith(("goes ", "stops "))
    ]
    out += [s for s in lines if s.startswith("stops ")]
    if not lines and not errors:
        raise Unknown("no program of the executor was read")
    return out


def refuse(stops):
    """Raise the exception for these places where the executor stops, if there are any."""
    for text in stops:
        reasons = re.findall(r"0x[0-9a-f]+: (.{12})", text)
        if not reasons or {*reasons} != {"no fuel left"}:
            raise Refused(f"the executor stops: {text[:160]}")
    if stops:
        raise Limit(f"the executor stops: {stops[0][:160]}")


def reader(arch, image, name, case):
    """What the module of a theorem prints about the changed byte and the theorem."""
    chunk = case.chunk or "text"
    offset = case.offset if case.chunk else image.offset["text"]
    look = f"AsIf.Machine.{ISA[arch][1]}.{chunk}.piece {offset} 1"
    return LOOK.replace("BYTE", look).replace("NAME", name)


def run(arch, image, module, name, case, timeout, record=None):
    """Whether the theorem fails, and what was seen. The unchanged case has to be the first one: a
    place where the executor stops counts only if it does not stop there without the change."""
    changed = image.source
    if case.chunk:
        changed, _, _ = image.change(case.chunk, case.offset, case.mask)
    again, rest = between(image.module, module)
    if image.module not in again:
        raise Unknown(f"{module} does not import {image.module}")
    before, limits, stops = [], [], []
    with tempfile.TemporaryDirectory() as work:
        build = Build(work, rest, timeout, record)
        for m in again:
            source = changed if m == image.module else read(m)
            programs = PROGRAMS.search(source)
            if programs:
                source += STOPS
            if m == module:
                source += reader(arch, image, name, case)
            errors, said = build.lean(m, source)
            if errors and MISSING.search(errors[0]["data"]):
                raise Unknown(f"{m}: {brief(errors[0]['data'])}")
            for e in errors:
                if e["pos"]["line"] > len(read(m).splitlines()):
                    raise Unknown(f"a line behind {m}: {brief(e['data'])}")
            first = errors
            if errors and m != module:
                # Go on without the declarations that fail. What needs them is lost.
                wrong = [e for e in errors if not LINTER.search(e["data"])]
                before += [place(m, source, e) for e in wrong]
                limits += [
                    place(m, source, e) for e in wrong if GIVEN_UP.search(e["data"])
                ]
                errors, said = build.lean(m, without(source, errors))
                if errors:
                    raise Unknown(f"{m}, once more: {brief(errors[0]['data'])}")
            if programs:
                stops += stopped(first, said)
    if not case.chunk:
        image.stops = {*stops}
    stops = [text for text in stops if text not in image.stops]
    return verdict(
        image, module, name, case, source, errors, said, before, limits, stops
    )


def axiom_report(name, said):
    """Require one complete #print axioms response for a surviving theorem."""
    prefix = f"'{name}' "
    reports = [s.removeprefix(prefix) for s in said if s.startswith(prefix)]
    if len(reports) != 1:
        raise Unknown(f"{len(reports)} axiom reports for {name}")
    if reports[0] == "does not depend on any axioms":
        return set()
    match = re.fullmatch(
        r"depends on axioms:\s*\[([\w.]+(?:,\s*[\w.]+)*)\]", reports[0]
    )
    if not match:
        raise Unknown(f"malformed axiom report for {name}: {reports[0]}")
    return {s.strip() for s in match[1].split(",")}


def verdict(image, module, name, case, source, errors, said, before, limits, stops=()):
    """Whether the theorem fails, and what was seen. `source`, `errors` and `said` belong to the
    module of the theorem. `before` has the errors of the modules that it needs, `limits` those of
    them where Lean gave up, and `stops` the places where the executor stops in the changed code.
    All three count for this theorem, so they have to come from the byte of this case."""
    offset = case.offset if case.chunk else image.offset["text"]
    old = image.byte(case.chunk or "text", offset)
    new = old ^ case.mask if case.chunk else old
    lines = "\n".join(said).splitlines()
    byte = [s for s in lines if s.startswith("byte ")]
    if byte != [f"byte {new}"]:
        raise Unknown(f"the module read {byte} at {offset:#x} and not {new}")
    checked = [s for s in lines if s.startswith("looked at ")]
    if len(checked) != 1 or not re.fullmatch(r"looked at [1-9][0-9]*", checked[0]):
        raise Unknown(f"incomplete inspection of {name}: {checked}")
    lost = [s for s in lines if s.startswith("lost ")]
    used = set() if lost else axiom_report(name, said)
    holds = not lost and used <= AXIOMS
    what = f"{case.chunk} {case.offset:#x} {old:02x}->{new:02x}: " if case.chunk else ""
    wrong = [e for e in errors if not LINTER.search(e["data"])]
    if holds:
        seen = [place(module, source, e) for e in wrong[:1]] or before[:1]
        elsewhere = f", with an error elsewhere: {seen[0]}" if seen else ""
        return False, f"{what}proved{elsewhere}"
    refuse(stops)
    own = failures(source, wrong, name)
    limits = limits + [
        place(module, source, e) for e in own if GIVEN_UP.search(e["data"])
    ]
    if limits:
        raise Limit(limits[0])
    seen = before + [place(module, source, e) for e in own]
    if not seen:
        raise Unknown(f"no error, but {lost} and the axioms {sorted(used)}")
    return True, f"{what}{seen[0]}"


def place(module, source, error):
    line = error["pos"]["line"]
    file = path(module).relative_to(ROOT)
    return f"{file}:{line}, {declaration(source, line)}: {brief(error['data'])}"


def begin(lines, error):
    """The index of the line where the declaration with an error begins."""
    at = error["pos"]["line"] - 1
    while at and not re.match(rf"(?:@\[.*\] *)?(?:{COMMANDS})\b", lines[at]):
        at -= 1
    return at


def failures(source, errors, name):
    """The first error of each declaration up to the theorem. The other errors of a declaration can
    follow from its first one."""
    lines = source.splitlines()
    own, spaces = [], []
    for at, line in enumerate(lines):
        said = re.match(r"(namespace|section|end)\b *([\w.']*)", line)
        if said and said[1] == "end":
            del spaces[-1:]
        elif said:
            spaces.append(said[2] if said[1] == "namespace" else "")
        said = re.match(r"(?:@\[.*\] *)?theorem ([\w.']+)", line)
        if said and ".".join([*filter(None, spaces), said[1]]) == name:
            own.append(at)
    last, out = own[-1] if own else len(lines), {}
    for error in errors:
        out.setdefault(begin(lines, error), error)
    return [out[at] for at in sorted(out) if at <= last]


def without(source, errors):
    """The source, where the errors of the declarations that have one do not count."""
    lines = source.splitlines()
    starts = set()
    for error in errors:
        at = begin(lines, error)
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
    old, new, why = SAME[arch]
    for code in (image.code(function), image.code(function, case)):
        text = " ".join(f"{x:#04x}" for x in code)
        r = execute(["llvm-mc", "--disassemble", *LLVM[arch]], input=text)
        if r.returncode:
            return None
        listings.append((r.stdout, "warning" in r.stderr))
    if listings[0][1] or listings[1][1]:
        return None
    if listings[0] == listings[1]:
        return "LLVM prints the same instructions"
    listings = [re.sub(old, new, text, flags=re.MULTILINE) for text, _ in listings]
    return why if listings[0] == listings[1] else None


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


# A load from an address in the image: the number of bytes and the address.
LOAD = r"Micro\.load \d+ (\d+) \(\S*Exp\.image (\d+)\)"


# For each of the instructions at INSNS the changes of one byte after which it loads from another
# slot and is the same instruction in all else: the slot, the byte, the bits and the new slot.
MOVES = """import AsIf.Machine.Config
open AsIf.Machine AsIf.Machine.Sym
def config : Cfg := {short}.cfg [] ({short}.call {start} [] [])
def slot (i : Insn) : Option Nat := i.body.findSome? fun
  | .load _ _ (.image a) => if {slots}.contains a then some a else none
  | _ => none
def moved (a b : Nat) : Micro → Micro
  | .load d n (.image x) => .load d n (.image (if x == a then b else x))
  | m => m
def changed (off mask : Nat) : Cfg :=
  {{ config with code := {{ config.code with
    data := config.code.data ^^^ (mask <<< (8 * (off - config.code.off))) }} }}
#eval show IO Unit from do
  for off in {insns} do
    let some i := config.insn off | continue
    let some a := slot i | continue
    for j in List.range i.size do
      for mask in List.range 256 do
        let some new := (changed (off + j) mask).insn off | continue
        let some b := slot new | continue
        if a != b && new == {{ i with body := i.body.map (moved a b) }} then
          IO.println s!"{{a}} {{off + j}} {{mask}} {{b}}"
"""


def moves(arch, image, function, insn, timeout):
    """For each slot that the function loads from, the changes of one byte after which it loads the
    address of another function of the C library."""
    out, places = {}, []
    for at, (_, _, body, _) in sorted(insn.items()):
        for _, a in re.findall(LOAD, body):
            if int(a) in image.slots:
                out[int(a)] = []
                places.append(at)
    if not out:
        return {}
    again, rest = between(image.module, "AsIf.Machine.Config")
    source = MOVES.format(
        short=ISA[arch][1],
        start=image.functions[function][0],
        slots=f"({sorted(image.slots)} : List Nat)",
        insns=f"({places} : List Nat)",
    )
    with tempfile.TemporaryDirectory() as work:
        build = Build(work, rest + again, timeout)
        errors, said = build.lean("Moves", source)
    if errors:
        raise Unknown(f"the changes of a slot: {brief(errors[0]['data'])}")
    for line in "\n".join(said).splitlines():
        a, byte, mask, b = (int(x) for x in line.split())
        note = f"{image.slots[b]} for {image.slots[a]}"
        out[a].append(Case("slot", "text", byte, True, note, mask=mask))
    return {image.slots[a]: out[a] for a in sorted(out)}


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
    loads, places = {}, set()
    for _, _, body, _ in insn.values():
        here = {int(at): int(n) for n, at in re.findall(LOAD, body)}
        for at, n in here.items():
            loads[at] = max(n, loads.get(at, 0))
        places |= {int(x) for x in re.findall(r"Exp\.image (\d+)", body)} - set(here)
    loads = {k: n for k, n in sorted(loads.items()) if image.has("rodata", k)}
    places = {k: image.table(k) for k in sorted(places) if image.has("rodata", k)}
    whole = args.every or args.sample
    slots = {} if whole else moves(arch, image, function, insn, args.timeout)
    for name, found in (("slot", slots), ("table", places), ("constant", loads)):
        if not found and not (whole and name == "slot"):
            notes.append(f"no {name} in its instructions, so no such case")
    if whole:
        start, size = image.functions[function]
        every = [Case("code", "text", start + k, True) for k in range(size)]
        for name, found in (("table", places), ("constant", loads)):
            every += [
                Case(name, "rodata", at + k, True)
                for at, n in found.items()
                for k in range(n)
            ]
        if args.sample:
            draw = random.Random(f"{args.seed} {arch} {function}")
            count = min(args.sample, 255 * len(every))
            picked = sorted(draw.sample(range(255 * len(every)), count))
            out += [every[k // 255]._replace(mask=k % 255 + 1) for k in picked]
            notes.append(f"{count} of {255 * len(every)} changes, seed {args.seed}")
        else:
            part, of = (int(x) for x in args.part.split("/"))
            out += every[part - 1 :: of]
            notes.append(f"part {args.part} of all {len(every)} bytes, one change each")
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
        none = [byte for byte, (_, new) in sorted(after.items()) if new[0] == "none"]
        for byte in none[:1]:
            out.append(Case("no rule", "text", byte, True, rule=False))
        if not none:
            notes.append("each change of its code gives an instruction")
        some = [case for found in slots.values() for case in found]
        out += [first._replace(more=tuple(some[1:8])) for first in some[:1]]
        notes += [
            f"slot: not tried for {name}, since no change of one byte loads another one"
            for name, found in slots.items()
            if not found
        ]
        for name, found in (("table", places), ("constant", loads)):
            ends = [*found, *(at + n - 1 for at, n in found.items())]
            some = [Case(name, "rodata", at, True) for at in dict.fromkeys(ends)]
            out += [first._replace(more=tuple(some[1:8])) for first in some[:1]]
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


def judge(arch, image, function, case, failed, seen):
    """The word for a case, and what to print with it."""
    why = None
    if case.fails and not failed:
        why = explain(arch, image, function, case)
    word = "found" if failed else "equal" if why else "passes"
    if failed != case.fails and not why or not case.rule:
        word = "WRONG"
    return word, seen + (f" ({why or case.note})" if why or case.note else "")


def test(arch, function, args):
    """Run the cases of a function. The result has the words that were printed for them."""
    print(f"{arch} {function}", flush=True)
    try:
        image = Image(arch)
        if function not in image.functions:
            raise Unknown(f"no function {function} in {image.module}")
        module, name, about = theorem(arch, image, function, args.timeout)
        chosen, notes = cases(arch, image, function, module, args)
    except Unknown as e:
        print(f"  UNKNOWN: {e}", flush=True)
        return ["UNKNOWN"]
    for note in about + notes:
        print(f"  {note}", flush=True)

    def attempt(case):
        tries = []
        for c in (case, *case.more):
            record = []
            try:
                failed, seen = run(arch, image, module, name, c, args.timeout, record)
                word, seen = judge(arch, image, function, c, failed, seen)
            except Unknown as e:
                seen = f"{c.chunk} {c.offset:#x} ^{c.mask:02x}: {e}"
                kinds = {Limit: "LIMIT", Refused: "refused" if c.rule else "no rule"}
                word = kinds.get(type(e), "UNKNOWN")
            head = (
                f"== {arch} {function}, {c.name}, {c.chunk} {c.offset:#x} ^{c.mask:02x}"
            )
            args.log.write("\n".join([f"{head}: {word}: {seen}", *record]) + "\n")
            args.log.flush()
            tries.append((c, word, seen))
            # Another byte can exercise an unsupported code path. It cannot
            # establish that a timed-out or incomplete test ran correctly.
            if word not in ("LIMIT", "refused"):
                break
        return tries

    for note in keep(order(module), args.log):
        print(f"  {note}", flush=True)
    words = ["not tried" for note in notes if "not tried" in note]
    first = attempt(chosen[0])
    if image.stops:
        print(f"  without a change: {'; '.join(sorted(image.stops))}", flush=True)
    with ThreadPoolExecutor(args.jobs) as pool:
        for tries in itertools.chain([first], pool.map(attempt, chosen[1:])):
            for case, word, seen in tries:
                shown = "refused" if word == "no rule" else word
                print(f"  {case.name}: {shown}: {seen}", flush=True)
            words += [f"{w} before" for _, w, _ in tries[:-1]] + [word]
    return words


def known(timeout):
    """Require that each proof in LIMITS counts as stopped at a limit, and no wrong one."""
    with tempfile.TemporaryDirectory() as work:
        errors, _ = Build(work, [], timeout).lean("Limits", LIMITS)
    names = re.findall(r"^theorem (\w+)", LIMITS, re.MULTILINE)[1:]
    for name in names:
        own = [
            e
            for e in failures(LIMITS, errors, name)
            if declaration(LIMITS, e["pos"]["line"]) == f"theorem {name}"
        ]
        if not own:
            raise Unknown(f"the made-up theorem {name} has no error")
        if bool(GIVEN_UP.search(own[0]["data"])) == name.startswith("wrong"):
            raise Unknown(
                f"the made-up theorem {name} counts as the wrong kind: {brief(own[0]['data'])}"
            )


def keep(modules, log):
    """Write the hashes of the files of modules that the log does not have yet."""
    for m in modules:
        if m not in KEPT:
            KEPT[m] = hashlib.sha256(path(m).read_bytes()).hexdigest()
            log.write(f"{KEPT[m]}  {path(m).relative_to(ROOT)}\n")
    text = "".join(f"{m} {KEPT[m]}\n" for m in sorted(modules))
    digest = hashlib.sha256(text.encode()).hexdigest()
    return [f"{len(modules)} files, hash of their hashes {digest[:16]}"]


def begin_log(name):
    """The log, with the command and the hashes of this script and of the core at its start."""
    file = Path(
        name or f"build/machine-bytes/{time.strftime('%m%d-%H%M%S')}-{os.getpid()}.log"
    )
    file = file if name else ROOT / file
    file.parent.mkdir(parents=True, exist_ok=True)
    log = file.open("w")
    own = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    print(f"log: {file}\n{own}  bytes.py", flush=True)
    log.write(f"{time.strftime('%F %T')} {' '.join(sys.argv)}\n{own}  bytes.py\n")
    print(f"the core: {keep(order('AsIf.Machine.Config'), log)[0]}", flush=True)
    return log


def look(arch, functions, timeout):
    """Look for the theorem of each function, and return the number of functions without one."""
    image, bad = Image(arch), 0
    build(modules(arch))
    for function in functions or sorted(image.functions):
        try:
            if function not in image.functions:
                raise Unknown(f"no function {function} in {image.module}")
            module, _, notes = theorem(arch, image, function, timeout, True)
            print(f"{arch} {function}: {'; '.join(notes)}; in {module}", flush=True)
        except Unknown as e:
            bad += 1
            print(f"{arch} {function}: NOT FOUND: {e}", flush=True)
    return bad


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    default = "; ".join(f"{arch}: {' '.join(names)}" for arch, names in FIRST.items())
    parser.add_argument("functions", nargs="*", help=f"default for {default}")
    parser.add_argument("--arch", choices=ISA, help="default: both")
    parser.add_argument(
        "--timeout", type=float, default=600, help="seconds for one module"
    )
    parser.add_argument("--every", action="store_true", help="each byte, one change")
    parser.add_argument("--part", default="1/1", help="of the bytes of --every")
    parser.add_argument("--sample", type=int, help="this number of random changes")
    parser.add_argument("--seed", type=int, default=1, help="for --sample")
    parser.add_argument("--text", type=lambda s: int(s, 0), help="only this code byte")
    parser.add_argument(
        "--rodata", type=lambda s: int(s, 0), help="only this byte of the constants"
    )
    parser.add_argument(
        "--mask", type=lambda s: int(s, 0), default=1, help="the bits to invert there"
    )
    parser.add_argument(
        "--theorems", action="store_true", help="only look for the theorems"
    )
    parser.add_argument("--log", help="default: a new file in build/machine-bytes")
    args = parse_worker_args(parser)
    if args.theorems:
        machines = [args.arch] if args.arch else ISA
        bad = sum(look(arch, args.functions, args.timeout) for arch in machines)
        print(f"{bad} functions without the theorem that has the program")
        return 1 if bad else 0
    args.log = begin_log(args.log)
    try:
        known(args.timeout)
    except Unknown as e:
        print(f"UNKNOWN: {e}", flush=True)
        return 2
    words = []
    for arch in [args.arch] if args.arch else ISA:
        for function in args.functions or FIRST[arch]:
            words += test(arch, function, args)
    return summary(words)


def summary(words):
    count = Counter(words)
    limits = count.pop("LIMIT before", 0)
    refusals = count.pop("refused before", 0)
    bad, unknown = count["WRONG"], count["UNKNOWN"] + count["LIMIT"]
    refused = count["refused"]
    skipped = count.pop("not tried", 0)
    good = count.total() - bad - unknown - refused
    print(
        f"{good} cases end as they must: {count['found']} found, {count['equal']} equal, "
        f"{count['passes']} pass, {count['no rule']} without a rule for the instruction; "
        f"{bad} do not; {refused} are refused; {unknown} are unknown, {count['LIMIT']} of them at "
        f"a limit. Replacements after a limit: {limits}, after refusal: {refusals}. "
        f"Not tried: {skipped} slots"
    )
    return 1 if bad else 2 if unknown or refused else 0


if __name__ == "__main__":
    sys.exit(main())
