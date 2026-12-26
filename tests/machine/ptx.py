"""Change one thing in the PTX text of a function and require the theorem about it to fail.

Run from the repository root in the pinned shell. It builds the modules of the functions first:

    python3 -B tests/machine/ptx.py [--jobs N] [--timeout S] [--seed S] [--sample N]
                                    [--kind KIND] [--read] [--list | --all | FUNCTION ...]

The text is that of kernels/ptx/math64/*.ptx. A case changes the bytes of a module in memory, and
tools/ptx64_text.py makes the Lean files of the library from it, as for the tracked text. So the
change goes through all that is between the .ptx file and the theorem: the tool, the parser in Lean,
the executor and the proof. The changed function has the same length.

    same      no change: the theorem must pass
    changed   one thing in one statement of the function: the theorem must fail
    table     one byte of a table that the function names: it must fail
    unread    one byte in a row of this table that the function does not read, for the functions in
              ROWS below: it must pass
    other     one thing in a function that the proofs do not name: it must pass

The kinds of a change in a statement are
    register, constant, comparison, order (two operands change places), rounding, instruction (`sub`
    for `add`), type (`s64` for `u64`), guard (`@!%p1` for `@%p1`), target (of a branch), callee
    and param (another parameter).
Declarations such as `.local` and `.reg` have no change. By default a function has one changed
statement. The seed and the name of the function choose first the kind and then the place. If the
result is LIMIT or refused, the next ones are tried, up to five. --sample takes more of them.

Before any proof, Lean reads the text with each possible change. It must refuse the statement or
give another function. If the parser reads a change as nothing, the case `read` is WRONG, unless the
change is in EQUAL below with a reason. The changes that the parser refuses do not go to a proof,
because then no theorem would see them. --read stops here, and takes all functions of the modules if
none is named.

A theorem is about a function if its conclusion is `Fulfils W Lib.NAME ..`, or this with `HFulfils`,
`Fn` or another form of them. Lean looks for these theorems, so there is no list. The test takes
those whose proofs do not use another one about the function, and prints the others as `behind it`. A
theorem can have hypotheses about the functions that are called. A public name with the hypotheses
filled in is behind the theorem that has them.

The changed files of the library, and all modules that name what has changed, are compiled again in a
private directory, with links to the other built modules. The checkout is not changed. Lean checks
that no other module uses the changed function or table. The module with the theorem also reads the
new text again, and compares it with the function that it has. So a change counts as found only if the
module saw it, and if a theorem or a part of its proof is missing or is `sorryAx` or an axiom.

A change is `refused` if the executor stops in the changed text and no theorem holds, for example
because a branch goes to a place without a statement, or because a path does not end and the executor
has no steps left. The theorem fails here too, but only because the text is outside of what the
executor can do. A place where it stops without the change does not count. The reason is not
printed, because the text that the executor has for it does not know a branch with a condition.

A reported Lean limit is LIMIT. A wall timeout, missing file or other test failure ends the
case as UNKNOWN. Both are unknown. None of the three words is a defect found. Each has its own line, and the
last line counts them, also if another change took the place of this one. A failure shows that the
proof needs the statement. It does not show that the changed text is wrong.

Without a FUNCTION it takes those in FIRST, and first tests itself with five defects: a statement
that does nothing, whose change has to be WRONG, a changed text that does not come to Lean, which has
to be UNKNOWN, a limit of Lean, and two branches that have to be `refused`: one that never ends and
one to the end of the text. These controls have their own report. Only edits of the tracked
functions and their unchanged controls enter the final counts.

The status is 0 if all cases end as they must, 1 if one does not, and else 2 if one is unknown or
refused and no other change took its place.
"""

import argparse
import itertools
import random
import re
import sys
import tempfile
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import NamedTuple

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / "tools"), str(ROOT / "tests/machine")]

import ptx64_text as tool
from bytes import (
    AXIOMS,
    GIVEN_UP,
    LINTER,
    MISSING,
    STOPS,
    Build,
    Limit,
    Refused,
    Unknown,
    axiom_report,
    brief,
    execute,
    failures,
    imports,
    order,
    parse_worker_args,
    place,
    read,
    stopped,
    without,
)

SPACE = "AsIf.GPU.PTX64"
FIRST = ["asif_m64_normalize", "asif_m64_copy", "asif_m64_trig_above"]
# Changes that leave the function as it is, with the reason: (function, old and new statement).
EQUAL: dict[tuple[str, str, str], str] = {}
# Functions that read only some rows of a table: the length of a row, the rows, and the reason.
ROWS = {
    ("asif_m64_atan_word", "ASIF_M64_ATAN_TURN"): (
        16, {0, 2}, "the number of quarter turns is 0, or 2 if the argument is above 1"
    )
}  # fmt: skip
TRIES = 5

# The commands that run the executor and add its program.
PROGRAMS = re.compile(
    r"^(?:ptx_lift|ptx_lift_loops|ptx_hlift|ptx_heap_lift|lift_program|lift_loops|machine_literal)\b",
    re.MULTILINE,
)

LINE = re.compile(rb"^\t(@!?%p\d+ )?([a-z][\w.]*)[ \t]*([^;\n]*);", re.MULTILINE)
COMPARE = {
    "eq": "ne", "ne": "eq", "lt": "le", "le": "lt", "gt": "ge", "ge": "gt",
    "ltu": "leu", "leu": "ltu", "gtu": "geu", "geu": "gtu", "equ": "leu", "neu": "gtu",
}  # fmt: skip
ROUND = {"rn": "rz", "rz": "rn", "rm": "rp", "rp": "rm"}
ROUND |= {f"{a}i": f"{b}i" for a, b in ROUND.items()}
TYPE = {"s64": "u64", "u64": "s64", "s32": "u32", "u32": "s32"}
SIGNED = {
    "setp",
    "shr",
    "min",
    "max",
    "rem",
    "mul",
}  # where the sign of the type counts
OTHER = {
    "add": "sub", "sub": "add", "addc": "subc", "subc": "addc", "and": "xor", "xor": "and",
    "min": "max", "max": "min", "abs": "neg", "neg": "abs", "mul": "add", "div": "mul",
}  # fmt: skip
ORDERED = {"sub", "subc", "div", "rem", "setp", "selp", "copysign", "shl", "shr"}


class Change(NamedTuple):
    kind: str
    at: int  # the offset in the text of the function, or in the module for a table
    old: bytes
    new: bytes

    def __str__(self):
        said = [" ".join(x.decode().split()) for x in (self.old, self.new)]
        return f"{self.kind}: `{said[0]}` -> `{said[1]}`"


class Case(NamedTuple):
    name: str
    subject: str = ""  # the function or the table that changes
    change: Change | None = None
    fails: bool = False  # whether the theorem must fail
    more: tuple = ()  # alternatives after a Lean limit or an executor refusal


class Library:
    """The modules, with a change or not, and the Lean files that the tool makes from them."""

    def __init__(self, modules):
        self.modules = modules
        try:
            self.files = tool.lean_files(modules)
        except SystemExit as e:
            raise Unknown(f"tools/ptx64_text.py: {e}") from None
        self.functions, self.tables = {}, {}
        for m in modules:
            tables, functions = tool.split(m)
            self.functions |= dict(functions)
            self.tables |= {name: data for name, _, data in tables}

    def names(self, function):
        """The tables that a function names, in the order that the parser gets."""
        words = dict.fromkeys(re.findall(r"\w+", self.functions[function].decode()))
        return [w for w in words if w in self.tables]

    def change(self, function, change):
        """The library with a changed function, or with a changed table without `function`."""
        text = self.functions[function] if function else b""
        modules, done = list(self.modules), 0
        for i, m in enumerate(modules):
            start = m.find(text) if function else 0
            at = start + change.at
            if start < 0 or m[at : at + len(change.old)] != change.old:
                continue
            modules[i] = m[:at] + change.new + m[at + len(change.old) :]
            done += 1
        if done != 1 or len(change.old) != len(change.new):
            raise Unknown(f"the change has {done} places")
        new = Library(modules)
        # What the tool says about the new text must hold, and it must see that the old files are
        # not those of the new text.
        if found := tool.problems(new.modules, new.files):
            raise Unknown(f"tools/ptx64_text.py check: {found[0]}")
        if not set(tool.problems(new.modules, self.files)) - {tool.OTHER}:
            raise Unknown("tools/ptx64_text.py check does not see the change")
        return new


def name(file):
    return file.removesuffix(".lean").replace("/", ".")


def variants(m, last, labels, functions):
    """The statement of a match with one thing changed: pairs of the kind and the new statement."""
    old = m[0].decode()
    guard, op, rest = ((x or b"").decode() for x in m.groups())
    stem, *parts = op.split(".")
    first, begin = (
        m.start(2) - m.start(),
        m.start(3) - m.start(),
    )  # the name and the operands
    out = []

    def put(kind, i, a, b):
        """`b` for `a` at the place `i`."""
        assert old[i : i + len(a)] == a
        out.append((kind, old[:i] + b + old[i + len(a) :]))

    def part(kind, known):
        """The parts of the name that `known` has."""
        at = first + len(stem) + 1
        for p in parts:
            if p in known:
                put(kind, at, p, known[p])
            at += len(p) + 1

    for r in re.finditer(r"%(rd|r|p)(\d+)", old):
        for k in (int(r[2]) - 1, int(r[2]) + 1):
            if 0 < k < last.get(r[1], 0) and len(str(k)) == len(r[2]):
                put("register", r.start(2), r[2], str(k))
    for r in re.finditer(r"\b0[df][0-9A-F]+\b|(?<![\w$%])\d+\b", rest):
        digit = r[0][-1]
        put("constant", begin + r.end() - 1, digit, f"{int(digit, 16) ^ 1:X}")
    if stem == "setp":
        part("comparison", COMPARE)
    part("rounding", ROUND)
    if stem in SIGNED and parts[0] not in ("lo", "rn"):
        part("type", TYPE)
    if stem in OTHER and (stem != "mul" or parts[0] == "rn"):
        put("instruction", first, stem, OTHER[stem])
    if stem in ORDERED and parts[0] not in ("eq", "ne", "neu", "equ"):
        to, a, b, *more = rest.split(", ")
        if a != b:
            put("order", begin, rest, ", ".join([to, b, a, *more]))
    if stem == "bra":
        other = labels[(labels.index(rest) + 1) % len(labels)]
        if other != rest and len(other) == len(rest):
            put("target", begin, rest, other)
        if guard and "!" in guard:
            put(
                "guard",
                0,
                old[:begin],
                old[:begin].replace("@!", "@").replace(" \t", "  \t"),
            )
        elif guard:
            put(
                "guard",
                0,
                old[:begin],
                old[:begin].replace("@", "@!").replace(" \t", "\t"),
            )
    if stem == "call":
        callee = re.sub(r"^\(\w+\), ", "", rest).split(",")[0]
        same = [f for f in functions if len(f) == len(callee)]
        if callee in same and len(same) > 1:
            other = same[(same.index(callee) + 1) % len(same)]
            put("callee", begin + rest.index(callee), callee, other)
    elif "param" in parts:
        for r in re.finditer(r"param_?(\d)\b", rest):
            put(
                "param",
                begin + r.start(1),
                r[1],
                str(int(r[1]) - 1 if r[1] != "0" else 1),
            )
    return out


def changes(library, function):
    """All changes of one thing in one statement of a function, each of the same length."""
    text = library.functions[function]
    last = {
        k.decode(): int(n)
        for k, n in re.findall(rb"\.reg \.\w+ \t%(\w+)<(\d+)>;", text)
    }
    labels = [x.decode() for x in re.findall(rb"^(\$\w+):", text, re.MULTILINE)]
    out = []
    for m in LINE.finditer(text, text.index(b"{")):
        for kind, new in variants(m, last, labels, list(library.functions)):
            if len(new) == len(m[0]):
                out.append(Change(kind, m.start(), m[0], new.encode()))
    return out


def mask(change):
    """The number to combine with the text by `^^^`."""
    old, new = (int.from_bytes(x, "little") for x in (change.old, change.new))
    return f"{(old ^ new) << 8 * change.at:#x}"


# For each change `INDEX|refused`, `INDEX|same`, or the first statement that differs, before and
# after the change.
PROBE = """
open AsIf.Machine {space}
def names : List Nat := [{names}]
def text : Nat := {text}
def flat (s : String) : String :=
  " ".intercalate ((s.splitToList Char.isWhitespace).filter (· ≠ ""))
def say : Stmt → String
  | .op ms => "; ".intercalate (ms.map Sym.Diag.showMicro)
  | s => flat (reprStr s)
def differs (f g : Func) : String :=
  match ((f.code.zip g.code).zipIdx.find? fun ((a, b), _) => a != b) with
  | some ((a, b), i) => s!"statement {{i}}|{{say a}}|{{say b}}"
  | none => "another place||"
set_option maxRecDepth 100000 in
def masks : List Nat := [
  {masks}]
#eval show IO Unit from do
  let some f := func names {size} text | IO.println "no function"
  let mut i := 0
  for m in masks do
    match func names {size} (text ^^^ m) with
    | none => IO.println s!"{{i}}|refused"
    | some g => IO.println <| s!"{{i}}|" ++
        if !g.known then "refused" else if g == f then "same" else differs f g
    i := i + 1
"""


def parse(library, function, wanted, timeout):
    """What the parser in Lean makes of each change: `refused`, `same` or the statement."""
    text = library.functions[function]
    source = f"import {SPACE}.Lift\n" + PROBE.format(
        space=SPACE,
        names=", ".join(f'ptx% "{x}"' for x in library.names(function)),
        text=tool.number(text),
        size=len(text),
        masks=",\n  ".join(mask(c) for c in wanted),
    )
    with tempfile.TemporaryDirectory() as work:
        errors, said = Build(work, order(f"{SPACE}.Lift"), timeout).lean(
            "Probe", source
        )
    if errors:
        raise Unknown(f"the parser: {brief(errors[0]['data'])}")
    lines = "\n".join(said).splitlines()
    if [x.split("|")[0] for x in lines] != [str(i) for i in range(len(wanted))]:
        raise Unknown(f"the parser: {lines[:1]}")
    return [x.split("|", 1)[1] for x in lines]


# `about NAME MODULE [OTHERS]` for each theorem about the function, with those of the other ones that
# its proof uses, and `uses MODULE [NAMES]` for each module of the PTX proofs, with the functions and
# tables of the library that its terms have.
FIND = """
open Lean
def forms : List Name := [`Fulfils, `HFulfils, `Fn, `Fn₀, `HFn, `HFn₀].map (`AsIf.GPU.PTX64 ++ ·)
def about (e : Expr) : Bool :=
  forms.any e.isAppOf && (e.getAppArgs[1]?.any (·.isConstOf `FUNCTION))
def used (i : ConstantInfo) : Array Name :=
  i.type.getUsedConstants ++ ((i.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
partial def says : Expr → Bool
  | .forallE _ t b _ => (t.find? about).isNone && says b
  | e => about e
def isAbout (i : ConstantInfo) : Bool := i matches .thmInfo _ && says i.type
def reach (env : Environment) (start : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := [start]
  repeat
    let c :: rest := todo | break
    todo := rest
    if seen.contains c || !(`AsIf).isPrefixOf c && !(`_private).isPrefixOf c then continue
    seen := seen.insert c
    if let some i := env.find? c then todo := (used i).toList ++ todo
  return seen
#eval show MetaM Unit from do
  let env ← getEnv
  let mut names : List Name := []
  for (m, data) in env.header.moduleNames.zip env.header.moduleData do
    if !(`AsIf.GPU.PTX64).isPrefixOf m then continue
    let mut lib : NameSet := {}
    for c in data.constNames do
      let some i := env.find? c | continue
      if isAbout i then names := c :: names
      for x in used i do
        if let `AsIf :: `GPU :: `PTX64 :: `Lib :: s :: _ := x.components then lib := lib.insert s
    IO.println s!"uses {m} {lib.toList}"
  for n in names do
    let all := reach env n
    let some at' := env.getModuleIdxFor? n | continue
    let others := names.filter fun x => x != n && all.contains x
    IO.println s!"about {n} {env.header.moduleNames[at'.toNat]!} {others}"
"""


def lean_name(n):
    return ".".join(
        x if re.fullmatch(r"[^\W\d][\w']*", x) else f"«{x}»" for x in n.split(".")
    )


def candidates():
    """Function to modules, for each theorem whose last contract is that of a function."""
    out = {}
    for file in sorted((ROOT / "AsIf/GPU/PTX64").rglob("*.lean")):
        for says in re.findall(
            r"^(?:protected )?theorem \S+(.*?):=\s",
            file.read_text(),
            re.MULTILINE | re.DOTALL,
        ):
            about = re.findall(r"\bH?(?:Fulfils|Fn₀?)\s+\w+\s+\(?(?:Lib\.)?(\w+)", says)
            if about:
                out.setdefault(about[-1], set()).add(name(str(file.relative_to(ROOT))))
    return out


class Theorem(NamedTuple):
    module: str
    names: list
    others: list
    users: dict  # a function or table to the modules with a term that has it
    stops: set  # where the executor stops without a change


def theorem(function, modules, timeout):
    """The theorems about a function that do not use another one, and who uses the library."""
    source = "".join(f"import {m}\n" for m in modules) + FIND
    source = source.replace("FUNCTION", f"{SPACE}.Lib.{function}")
    with tempfile.TemporaryDirectory() as work:
        old = dict.fromkeys(m for x in modules for m in order(x))
        errors, said = Build(work, old, timeout).lean("Find", source)
    if errors:
        raise Unknown(f"the theorems about {function}: {brief(errors[0]['data'])}")
    said = "\n".join(said)
    users = {}
    for m, uses in re.findall(r"^uses (\S+) \[(.*)\]$", said, re.MULTILINE):
        for x in uses.split(", "):
            users.setdefault(x, set()).add(m)
    found = re.findall(r"^about (\S+) (\S+) \[(.*)\]$", said, re.MULTILINE)
    own = [(m, n) for n, m, uses in found if not uses]
    if not own or len({m for m, _ in own}) != 1:
        raise Unknown(f"the theorems about {function}: {found}")
    others = [n for n, _, uses in found if uses]
    return Theorem(own[0][0], [n for _, n in own], others, users, set())


# As in bytes.py, `lost` is printed with a theorem and each constant behind it that the kernel does
# not have or that is `sorryAx`. Imported constants are complete, since their modules had no error. `read`
# says whether the library here has the new text, and whether it has the old one.
LOOK = """
#eval IO.println s!"read {NEW} {OLD}"
open Lean in
#eval show MetaM Unit from do
  let env := (← getEnv)
  for name in [NAMES] do
    let mut todo : List Name := [name]
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let c := todo.head!
      todo := todo.tail!
      if seen.contains c then continue
      seen := seen.insert c
      if c == ``sorryAx then IO.println s!"lost {name} sorryAx"
      if (env.getModuleIdxFor? c).isSome then continue
      match env.checked.get.find? c with
      | none => IO.println s!"lost {name} {c}"
      | some i =>
        let value := match i with
          | .thmInfo t => t.value.getUsedConstants
          | .defnInfo t => t.value.getUsedConstants
          | .opaqueInfo t => t.value.getUsedConstants
          | _ => #[]
        todo := i.type.getUsedConstants.toList ++ value.toList ++ todo
    IO.println s!"looked at {name}"
"""


def look(library, subject):
    """A term for whether Lean has the text of the function or the bytes of the table."""
    if subject in library.tables:
        data = library.tables[subject]
        return f"({SPACE}.Lib.{subject}.data == {tool.number(data)})"
    text = library.functions[subject]
    names = ", ".join(f'ptx% "{x}"' for x in library.names(subject))
    read = f"{SPACE}.func [{names}] {len(text)} {tool.number(text)}"
    return f"({read} == some {SPACE}.Lib.{subject})"


def proper(errors):
    """The errors without those of a linter, which say nothing about a proof."""
    return [e for e in errors if not LINTER.search(e["data"])]


def run(library, found, subject, change, timeout, defect=None):
    """The theorems that still hold, and what was seen. The unchanged text has to be the first one: a
    place where the executor stops counts only if it does not stop there without the change. `defect`
    is one of the test itself: `stale` gives Lean the old text, and `limit` gives it almost no steps
    for the theorem."""
    in_table = subject in library.tables
    new = library.change("" if in_table else subject, change) if change else library
    if new.files.keys() != library.files.keys():
        raise Unknown("the change moves a function to another file")
    files = {name(k): v for k, v in new.files.items()}
    # The modules to compile: the files with the change, those that name it, and the theorem.
    touched = {
        m for m, v in files.items() if v != read(m) or re.search(rf"\b{subject}\b", v)
    }
    again, rest, behind = [], [], set()
    for m in order(found.module):
        if m in touched or set(imports(m)) & behind:
            behind.add(m)
        names_it = re.search(rf"\b{subject}\b", read(m))
        redo = (
            m in touched
            or m in behind
            and (names_it or m in found.users.get(subject, set()))
        )
        (again if redo or m == found.module else rest).append(m)
    if missing := found.users.get(subject, set()) & set(rest):
        raise Unknown(f"{sorted(missing)} use {subject}")
    before, stops = [], []
    with tempfile.TemporaryDirectory() as work:
        build = Build(work, rest, timeout)
        for m in again:
            source = files[m] if m in files and defect != "stale" else read(m)
            if m == found.module and defect == "limit":
                last = source.index("\n", source.rindex("\nimport ") + 1)
                few = "\nset_option maxHeartbeats 1"
                source = source[:last] + few + source[last:]
                # What follows is not the proof and has its steps.
                source += "\nset_option maxHeartbeats 200000\n"
            programs, end = PROGRAMS.search(source), len(source.splitlines())
            if programs:
                source += STOPS
            behind = range(end + 1, len(source.splitlines()) + 1)
            if m == found.module:
                source += (
                    LOOK.replace("NEW", look(new, subject), 1)
                    .replace("OLD", look(library, subject), 1)
                    .replace(
                        "NAMES", ", ".join(f"`{lean_name(n)}" for n in found.names)
                    )
                )
                source += "".join(
                    f"#print axioms {lean_name(n)}\n" for n in found.names
                )
            errors, said = build.lean(m, source)
            if errors and MISSING.search(errors[0]["data"]):
                raise Unknown(f"{m}: {brief(errors[0]['data'])}")
            for e in errors:
                if e["pos"]["line"] in behind:
                    raise Unknown(f"a line behind {m}: {brief(e['data'])}")
            first = errors
            if errors and m != found.module:
                if m in files:
                    raise Unknown(f"the library: {place(m, source, errors[0])}")
                # Go on without the declarations that fail. What needs them is lost.
                before += [(m, source, e) for e in proper(errors)]
                errors, said = build.lean(m, without(source, errors))
                if errors:
                    raise Unknown(f"{m}, once more: {brief(errors[0]['data'])}")
            if programs:
                stops += stopped(first, said)
    if change is None:
        found.stops.update(stops)
    # Only the module of the theorem is left.
    errors = proper(errors)
    lines = "\n".join(said).splitlines()
    have = [x for x in lines if x.startswith("read ")]
    if have != [f"read true {str(not change).lower()}"]:
        raise Unknown(f"the theorem did not see the new text of {subject}: {have}")
    checked = [
        s.removeprefix("looked at ") for s in lines if s.startswith("looked at ")
    ]
    if sorted(checked) != sorted(found.names):
        raise Unknown(f"inspected {checked}, expected {found.names}")
    lost = {s.split()[1] for s in lines if s.startswith("lost ")}
    for n in found.names:
        if n not in lost and not axiom_report(n, said) <= AXIOMS:
            lost.add(n)
    holds = [n for n in found.names if n not in lost]
    if not holds and not found.stops.issuperset(stops):
        raise Refused("the executor stops in the changed text")
    # Of a declaration only the first error counts, and none behind the last theorem that fails.
    own = [e for n in found.names if n in lost for e in failures(source, errors, n)]
    failed = before + [(found.module, source, e) for e in own]
    if lost:
        limits = [x for x in failed if GIVEN_UP.search(x[2]["data"])]
        if limits:
            raise Limit(place(*limits[0]))
        if not failed:
            raise Unknown(f"no error, but {sorted(lost)} have no proof")
    if holds:
        which = "" if len(holds) == len(found.names) else f"{' '.join(holds)} "
        seen = failed or [(found.module, source, e) for e in errors]
        elsewhere = "".join(f", with an error elsewhere: {place(*x)}" for x in seen[:1])
        return holds, f"{which}proved{elsewhere}"
    return [], place(*failed[0])


def table_change(library, table, draw, wanted=lambda byte: True):
    """Another value for one byte of a table, among the bytes that are `wanted`."""
    for m in library.modules:
        for line in tool.TABLE.finditer(m):
            if line[2].decode() == table:
                values = list(re.finditer(rb"\d+", line[4]))
                k = draw.choice([k for k in range(len(values)) if wanted(k)])
                old, at = values[k][0], line.start(4) + values[k].start()
                kind = f"byte {k} of {table}"
                return Change(kind, at, old, str(int(old) ^ 1).encode())
    raise Unknown(f"no table {table}")


def reads(library, function, timeout):
    """What Lean reads for the changes of a function: those that give another function, those that it
    reads as nothing, and a note."""
    wanted = changes(library, function)
    result = Counter()
    other, same, refused = [], [], Counter()
    for c, r in zip(wanted, parse(library, function, wanted, timeout), strict=True):
        old, new = (" ".join(x.decode().split()) for x in (c.old, c.new))
        result[r if r in ("same", "refused") else "other"] += 1
        if r == "refused":
            refused[c.kind] += 1
        elif (function, old, new) not in EQUAL:
            (same if r == "same" else other).append(c)
    kinds = ", ".join(f"{n} {k}" for k, n in sorted(refused.items()))
    note = (
        f"{len(wanted)} changes of one thing: the parser refuses {result['refused']}"
        f"{f' ({kinds})' if kinds else ''}, reads {result['same']} as the same function and "
        f"{result['other']} as another one"
    )
    return other, same, note


def cases(library, function, module, args):
    """The cases of a function, notes, and the changes that the parser does not see."""
    draw = random.Random(f"{args.seed} {function}")
    good, same, note = reads(library, function, args.timeout)
    kinds, notes = {}, [note]
    for c in good:
        if args.kind in (None, c.kind):
            kinds.setdefault(c.kind, []).append(c)
    # One kind after the other, in an order by the seed.
    for v in kinds.values():
        draw.shuffle(v)
    turn = sorted(kinds)
    draw.shuffle(turn)
    mixed = [v[i] for i in range(max(map(len, kinds.values()), default=0))
             for v in (kinds[k] for k in turn) if i < len(v)]  # fmt: skip
    out = [Case("same", function)]
    count = min(args.sample, len(mixed))
    if not count:
        notes.append("no change for a proof")
    for i in range(count):
        more = mixed[count + i :: count][:TRIES]
        out.append(Case("changed", function, mixed[i], True, tuple(more)))
    if tables := library.names(function):
        table = draw.choice(tables)
        size, rows, why = ROWS.get((function, table), (1, None, ""))
        if rows is None:
            change = table_change(library, table, draw)
        else:
            notes.append(f"of {table} it reads only the rows {sorted(rows)}: {why}")
            change = table_change(library, table, draw, lambda k: k // size in rows)
            off = table_change(library, table, draw, lambda k: k // size not in rows)
        out.append(Case("table", table, change, True))
        if rows is not None:
            out.append(Case("unread", table, off, False))
    else:
        notes.append("no table in its text")
    # What the proofs do not name. The lists of all functions do not count.
    lists = {name(k) for k in library.files} | {f"{SPACE}.Specs", f"{SPACE}.HSpecs"}
    proofs = [m for m in order(module) if m.startswith(SPACE) and m not in lists]
    named = set(re.findall(r"\w+", "\n".join(map(read, proofs))))
    free = [f for f in library.functions if f not in named and f != function]
    for f in random.Random(f"{args.seed} {function} other").sample(free, len(free)):
        kept = [c for c in changes(library, f) if c.kind == "constant"]
        seen = parse(library, f, kept[:1], args.timeout)
        if seen and seen[0] not in ("same", "refused"):
            out.append(Case("other", f, kept[0], False))
            break
    else:
        notes.append("no function that the proofs do not name")
    return out, notes, same


def attempt(library, found, case, timeout, defect=None):
    """A list of (word, what was seen), one for each try. `defect` is only for the first one."""
    tries = []
    for change in (case.change, *case.more):
        said = f"{case.subject}: {change}: " if change else ""
        try:
            first = None if tries else defect
            holds, seen = run(library, found, case.subject, change, timeout, first)
            # All theorems must fail, or all must hold.
            if len(holds) != (0 if case.fails else len(found.names)):
                word = "WRONG"
            else:
                word = "found" if case.fails else "passes"
        except Unknown as e:
            seen = str(e)
            # If the theorems must hold, it does not matter why they fail.
            refused = "refused" if case.fails else "WRONG"
            word = {Limit: "LIMIT", Refused: refused}.get(type(e), "UNKNOWN")
        tries.append((word, said + seen))
        if word not in ("LIMIT", "refused"):
            break
    return tries


def words_of(tries):
    """The word of the case, which is that of the last try, and one for each try before it."""
    return [f"{word} before" for word, _ in tries[:-1]] + [tries[-1][0]]


def summary(words):
    """The last line and the status."""
    count = Counter(words)
    bad, unknown = count["WRONG"], count["UNKNOWN"] + count["LIMIT"]
    line = (
        f"{count['found'] + count['passes']} cases end as they must: {count['found']} found, "
        f"{count['passes']} pass; {bad} do not; {unknown} are unknown, "
        f"{count['LIMIT']} of them at a limit; {count['refused']} are refused. Another change took the "
        f"place of {count['LIMIT before']} more at a limit and of {count['refused before']} more "
        "that are refused"
    )
    return line, 1 if bad else 2 if unknown or count["refused"] else 0


def prepare(function, timeout):
    """Build the modules with a theorem about a function."""
    modules = sorted(candidates().get(function, ()))
    if not modules:
        raise Unknown(f"no theorem about {function}")
    # This drops what lean-beam saved, so the unchanged modules are what Lake builds.
    built = execute([sys.executable, "-B", "tools/lean_build.py", *modules])
    if built.returncode:
        raise Unknown(f"{' '.join(modules)} do not build")
    return modules


def test(library, function, args):
    """Run the cases of a function. The result has the words that were printed for them."""
    print(function, flush=True)
    try:
        if function not in library.functions:
            raise Unknown(f"no function {function} in the modules")
        modules = prepare(function, args.timeout)
        found = theorem(function, modules, args.timeout)
        chosen, notes, same = cases(library, function, found.module, args)
    except Unknown as e:
        print(f"  UNKNOWN: {e}", flush=True)
        return ["UNKNOWN"]
    print(f"  theorem {' '.join(found.names)}", flush=True)
    for other in found.others:
        print(f"  behind it: {other}", flush=True)
    for note in notes:
        print(f"  {note}", flush=True)
    for c in same:
        print(f"  read: WRONG: the parser gives the same function for {c}", flush=True)
    words = ["WRONG"] * len(same)

    def one(case):
        return case, attempt(library, found, case, args.timeout)

    first = one(chosen[0])
    outcomes = []
    if found.stops:
        print(f"  without a change: {'; '.join(sorted(found.stops))}", flush=True)
    with ThreadPoolExecutor(args.jobs) as pool:
        for case, tries in itertools.chain([first], pool.map(one, chosen[1:])):
            for word, seen in tries:
                print(f"  {case.name}: {word}: {seen}", flush=True)
            words += words_of(tries)
            outcomes.append(f"{case.name} {tries[-1][0]}")
    print(f"PTX {function}: {', '.join(outcomes)}", flush=True)
    return words


def read_only(library, functions, args):
    """Only what the parser reads, for all changes of the functions."""

    def one(function):
        try:
            return reads(library, function, args.timeout)[1:]
        except Unknown as e:
            return None, str(e)

    words = []
    with ThreadPoolExecutor(args.jobs) as pool:
        for function, (same, note) in zip(
            functions, pool.map(one, functions), strict=True
        ):
            print(
                f"{function}: {'UNKNOWN: ' if same is None else ''}{note}", flush=True
            )
            for c in same or ():
                print(
                    f"  read: WRONG: the parser gives the same function for {c}",
                    flush=True,
                )
            words.append("UNKNOWN" if same is None else "WRONG" if same else "read")
    return words


def itself(library, function, args):
    """Five defects of the kind that the test is for. All must be reported."""
    print(f"the test itself, with {function}", flush=True)
    text = library.functions[function]
    dead = b"\tmov.b64 \t%rd1, 5;\n"
    # A branch to the next statement. After the end there is a label and no statement.
    branch, ret = b"$L_it:\n\tbra.uni \t$L_go;\n$L_go:\n", b"\tret;\n"
    i = text.rindex(ret)
    longer = text[:i] + dead + branch + ret + b"$L_no:\n" + text[i + len(ret) :]
    modules = [m.replace(text, longer) for m in library.modules]
    changed = Change("dead", i, dead, dead.replace(b"5", b"4"))
    at, jump = i + len(dead), branch[: -len(b"$L_go:\n")]
    around = Change("no end", at, jump, jump.replace(b"$L_go", b"$L_it"))
    out = Change("no statement", at, jump, jump.replace(b"$L_go", b"$L_no"))
    checked = []
    ok = True
    try:
        found = theorem(function, prepare(function, args.timeout), args.timeout)
        holds, seen = run(library, found, function, None, args.timeout)
        if holds != found.names:
            raise Unknown(f"the unchanged text: {seen}")
        first = next(c for c in changes(library, function) if c.kind == "constant")
        # A working fallback must never mask a stale first build.
        twice = Case("change", function, first, True, (first,))
        tries = attempt(library, found, twice, args.timeout, "stale")
        seen = tries[0][1]
        ok &= words_of(tries) == ["UNKNOWN"] and "did not see" in seen
        ok &= summary(words_of(tries))[1] == 2
        checked.append("stale text")
        print(f"  a change that does not come to Lean: {seen}", flush=True)
        with_dead = Library(modules)
        dead_case = Case("dead", function, changed, True)
        [(word, seen)] = attempt(with_dead, found, dead_case, args.timeout)
        ok &= word == "WRONG"
        checked.append("dead statement")
        print(
            f"  a change of a statement that does nothing: {word}: {seen}", flush=True
        )
        tries = attempt(library, found, twice, args.timeout, "limit")
        for word, seen in tries:
            print(
                f"  a limit of Lean, then the same change: {word}: {seen}", flush=True
            )
        said, status = summary(words_of(tries))
        print(f"  the last line for these two: {said}", flush=True)
        ok &= words_of(tries) == ["LIMIT before", "found"] and status == 0
        ok &= said.startswith("1 cases end as they must: 1 found")
        ok &= "place of 1 more at a limit" in said
        checked.append("Lean limit")
        for case in (around, out):
            tries = attempt(
                with_dead, found, Case("", function, case, True, (first,)), args.timeout
            )
            for word, seen in tries:
                print(
                    f"  {case.kind}, then a changed constant: {word}: {seen}",
                    flush=True,
                )
            said, status = summary(words_of(tries))
            print(f"  the last line for these two: {said}", flush=True)
            ok &= words_of(tries) == ["refused before", "found"] and status == 0
            ok &= said.startswith("1 cases end as they must: 1 found")
            ok &= said.endswith("and of 1 more that are refused")
            said, status = summary(words_of(tries[:1]))
            ok &= said.startswith("0 cases end as they must: 0 found") and status == 2
            checked.append(case.kind)
    except Unknown as e:
        print(f"  UNKNOWN: {e}", flush=True)
        return 2
    if not ok:
        print("WRONG: PTX harness failed a control", flush=True)
        return 1
    print(f"PTX controls checked {', '.join(checked)}", flush=True)
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("functions", nargs="*", help=f"default: {' '.join(FIRST)}")
    parser.add_argument(
        "--all", action="store_true", help="each function with a theorem"
    )
    parser.add_argument("--list", action="store_true", help="print them and stop")
    parser.add_argument(
        "--read", action="store_true", help="no proof: only what the parser reads"
    )
    parser.add_argument(
        "--timeout", type=float, default=600, help="seconds for one module"
    )
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--sample", type=int, default=1, help="changed statements")
    parser.add_argument("--kind", help="only this kind of change in a statement")
    args = parse_worker_args(parser)
    library = Library([(ROOT / m).read_bytes() for m in tool.MODULES])
    for file, text in library.files.items():
        if (ROOT / file).read_text() != text:
            sys.exit(f"{file} is not what `tools/ptx64_text.py lean` writes")
    known = [f for f in library.functions if f in candidates()]
    if args.list:
        print("\n".join(known))
        return 0
    if args.read:
        words = read_only(library, args.functions or list(library.functions), args)
        bad, unknown = words.count("WRONG"), words.count("UNKNOWN")
        print(
            f"{len(words)} functions: {bad} with a change that the parser does not see, ",
            end="",
        )
        print(f"{unknown} unknown")
        return 1 if bad else 2 if unknown else 0
    words = []
    if (
        not args.functions
        and not args.all
        and (status := itself(library, FIRST[0], args))
    ):
        return status
    for function in args.functions or (known if args.all else FIRST):
        words += test(library, function, args)
    line, status = summary(words)
    print(line)
    return status


if __name__ == "__main__":
    sys.exit(main())
