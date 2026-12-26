"""The StableHLO texts of kernels/tpu/hlo in Lean: write the files, and compare what Lean has with the texts.

  python3 -B tools/hlo_lean.py write [--width 64|32]    write AsIf/TPU/HLO/Text64 and Text32
  python3 -B tools/hlo_lean.py check [--width 64|32]    compare the files, and the constants of a build

Each function of a text becomes one command `hlo_lift`, which proves what the function computes
(AsIf/TPU/HLO/Exec.lean). The commands are in several files, so that a build works on them at once.
The last file, Text64/Module.lean or Text32/Module.lean, puts the module together and has a theorem for
each public function. Text64.lean and Text32.lean only import it, because `leanchecker` takes their
names for all files in the folder.

`check` does not trust those commands. It reads the constants of the module from the modules that Lean
built, makes the bytes of a text from them, and compares these with the tracked text. It writes the
statement about each public function again, in full names, and Lean has to accept the theorem for it.
Then it changes one character of an operation, of a constant, of a table and of a name in a statement,
and fails if a comparison does not see it.
Run `make proof` first.
"""

import argparse
import re
import subprocess
import sys
import tempfile
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
TEXTS = ROOT / "kernels/tpu/hlo"
LEAN = Path("AsIf/TPU/HLO")
SPACE = "AsIf.TPU.HLO"
# The text of these functions has a loop with a constant number of steps. The theorem after `using`, in
# the given Lean file, says that C never takes more. For asif_tgamma_pos_df this is so only for the
# arguments that its caller has: `hlo_lift` then proves what `Steps.asif_tgamma_pos_df` of that file
# is, and tgammaf_steps is about the caller.
LOOPS = {
    "as_if_fmod_cr": ("Bounds", " using fmod_steps"),
    "as_if_fmodf_cr": ("Bounds", " using fmodf_steps"),
    "asif_m64_pow_tie": ("Bounds", " using pow_tie_steps"),
    "asif_m64_powf_tie": ("Bounds", " using powf_tie_steps"),
    "asif_tgamma_pos_df": ("Bounds32", ""),
    "as_if_tgammaf_cr": ("Bounds32", " using tgammaf_steps"),
    "asif_lgamma_pos_df": ("Bounds32", " using lgamma_pos_df_steps"),
    "asif_e1e_gt_df": ("BoundsSeries", " using e1e_gt_df_steps"),
    "as_if_lambert_w0f_cr": ("BoundsSeries", " using lambert_steps"),
}
# The Lean files that a group needs, apart from Exec.lean and the groups that it calls.
IMPORTS = {
    "Words": [],
    "Soft64": ["SoftFused64", "SoftQuotient64", "SoftSmall64"],
    "Soft32": ["SoftFused32", "SoftQuotient32", "SoftSmall32"],
}
PARTS = 16
# Functions of the 32-bit text that more public functions than this call are in the files Core*.
FEW = 2
WORD = {"!b": ("Bool", ".b"), "!w": ("BitVec 32", ".w"), "!d": ("BitVec 64", ".d")}
NOTE = "/-! Written by `tools/hlo_lean.py` from `{}`. Do not edit. -/"


class Difference(Exception):
    pass


class Function:
    def __init__(self, text):
        self.text = text
        m = re.match(
            r"func\.func private @(\w+)\((.*?)\) -> (?:\((.*?)\)|(\S+)) \{\n", text
        )
        if not m or not text.endswith("\n}\n") or '"#' in text:
            raise Difference(f"not a function: {text[:80]!r}")
        self.name = m[1]
        self.arguments = [a.split(": ")[1] for a in m[2].split(", ")] if m[2] else []
        self.results = (m[3] or m[4]).split(", ")
        self.calls = list(dict.fromkeys(re.findall(r"func\.call @(\w+)", text)))
        self.size = text.count("\n")


class Module:
    """A text: the lines of comment, the head and the functions, in order."""

    def __init__(self, path):
        text = path.read_text()
        self.path, self.width = path, int(path.stem[-2:])
        comment = re.match(r"(?://.*\n)+", text)
        self.comment = comment[0] if comment else ""
        self.body = text[len(self.comment) :]
        self.head, *functions = self.body.split("\nfunc.func ")
        self.functions = {}
        for f in functions:
            f = Function("func.func " + f + ("" if f.endswith("}\n") else "\n"))
            if f.name in self.functions:
                raise Difference(f"{path.name}: two functions {f.name}")
            for g in f.calls:
                if g not in self.functions:
                    raise Difference(
                        f"{path.name}: {f.name} calls {g}, which does not come before it"
                    )
            self.functions[f.name] = f
        if join(self.head, [f.text for f in self.functions.values()]) != self.body:
            raise Difference(f"{path.name} is not a head and functions")

    def reach(self):
        """For each function, all functions that it needs, and itself."""
        needs = {}
        for f in self.functions.values():
            needs[f.name] = {f.name}.union(*(needs[g] for g in f.calls))
        return needs

    def public(self):
        return [f for f in self.functions.values() if f.name.startswith("as_if_")]


def join(head, functions):
    return head + "".join("\n" + f for f in functions)


# The functions of each file.


def definitions(path):
    return re.findall(r"^def (\w+)", path.read_text(), re.MULTILINE)


def tool(name):
    """The file of an arithmetic function, which has no definition in the C sources."""
    if name.startswith(("u128_", "u64_")):
        return "Words"
    if name.startswith("soft32_"):
        return "Soft32"
    return "Soft64" if name.startswith("soft_") else None


def groups64(module):
    """One file for each Lean file of the C functions."""
    where = {
        name: path.stem
        for path in sorted((ROOT / "AsIf/Math64/Source").glob("*.lean"))
        for name in definitions(path)
    }
    group = {}
    for name in module.functions:
        # `f_7` is `f` with an argument that is a number.
        known = [d for d in where if name == d or name.startswith(d + "_")]
        group[name] = tool(name) or where[max(known, key=len)]
    # Two files that need each other: what the other one calls goes to a file of its own.
    needs, early = module.reach(), set()
    for name in module.functions:
        for low in needs[name]:
            for x in needs[low]:
                if group[x] == group[name] != group[low]:
                    early.add(x)
    early = {
        x for y in early for x in needs[y] if group[x] == group[y]
    }  # and what they call
    sources = {g: [f"AsIf.Math64.Source.{g}"] for g in where.values()}
    result = {}
    for name, g in group.items():
        result[name] = g + "Core" if name in early else g
        sources[g + "Core"] = sources.get(g, [])
    return result, sources


def groups32(module):
    """All C functions are in one Lean file. So the functions that many need come first, and the rest
    is in files of similar size that do not need each other."""
    needs, public = module.reach(), [f.name for f in module.public()]
    users = {n: [p for p in public if n in needs[p]] for n in module.functions}
    group, core = {}, []
    for name in module.functions:
        if tool(name):
            group[name] = tool(name)
        elif len(users[name]) > FEW:
            core.append(name)
    core = [n for n in module.functions if n in set().union(*(needs[c] for c in core))]
    core = [n for n in core if n not in group]
    size = {n: f.size for n, f in module.functions.items()}
    limit = sum(size.values()) / PARTS
    total = 0
    for name in core:
        group[name] = f"Core{1 + int(total // limit)}"
        total += size[name]
    # Public functions that share another function are in one file.
    leader = {p: p for p in public}

    def find(p):
        while leader[p] != p:
            p = leader[p]
        return p

    for name in module.functions:
        if name not in group:
            for p in users[name][1:]:
                leader[find(p)] = find(users[name][0])
    parts = {}
    for name in module.functions:
        if name not in group:
            parts.setdefault(find(users[name][0]), []).append(name)
    bins = [[] for _ in range(PARTS - len(set(group.values())))]
    for part in sorted(parts.values(), key=lambda p: -sum(size[n] for n in p)):
        min(bins, key=lambda b: sum(size[n] for n in b)).extend(part)
    order = {n: i for i, n in enumerate(module.functions)}
    for i, part in enumerate(
        sorted(filter(None, bins), key=lambda b: min(order[n] for n in b)), 1
    ):
        group |= {name: f"Parts{i:02}" for name in part}  # fmt: skip
    return group, {g: ["AsIf.MathCore.Source"] for g in group.values()}


def files(module):
    """The path and the text of each file that Lean gets."""
    group, sources = {64: groups64, 32: groups32}[module.width](module)
    space = f"Text{module.width}"
    source = f"kernels/tpu/hlo/{module.path.name}"
    result, called = {}, {}
    for g in dict.fromkeys(group.values()):
        inside = [f for n, f in module.functions.items() if group[n] == g]
        called[g] = sorted({group[c] for f in inside for c in f.calls} - {g})
        soft = [f"{SPACE}.{m}" for m in IMPORTS[g]] if g in IMPORTS else sources[g]
        imports = [*soft, f"{SPACE}.Exec", *(f"{SPACE}.{space}.{c}" for c in called[g])]
        imports += {f"{SPACE}.{LOOPS[f.name][0]}" for f in inside if f.name in LOOPS}
        lines = [f"import {m}" for m in sorted(imports)]
        lines += ["", NOTE.format(source), "", "set_option maxRecDepth 100000", ""]
        lines += [f"namespace {SPACE}", ""]
        for f in inside:
            _, using = LOOPS.get(f.name, ("", ""))
            lines += [f'hlo_lift {space} r#"{f.text}"#{using}', ""]
        result[LEAN / space / f"{g}.lean"] = "\n".join([*lines, f"end {SPACE}", ""])
    done = set()
    while left := [g for g in called if g not in done]:
        ready = [g for g in left if set(called[g]) <= done]
        if not ready:
            raise Difference(f"the files {left} need each other")
        done |= set(ready)
    result[LEAN / space / "Module.lean"] = last(module, space, source, called)
    result[LEAN / f"{space}.lean"] = f"import {SPACE}.{space}.Module\n"
    return result


def theorem(module, space, f):
    """What the text of a public function computes, in the words of its Lean definition."""
    core = {64: "Math64", 32: "MathCore"}[module.width]
    number = re.fullmatch(r"(as_if_\w+_cr)_(\d+)", f.name)
    names = ["x", "y", "z"][: len(f.arguments)]
    types = [WORD[t][0] for t in f.arguments]
    if len(set(types)) != 1:
        raise Difference(f"the arguments of {f.name}")
    given = ", ".join(f"{WORD[t][1]} {x}" for t, x in zip(f.arguments, names))
    value = " ".join([f"{core}.{number[1]} {number[2]}" if number else f"{core}.{f.name}", *names])  # fmt: skip
    run = f'run E {space}.module (txt% "@{f.name}") [{given}] ='
    head = f"theorem {f.name}_text (E : Free) ({' '.join(names)} : {types[0]}) :"
    has = f"{space}.{f.name}"
    if number:
        flag, word = f.results
        if flag != "!b":
            raise Difference(f"the results of {f.name}")
        return [
            f"{head} ∃ b v,",
            f"    {run} some [.b b, {WORD[word][1]} v] ∧",
            f"      {value} = opt b v :=",
            f"  ⟨_, _, {has}.computes E {' '.join(names)}, {has}.eq {' '.join(names)}⟩",
            "",
        ]
    [word] = f.results
    return [
        head,
        f"    {run}",
        f"      some [{WORD[word][1]} ({value})] := by",
        f"  rw [{has}.eq]",
        f"  exact {has}.computes E {' '.join(names)}",
        "",
    ]


def last(module, space, source, groups):
    lines = [f"import {m}" for m in sorted(f"{SPACE}.{space}.{g}" for g in groups)]
    lines += [
        "",
        "/-!",
        f"The module of `{source}`, and what its public functions compute in each lane.",
        "Written by `tools/hlo_lean.py`. Do not edit.",
        "",
        "`run E M g a` is what the text says about the function `g` of the module `M` for the arguments",
        "`a` (Sem.lean), for every choice `E` of what StableHLO leaves open. An `Option` is a flag and a",
        "word, and the word counts if the flag is set.",
        "-/",
        "",
        "set_option maxRecDepth 100000",
        "",
        f"namespace {SPACE}",
        "",
        f'hlo_library {space} r#"{module.head}"# [',
        "  " + ",\n  ".join(module.functions) + "]",
        "",
    ]
    for f in module.public():
        lines += theorem(module, space, f)
    return "\n".join([*lines, f"end {SPACE}", ""])


# The comparison with what Lean built.

READER = """import AsIf.TPU.HLO.Text%d
open Lean Elab Command

/-- A number that is written as such. -/
def number : Expr → Except String Nat
  | .lit (.natVal n) => .ok n
  | .app (.app (.app (.const ``OfNat.ofNat _) (.const ``Nat _)) (.lit (.natVal n)))
      (.app (.const ``instOfNatNat _) (.lit (.natVal m))) =>
    if n = m then .ok n else .error "an instance"
  | e => .error s!"not a number: {e}"

/-- The elements of a list that is written as such. -/
def elements (type : Expr) : Expr → Except String (List Expr)
  | .app (.const ``List.nil _) t => if t == type then .ok [] else .error "a type"
  | .app (.app (.app (.const ``List.cons _) t) x) l => do
    unless t == type do throw "a type"
    return x :: (← elements type l)
  | e => .error s!"not a list: {e}"

/-- The value of a constant that is defined with the type `type`. -/
def value (env : Environment) (type : Expr) : Expr → Except String Expr
  | .const n [] => match env.find? n with
    | some (.defnInfo d) => if d.type == type then .ok d.value else .error s!"the type of {n}"
    | _ => .error s!"no definition {n}"
  | e => .error s!"not a constant: {e}"

def numbers (env : Environment) (e : Expr) : Except String (List Nat) := do
  let nat := mkConst ``Nat
  (← elements nat (← value env (mkApp (.const ``List [.zero]) nat) e)).mapM number

def texts (env : Environment) (module : Name) : Except String (List (List Nat)) := do
  let v ← value env (mkConst ``AsIf.TPU.HLO.Module) (.const module [])
  let .app (.app (.const ``AsIf.TPU.HLO.Module.mk _) head) functions := v | throw "not a module"
  let text := mkApp (.const ``List [.zero]) (mkConst ``Nat)
  return (← numbers env head) :: (← (← elements text functions).mapM (numbers env))

run_cmd do
  match texts (← getEnv) `AsIf.TPU.HLO.Text%d.module with
  | .ok l => for t in l do IO.println s!"text {" ".intercalate (t.map toString)}"
  | .error e => throwError e
"""

STATEMENT = """import AsIf.TPU.HLO.Text%d
open Lean Meta Elab Command

/-- The theorem `n` says `t`, up to abbreviations, and uses only the usual axioms. -/
elab "says " n:ident t:term : command => liftTermElabM do
  let n := n.getId
  let some (.thmInfo i) := (← getEnv).find? n | throwError "no theorem {n}"
  let t ← Term.elabType t
  Term.synthesizeSyntheticMVarsNoPostponing
  unless ← withReducible (isDefEq (← instantiateMVars t) i.type) do throwError "{n} says {i.type}"
  for a in ← collectAxioms n do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "{n} uses {a}"
  logInfo m!"{n} as it has to be"

"""


def lean(width, text):
    """The output of a Lean program that imports the text of this width."""
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "Read.lean"
        path.write_text(text)
        command = ["lake", "env", "lean", path]
        done = subprocess.run(
            command, cwd=ROOT, capture_output=True, text=True, check=False
        )
    if done.returncode:
        raise Difference(f"Lean on Text{width}: {(done.stdout + done.stderr)[-2000:]}")
    return done.stdout


def statement(module, f, name=None):
    """What the theorem about a public function has to say, in full names."""
    space = "_root_.AsIf.TPU.HLO"
    core = {64: "_root_.AsIf.Math64", 32: "_root_.AsIf.MathCore"}[module.width]
    number = re.fullmatch(r"(as_if_\w+_cr)_(\d+)", f.name)
    names = ["x", "y", "z"][: len(f.arguments)]

    def value(t, x):
        return f"{space}.Val{WORD[t][1]} {x}"

    left = (
        f"{space}.run E {space}.Text{module.width}.module "
        f"{int.from_bytes(('@' + (name or f.name)).encode(), 'big')} "
        f"[{', '.join(map(value, f.arguments, names))}]"
    )
    given = "".join(f" ({x} : {WORD[t][0]})" for t, x in zip(f.arguments, names))
    head = f"∀ (E : {space}.Free){given}, "
    if not number:
        c = " ".join([f"{core}.{f.name}", *names])
        return f"{head}{left} = some [{value(f.results[0], f'({c})')}]"
    c = " ".join([f"{core}.{number[1]} {number[2]}", *names])
    word = f.results[1]
    return (
        f"{head}∃ (b : Bool) (v : {WORD[word][0]}), {left} = some [{value('!b', 'b')}, {value(word, 'v')}] ∧ "
        f"{c} = {space}.opt b v"
    )


def compare_theorems(module, name=None):
    """Lean has the theorem of each public function with that statement. `name` is a wrong name for the
    first one."""
    public = module.public()[: 1 if name else None]
    lines = [
        f"says {SPACE}.{f.name}_text ({statement(module, f, name)})" for f in public
    ]
    output = lean(module.width, STATEMENT % module.width + "\n".join(lines) + "\n")
    if output.count(" as it has to be") != len(public):
        raise Difference(f"Lean did not compare each theorem: {output[-2000:]}")
    return len(public)


def built(width):
    """The head and the functions of the module that Lean built, as bytes."""
    result = []
    for line in lean(width, READER % (width, width)).splitlines():
        kind, *numbers = line.split(" ")
        if kind != "text" or not numbers:
            raise Difference(f"a line of the reader: {line[:80]!r}")
        *full, end = map(int, numbers)
        # Each number has 64 bytes, the first one lowest. The last one ends with its highest byte.
        if any(n.bit_length() <= 63 * 8 or n >> 64 * 8 for n in full) or not end:
            raise Difference(f"a number of text {len(result)} does not have 64 bytes")
        parts = [n.to_bytes(64, "little") for n in full]
        result.append(
            b"".join(parts) + end.to_bytes((end.bit_length() + 7) // 8, "little")
        )
    return result


def compare(texts, path):
    """The bytes that Lean has are those of the text without its lines of comment."""
    text = re.sub(rb"\A(?://.*\n)+", b"", path.read_bytes())
    ours = join_bytes(texts)
    if ours != text:
        at = next(
            (i for i, (a, b) in enumerate(zip(ours, text)) if a != b),
            min(len(ours), len(text)),
        )
        line = text[:at].count(b"\n") + 1
        raise Difference(f"{path.name} differs from the build in line {line} after the comment")  # fmt: skip


def join_bytes(texts):
    head, *functions = texts
    return head + b"".join(b"\n" + f for f in functions)


def compare_files(written, module, root=ROOT):
    """The tracked files are those that `write` makes, and there are no others."""
    folder = root / LEAN / f"Text{module.width}"
    found = {p.relative_to(root) for p in folder.glob("**/*") if p.is_file()}
    if extra := sorted(map(str, found - set(written))):
        raise Difference(f"nobody writes {', '.join(extra)}")
    for path, text in written.items():
        if not (root / path).exists():
            raise Difference(f"there is no {path}")
        if (root / path).read_text() != text:
            raise Difference(f"{path} differs from what `write` makes")


def planted(text):
    """The text with one other character in an operation, in a constant and in a table."""
    for what, pattern in (
        ("an operation", r"stablehlo\.compare L(T), .*UNSIGNED"),
        ("a constant", r"dense<0x[0-9a-f]*([0-9a-f])> : ![wd]"),
        ("a table", r"dense<\[0x[0-9a-f]*, 0x[0-9a-f]*([0-9a-f]),"),
    ):
        old = list(re.finditer(pattern, text))
        old = old[len(old) // 2]
        new = "E" if old[1] == "T" else f"{int(old[1], 16) ^ 1:x}"
        yield what, text[: old.start(1)] + new + text[old.end(1) :]


def refused(test, *arguments):
    try:
        test(*arguments)
    except Difference as why:
        return str(why)
    return ""


def check(path, root=ROOT):
    module = Module(path)
    written = files(module)
    compare_files(written, module, root)
    texts = built(module.width)
    compare(texts, path)
    count = compare_theorems(module)
    why = refused(compare_theorems, module, "as_if_other_cr")
    if " says " not in why:
        raise Difference(f"{path.name}: nobody saw a theorem about another function")
    print(f"{path.name}: planted another name in a statement: {why.split(': ', 3)[-1].splitlines()[0]}")  # fmt: skip
    text = path.read_text()
    with tempfile.TemporaryDirectory() as tmp:
        copy = Path(tmp) / path.name
        for what, changed in planted(text):
            if sum(a != b for a, b in zip(text, changed)) != 1 or len(text) != len(changed):  # fmt: skip
                raise Difference(f"the change of {what} is not one character")
            copy.write_text(changed)
            for test, given in (
                (compare, (texts, copy)),
                (lambda: compare_files(written_from(copy), module, root), ()),
            ):
                why = refused(test, *given)
                if not why:
                    raise Difference(f"{path.name}: nobody saw a change of {what}")
                print(f"{path.name}: planted a change of {what}: {why}")
    size = sum(map(len, texts))
    print(f"{path.name}: {len(texts) - 1} functions and the head, {size} bytes, are in the build with "
          f"{count} theorems, and {len(written)} files are as written")  # fmt: skip


def written_from(path):
    return files(Module(path))


def write(path, root=ROOT):
    module = Module(path)
    written = files(module)
    folder = root / LEAN / f"Text{module.width}"
    folder.mkdir(parents=True, exist_ok=True)
    for old in folder.glob("*.lean"):
        if old.relative_to(root) not in written:
            old.unlink()
    for name, text in written.items():
        if not (root / name).exists() or (root / name).read_text() != text:
            (root / name).write_text(text)
    lines = Counter()
    for name, text in written.items():
        lines[name.stem] = text.count("\n")
    most, count = lines.most_common(1)[0]
    print(f"{path.name}: {len(module.functions)} functions in {len(written)} files, at most {count} lines ({most})")  # fmt: skip


def main():
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument("command", choices=("write", "check"))
    parser.add_argument("--width", type=int, choices=(64, 32), action="append")
    parser.add_argument(
        "--texts", type=Path, default=TEXTS, help="the folder with the texts"
    )
    parser.add_argument(
        "--root", type=Path, default=ROOT, help="the checkout to write or compare"
    )
    args = parser.parse_args()
    try:
        for width in args.width or (64, 32):
            {"write": write, "check": check}[args.command](
                args.texts / f"math{width}.mlir", args.root
            )
    except Difference as problem:
        sys.exit(str(problem))


if __name__ == "__main__":
    main()
