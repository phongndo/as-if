"""The text of the PTX math functions as Lean data, and a check that it is the text of the modules.

  python3 -B tools/ptx64_text.py lean     write Library.lean, Library/*.lean and Calls64.lean in
                                          AsIf/GPU/PTX64
  python3 -B tools/ptx64_text.py check    compare these files with kernels/ptx/math64/*.ptx

The proofs take a function as one number, with the first byte of its text in the lowest 8 bits, and
a table as another one. `ptx_function` then makes the kernel of Lean read the instructions. So this
file is trusted for one thing: that the numbers are what the modules say. `check` puts the modules
together again from the Lean files alone, and fails if one of these differs:
- a function or a table, by one byte, and their order;
- what the modules have besides: comments, and exactly the directives and declarations in `REST`;
- the Lean files, if they have one line that does not follow from this data.

Calls64.lean says where the PTX text has the arguments and results of a function, with the tags of
AsIf/X86/Calls64.lean, so that one contract is for all architectures. It is part of the statements of
the theorems, so a wrong one cannot make a proof wrong. It makes it a proof about something else.

It then changes one character of an instruction and of a table, and other places, and fails if a
comparison does not see it. That the modules are what Clang makes from the C code is not needed for
the proofs. `tools/ptx64.py check` looks at that.

The Lean semantics gives a meaning to some texts that PTX leaves undefined or does not allow, such as
a generic load from an address in `.local`. `check` also requires that these modules and the binary32
module have none of the faults that ptx_rules.py lists. That this list is complete is not shown. The
rules are trusted too. Their two named exceptions and the wrong texts that they have to refuse are in
the same file. The numbers of these checks in docs/ptx.md have to be the ones that come out.
"""

import re
import sys
from pathlib import Path

import ptx_rules as rules

ROOT = Path(__file__).resolve().parents[1]
MODULES = ["kernels/ptx/math64/library.ptx", "kernels/ptx/math64/memory.ptx"]
# The rules are checked here too. No theorem is about this module.
BINARY32 = "kernels/ptx/math32/library.ptx"
LEAN = "AsIf/GPU/PTX64/Library"
CALLS = "AsIf/GPU/PTX64/Calls64.lean"
TAGS = "AsIf/X86/Calls64.lean"
# The page has numbers of this check.
PAGE = "docs/ptx.md"
# About as many bytes of text for each Lean file, so that the files build in parallel.
PART = 64000
HEAD = ".version 6.3 .target sm_75 .address_size 64 "
# The tokens of each module that are not in a function or a table.
REST = [
    HEAD + ".extern .func asif_ptx_abort () ; "
    ".extern .func (.param .b64 func_retval0) asif_ptx_calloc "
    "( .param .b64 asif_ptx_calloc_param_0, .param .b64 asif_ptx_calloc_param_1 ) ; "
    ".extern .func asif_ptx_free ( .param .b64 asif_ptx_free_param_0 ) ;",
    HEAD
    + ".extern .func (.param .b64 func_retval0) malloc ( .param .b64 malloc_param_0 ) ; "
    ".extern .func free ( .param .b64 free_param_0 ) ;",
]
OTHER = "the Lean files are not those that `lean` writes"
# A decimal number. With a 0 in front it would be octal (4.5.1): 010 is 8.
N = rules.N
TABLE = re.compile(
    rf"^\.visible \.global \.align ({N}) \.b8 (\w+)\[({N})\] = \{{({N}(?:, {N})*)\}};\n".encode(),
    re.MULTILINE,
)
FUNC = re.compile(
    rb"^(?:\.visible |\.weak )\.func\s*(?:\(\.param [^()]*\)\s*)?(\w+)\([^{;]*\{",
    re.MULTILINE,
)


def number(data):
    return f"0x{int.from_bytes(data, 'little'):x}"


def table(m):
    """A table from its line: name, alignment and bytes. As the PTX manual says in 5.4.4, the values
    can be fewer than the bytes, and the others are zero."""
    values = [int(x) for x in m[4].split(b",")]
    if len(values) > int(m[3]) or max(values) > 255:
        sys.exit(f"{m[2].decode()} has wrong values")
    return m[2].decode(), int(m[1]), bytes(values).ljust(int(m[3]), b"\0")


def split(text):
    """The tables of a module as (name, align, bytes), and its functions as (name, text)."""
    tables = [table(m) for m in TABLE.finditer(text)]
    functions = []
    for m in FUNC.finditer(text):
        end = text.index(b"\n}\n", m.end()) + 3
        functions.append((m[1].decode(), text[m.start() : end]))
    return tables, functions


def imports(names):
    return "".join(f"import {n}\n" for n in names)


NOTE = """The text of the PTX functions as numbers{}. Written by
`python3 -B tools/ptx64_text.py lean`; `check` compares it with the modules in kernels/ptx/math64."""


def words(function, text):
    """Where a function has its arguments and results: (slot, widths) for each word, in order."""
    used = {}
    access = rf"(?:ld|st)\.param(?:\.v(\d))?\.b(\d+)\s[^;]*?\[(\w+)(?:\+({N}))?\]"
    for count, bits, name, off in re.findall(access, text):
        for i in range(int(count or 1)):
            at = int(off or 0) + i * int(bits) // 8
            used.setdefault((name, at // 8), set()).add((at % 8, int(bits)))
    args, results = [], []
    param = rf"\.param (?:\.align {N} )?\.b(\d+) (\w+?)(?:\[({N})\])?[,)\n]"
    for bits, name, size in re.findall(param, text[: text.index("{")]):
        out = name == "func_retval0"
        i = 0 if out else int(name.removeprefix(f"{function}_param_"))
        for k in range(int(size or 8) // 8):
            found = sorted(used.get((name, k), set()) if size else {(0, int(bits))})
            # The numbers of the registers are those of `inSlot` and `retSlot` in Text.lean.
            slot = 131 + 4 * (64 + 2 * k) if out else 8 * i + 2 * k
            (results if out else args).append((slot, found))
    return args, results


def calls_file(functions, tags):
    """Calls64.lean, with the tags of the file for x86-64."""
    known = {}
    entry = r"^/-- `(\w+)(\(.*?\))`\.(.*?) -/\nabbrev (\w+) : Call :=\n(.*?)\n\n"
    for m in re.finditer(entry, tags, re.MULTILINE | re.DOTALL):
        lists = [re.findall(r"\.(\w+)", x) for x in re.findall(r"\[([^\]]*)\]", m[5])]
        known[m[4]] = (" ".join(m[2].split()), "abort" in m[3], *lists[:2])
    out = f"""import AsIf.GPU.PTX64.Lift

/-!
Where the PTX functions have their arguments and results: the registers `inSlot` and `retSlot` of
Text.lean, in the order of the C code. The tags are those of {TAGS}, so a
contract from AsIf/Machine/Math64 serves all architectures. Two numbers of 32 bits that the CPUs
return in one register are two results here. `quits` says that `asif_ptx_abort` can end the thread.
Written by `python3 -B tools/ptx64_text.py lean`.
-/

namespace AsIf.GPU.PTX64

open AsIf.Machine AsIf.Machine.Sym

namespace Calls64

"""
    for name, text in functions:
        if name not in known:
            continue
        shape, aborts, arg_tags, result_tags = known[name]
        args, results = words(name, text.decode())
        if (len(args), len(results)) != (len(arg_tags), len(result_tags)):
            sys.exit(f"{name} has other arguments or results in {TAGS}")
        a, b = [], []
        for (slot, use), tag in zip(args, arg_tags, strict=True):
            if use and use != [(0, 32 if tag in ("half", "s") else 64)]:
                sys.exit(
                    f"{name}: the argument {slot} has the tag {tag}, and the text uses {use}"
                )
            a.append(f"({slot}, .{tag})")
        for (slot, use), tag in zip(results, result_tags, strict=True):
            if tag == "word" and use == [(0, 32), (4, 32)]:
                b += [f"({slot}, .half, 32)", f"({slot + 4}, .half, 32)"]
                continue
            bits = 32 if tag in ("half", "s") else 64
            if use != [(0, bits)]:
                sys.exit(
                    f"{name}: the result {slot} has the tag {tag}, and the text uses {use}"
                )
            b.append(f"({slot}, .{tag}, {bits})")
        more = " (quits := true)" if aborts else ""
        line = f"  .of [{', '.join(a)}] [{', '.join(b)}] g{more}"
        if len(line) > 100:
            first = f"  .of [{', '.join(a)}]"
            if len(first) > 100:
                first = f"  .of [{', '.join(a[:6])},\n    {', '.join(a[6:])}]"
            line = f"{first}\n    [{', '.join(b)}] g{more}"
        out += f"/-- `{name}{shape}`{'. Reaches abort' if aborts else ''}. -/\n"
        out += f"abbrev {name} (g : Call → Sym.Callee) : Spec :=\n{line}\n\n"
    return out + "end Calls64\n\nend AsIf.GPU.PTX64\n"


def lean_files(modules):
    """The Lean files for the modules: name to contents."""
    pieces = [split(m) for m in modules]
    tables = [t for ts, _ in pieces for t in ts]
    functions = [f for _, fs in pieces for f in fs]
    names = [n for n, _, _ in tables]
    parts, size = [[]], 0
    for name, text in functions:
        if size and size + len(text) > PART:
            parts.append([])
            size = 0
        parts[-1].append((name, text))
        size += len(text)
    out = {}
    module = LEAN.replace("/", ".")
    space = "namespace AsIf.GPU.PTX64.Lib\n\n"
    end = "\nend AsIf.GPU.PTX64.Lib\n"
    doc = NOTE.format(": the tables")
    out[f"{LEAN}/Tables.lean"] = (
        f"import AsIf.GPU.PTX64.Machine\n\n/-!\n{doc}\n-/\n\n{space}"
        + "".join(
            f'def {n} : Table := ⟨ptx% "{n}", {a}, {len(d)},\n  {number(d)}⟩\n'
            for n, a, d in tables
        )
        + end
    )
    for i, part in enumerate(parts, 1):
        doc = NOTE.format(f", part {i}")
        body = []
        for name, text in part:
            words = dict.fromkeys(re.findall(r"\w+", text.decode()))
            used = ", ".join(f'ptx% "{w}"' for w in words if w in names)
            body.append(f"ptx_function {name} [{used}] {len(text)}\n  {number(text)}\n")
        out[f"{LEAN}/Parts{i:02}.lean"] = (
            f"import AsIf.GPU.PTX64.Lift\n\n/-!\n{doc}\n-/\n\n{space}"
            + "".join(body)
            + end
        )
    listed = lambda xs: "[\n  " + ",\n  ".join(xs) + "]\n"
    index = imports(
        [f"{module}.Tables"]
        + [f"{module}.Parts{i:02}" for i in range(1, len(parts) + 1)]
    )
    index += f"""
/-!
The PTX modules kernels/ptx/math64/library.ptx and memory.ptx: all functions and tables, in the
order of the text. Written by `python3 -B tools/ptx64_text.py lean`, and compared with the modules
by `check`. `HasMath64 W` says that a module on a GPU has them. `NAME.mem` is for proofs.
-/

{space}def library : List Func := {listed([n for n, _ in functions])}
def tables : List Table := {listed(names)}
/-- The names are different, so a name means one function. -/
theorem library_names : (library.map (·.name)).Nodup := by decide +kernel

end AsIf.GPU.PTX64.Lib

namespace AsIf.GPU.PTX64

/-- The module has all functions and tables of the library. It can have others too. -/
structure HasMath64 (W : World) : Prop where
  find : ∀ f ∈ Lib.library, W.find f.name = some f
  tables : ∀ t ∈ Lib.tables, t ∈ W.tables

theorem find_of_mem {{f : Func}} : ∀ {{l : List Func}}, (l.map (·.name)).Nodup → f ∈ l →
    l.find? (fun g => Nat.beq g.name f.name) = some f
  | g :: l, d, h => by
    rw [List.map_cons, List.nodup_cons] at d
    rw [List.find?_cons]
    rcases List.mem_cons.1 h with rfl | h
    · rw [Nat.beq_refl]
    · have n : Nat.beq g.name f.name = false := Bool.eq_false_iff.2 fun e =>
        d.1 (Nat.eq_of_beq_eq_true e ▸ List.mem_map_of_mem (f := (·.name)) h)
      rw [n]
      exact find_of_mem d.2 h

/-- The library alone is such a module. -/
theorem HasMath64.alone {{W : World}} (l : W.lib = Lib.library) (t : W.tables = Lib.tables) :
    HasMath64 W where
  find := fun f h => by rw [World.find, l]; exact find_of_mem Lib.library_names h
  tables := fun _ h => t ▸ h

end AsIf.GPU.PTX64

{space}"""
    for i, (n, _) in enumerate(functions):
        index += f"theorem {n}.mem : {n} ∈ library :=\n  List.mem_of_getElem? (i := {i}) rfl\n"
    for i, n in enumerate(names):
        index += f"theorem {n}.mem : {n} ∈ tables :=\n  List.mem_of_getElem? (i := {i}) rfl\n"
    out[f"{LEAN}/Module.lean"] = index + end
    # leanchecker takes this name for all modules below it, so the file has only an import.
    out[f"{LEAN}.lean"] = imports([f"{module}.Module"])
    out[CALLS] = calls_file(functions, (ROOT / TAGS).read_text())
    return out


def problems(modules, files):
    """What is wrong with the Lean files, as proofs about the text of the modules."""
    found = []
    tables, functions = [], []
    text = files.get(f"{LEAN}/Tables.lean", "")
    for m in re.finditer(
        r'^def (\w+) : Table := ⟨ptx% "(\w+)", (\d+), (\d+),\n  0x([0-9a-f]+)⟩$',
        text,
        re.MULTILINE,
    ):
        if m[1] != m[2]:
            found.append(f"the table {m[1]} has the name {m[2]}")
        tables.append((m[2], int(m[3]), int(m[5], 16).to_bytes(int(m[4]), "little")))
    for i in range(1, len(files)):
        text = files.get(f"{LEAN}/Parts{i:02}.lean", "")
        for m in re.finditer(
            r"^ptx_function (\w+) \[[^\]\n]*\] (\d+)\n  0x([0-9a-f]+)$",
            text,
            re.MULTILINE,
        ):
            functions.append((m[1], int(m[3], 16).to_bytes(int(m[2]), "little")))
    index = files.get(f"{LEAN}/Module.lean", "")
    for kind, items in (
        ("library : List Func", functions),
        ("tables : List Table", tables),
    ):
        m = re.search(rf"^def {kind} := \[([^\]]*)\]$", index, re.MULTILINE)
        if not m or re.findall(r"\w+", m[1]) != [x[0] for x in items]:
            found.append(f"the list `{kind}` is not that of the files")
    # Take the tables and functions out of the modules, in their order, by their Lean data alone.
    ts, fs = iter(tables), iter(functions)
    t, f = next(ts, None), next(fs, None)
    for path, module, rest in zip(MODULES, modules, REST, strict=True):
        left, at = b"", 0
        while True:
            if t:
                m = TABLE.search(module, at)
                if not m or table(m) != t:
                    break
                i, end = m.span()
            elif f:
                if not re.search(
                    rb"\.func[^;{]*\b" + f[0].encode() + rb"\([^;{]*\{", f[1]
                ):
                    found.append(f"{f[0]} is not the name in its text")
                i = module.find(f[1], at)
                if i < 0:
                    break
                end = i + len(f[1])
            else:
                break
            left += module[at:i] + b"\n"
            at = end
            t, f = (next(ts, None), f) if t else (None, next(fs, None))
        left = re.sub(rb"//[^\n]*", b"", left + module[at:]).decode()
        tokens = lambda s: re.findall(r"[\w.]+|[^\s\w.]", s)
        if tokens(left) != tokens(rest):
            found.append(
                f"{path} has more than the Lean files: {' '.join(left.split())[:200]}"
            )
    if over := t or f:
        found.append(f"{over[0]} is not in the modules, or not in its place")
    if files != lean_files(modules):
        found.append(OTHER)
    return found


def swap(data, old, new):
    if old not in data:
        sys.exit(f"the planted defect has no place: {old}")
    return data.replace(old, new, 1)


def planted(modules, files):
    """Wrong pairs of modules and Lean files, each with its name."""
    lib, mem = modules
    part, tabs, index = (
        f"{LEAN}/Parts01.lean",
        f"{LEAN}/Tables.lean",
        f"{LEAN}/Module.lean",
    )
    for name, old, new in (
        ("an instruction", b"setp.lt.u64", b"setp.lt.s64"),
        (
            "a constant in an instruction",
            b", 18014398509481984;",
            b", 18014398509481985;",
        ),
        ("a table", b"{0, 0, 0, 0, 0, 0, 240, 63,", b"{0, 0, 0, 0, 0, 0, 241, 63,"),
        ("an octal number in a table", b"240, 63,", b"240, 063,"),
        ("an octal size of a table", b"[64] = {", b"[064] = {"),
        ("the alignment of a table", b".global .align 8", b".global .align 4"),
        (
            "a declaration",
            b".extern .func asif_ptx_free",
            b".extern .func asif_ptx_fred",
        ),
    ):
        yield name, [swap(lib, old, new), mem], files
    yield "one more directive", [lib, mem + b".global .b8 x;\n"], files
    first, text = split(lib)[1][0]
    yield "one more function", [lib + swap(text, first.encode(), b"other"), mem], files
    yield "a function that is not in the text", [swap(lib, text, b""), mem], files
    for name, file, data in (
        ("table", tabs, split(lib)[0][0][2]),
        ("function", part, text),
    ):
        digits = number(data)
        other = digits[:-1] + ("1" if digits[-1] != "1" else "2")
        yield (
            f"a digit of a {name} in Lean",
            modules,
            files | {file: swap(files[file], digits, other)},
        )
    shorter = files | {index: swap(files[index], f"  {first},\n", "")}
    yield "a function that is not in the list", modules, shorter


def unsaid(page, sentences):
    """The sentences that the page does not have."""
    page = " ".join(page.split())
    return [s for s in sentences if s not in page]


def main():
    if sys.argv[1:] not in (["lean"], ["check"]):
        sys.exit(__doc__)
    modules = [(ROOT / m).read_bytes() for m in MODULES]
    wanted = lean_files(modules)
    folder = ROOT / LEAN
    if sys.argv[1] == "lean":
        folder.mkdir(exist_ok=True)
        for old in folder.glob("*.lean"):
            if str(old.relative_to(ROOT)) not in wanted:
                sys.exit(f"{old} is not a file of the library")
        for name, text in wanted.items():
            (ROOT / name).write_text(text)
        print(f"wrote {len(wanted)} files")
        return
    paths = [ROOT / f"{LEAN}.lean", ROOT / CALLS, *sorted(folder.glob("*.lean"))]
    files = {str(p.relative_to(ROOT)): p.read_text() for p in paths}
    if found := problems(modules, files):
        sys.exit("\n".join(found))
    count = 0
    for name, ms, fs in planted(modules, files):
        # The other comparisons have to see it, not only the one with what `lean` writes.
        if not set(problems(ms, fs)) - {OTHER}:
            sys.exit(f"the check does not see a planted defect: {name}")
        count += 1
    more = f"{LEAN}/Parts01.lean"
    if problems(modules, files | {more: files[more] + "axiom x : False\n"}) != [OTHER]:
        sys.exit("the check does not see one more line in Lean")
    count += 1
    tables, functions = map(
        sum, zip(*[map(len, split(m)) for m in modules], strict=True)
    )
    print(f"{functions} functions and {tables} tables are the text of the PTX modules")
    print(f"the check sees {count} of {count} planted defects")
    totals, cvta = {}, {}
    for name, texts in (
        ("binary64", modules),
        ("binary32", [(ROOT / BINARY32).read_bytes()]),
    ):
        try:
            found, counts = rules.look([t.decode() for t in texts])
        except rules.Unknown as e:
            sys.exit(f"{name}: {e}")
        if found:
            sys.exit("\n".join(found))
        print(
            "{}: {} functions, {} instructions and {} calls have none of the faults that "
            "ptx_rules.py lists".format(name, *counts)
        )
        seen, n = rules.without_cvta([t.decode() for t in texts])
        if seen != n:
            sys.exit(f"{name}: a mov instead of a cvta is not seen, {seen} of {n}")
        print(f"{name}: a mov instead of one of the {n} cvta is seen each time")
        totals[name], cvta[name] = counts, n
    for name, n in rules.SELECTED.items():
        print(f"except {name}: {n} ld.param through a register")
    for name, registers in rules.UNWRITTEN.items():
        print(f"except {name}: a path does not write {' '.join(registers)}")
    wrong = rules.seen()
    print(f"the rules refuse {wrong} of {len(rules.WRONG)} wrong texts")
    places, idle = rules.unseen()
    if idle:
        sys.exit(f"ptx_rules.py: no wrong text needs the report in the lines {idle}")
    if not rules.unseen(rules.WRONG[:9])[1]:
        sys.exit("the check does not see that most wrong texts are missing")
    print(f"each of the {places} reports in ptx_rules.py is needed for one of them")
    n, steps, calls, apart = totals["binary64"]
    sentences = [
        f"has to see {count} planted defects",
        f"{count} planted defects and {wrong} wrong texts",
        f"the {n} functions with {steps:,} instructions and {calls} calls",
        f"refuse {wrong} wrong texts, each for its own reason",
        f"each of the {places} places in the rules that report a fault",
        f"one of the {wrong} has to notice it",
        f"{cvta['binary64']} in the binary64 modules and {cvta['binary32']} in the binary32 module",
        f"In {apart} of the {calls} call blocks of the binary64 modules, and in "
        "{3} of {2} in the binary32 module".format(*totals["binary32"]),
    ]
    page = " ".join((ROOT / PAGE).read_text().split())
    if missing := unsaid(page, sentences):
        sys.exit(f"{PAGE} does not say: {'; '.join(missing)}")
    if any(unsaid(page.replace(s, ""), sentences) != [s] for s in sentences):
        sys.exit(f"the check does not see that {PAGE} has another number")
    print(f"{PAGE} has the {len(sentences)} sentences with these numbers")


if __name__ == "__main__":
    main()
