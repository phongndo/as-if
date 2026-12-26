"""Check that every public PTX function has its final theorem or is listed as open.

    python3 -B tests/machine/ptx_public.py

Run from the repository root in the pinned shell. AsIf/GPU/PTX64/Math64/Public.lean has the final
theorems, and its last command, `ptx_open`, compares them with the library. The build of that module
is the check. This test looks at the check itself:

- Public.lean imports every module in AsIf/GPU/PTX64/Math64, directly or through another one.
  `ptx_open` sees only the theorems that are imported, so without this it could miss that a function
  is not open any more.
- Changed copies of Public.lean, each with one error, have to fail with the message for this error,
  and an unchanged copy has to pass.
- The reader of the text in Text.lean, Insn.lean and Func.lean is trusted. The kernel computes that
  it refuses the spellings in READER, which PTX does not have or which mean something else there, and
  that it takes the same functions without them. The tracked text has none of them.

It prints the functions that are open, and those whose theorem has the hypothesis `Places`, which is
proved in real/. The copies are in a temporary directory.
"""

import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
import ptx64_text as tool

FOLDER = "AsIf/GPU/PTX64/Math64"
PUBLIC = f"{FOLDER}/Public.lean"
THEOREM = re.compile(
    r"^theorem (as_if_\w+)( \(pl : Places\))? :\s+(Fn₀?) W Lib\.\w+ Specs\.\w+ :=\s+(.*)\n",
    re.MULTILINE,
)
OPEN = re.compile(r"^ptx_open \[([^\]]*)\]", re.MULTILINE)

# what is wrong, the function, and one place in its text with what stands there instead
GUESS, WORD = "asif_m64_cbrt_guess", "asif_m64_atan_word"
READER = [
    ("a decimal with a 0 in front", GUESS, "%rd17, %rd3, 3;", "%rd17, %rd3, 03;"),
    (
        "a decimal of 2^64 or more",
        GUESS,
        "%rd4, %rd3, 52;",
        f"%rd4, %rd3, {2**64 + 52};",
    ),
    ("a register with a 0 in front", GUESS, "%rd17, %rd3, 3;", "%rd17, %rd03, 3;"),
    ("a register without a number", GUESS, "%rd17, %rd3, 3;", "%rd17, %rd, 3;"),
    ("a register of another type", GUESS, ".b64 \t%rd<33>;", ".b32 \t%rd<33>;"),
    ("another declaration", GUESS, ".reg .b64", ".sreg .b64"),
    ("a shared address", WORD, "cvta.local.u64", "cvta.shared.u64"),
    ("a constant address", WORD, "cvta.local.u64", "cvta.const.u64"),
    ("the way back to another space", WORD, "cvta.to.local.u64", "cvta.to.const.u64"),
    ("another pragma", "asif_m64_copy", '"nounroll"', '"other"'),
]


def reached(start, read):
    """The files that `start` imports, directly or not. `read` gives the text of a file or None."""
    seen, todo = set(), [start]
    while todo:
        text = read(todo.pop())
        for name in re.findall(r"^import (\S+)$", text or "", re.MULTILINE):
            file = name.replace(".", "/") + ".lean"
            if file not in seen and read(file) is not None:
                seen.add(file)
                todo.append(file)
    return seen


def not_imported(files, read):
    return sorted(set(files) - reached(PUBLIC, read) - {PUBLIC})


def read(file):
    path = ROOT / file
    return path.read_text(encoding="utf-8") if path.is_file() else None


def lean(text, folder):
    """The output of Lean for a text such as a copy of Public.lean, or None if it accepts it."""
    path = Path(folder) / "Public.lean"
    path.write_text(text, encoding="utf-8")
    run = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", str(path)],
        cwd=ROOT,
        capture_output=True,
        text=True,
        check=False,
    )
    return None if run.returncode == 0 else run.stdout + run.stderr


def swap(text, old, new):
    if text.count(old) != 1:
        sys.exit(f"the planted defect has no single place: {old!r}")
    return text.replace(old, new)


def open_list(text):
    matches = list(OPEN.finditer(text))
    if len(matches) != 1:
        sys.exit(f"{PUBLIC}: expected one ptx_open list, found {len(matches)}")
    return matches[0]


def planted(text, listed):
    """Copies with one error: its name, the copy, and what Lean has to say."""
    # two functions that need neither `System` nor `Places`
    m, other = [m for m in THEOREM.finditer(text) if m[2] is None and m[3] == "Fn₀"][:2]
    name, line = m[1], m[0]

    def names(xs):
        return f"ptx_open [{', '.join(xs)}]"

    old = open_list(text)[0]
    without = swap(text, line, "")
    yield (
        "a theorem is missing",
        without,
        f"{name} has no final theorem and is not listed",
    )
    yield (
        "a function is listed as open that is not",
        swap(without, old, names([name, *listed])),
        f"{name} is listed as open, but all that it needs is proved",
    )
    yield (
        "a function with its theorem is listed",
        swap(text, old, names([name, *listed])),
        f"{name} has its final theorem and is listed",
    )
    for needs, what in (
        ("HFulfils W Lib.asif_m64_copy HSpecs.asif_m64_copy", "about a callee"),
        ("Lib.library.length = 0", "about something else"),
    ):
        yield (
            f"a theorem has a hypothesis {what}",
            swap(text, f"theorem {name} :", f"theorem {name} (_ : {needs}) :"),
            f"Public.{name} has another statement",
        )
    yield (
        "a theorem has Places for no reason",
        swap(text, f"theorem {name} :", f"theorem {name} (_ : Places) :"),
        f"{name} does not need `Places`",
    )
    yield (
        "a theorem assumes System for no reason",
        swap(
            text,
            line,
            f"theorem {name} : Fn W Lib.{name} Specs.{name} := Fn₀.fn ({m[4]})\n",
        ),
        f"{name} does not need `System`",
    )
    yield (
        "a theorem is about another function",
        swap(
            text,
            line,
            f"theorem {name} : Fn₀ W Lib.{other[1]} Specs.{other[1]} :=\n  {other[4]}\n",
        ),
        f"Public.{name} has another statement",
    )
    yield (
        "a name in the list is no function",
        swap(text, old, names(["as_if_nothing_cr", *listed])),
        "as_if_nothing_cr is no public function",
    )
    if listed:
        yield (
            "an open function is not listed",
            swap(text, old, names(listed[1:])),
            f"{listed[0]} has no final theorem and is not listed",
        )


def reader():
    """A Lean file that says of each text in READER that it is refused, and of the text before the
    change that it is known."""
    tables, functions = [], {}
    for module in tool.MODULES:
        found, more = tool.split((ROOT / module).read_bytes())
        tables += [name for name, _, _ in found]
        functions |= dict(more)
    out = ["import AsIf.GPU.PTX64.Func\nopen AsIf.GPU.PTX64\n"]

    def known(name, text, answer):
        used = [t for t in tables if re.search(rf"\b{t}\b", text.decode())]
        names = ", ".join(f'ptx% "{t}"' for t in used)
        out.append(
            f"-- {name}\nexample : (func [{names}] {len(text)} {tool.number(text)}).any Func.known"
            f" = {answer} := by decide +kernel\n"
        )

    for name in sorted({function for _, function, _, _ in READER}):
        known(name, functions[name], "true")
    for wrong, name, old, new in READER:
        known(wrong, swap(functions[name].decode(), old, new).encode(), "false")
    return "\n".join(out)


def main():
    files = [str(p.relative_to(ROOT)) for p in (ROOT / FOLDER).rglob("*.lean")]
    if missing := not_imported(files, read):
        sys.exit("Public.lean does not import " + ", ".join(missing))
    if not not_imported([*files, f"{FOLDER}/Planted.lean"], read):
        sys.exit("the test does not see a module that is not imported")
    built = subprocess.run(
        # not Lake itself: this one drops what lean-beam saved
        [sys.executable, "-B", "tools/lean_build.py", PUBLIC[:-5].replace("/", ".")],
        cwd=ROOT,
        check=False,
    )
    if built.returncode:
        sys.exit("Public.lean does not build")
    text = read(PUBLIC)
    if text is None:
        sys.exit(f"missing {PUBLIC}")
    proofs = [m[0] for m in THEOREM.findall(text)]
    listed = re.findall(r"\w+", open_list(text)[1])
    count = 1
    with tempfile.TemporaryDirectory() as folder:
        if output := lean(text, folder):
            sys.exit(f"an unchanged copy fails:\n{output}")
        for name, copy, message in planted(text, listed):
            output = lean(copy, folder)
            if output is None:
                sys.exit(f"Lean accepts a planted defect: {name}")
            if message not in output:
                sys.exit(f"a planted defect fails for another reason: {name}\n{output}")
            count += 1
        if output := lean(reader(), folder):
            sys.exit(f"the reader of the text takes what it must refuse:\n{output}")
    print(
        f"{len(proofs)} public functions have their final theorem: {' '.join(proofs)}"
    )
    places = [m[0] for m in THEOREM.findall(text) if m[1]]
    print(
        f"{len(places)} of them have the hypothesis Places: {' '.join(places) or 'none'}"
    )
    print(f"{len(listed)} are open: {' '.join(listed) or 'none'}")
    print(f"the check sees {count} of {count} planted defects")
    print(f"the reader refuses {len(READER)} of {len(READER)} wrong texts")


if __name__ == "__main__":
    main()
