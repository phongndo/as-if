"""The tracked StableHLO texts of kernels/tpu/hlo.

  python3 -B tools/hlo64.py build     write them with kernels/tpu/math64_hlo.py and math32_hlo.py
  python3 -B tools/hlo64.py check     write them again, compare, and read each line against the subset
  python3 -B tools/hlo64.py planted   change one operation, then one constant, and see `check` fail
  python3 -B tools/hlo64.py forms     the forms of operations with their numbers
  python3 -B tools/hlo64.py evidence  what the archived device runs say about these texts

The reader knows the few forms that docs/hlo.md lists and refuses everything else, so no operation
with a floating-point type, no reduction and no custom call can get into a text.
"""

import argparse
import copy
import hashlib
import json
import re
import sys
import tempfile
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "kernels/tpu/hlo"
sys.path.insert(0, str(ROOT / "kernels/tpu"))
import math32_hlo  # ty: ignore[import-not-found]
import math64_hlo  # ty: ignore[import-not-found]

TEXTS = {"math64.mlir": math64_hlo.generate, "math32.mlir": math32_hlo.generate}

T = r"!([bwdsl])"
V = r"%(?:arg\d+|\d+(?:#\d+)?|s\d+_\d+)"
N = r"(?:\d+|0x[0-9a-f]+)"
WORD = r"!([wd])"
# One line of a function each. The groups are the letters of the types that a form may vary in.
FORMS = {
    "constant": rf"%\d+ = stablehlo\.constant dense<{N}> : {T}",
    "constant of a flag": r"%\d+ = stablehlo\.constant dense<(?:true|false)> : !(b)",
    "constant of a counter": rf"%\d+ = stablehlo\.constant dense<{N}> : tensor<i32>",
    "table": rf"%\d+ = stablehlo\.constant dense<\[{N}(?:, {N})*\]> : tensor<\d+xui(32|64)>",
    "add subtract multiply divide remainder": rf"%\d+ = stablehlo\.(add|subtract|multiply|divide|remainder) {V}, {V} : {WORD}",
    "and or xor": rf"%\d+ = stablehlo\.(and|or|xor) {V}, {V} : !([bwd])",
    "not": rf"%\d+ = stablehlo\.not {V} : !([bwd])",
    "shift": rf"%\d+ = stablehlo\.(shift_left|shift_right_logical) {V}, {V} : {WORD}",
    "arithmetic shift": rf"%\d+ = stablehlo\.shift_right_arithmetic {V}, {V} : !([sl])",
    "count_leading_zeros": rf"%\d+ = stablehlo\.count_leading_zeros {V} : {WORD}",
    "compare": rf"%\d+ = stablehlo\.compare (EQ|NE|LT|LE), {V}, {V}, UNSIGNED : \(!([bwd]), !\2\) -> !b",
    "signed compare": rf"%\d+ = stablehlo\.compare (LT|LE), {V}, {V}, SIGNED : \(!([sl]), !\2\) -> !b",
    "select": rf"%\d+ = stablehlo\.select {V}, {V}, {V} : !b, !([bwd])",
    "convert": rf"%\d+ = stablehlo\.convert {V} : \(!([bwsd])\) -> !([wdl])",
    "bitcast_convert": rf"%\d+ = stablehlo\.bitcast_convert {V} : \(!([wsdl])\) -> !([wsdl])",
    "reshape": rf"%\d+ = stablehlo\.reshape {V} : \({WORD}\) -> !(?:\1)1",
    "gather": rf'%\d+ = "stablehlo\.gather"\({V}, {V}\) <\{{dimension_numbers = #row, '
    rf"slice_sizes = array<i64: 1>\}}> : \(tensor<\d+xui(?:32|64)>, {WORD}1\) -> {WORD}",
    "call": rf"%\d+(?::\d+)? = func\.call @\w+\((?:{V}(?:, {V})*)?\) : \((?:{T}(?:, {T})*)?\) -> (?:{T}|\({T}(?:, {T})+\))",
    "while": rf"%\d+:\d+ = stablehlo\.while\(%s\d+_\d+ = {V}(?:, %s\d+_\d+ = {V})*\) : tensor<i32>(?:, {T})*",
    "compare of a counter": rf"%\d+ = stablehlo\.compare LT, {V}, {V}, SIGNED : \(tensor<i32>, tensor<i32>\) -> tensor<i1>",
    "add of a counter": rf"%\d+ = stablehlo\.add {V}, {V} : tensor<i32>",
    "end of a condition": rf"stablehlo\.return {V} : tensor<i1>",
    "end of a step": rf"stablehlo\.return {V}(?:, {V})* : tensor<i32>(?:, {T})*",
    "end of a function": rf"return {V}(?:, {V})* : {T}(?:, {T})*",
    "start of a function": rf"func\.func private @\w+\((?:%arg\d+: {T}(?:, %arg\d+: {T})*)?\) -> (?:{T}|\({T}(?:, {T})+\)) \{{",
    "cond do end": r"cond \{|\} do \{|\}",
}
HEAD = [
    r"(// .*\n)+",
    *(
        rf"!{a} = tensor<(\d+)x{t}>\n"
        for a, t in (
            ("b", "i1"),
            ("w", "ui32"),
            ("d", "ui64"),
            ("s", "i32"),
            ("l", "i64"),
        )
    ),
    r"!w1 = tensor<(\d+)x1xui32>\n",
    r"!d1 = tensor<(\d+)x1xui64>\n",
    r"#row = #stablehlo\.gather<collapsed_slice_dims = \[0\], start_index_map = \[0\], index_vector_dim = 1>\n",
]
PATTERNS = {name: re.compile(p) for name, p in FORMS.items()}


def read(name, text, count):
    """Every line has one of the forms. Returns what is wrong."""
    head = re.match("".join(HEAD), text)
    if not head or len(set(head.groups()[1:])) != 1:
        return [f"{name}: the head"]
    wrong = []
    start = text[: head.end()].count("\n") + 1
    for i, line in enumerate(text[head.end() :].splitlines(), start):
        s = line.strip()
        if not s:
            continue
        for form, pattern in PATTERNS.items():
            if pattern.fullmatch(s):
                kind = re.search(r"(?:stablehlo|func)\.(\w+)", s)
                label = kind[1] if kind else form
                types = (
                    re.sub(
                        r"%[\w#]+|0x[0-9a-f]+|\d+(?=>|x)|@\w+", "", s.split(" : ", 1)[1]
                    )
                    if " : " in s
                    else ""
                )
                if form in ("call", "while", "table") or form.startswith(
                    ("start", "end")
                ):
                    types = ""
                direction = re.search(r"compare (\w+)", s)
                count[
                    f"{form}: {label}{' ' + direction[1] if direction else ''} {types}".strip()
                ] += 1
                break
        else:
            wrong.append(f"{name}:{i}: no form of the subset: {s[:120]}")
    return wrong


def check(folder, count=None):
    """What is wrong with the files of a folder, compared with what the generators write now."""
    wrong = []
    for name, generate in TEXTS.items():
        path = folder / name
        if not path.exists():
            wrong.append(f"{name}: missing")
            continue
        text = path.read_text()
        wrong += read(name, text, Counter() if count is None else count)
        fresh = generate()
        if text != fresh:
            a, b = text.splitlines(), fresh.splitlines()
            i = next(
                (i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b))
            )
            wrong.append(f"{name}:{i + 1}: not what the generator writes")
    wrong += [
        f"{p.name}: not written by a generator"
        for p in folder.glob("*")
        if p.name not in TEXTS
    ]
    return wrong


def planted():
    """One operation, one constant, one line outside the subset: each has to be noticed."""
    changes = [
        ("math64.mlir", "stablehlo.subtract", "stablehlo.add", "an operation"),
        (
            "math64.mlir",
            "dense<0x7ff0000000000000>",
            "dense<0x7ff0000000000001>",
            "a constant",
        ),
        (
            "math32.mlir",
            "stablehlo.shift_right_logical",
            "stablehlo.shift_left",
            "an operation",
        ),
        ("math32.mlir", "dense<[0x", "dense<[0x1", "an entry of a table"),
    ]
    bad = []
    for name, old, new, what in changes:
        with tempfile.TemporaryDirectory() as tmp:
            for other in TEXTS:
                text = (OUT / other).read_text()
                if other == name:
                    at = text.index(old, len(text) // 2)
                    text = text[:at] + new + text[at + len(old) :]
                (Path(tmp) / other).write_text(text)
            found = check(Path(tmp))
        print(f"{name}, {what} changed: {found[0] if found else 'NOT NOTICED'}")
        bad += [] if found else [what]
    # The reader alone, without the comparison.
    text = (OUT / "math64.mlir").read_text()
    float_op = text.replace("stablehlo.subtract", "stablehlo.power", 1)
    found = read("math64.mlir", float_op, Counter())
    print(f"an operation outside the subset: {found[0] if found else 'NOT NOTICED'}")
    return bad or not found


PLANTED = "planted: constant, bit, wrong, open"


def reports():
    return {
        path.name: json.loads(path.read_text())
        for path in sorted((ROOT / "tests/oracle/evidence").glob("tpu-hlo-*.json"))
    }


def evidence(runs, page, say=print):
    """The archived runs: each has to be about the tracked texts and without a wrong row.

    Of the runs `functions`, `math64` and `math32` each has to name the functions that it did not run.
    A planted constant has to give a wrong row in every function that the page says it was tried on.
    The table of docs/hlo.md has to have the numbers of the reports."""
    now = {
        name: hashlib.sha256((OUT / name).read_bytes()).hexdigest() for name in TEXTS
    }
    public = {
        name: {
            re.sub(r"_(\d+)$", r".\1", f.removesuffix("_cr").replace("_cr_", "_"))
            for f in re.findall(
                r"^func\.func private @as_if_(\w+)\(",
                (OUT / name).read_text(),
                re.MULTILINE,
            )
        }
        for name in TEXTS
    }
    wrong = []
    for file, run in runs.items():
        wrong += [f"{file}: another {n}" for n in TEXTS if run["files"][n] != now[n]]
        total = Counter()
        kind = file.split("-")[2]
        for name, row in run["modules"].items():
            tried = kind in ("parts", "math64", "math32") or (
                kind == "functions" and row["operations"] <= 20000
            )
            if tried or PLANTED in row:
                if not any(w for _, _, w, _ in row.get(PLANTED, [])):
                    wrong.append(f"{file}: {name}: no planted constant was seen")
            if "error" in row:
                wrong.append(f"{file}: {name}: {row['error'][:80]}")
            for part, got in row.get("parts", {}).items():
                total[part] += got["rows"]
                total[f"{part}, left open"] += got["open"]
                if got["wrong"]:
                    wrong.append(f"{file}: {name}: {got['wrong']} wrong rows")
                if part == "all 2^32":
                    total["functions on all inputs"] += 1
                    if got["rows"] != 1 << 32 or got["open"]:
                        wrong.append(f"{file}: {name}: not all inputs")
        if kind != "exhaustive":
            cells = [f"{total[k]:,}" if total[k] else "" for k in ("edges", "hard", "random")]
            still = sum(n for k, n in total.items() if k.endswith(", left open"))
            line = f"| {' | '.join(cells)} | 0 | {still:,} |"
            if not any(file in x and x.endswith(line) for x in page.splitlines()):
                wrong.append(f"docs/hlo.md: no row for {file} that ends with {line}")
        need = public.get(f"{kind}.mlir") or (
            set().union(*public.values()) if kind == "functions" else set()
        )
        left = need - set(run["modules"])
        silent = left - {n for names in run["not run"].values() for n in names}
        wrong += [
            f"{file}: {n}: no row, and no word about it" for n in sorted(silent)
        ]
        if left:
            say(f"{file}: did not run {' '.join(sorted(left))}")
        rows = ", ".join(f"{k}: {v:,}" for k, v in total.items() if v)
        say(
            f"{file}: {run['environment']['device']}, {len(run['modules'])} functions. {rows}"
        )
    return wrong


def refused(runs, page):
    """Changed reports and a changed page, each of which `evidence` has to refuse for its own reason."""
    name = "tpu-hlo-functions-v5e1.json"

    def seen(run):
        for row in run["modules"].values():
            row[PLANTED] = [[c, b, 0, o] for c, b, _, o in row.get(PLANTED, [])]

    def none(run):
        for row in run["modules"].values():
            row.pop(PLANTED, None)

    def row(run):
        next(iter(run["modules"].values()))["parts"]["random"]["wrong"] = 1

    def count(run):
        next(iter(run["modules"].values()))["parts"]["random"]["rows"] += 1

    cases = {
        "a run whose planted constants were not seen": (seen, "no planted constant"),
        "a run without planted constants": (none, "no planted constant"),
        "one wrong row": (row, "1 wrong rows"),
        "a count that the page does not have": (count, "docs/hlo.md: no row"),
    }
    good = True
    for what, (change, reason) in cases.items():
        changed = copy.deepcopy(runs)
        change(changed[name])
        found = any(reason in x for x in evidence(changed, page, lambda _: None))
        print(f"{'refused' if found else 'NOT REFUSED'}: {what}")
        good &= found
    return good


def main():
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument(
        "command", choices=("build", "check", "planted", "forms", "evidence")
    )
    command = parser.parse_args().command
    if command == "build":
        OUT.mkdir(parents=True, exist_ok=True)
        for name, generate in TEXTS.items():
            text = generate()
            (OUT / name).write_text(text)
            print(
                f"{name}: {text.count('func.func')} functions, {text.count(chr(10))} lines"
            )
        return 0
    if command == "planted":
        return int(bool(planted()))
    if command == "evidence":
        runs, page = reports(), (ROOT / "docs/hlo.md").read_text()
        wrong = evidence(runs, page)
        print("\n".join(wrong) if wrong else "no wrong row")
        return int(bool(wrong) or not refused(runs, page))
    count = Counter()
    wrong = check(OUT, count)
    if command == "forms":
        for form, n in sorted(count.items()):
            print(f"{n:7} {form}")
    print(
        "\n".join(wrong)
        if wrong
        else f"kernels/tpu/hlo: {len(TEXTS)} texts, {sum(count.values())} lines, as written"
    )
    return int(bool(wrong))


if __name__ == "__main__":
    sys.exit(main())
