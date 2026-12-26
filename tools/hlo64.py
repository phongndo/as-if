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
import functools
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
# The archived runs, each with its device and platform. All of them have to be there.
TPU, CPU = ("TPU v5 lite", "tpu"), ("cpu", "cpu")
SAMPLES, SWEEPS = "tpu-hlo-functions-v5e1.json", "tpu-hlo-exhaustive-v5e1.json"
REPORTS = {
    SAMPLES: TPU,
    SWEEPS: TPU,
    "tpu-hlo-parts-v5e1.json": TPU,
    "tpu-hlo-math64-cpu.json": CPU,
    "tpu-hlo-math32-cpu.json": CPU,
}
# The functions that ran on the TPU for all 2^32 words, as docs/hlo.md and CLM-120h say.
SWEPT = {
    "hypot1f", "cbrtf", "log_norm_pdf_f", "cauchy_pdff", "rsqrtf", "softsignf",
    "lorentz_gammaf", "rcbrtf", "exp2f", "exp10f", "expf", "exp_neg_sqf", "sqrt1pm1f",
    "laplace_cdff", "norm_pdf_f", "log2f", "rsqrt1pf", "log10f", "sechf", "sigmoid_derivf",
    "tanh_derivf", "gumbel_cdff", "cospif",
}  # fmt: skip


def reports(folder=ROOT / "tests/oracle/evidence"):
    """The reports of a folder, with None for a file that has no report in it."""
    runs = {}
    for path in sorted(folder.glob("tpu-hlo-*.json")):
        try:
            run = json.loads(path.read_text())
        except json.JSONDecodeError:
            run = None
        keys = {"environment", "files", "modules", "not run"}
        runs[path.name] = run if isinstance(run, dict) and keys <= set(run) else None
    return runs


def operation_counts(text):
    """Recompute Text.size in tests/cross/tpu_hlo.py without importing JAX."""
    bodies = {
        m[1]: m[0]
        for m in re.finditer(
            r"^func\.func private @(\w+)\(.*?^\}\n", text, re.DOTALL | re.MULTILINE
        )
    }

    @functools.cache
    def size(name):
        body = bodies[name]
        calls = re.findall(r"func\.call @(\w+)\(", body)
        return body.count("\n") - 3 + sum(size(f) for f in calls)

    counts = {}
    for name in bodies:
        public = re.fullmatch(r"as_if_(\w+?)_cr(?:_(\d+))?", name)
        if public:
            key = public[1] + (f".{public[2]}" if public[2] else "")
            counts[key] = size(name)
        elif name.startswith("soft"):
            counts[name] = size(name)
    return counts


@functools.cache
def tracked():
    """Hashes and operation counts of the tracked texts, including the six slow paths."""
    texts = {name: (OUT / name).read_bytes() for name in TEXTS}
    return {name: hashlib.sha256(text).hexdigest() for name, text in texts.items()}, {
        name: operation_counts(text.decode()) for name, text in texts.items()
    }


def part_errors(file, name, row, expected, lanes):
    """A result can be wrong or undecided, never both."""
    where = f"{file}: {name}"
    parts = row.get("parts", {})
    if set(parts) != expected:
        yield f"{where}: expected parts {sorted(expected)}"
    for part, result in parts.items():
        rows, wrong, opened = (result.get(k) for k in ("rows", "wrong", "open"))
        if (
            any(type(n) is not int or n < 0 for n in (rows, wrong, opened))
            or not rows
            or wrong + opened > rows
        ):
            yield f"{where}: invalid counts for {part}"
        elif opened and not (
            name.endswith((".0", ".1"))
            or name in {"soft32_to_i32", "soft_to_i64", "soft_to_i32"}
        ):
            yield f"{where}: unexpected open rows for {part}"
        elif part == "random" and rows % lanes:
            yield f"{where}: incomplete random batch"


def row_errors(file, kind, name, row, math64, operations):
    """Check function coverage and the control trial separately from the table totals."""
    where = f"{file}: {name}"
    if name not in operations or name.startswith(("soft32_", "soft_")) != (
        kind == "parts"
    ):
        yield f"{where}: unknown function"
        return
    if "error" in row:
        yield f"{where}: {row['error'][:80]}"
        return
    # The first CPU math32 report lacks the operation count field.
    if ("operations" in row or kind != "math32") and row.get(
        "operations"
    ) != operations[name]:
        yield f"{where}: wrong operation count"
    if not re.fullmatch(r"[0-9a-f]{64}", row.get("results sha256", "")):
        yield f"{where}: missing or invalid results digest"
    lanes = row.get("lanes")
    if type(lanes) is not int or lanes <= 0:
        yield f"{where}: invalid lane count"
        return
    expected = {"edges", "random"}
    if name in math64:
        expected.add("hard")
    if file == SWEEPS and name in SWEPT:
        expected.add("all 2^32")
    yield from part_errors(file, name, row, expected, lanes)

    tried = kind in ("parts", "math64", "math32") or (
        kind == "functions" and operations[name] <= 20000
    )
    changes = row.get(PLANTED, [])
    if any(
        type(w) is not int or type(o) is not int or min(w, o) < 0 or w + o > lanes
        for _, _, w, o in changes
    ):
        yield f"{where}: invalid planted counts"
    elif (tried or PLANTED in row) and not any(w for _, _, w, _ in changes):
        yield f"{where}: no planted constant was seen"


def evidence(runs, page, say=print):
    """The archived runs: each has to be there, to come from its device, to be about the tracked texts
    and to have no wrong row.

    The functions and CPU reports must cover every public function of their texts.
    The run `exhaustive` has to have a full sweep of each function in SWEPT and of no other one.
    A planted constant has to give a wrong row in every function that the page says it was tried on.
    The table of docs/hlo.md has to have the numbers of the reports."""
    now, sizes = tracked()
    public = {
        file: {n for n in names if not n.startswith(("soft32_", "soft_"))}
        for file, names in sizes.items()
    }
    operations = sizes["math64.mlir"] | sizes["math32.mlir"]
    wrong = [f"{file}: missing" for file in REPORTS if file not in runs]
    for file, run in runs.items():
        if file not in REPORTS:
            wrong.append(f"{file}: not in the list of the reports")
            continue
        if run is None:
            wrong.append(f"{file}: no report in it")
            continue
        device = tuple(run["environment"].get(k) for k in ("device", "platform"))
        if device != REPORTS[file]:
            wrong.append(f"{file}: ran on {device}, not on {REPORTS[file]}")
        wrong += [
            f"{file}: another {n}" for n in TEXTS if run["files"].get(n) != now[n]
        ]
        total = Counter()
        kind = file.split("-")[2]
        for name, row in run["modules"].items():
            issues = list(
                row_errors(file, kind, name, row, public["math64.mlir"], operations)
            )
            if issues:
                wrong += issues
                continue
            for part, got in row.get("parts", {}).items():
                total[part] += got["rows"]
                total[f"{part}, left open"] += got["open"]
                if got["wrong"]:
                    wrong.append(f"{file}: {name}: {got['wrong']} wrong rows")
                if part == "all 2^32":
                    total["functions on all inputs"] += 1
                    if got["rows"] != 1 << 32 or got["open"]:
                        wrong.append(f"{file}: {name}: not all inputs")
        if file == SWEEPS:
            # erff was estimated to exceed the time limit before the sweep.
            if set(run["modules"]) != SWEPT | {"erff"} or run["not run"].get(
                "on all inputs"
            ) != ["erff"]:
                wrong.append(f"{file}: incomplete preflight or unexpected function")
            full = {
                n
                for n, row in run["modules"].items()
                if "all 2^32" in row.get("parts", {})
            }
            wrong += [f"{file}: {n}: no full sweep" for n in sorted(SWEPT - full)]
            wrong += [
                f"{file}: {n}: a full sweep that is not in the list"
                for n in sorted(full - SWEPT)
            ]
        else:
            cells = [
                f"{total[k]:,}" if total[k] else "" for k in ("edges", "hard", "random")
            ]
            still = sum(n for k, n in total.items() if k.endswith(", left open"))
            line = f"| {' | '.join(cells)} | 0 | {still:,} |"
            if not any(file in x and x.endswith(line) for x in page.splitlines()):
                wrong.append(f"docs/hlo.md: no row for {file} that ends with {line}")
        need = public.get(f"{kind}.mlir") or (
            set().union(*public.values()) if kind == "functions" else set()
        )
        if need:
            for n in sorted(need - run["modules"].keys()):
                wrong.append(f"{file}: {n}: no row for a required function")
            for n in sorted(run["modules"].keys() - need):
                wrong.append(f"{file}: {n}: unexpected function")
            if any(run["not run"].values()):
                wrong.append(f"{file}: some required functions did not run")
        rows = ", ".join(f"{k}: {v:,}" for k, v in total.items() if v)
        say(
            f"{file}: {run['environment']['device']}, {len(run['modules'])} functions. {rows}"
        )
    return wrong


def changed(runs):
    """Changed reports: what was changed, the reports, and the reason that `evidence` has to give."""

    def edit(file, change):
        run = copy.deepcopy(runs[file])
        change(run)
        return {**runs, file: run}

    def seen(run):
        for row in run["modules"].values():
            row[PLANTED] = [[c, b, 0, o] for c, b, _, o in row.get(PLANTED, [])]

    def none(run):
        for row in run["modules"].values():
            row.pop(PLANTED, None)

    def first(run):
        return next(iter(run["modules"].values()))["parts"]["random"]

    def skip(run):
        rows = run["modules"]
        rows["untracked"] = rows.pop("fmod")
        run["not run"]["after the time limit"].append("fmod")

    def hide_control(run):
        row = run["modules"]["fmod"]
        row["operations"] = 20001
        del row[PLANTED]

    def shift(run, count):
        # Keep the totals that docs/hlo.md checks.
        rows = run["modules"]
        a = rows["fmod"]["parts"]["edges"]
        b = rows["exp.0"]["parts"]["hard"]
        a["open"] += count
        b["open"] -= count

    def empty_trial(run):
        rows = run["modules"]
        for part, value in rows["fmod"]["parts"].items():
            rows["fmodf"]["parts"][part]["rows"] += value["rows"]
            value["rows"] = 0

    yield "substitute an omitted function", edit(SAMPLES, skip), "fmod: no row"
    yield (
        "hide a control by changing the size",
        edit(SAMPLES, hide_control),
        "no planted constant",
    )
    yield (
        "a false flag on an unflagged result",
        edit(SAMPLES, lambda r: shift(r, 1)),
        "unexpected open rows",
    )
    yield (
        "impossible open counts",
        edit(SAMPLES, lambda r: shift(r, 1 << 32)),
        "invalid counts",
    )
    yield "empty trials", edit(SAMPLES, empty_trial), "invalid counts"
    yield (
        "a missing digest",
        edit(SAMPLES, lambda r: r["modules"]["fmod"].pop("results sha256")),
        "invalid results digest",
    )
    yield (
        "impossible planted counts",
        edit(
            SAMPLES, lambda r: r["modules"]["fmod"].update({PLANTED: [["0", 0, -1, 0]]})
        ),
        "invalid planted counts",
    )
    yield (
        "missing estimate for erff",
        edit(SWEEPS, lambda r: r["modules"].pop("erff")),
        "incomplete preflight",
    )
    yield (
        "unreported random sample",
        edit(SAMPLES, lambda r: first(r).update(rows=1)),
        "incomplete random batch",
    )

    page = "docs/hlo.md: no row"
    yield (
        "planted constants that were not seen",
        edit(SAMPLES, seen),
        "no planted constant",
    )
    yield "no planted constants", edit(SAMPLES, none), "no planted constant"
    yield (
        "one wrong row",
        edit(SAMPLES, lambda run: first(run).update(wrong=1)),
        "1 wrong rows",
    )
    more = edit(SAMPLES, lambda run: first(run).update(rows=first(run)["rows"] + 1))
    yield "a count that the page does not have", more, page
    # On files, so that reading them is part of it.
    with tempfile.TemporaryDirectory() as tmp:
        for name in REPORTS:
            for file, run in runs.items():
                (Path(tmp) / file).write_text(json.dumps(run))
            (Path(tmp) / name).write_text("")
            yield "an empty file", reports(Path(tmp)), f"{name}: no report in it"
            (Path(tmp) / name).unlink()
            yield "a missing file", reports(Path(tmp)), f"{name}: missing"
    for file, device in REPORTS.items():
        other = dict(
            zip(("device", "platform"), CPU if device == TPU else TPU, strict=True)
        )
        moved = edit(file, lambda run, other=other: run["environment"].update(other))
        yield "another device", moved, f"{file}: ran on"
        for name in SWEPT if file == SWEEPS else runs[file]["modules"]:
            rest = {n: row for n, row in runs[file]["modules"].items() if n != name}
            reason = page if "parts" in file else f"{file}: {name}: no "
            yield (
                f"one function less in {file}",
                {**runs, file: {**runs[file], "modules": rest}},
                reason,
            )
        reason = page if "parts" in file else f"{file}: "
        yield "no function", {**runs, file: {**runs[file], "modules": {}}}, reason
    sweep = runs[SWEEPS]["modules"]["cospif"]
    extra = edit(SWEEPS, lambda run: run["modules"].update(sinpif=sweep))
    yield "a sweep that is not in the list", extra, "sinpif: a full sweep that is not"


def refused(runs, page):
    """`evidence` has to refuse each of the changed reports, and to give the reason."""
    count, good = Counter(), Counter()
    for what, other, reason in changed(runs):
        count[what] += 1
        good[what] += any(reason in x for x in evidence(other, page, lambda _: None))
    for what, n in count.items():
        print(
            f"{'refused' if good[what] == n else 'NOT REFUSED'}: {what}, {good[what]} of {n}"
        )
    print(f"refused {good.total()} of {count.total()} changed reports")
    return good == count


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
