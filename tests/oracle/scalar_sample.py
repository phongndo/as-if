"""Repeat the sample and compare the instrumented calls before and after link.

The fault examples run in a separate executable. This check concerns the
actual comparison. Seeing these abort calls does not prove that all C
hazards are instrumented or that an invocation reaches any particular call.
"""

import re
import subprocess
import tempfile
from collections import Counter
from pathlib import Path

import sample_link
import scalar_record
import scalar_words as runner
from scalar_words import require

HANDLERS = {
    "add_overflow": 34,
    "float_cast_overflow": 27,
    "invalid_builtin": 7,
    "mul_overflow": 5,
    "negate_overflow": 3,
    "out_of_bounds": 3,
    "pointer_overflow": 220,
    "shift_out_of_bounds": 1,
    "sub_overflow": 34,
    "type_mismatch_v1": 13,
}
ABORT = r"__ubsan_handle_(\w+)_abort"
RELOC = re.compile(r"([0-9a-f]+):\s+R_X86_64_PLT32\s+" + ABORT + "-0x4")
CALL = re.compile(r"([0-9a-f]+):\s+callq\s+0x[0-9a-f]+ <" + ABORT + ">")


def dump(path):
    return subprocess.check_output(
        ["llvm-objdump", "-dr", "--no-show-raw-insn", path], text=True
    ).splitlines()


def sites(lines):
    # The relocation points to the displacement, one byte after the opcode.
    observed = []
    for i, line in enumerate(lines):
        if "__ubsan_" not in line:
            continue
        match = RELOC.fullmatch(line.strip())
        if not i or match is None:
            raise ValueError("unexpected sanitizer relocation")
        offset = int(match[1], 16) - 1
        entry = lines[i - 1].split()
        require(
            len(entry) >= 3 and entry[:2] == [f"{offset:x}:", "callq"],
            "relocation outside a direct call",
        )
        observed.append((offset, match[2]))
    return observed


def inspect(before, after):
    require(
        Counter(name for _, name in before) == HANDLERS
        and len({offset for offset, _ in before}) == len(before),
        "instrumented call inventory",
    )
    require(len(before) == len(after), "linked handler count")
    base = after[0][0] - before[0][0]
    require(
        after == [(offset + base, name) for offset, name in before],
        "linked handler or position",
    )


def controls(out):
    before = sites(dump(out / "checked.o"))
    after = [
        (int(m[1], 16), m[2])
        for line in dump(out / "compare")
        if (m := CALL.fullmatch(line.strip()))
    ]
    inspect(before, after)
    # Recompile the same source with sanitizer instrumentation removed.
    clean = out / "plain.o"
    cmd = list(runner.commands())[1]
    require(cmd[-2:] == ["-o", "@/checked.o"], "unexpected checked object command")
    subprocess.run([*cmd[:-2], "-fno-sanitize=all", "-o", clean], check=True)
    plain = sites(dump(clean))
    require(not plain, "instrumentation still present in the negative control")
    pos, name = after[-1]
    for obj, linked, why in (
        (plain, after, "instrumented call inventory"),
        (before, after[:-1], "linked handler count"),
        (before, after[:-1] + [(pos + 1, name)], "linked handler or position"),
        (before, after[:-1] + [(pos, "wrong")], "linked handler or position"),
    ):
        try:
            inspect(obj, linked)
        except ValueError as exc:
            if str(exc) == why:
                continue
            raise
        raise ValueError(f"accepted bad {why}")
    built = {name: runner.sha(out / name) for name in scalar_record.CHECKED}
    sample_link.verify(built, scalar_record.CHECKED, "compare")
    print(
        f"Matched {len(before)} calls to {len(HANDLERS)} aborting sanitizer handlers "
        "and rejected four changes"
    )


if __name__ == "__main__":
    Path("build").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir="build") as directory:
        root = Path(directory).resolve()
        with sample_link.environment():
            runner.acquire(root, None, 2)
        controls(root)
