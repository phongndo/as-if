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
# Loadable code, data and interpreter sections of the pinned compare binary
# (scalar_record.CHECKED["compare"]). Linking under nix develop embeds the
# checkout directory in DT_RUNPATH (.dynstr), so hashing these sections checks
# every linked instruction, stub, table and constant across checkout paths.
COMPARE_SECTIONS = {
    ".interp": "a5cbc3efbb07df39ed3d9a6796c8b11bb1ff8cf34be600693597006662cc5f4a",
    ".init": "0ac979c7d532297516dbc5431952b4e08b7dc76f5e96a56d4c91f31714d81d1d",
    ".plt": "823a9f1be7d713ff9000bd8d7678fc6cc3edfac1598b2484ccd5c9783b892d25",
    ".plt.got": "2f3de3c13af045825c24072c03917bd8ed5af3328649dfacca44c767364f849e",
    ".text": "397353b06b7bd2eb3d04cd286f2454ce559084eea220142d40f3f4b0953d5a1b",
    ".fini": "6a4f3e5efc7c1f7ee7d6f21afd9ed040ba1d7f0b97bb12b016f5b176cc558bd8",
    ".rodata": "3dc0abc04d2814dc8284ee7a82bd007d2ce1c91da81eb48d6e389452a2a39bf9",
    ".preinit_array": "92c639a40f09d880261099c9ba3550382789f0800dfb67014ce424615856087e",
    ".init_array": "c64e18b5834ca853312965a13785820e6034697d6d722789765a7b64a9af0ca1",
    ".fini_array": "0835b90b3f26c3c5058522ef163f7ccc7144c3a7cbd1d9fddb81a5dd32d93354",
    ".data.rel.ro": "723fc51cc26a9475939dc3b269acd57942350f49557bb2d2fa94be8c538ea4cd",
    ".got": "8e592a8b1ddbd3a5c4fb8d89e78148ac954c9f5578ed51ec1bfe9c1589cd0c28",
    ".data": "cfbcd45570479dd43ee9293512879605b3b070cc1504786ab6ebbd0984df0c7b",
}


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


def check_sections(binary, out):
    for section, expected in COMPARE_SECTIONS.items():
        dumped = out / f"compare{section}"
        subprocess.run(
            ["llvm-objcopy", f"--dump-section={section}={dumped}", binary], check=True
        )
        require(runner.sha(dumped) == expected, f"changed compare {section}")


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
    for file, expected in scalar_record.CHECKED.items():
        if file == "compare":
            check_sections(out / file, out)
        else:
            require(runner.sha(out / file) == expected, f"changed {file}")
    print(
        f"Matched {len(before)} calls to {len(HANDLERS)} aborting sanitizer handlers "
        "and rejected four changes"
    )


if __name__ == "__main__":
    Path("build").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir="build") as directory:
        root = Path(directory).resolve()
        runner.acquire(root, None, 2)
        controls(root)
