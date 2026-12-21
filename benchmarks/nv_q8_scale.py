"""Compare shifted scales, raw nibble interleave and grouped conversion on z."""

import re
import sys
from pathlib import Path
from typing import TYPE_CHECKING

import nv_q8 as q
import pin_merge
from nv_q8 import require
from reference_import import references
from trial import command, digest

if TYPE_CHECKING:
    from tests.inference.inkling import scale_scope, test_fusion
else:
    with references(
        "inference/inkling",
        "test_fusion",
        "scale_scope",
        "q8_ref",
        "ggml_probe",
        "project",
        "state",
    ):
        import scale_scope
        import test_fusion

ARMS = (*pin_merge.ARMS, *q.SCALE_RAW)
LIBRARIES = {n: Path(f"build/{n}.so") for n in ("nvqs", "nvqs-alt")}
PAIRS = (
    ("g_raw", "g_grouped"),
    ("c_raw", "c_grouped"),
    ("ggml", "g_grouped"),
    ("g_plain", "g_interleave"),
    ("merge", "c_interleave"),
    ("ggml", "g_interleave"),
)
HOT = (
    ("g_scaled", "g_grouped"),
    ("c_scaled", "c_grouped"),
    ("g_split", "g_interleave"),
    ("c_split", "c_interleave"),
    ("g_split", "g_late"),
    ("c_split", "c_late"),
)


def schedule():
    for seed in q.SEEDS:
        for projection in ("up", "down"):
            for case, copies, pairs in (("hot", 1, PAIRS + HOT), ("stream", 64, PAIRS)):
                for src, dst in pairs:
                    yield seed, projection, case, copies, src, dst


def instructions(asm):
    """A matching value cannot identify which equivalent routine ran.
    Follow the direct references and check the pinned instruction counts."""
    bodies, labels = scale_scope.disassembled(asm)

    def at(name):
        (address,) = [a for a, k in labels.items() if k == name]
        return bodies[address]

    def indirect(name, pattern):
        (target,) = [v for inst in at(name) if (v := re.search(pattern, inst))]
        address = int(target[1], 16)
        require(address % 64 == 0 and labels[address] == target[2], ("target", name))
        return bodies[address]

    for name in q.SCALE_RAW:
        compiler, op = name.split("_")
        if op in ("raw", "scaled", "grouped"):
            if compiler == "c":
                body = at(name)
                # Static loop bodies, including activation preparation.
                half = {"raw": 5, "scaled": 9, "grouped": 6}[op]
            else:
                body = indirect(name, r"^call\s+([0-9a-f]+) <(asif_nv_[^>]+)>")
                half = {"raw": 2, "scaled": 5, "grouped": 2}[op]
            permuted = 4 if compiler == "c" or op == "grouped" else 0
            counts = (half, permuted, 4, 8)
        else:
            require(any(s.endswith("<ggml@plt>") for s in at(name)), ("ABI", name))
            body = indirect(name, r"^lea\s+rdi,.*# ([0-9a-f]+) <(asif_nv_q8_[^>]+)>")
            if op != "plain":
                require(
                    sum(s.startswith("vmulss") for s in body) == int(op == "late"),
                    ("exit multiply", name),
                )
            counts = (
                (6, 3, 3, 6) if compiler == "c" else (2, int(op == "interleave"), 1, 2)
            )
        ops = ("vcvtph2ps", ("vpermt2q", "vpermi2q"), "vpermb", "vfmadd")
        actual = tuple(sum(s.startswith(p) for s in body) for p in ops)
        require(actual == counts, ("instruction inventory", name, actual, counts))


def linked():
    _, codes = pin_merge.pin.objects()
    for path in LIBRARIES.values():
        pin_merge.linked(path, ("row", "merge"), codes)
        asm = command("objdump", "-d", "-Mintel", "--no-show-raw-insn", str(path))
        instructions(asm)
        # GCC gives the grouped and ungrouped helpers identical local names.
        # A substitution changes neither the wrapper ABI nor any output.
        refs = re.findall(r"call\s+[0-9a-f]+ <asif_nv_scale_matrix\.constprop\.0>", asm)
        require(len(set(refs)) == len(refs) == 2, "two matrix targets")
        try:
            instructions(asm.replace(*refs))
        except ValueError as exc:
            require(exc.args[0][0] == "instruction inventory", str(exc))
        else:
            raise ValueError("missed a grouped/ungrouped helper substitution")
        labels = command("llvm-nm", "--defined-only", str(path))
        positions = {
            r[2]: int(r[0], 16)
            for line in labels.splitlines()
            if len(r := line.split()) == 3 and r[1] == "T"
        }
        require(all(positions[k] % 64 == 0 for k in q.SCALE_RAW), "alignment")


def controls():
    linked()
    tests = pin_merge.synthetic()
    cases = set()
    for case, _, w, x, answer in test_fusion.cases():
        if case[:2] in {(0, 0), (7, 6), (29, 14)}:
            require(q.q8_ref.reference(w, x) == answer, "cancellation oracle")
            tests.append((str(case), w * q.ROWS, x, answer[4:] * q.ROWS))
            cases.add(case)
    require(len(cases) == 12, "cancellation fixture coverage")
    for name, path in LIBRARIES.items():
        lib = q.load(path, ARMS)
        entries = [getattr(lib, k) for k in ("row", "merge", *q.SCALE_RAW)]
        pin_merge.verify_raw(name, tests, entries)
        print("Shifted-scale linked raw results and guards verified", name)


def provenance():
    linked()
    tools = {
        "gcc-wrapper": q.executable("gcc"),
        "gcc-cc1": Path(command("gcc", "-print-prog-name=cc1")),
        "as": q.executable("as"),
        "ld": q.executable("ld"),
    }
    extra = [
        Path(p)
        for p in (
            "benchmarks/nv_q8_scale.c",
            "benchmarks/nv_q8_scale.py",
            "benchmarks/nv_q8_scale.mk",
            "benchmarks/q8-scale-plan.md",
            "kernels/x86_64/nv_q8_scale.h",
            "tests/inference/inkling/test_fusion.py",
            "tests/inference/inkling/scale_scope.py",
            *(f"build/nvqs-{arm}.o" for arm in q.SCALE_RAW),
        )
    ]
    files = {str(p): p for p in extra} | tools
    return pin_merge.build_info(("timer", "ggml", "pack")) | {
        k: digest(p.read_bytes()) for k, p in files.items()
    }


if __name__ == "__main__":
    if sys.argv[1:] == ["--controls"]:
        controls()
    else:
        q.main(__doc__, LIBRARIES, ARMS, schedule, provenance, gcc=True)
