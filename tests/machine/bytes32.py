"""Reverse the sign branch of binary32 ELU and replay its machine-code theorem.

    python3 -B tools/lean_build.py AsIf.X86.Math32.Eluf AsIf.AArch64.Math32.Eluf
    python3 -B tests/machine/bytes32.py [--arch x86|arm64] [--timeout S] [--log FILE]

Each replay rebuilds every module from Image32 to Math32.Eluf in private.
The original fn must pass. Changing one bit must invert the decoded sign
test at the same address, with the same length and target. The executor must
finish and fn itself must leave goals open. A third encoding at the same
site must stop the executor there with no decoder rule.

This tests one proof per image, conditional on the expm1f callee contract.
It does not execute a mutant or establish a numerical error. An unexpected
proof result exits 1. Limits, timeouts and inconclusive runs exit 2.
--list and --test need only Python and the tracked sources.
"""

import argparse
import hashlib
import re
import sys
import tempfile
from pathlib import Path
from typing import NamedTuple

import bytes as machine

FUNCTION = "as_if_eluf_cr"


class Branch(NamedTuple):
    at: int
    target: int
    byte: int  # index of the opcode byte in the instruction
    raw: bytes
    unsupported: int
    condition: str
    opposite: str


# The actual instruction predicates of the model. x86 register 82 is SF.
# On Arm, test bit 31 of w8 after zero extension into the register file.
SIGN = ".bi .and (.bi .shr (.un (.zext 32) (.reg 8)) (.const 31)) (.const 1)"
BRANCHES = {
    "x86": Branch(  # js -> jns
        0x1205B,
        0x1205E,
        0,
        bytes.fromhex("7801"),
        0x06,
        ".reg 82",
        ".bi .xor (.reg 82) (.const 1)",
    ),
    "arm64": Branch(  # tbnz -> tbz
        0x13ADC,
        0x13AE4,
        3,
        bytes.fromhex("4800f837"),
        0x00,
        SIGN,
        f".bi .eq ({SIGN}) (.const 0)",
    ),
}


def cases(image, branch):
    start, size = image.functions[FUNCTION]
    at, raw = branch.at, branch.raw
    if not start <= at < at + len(raw) <= branch.target < start + size:
        raise machine.Unknown(f"{at:#x} or its target is outside {FUNCTION}")
    if bytes(image.byte("text", at + i) for i in range(len(raw))) != raw:
        raise machine.Unknown(f"expected {raw.hex()} at {at:#x}")
    index = branch.byte
    for kind, bits, cond in (
        ("same", 0, branch.condition),
        ("reverse", 1, branch.opposite),
        ("unsupported", raw[index] ^ branch.unsupported, None),
    ):
        code = bytearray(raw)
        code[index] ^= bits
        source = image.source
        if bits:
            source, _, _ = image.change("text", at + index, bits)
        yield kind, bytes(code), cond, source


def diagnostics(arch, branch, condition, theorem):
    """Ask the theorem module about its own bytes, decoded instruction and proof."""
    isa, short = machine.ISA[arch]
    # The successful lift supplies F.cfg. A refused lift does not. Cfg.insn
    # uses only the decoder and the text, so no callee list is needed then.
    cfg = f"AsIf.Machine.{short}.cfg32 [] AsIf.{isa}.Calls32.{FUNCTION}"
    size = len(branch.raw)
    want = "none"
    if condition:
        cfg = theorem.removesuffix(".fn") + ".F.cfg"
        want = f"some ⟨{size}, [], .branch ({condition}) {branch.target}⟩"
    check = f"""
#eval show IO Unit from do
  let cfg := {cfg}
  let expected : Option AsIf.Machine.Insn := {want}
  IO.println s!"branch {{decide (cfg.insn {branch.at} = expected)}}"
"""
    read = f"AsIf.Machine.{short}.text32.piece {branch.at} {size}"
    if not condition:
        return check + f'#eval IO.println s!"byte {{{read}}}"\n'
    return (
        check
        + machine.LOOK.replace("NAME", theorem).replace("BYTE", read)
        + machine.STOPS
    )


def result(module, theorem, source, branch, raw, errors, said):
    """Only an unsolved goal in fn with a complete program counts as a rejection."""
    for error in errors:
        data = error["data"]
        if machine.GIVEN_UP.search(data):
            raise machine.Limit(machine.place(module, source, error))
        if machine.MISSING.search(data) or error["pos"]["line"] > len(
            source.splitlines()
        ):
            raise machine.Unknown(machine.place(module, source, error))
    lines = "\n".join(said).splitlines()
    seen = [s for s in lines if s.startswith(("branch ", "byte "))]
    if sorted(seen) != ["branch true", f"byte {int.from_bytes(raw, 'little')}"]:
        raise machine.Unknown("instruction or bytes differ from the expected encoding")
    stops = machine.stopped(errors, said)
    if stops:
        if (
            stops == [f"{branch.at:#x}: no instruction"]
            and errors
            and machine.declaration(source, errors[0]["pos"]["line"])
            == "lift_program F"
        ):
            return "no rule"
        machine.refuse(stops)
    if f"goes {theorem.removesuffix('.fn')}.F.prog" not in lines:
        raise machine.Unknown("no lifted program for this theorem")
    if not any(s.startswith("looked at ") for s in lines):
        raise machine.Unknown("missing theorem inspection")
    lost = [s for s in lines if s.startswith("lost ")]
    if errors:
        for error in errors:
            if (
                machine.declaration(source, error["pos"]["line"]) != "theorem fn"
                or not error["data"].startswith("unsolved goals")
                or "⊢" not in error["data"]
            ):
                raise machine.Unknown(machine.place(module, source, error))
        if not lost:
            raise machine.Unknown("error with a complete proof")
        return "rejected"
    reports = [s for s in said if s.startswith(f"'{theorem}' ")]
    if lost or len(reports) != 1:
        raise machine.Unknown(f"incomplete kernel report for {theorem}: {lost}")
    axioms = reports[0].partition(" depends on axioms: ")[2]
    if not axioms and not reports[0].endswith(" does not depend on any axioms"):
        raise machine.Unknown(reports[0])
    if not set(re.findall(r"[\w.]+", axioms)) <= machine.AXIOMS:
        raise machine.Unknown(reports[0])
    return "proved"


def replay(arch, image, module, theorem, changed, condition, raw, timeout, record):
    branch = BRANCHES[arch]
    again, rest = machine.between(image.module, module)
    if not again or again[0] != image.module or again[-1] != module:
        raise machine.Unknown(f"{module} does not depend on {image.module}")
    with tempfile.TemporaryDirectory() as work:
        build = machine.Build(work, rest, timeout, record)
        for m in again:
            source = changed if m == image.module else machine.read(m)
            if m == module:
                extra = diagnostics(arch, branch, condition, theorem)
                errors, said = build.lean(m, source + extra)
                return result(m, theorem, source, branch, raw, errors, said)
            errors, _ = build.lean(m, source)
            if errors:
                raise machine.Unknown(machine.place(m, source, errors[0]))


def test_reader():
    module, theorem = "Test", "Test.fn"
    source = "lift_program F\ntheorem fn : False := by\n  skip"
    branch = BRANCHES["x86"]
    raw = branch.raw
    info = ["branch true", "byte 376", "goes Test.F.prog", "looked at 1"]
    clean = info + ["'Test.fn' depends on axioms: [propext]"]
    lost = info + ["lost sorryAx"]
    error = {"pos": {"line": 3}, "data": "unsolved goals\n⊢ False"}
    stop = {"pos": {"line": 1}, "data": "the executor stops\n  0x1205b: no instruction"}

    def check(errors, said):
        return result(module, theorem, source, branch, raw, errors, said)

    if check([], clean) != "proved" or check([error], lost) != "rejected":
        raise ValueError("failed to distinguish a proof from an open goal")
    if check([stop], clean[:2]) != "no rule":
        raise ValueError("unsupported instruction counted as a proof failure")
    for errors, said in (
        ([], info),
        ([], info + ["'Test.fn' depends on axioms: [sorryAx]"]),
        ([], clean + ["branch false"]),
        ([], clean + ["byte 377"]),
        ([error], clean),
        ([error], lost[1:]),
        ([error], [s for s in lost if not s.startswith("byte ")]),
        ([error], [s for s in lost if not s.startswith("goes ")]),
        ([error | {"pos": {"line": 1}}], lost),
        ([error | {"data": "unknown module"}], lost),
        ([error | {"data": "maximum recursion depth exceeded"}], lost),
        ([error | {"data": "timeout"}], lost),
        ([stop | {"data": "the executor stops\n  0x999: no instruction"}], lost),
    ):
        try:
            check(errors, said)
        except machine.Unknown:
            continue
        raise ValueError(f"accepted an inconclusive result: {errors}, {said}")


def main():
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument("--arch", choices=BRANCHES)
    parser.add_argument("--timeout", type=float, default=600, help="seconds per module")
    parser.add_argument("--log", help="default: a new file in build/machine-bytes")
    parser.add_argument(
        "--list", action="store_true", help="check the planned encodings"
    )
    parser.add_argument(
        "--test", action="store_true", help="also test the reader on synthetic messages"
    )
    args = parser.parse_args()
    if args.test:
        test_reader()
    plan = args.test or args.list
    if not plan:
        log = machine.begin_log(args.log)
        log.write(
            f"{hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}  bytes32.py\n"
        )
        machine.known(args.timeout)
    for arch in [args.arch] if args.arch else BRANCHES:
        image = machine.Image(arch, bits=32)
        isa = machine.ISA[arch][0]
        module = f"AsIf.{isa}.Math32.Eluf"
        theorem = f"AsIf.{isa}.Machine32.{FUNCTION}.fn"
        branch = BRANCHES[arch]
        if not plan:
            print(theorem, *machine.keep(machine.order(module), log), flush=True)
        for kind, raw, condition, changed in cases(image, branch):
            title = f"{arch} {FUNCTION} {branch.at:#x} {raw.hex()} {kind}"
            if plan:
                print(f"planned: {title}")
                continue
            record = []
            try:
                outcome = replay(
                    arch,
                    image,
                    module,
                    theorem,
                    changed,
                    condition,
                    raw,
                    args.timeout,
                    record,
                )
            finally:
                log.write("\n".join([f"== {title}", *record]) + "\n")
                log.flush()
            want = {"same": "proved", "reverse": "rejected", "unsupported": "no rule"}[
                kind
            ]
            print(f"{title}: {outcome}", flush=True)
            if outcome != want:
                print(f"WRONG: expected {want}")
                return 1
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (machine.Unknown, OSError) as error:
        print(f"UNKNOWN ({type(error).__name__}): {error}")
        sys.exit(2)
