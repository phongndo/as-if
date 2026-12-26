"""Change one instruction of quant_image and require the theorem about its function to fail.

Run from the repository root in the pinned shell. It builds the modules of the theorems first:

    python3 -B tests/machine/quant.py [--arch x86|arm64] [--timeout S] [--log FILE] [--list]
                                      [FUNCTION ...]

The bytes are those of AsIf/X86/ImageQuant.lean and AsIf/AArch64/ImageQuant.lean, and the theorems
are `weights_ok`, `scales_ok` and `nearest_int`. For each function the first case changes nothing,
and the theorem must pass. Each other case is one of CHANGES below: another instruction of the same
length, or another constant, and the theorem must fail.

As in bytes.py, the modules between the image and the theorem are compiled again in a private
directory. A change counts as found only if the module read the new bytes and the theorem or a part
of its proof is missing. If Lean gives up at a limit, the case is LIMIT. This is unknown and not a
defect found.

If the decoder has no rule for the changed instruction, or if the executor stops for another reason,
the proof fails without a word about the changed code. Such a case is `refused` and not a defect
found, as in bytes.py. One more case for each machine has bytes that are no instruction, and it must
end like that: the output says `no rule`.

These are chosen changes and not a sample. The four in KNOWN reach a limit of Lean. They change the
instruction that masks the sum in `nearest_int`, on each machine. The output counts them as unknown,
and they do not change the status as long as they end that way.

A failure shows that the proof needs the instruction. It does not show that the changed code is
wrong.

With --log the whole messages of Lean for each case go into a file.

The status is 0 if all other cases end as they must, 1 if one does not, and else 2 if one is
unknown or refused.
"""

import argparse
import re
import sys
import tempfile
from collections import Counter
from contextlib import ExitStack

import bytes as machine

THEOREMS = {"Weights": "weights_ok", "Scales": "scales_ok", "Nearest": "nearest_int"}
# The offset, the bytes in the order of the memory, and what the instruction becomes.
CHANGES = {
    "x86": {
        "Weights": [
            (0x100E, "ffff0040", "feff0040", "test with 0x4000fffe, not 0x4000ffff"),
            (0x1012, "0f45c1", "0f44c1", "cmovne: cmove"),
            (0x1015, "4883c714", "4883c718", "blocks of 24 bytes, not 20"),
        ],
        "Scales": [
            (0x1036, "81f901008077", "81f902008077", "cmp with 0x77800002, one more"),
            (0x102B, "4883c728", "4883c72c", "blocks of 44 bytes, not 40"),
            (0x104E, "70db", "78db", "jo: js"),
            (0x105C, "77cc", "73cc", "ja: jae"),
            (0x105E, "f30fb8c9", "f30fbdc9", "popcnt: lzcnt"),
            (0x1062, "83f901", "83f902", "cmp of the number of ones with 2, not 1"),
        ],
        "Nearest": [
            (0x107C, "25ffff7f00", "0dffff7f00", "and: or"),
            (0x107C, "25ffff7f00", "25ffff3f00", "and with 0x3fffff, not 0x7fffff"),
            (0x107C, "25ffff7f00", "b8ffff7f00", "and: mov"),
            (0x1081, "050000c0ff", "050100c0ff", "add of 0xffc00001, not 0xffc00000"),
            (0x2000, "0000404b", "0000004b", "the constant 2^23, not 1.5 * 2^23"),
        ],
    },
    "arm64": {
        "Weights": [
            (0x3F58, "0a4541b8", "0a8541b8", "blocks of 24 bytes, not 20"),
            (0x3F60, "00009f1a", "00109f1a", "csel for eq: ne"),
        ],
        "Scales": [
            (0x3F84, "09f0ae72", "29f0ae72", "the limit 0x77810001, not 0x77800001"),
            (0x3F94, "0b8442b8", "0bc442b8", "blocks of 44 bytes, not 40"),
            (0x3FB8, "6b010c0a", "6b010c2a", "and: orr"),
        ],
        "Nearest": [
            (0x3FD4, "0868a952", "0860a952", "the constant 2^23, not 1.5 * 2^23"),
            (0x3FE4, "08590012", "08590032", "and: orr"),
            (0x3FE4, "08590012", "08550012", "and with 0x3fffff, not 0x7fffff"),
            (0x3FE4, "08590012", "28590012", "and of w9, not w8"),
            (0x3FE4, "08590012", "e8ff8f52", "and: mov of 0x7fff"),
        ],
    },
}

# No instruction of the processor. The decoder has no rule for it, so this must not count as found.
NO_RULE = {
    "X86": (0x107C, "25ffff7f00", "0f0b909090", "ud2"),
    "AArch64": (0x3FE4, "08590012", "00000000", "udf"),
}
# The new bytes of the changes that are known to end at a limit of Lean.
KNOWN = {
    (0x107C, "0dffff7f00"),
    (0x107C, "25ffff3f00"),
    (0x3FE4, "08590032"),
    (0x3FE4, "08550012"),
}


class Image(machine.Image):
    """The Lean file of quant_image."""

    def __init__(self, isa):
        self.module = f"AsIf.{isa}.ImageQuant"
        self.source = machine.read(self.module)
        self.offset, self.size, self.stops = {}, {}, {}
        for chunk, field, value in re.findall(
            r"^def (text|rodata)(Offset|Size) : Nat := (0x[0-9a-f]+)$",
            self.source,
            re.MULTILINE,
        ):
            (self.offset if field == "Offset" else self.size)[chunk] = int(value, 16)

    def chunk(self, at):
        for name in self.offset:
            if self.has(name, at):
                return name
        raise machine.Unknown(f"{at:#x} is not in the image")

    def patched(self, at, old, new):
        """The source with other bytes at an offset."""
        chunk, size = self.chunk(at), len(old) // 2
        if len(new) != len(old) or not self.has(chunk, at + size - 1):
            raise machine.Unknown(f"{at:#x} is not a place for the change")
        if [self.byte(chunk, at + k) for k in range(size)] != [*bytes.fromhex(old)]:
            raise machine.Unknown(f"other bytes than {old} are at {at:#x}")
        digits = self.digits(chunk)
        both = int.from_bytes(bytes.fromhex(old), "little")
        both ^= int.from_bytes(bytes.fromhex(new), "little")
        value = int(digits, 16) ^ both << 8 * (at - self.offset[chunk])
        return self.source.replace(f"0x{digits}\n", f"0x{value:x}\n")


def run(isa, image, function, change, timeout, record):
    """Whether the theorem fails, and what was seen. The messages of Lean go to `record`."""
    module = f"AsIf.{isa}.Quant.{function}"
    name = f"AsIf.{isa}.Quant.{THEOREMS[function]}"
    again, rest = machine.between(image.module, module)
    if again != [image.module, f"AsIf.{isa}.Quant.Image", module]:
        raise machine.Unknown(f"other modules than expected: {' '.join(again)}")
    at = change[0] if change else image.offset["text"]
    size = len(change[1]) // 2 if change else 1
    want = change[2] if change else f"{image.byte('text', at):02x}"
    look = f"AsIf.{isa}.Quant.{image.chunk(at)}.piece {at} {size}"
    with tempfile.TemporaryDirectory() as work:
        build = machine.Build(work, rest, timeout, record)
        for m in again:
            source = machine.read(m)
            if m == image.module and change:
                source = image.patched(*change[:3])
            if m == module:
                source += machine.LOOK.replace("BYTE", look).replace("NAME", name)
                source += machine.STOPS
            errors, said = build.lean(m, source)
            if errors and (m != module or machine.MISSING.search(errors[0]["data"])):
                raise machine.Unknown(f"{m}: {machine.brief(errors[0]['data'])}")
            for e in errors:
                if e["pos"]["line"] > len(machine.read(m).splitlines()):
                    raise machine.Unknown(f"behind {m}: {machine.brief(e['data'])}")
    lines = "\n".join(said).splitlines()
    seen = [int(s.split()[1]) for s in lines if s.startswith("byte ")]
    if seen != [int.from_bytes(bytes.fromhex(want), "little")]:
        raise machine.Unknown(f"the module read {seen} at {at:#x} and not {want}")
    if not any(s.startswith("looked at ") for s in lines):
        raise machine.Unknown(f"nothing is known about {name}")
    stops = machine.stopped(errors, said)
    if not change:
        image.stops[function] = {*stops}
    lost = [s for s in lines if s.startswith("lost ")]
    if not errors:
        axioms = [s for s in said if s.startswith(f"'{name}' depends on axioms: ")]
        used = axioms[0].partition(": ")[2] if axioms else ""
        if lost or not {*re.findall(r"[\w.]+", used)} <= machine.AXIOMS:
            raise machine.Unknown(f"no error, but {lost} and the axioms {used}")
        return False, f"proved, and {len(stops)} programs of the executor stop"
    # Where the program of the frozen bytes stops too, it is not because of the change.
    machine.refuse([x for x in stops if x not in image.stops.get(function, ())])
    own = machine.failures(source, errors, name)
    for e in own:
        if machine.GIVEN_UP.search(e["data"]):
            raise machine.Limit(machine.place(module, source, e))
    if not own or not lost:
        raise machine.Unknown(f"an error, but {name} is there")
    return True, machine.place(module, source, own[0])


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("functions", nargs="*", help="default: all")
    parser.add_argument("--arch", choices=CHANGES, help="default: both")
    parser.add_argument(
        "--timeout", type=float, default=600, help="seconds for one module"
    )
    parser.add_argument("--log", help="file for the messages, or - for stdout")
    parser.add_argument("--list", action="store_true", help="only print the changes")
    args = parser.parse_args()
    if unknown := set(args.functions) - set(THEOREMS):
        parser.error(f"no function {' '.join(sorted(unknown))}")
    todo = []
    for arch in [args.arch] if args.arch else CHANGES:
        for function in args.functions or THEOREMS:
            cases = [None, *CHANGES[arch][function]]
            if function == "Nearest":
                cases.append(NO_RULE[machine.ISA[arch][0]])
            todo += [(machine.ISA[arch][0], function, c) for c in cases]
    images = {isa: Image(isa) for isa, _, _ in todo}
    if args.list:
        for isa, function, change in todo:
            if change:
                images[isa].patched(*change[:3])
                print(f"{isa} {function} {change[0]:#x}: {change[3]}")
        return 0
    with ExitStack() as stack:
        log = None
        if args.log == "-":
            log = sys.stdout
        elif args.log is not None:
            try:
                log = stack.enter_context(open(args.log, "w", encoding="utf-8"))
            except OSError as exc:
                parser.error(str(exc))
        return check_cases(todo, images, args.timeout, log)


def check_cases(todo, images, timeout, log):
    machine.build(list(dict.fromkeys(f"AsIf.{isa}.Quant.{f}" for isa, f, _ in todo)))
    count, known = Counter(), 0
    for isa, function, change in todo:
        record = []
        try:
            failed, seen = run(isa, images[isa], function, change, timeout, record)
            word = "found" if failed else "passes"
            if failed != bool(change):
                word = "WRONG"
        except machine.Unknown as e:
            word, seen = "UNKNOWN", str(e)
            if isinstance(e, machine.Limit):
                word = "LIMIT"
                known += bool(change) and (change[0], change[2]) in KNOWN
            elif isinstance(e, machine.Refused):
                word = "no rule" if change == NO_RULE[isa] else "refused"
        if change == NO_RULE[isa] and word == "found":
            word = "WRONG"
        what = f"{change[0]:#x}, {change[3]}" if change else "no change"
        print(f"{isa} {function}: {word}: {what}: {seen}", flush=True)
        if log is not None:
            log.write("\n".join([f"== {isa} {function}: {word}: {what}", *record]))
            log.write("\n")
        count[word] += 1
    unknown = count["UNKNOWN"] + count["LIMIT"]
    print(
        f"{count['found']} changes found, {count['passes']} controls pass, "
        f"{count['no rule']} without a rule for the instruction, "
        f"{count['WRONG']} do not end as they must, {count['refused']} are refused, "
        f"{unknown} are unknown, {count['LIMIT']} of them at a limit, {known} of these are known"
    )
    bad = unknown > known or count["refused"]
    return 1 if count["WRONG"] else 2 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
