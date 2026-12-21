"""Check each selected instruction in original and edited row objects."""

import re
import subprocess

from pin import BUILD, objects, require, section

# Offsets are relative to .text in both unlinked row objects. Only these
# eight instructions are in Pins.lean. Read instruction lengths from the
# disassembler so a cut through part of an instruction cannot match.
OPS = {
    0xE1: "vpinsrw",
    0xE8: "vpinsrw",
    0x103: "vpunpcklwd",
    0x114: "vcvtph2ps",
    0x119: "vmulps",
    0x15F: "vbroadcastss",
    0x164: "vmovshdup",
    0x169: "vbroadcastss",
}


def check(obj, text, lean):
    dump = subprocess.check_output(["llvm-objdump", "-d", obj], text=True)
    picked = {}
    for line in dump.splitlines():
        first, _, rest = line.partition("\t")
        addr, colon, data = first.partition(":")
        if not rest or not colon or not re.fullmatch(r"[0-9a-f]+", addr.strip()):
            continue
        i = int(addr, 16)
        if i in OPS:
            code = bytes.fromhex(data)
            require(
                i not in picked
                and rest.split()[0] == OPS[i]
                and code
                and text[i : i + len(code)] == code,
                ("instruction", i),
            )
            picked[i] = code
    require(
        tuple(picked) == tuple(OPS) and b"".join(picked.values()) == lean,
        "object/Lean instruction slice",
    )


def flags_probe():
    """Extract both fragments from the actual linked MXCSR executable."""
    path = BUILD / "pin-flags"
    image = section(path)
    sections = subprocess.check_output(["llvm-objdump", "-h", path], text=True)
    [base] = [
        int(r[3], 16)
        for line in sections.splitlines()
        if (r := line.split())[1:2] == [".text"]
    ]
    labels = subprocess.check_output(["llvm-nm", "--defined-only", path], text=True)
    loc = {
        r[2]: int(r[0], 16) - base
        for line in labels.splitlines()
        if len(r := line.split()) == 3 and r[1] in ("T", "t")
    }
    for name in ("stock", "edited"):
        start, end = loc[name + "_begin"], loc[name + "_end"]
        require(0 <= loc[name] < start < end <= len(image), "flag probe boundaries")
        yield image[start:end]


def main():
    paths, code = objects()
    lean = subprocess.check_output(
        [
            "lake",
            "env",
            "lean",
            "-DwarningAsError=true",
            "--run",
            "tests/llvm/PinBytes.lean",
        ],
        text=True,
    )
    for obj, t, line, probe in zip(
        paths, code, lean.splitlines(), flags_probe(), strict=True
    ):
        data = bytes(map(int, line.split()))
        check(obj, t, data)
        require(probe == data, "linked flag probe differs from proved slice")
        try:
            check(obj, t, data[:-1] + bytes([data[-1] ^ 1]))
        except ValueError as exc:
            require(str(exc) == "object/Lean instruction slice", "unexpected control")
        else:
            raise ValueError("accepted a changed byte in the proof input")
    print(
        "PinMerge Lean, row and flag probe slices matched, mutation rejected for both programs"
    )


if __name__ == "__main__":
    main()
