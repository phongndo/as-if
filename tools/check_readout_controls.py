"""Reject altered copies of the pinned ELF and a swapped Lean polynomial."""

import argparse
import os
import struct
import subprocess
from pathlib import Path
from typing import TYPE_CHECKING

if TYPE_CHECKING or __package__:
    from tools import check_readout_bindings as binding
else:
    import check_readout_bindings as binding


def image_controls(raw: bytes):
    binding.activation_words(raw)
    info = binding.elf_info(raw)
    eh = info["ElfHeader"]
    sections = {s["Section"]["Name"]["Name"]: s["Section"] for s in info["Sections"]}

    def sh(name):
        return eh["SectionHeaderOffset"] + 64 * sections[name]["Index"]

    def ph(index):
        return eh["ProgramHeaderOffset"] + 56 * index

    def offset(name, addr):
        s = sections[name]
        return s["Offset"] + addr - s["Address"]

    code = offset(".text", binding.BODY_VA)
    coeff = offset(".rodata", 0x1D2180)
    reloc = sections[".rela.dyn"]["Offset"]
    dynsym = sections[".dynsym"]["Offset"] + 24 * 635
    dynamic = sections[".dynamic"]["Offset"]
    rela_tag = dynamic + 16 * 22 + 8
    count_tag = dynamic + 16 * 30 + 8
    # Every control passes the original words through the same parser, with
    # only the listed field changed. A rejection for an unrelated reason fails.
    cases = [
        ("early return", code, b"\xc3", "body"),
        ("broadcast destination", code + 0x5A + 5, b"\x0d", "body"),
        ("broadcast address", code + 0x5A + 6, b"\xe0", "body"),
        ("FMA operand", code + 0x13B, b"\xd0", "body"),
        (
            "swap c5/c4",
            coeff,
            raw[coeff + 4 : coeff + 8] + raw[coeff : coeff + 4],
            "zmm8",
        ),
        ("high mask", offset(".rodata", 0x1D200F), b"\xff", "zmm6"),
        ("symbol extent", dynsym + 16, struct.pack("<Q", 493), "DynamicSymbols"),
        (
            "short data section",
            sh(".rodata") + 32,
            struct.pack("<Q", 8192),
            "bad range",
        ),
        ("NOBITS text", sh(".text") + 4, b"\x08", ".text mapping"),
        ("NOBITS data", sh(".rodata") + 4, b"\x08", ".rodata mapping"),
        ("writable data", sh(".rodata") + 8, b"\x03", ".rodata mapping"),
        ("non-executable code", ph(1) + 4, b"\x04", "PT_LOAD flags"),
        ("writable load", ph(2) + 4, b"\x06", "PT_LOAD flags"),
        (
            "overlapping loads",
            ph(1) + 40,
            struct.pack("<Q", 0x1BC001),
            "overlapping PT_LOAD",
        ),
        ("wrong file offset", sh(".rodata") + 24, b"\x40", ".rodata mapping"),
        ("short file mapping", ph(2) + 32, struct.pack("<Q", 4096), ".rodata mapping"),
        (
            "relocated code",
            reloc,
            struct.pack("<Q", binding.BODY_VA),
            "unexpected relocation",
        ),
        ("relocation info", sh(".rela.dyn") + 44, b"\x0d", "inconsistent .rela.dyn"),
        (
            "redirected DT_RELA",
            rela_tag,
            struct.pack("<Q", reloc + 24),
            "inconsistent .rela.dyn",
        ),
        (
            "invalid DT_RELACOUNT",
            count_tag,
            struct.pack("<Q", 65536),
            "inconsistent dynamic table",
        ),
        ("relocated c5", reloc, struct.pack("<Q", 0x1D2180), "unexpected relocation"),
    ]
    for label, pos, replacement, reason in cases:
        changed = raw[:pos] + replacement + raw[pos + len(replacement) :]
        if raw == changed:
            raise ValueError(f"inactive control: {label}")
        try:
            binding.activation_words(changed)
        except ValueError as e:
            if reason not in str(e):
                raise ValueError(f"wrong rejection of {label}: {e}") from e
        else:
            raise ValueError(f"accepted {label}")
    print(f"Rejected {len(cases)} in-memory ELF mutations")


def lean_control(words):
    # Keep every literal and exchange just the polynomial roles in the
    # generated equation. Require the original certificate to elaborate first.
    def elaborate(src):
        return subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
            cwd=binding.ROOT,
            input=src,
            check=False,
            env=dict(os.environ, LEAN_NUM_THREADS="1"),
            text=True,
            capture_output=True,
        )

    src = binding.certificate(words)
    original = elaborate(src)
    if original.returncode:
        raise ValueError(original.stdout + original.stderr)
    changed = elaborate(src.replace("Act.ma b z8 z9", "Act.ma b z9 z8"))
    diagnostic = (changed.stdout + changed.stderr).lower()
    if (
        changed.returncode != 1
        or "tactic `rfl` failed" not in diagnostic
        or "act.ma b 1026268951 1007099920" not in diagnostic
        or "timeout" in diagnostic
    ):
        raise ValueError(f"expected a failed polynomial equality, got {diagnostic}")
    print("Rejected swapped c5/c4 operands in the Lean equation")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lib", type=Path, default=binding.DEFAULT_LIB)
    p.add_argument(
        "--lean", action="store_true", help="also test after readout-bindings"
    )
    args = p.parse_args()
    raw = args.lib.read_bytes()
    image_controls(raw)
    if args.lean:
        lean_control(binding.activation_words(raw))


if __name__ == "__main__":
    main()
