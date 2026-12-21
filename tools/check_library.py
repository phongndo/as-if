"""Reflect the ELF and mapped ggml dot symbol, then replay tile and matrix equivalence."""

import argparse
import os
import subprocess
from hashlib import sha256
from pathlib import Path

from check_text import text

SYMBOL = "ggml_vec_dot_bf16"
EXPECTED = "96d29b5d16d6b0b0771e70e73fbd284b4963de5a37e7571bc2b1a8da9326ce43"

# Single-byte substitutions: bound, SIB, dot source, increment, branch
# displacement, shuffle, tail target, destination and return instruction.
CHANGES = [
    (0x06, 0x40, 0x41, "entry"),
    (0x29, 0x51, 0x52, "first"),
    (0x37, 0x6E, 0x66, "again"),
    (0x46, 0x80, 0x81, "again"),
    (0x4A, 0xD5, 0xD6, "again"),
    (0x66, 0x01, 0x00, "last"),
    (0xB3, 0x8E, 0x8D, "last"),
    (0x24C, 0x06, 0x07, "done"),
    (0x264, 0xC3, 0x90, "done"),
]


def certificate(data):
    lines = [
        "import Lean",
        "import AsIf",
        "open AsIf.X86 AsIf.X86.Library",
        f"def ggml : Code := {list(data)}",
        "theorem image : Image ggml := by constructor <;> decide +kernel",
    ]

    def audit(name):
        lines.extend(
            [
                f"#print axioms {name}",
                "run_cmd do",
                f"  for ax in ← Lean.collectAxioms `{name} do",
                "    unless [`propext, `Classical.choice, `Quot.sound].contains ax do",
                '      throwError "unexpected axiom: {ax}"',
            ]
        )

    for name, code, proof in (
        ("checked", "Dot.bytes", "equivalent image Dot.x86"),
        ("checkedNarrow", "Dot.Narrow.bytes", "Dot.Narrow.equivalent image"),
    ):
        lines.extend(
            [
                f"theorem {name} {{tile lib : State}} {{n i : Nat}}",
                "    (ht : Dot.Args tile n) (hl : Args lib n) (hi : i < 8)",
                "    (same : SameInputs tile lib n i) :",
                f"    ∃ u v, Dot.Run Dot.x86 (Dot.permissions tile) {code} 0 tile u ∧",
                "      Run Dot.x86 (permissions lib) ggml 0 lib v ∧",
                "      Dot.Post Dot.x86 tile u n ∧ Post Dot.x86 lib v n ∧",
                "      u.z 0 i = readD v.mem (dst lib) :=",
                f"  {proof} ht hl hi same",
            ]
        )
        audit(name)
    lines.extend(
        [
            "open Dot.Panel in",
            "theorem checkedProduct {d : Shape} {s : State} (h : Shared d s) :",
            "    ∃ out ref, Exec Dot.x86 s d Dot.bytes (schedule d) s.mem out ∧",
            "      Exec Dot.x86 s d Dot.Narrow.bytes (schedule d) s.mem out ∧",
            "      Rows Dot.x86 s d ggml (calls d) s.mem ref ∧ Dot.Panel.Post Dot.x86 s d out ∧",
            "      Agree s out ref ∧ ∀ i, i < d.m → ∀ j, j < d.n →",
            "        readD out (Dot.Panel.address d i j) = readD ref (Dot.Panel.address d i j) :=",
            "  matched image h",
        ]
    )
    audit("checkedProduct")
    for index, orig, value, field in CHANGES:
        if data[index] != orig:
            raise ValueError(f"wrong control at {index:#x}")
        lines.extend(
            [
                f"example : ¬ Image (ggml.set {index} {value}) := by",
                f"  intro h; have e := h.{field}; clear h; revert e; decide +kernel",
            ]
        )
    # A mutation in the unreachable scalar tail still meets the contract.
    lines.append(
        f"example : Image (ggml.set 183 {data[183] ^ 1}) := by constructor <;> decide +kernel"
    )
    return "\n".join(lines) + "\n"


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("library", type=Path)
    p.add_argument("executables", type=Path, nargs="+")
    args = p.parse_args()
    data = text(args.library, SYMBOL, linked=True)
    if len(data) != 613 or sha256(data).hexdigest() != EXPECTED:
        raise ValueError(
            f"changed {SYMBOL}: {len(data)} bytes, SHA-256 {sha256(data).hexdigest()}"
        )
    for exe in args.executables:
        if subprocess.check_output([exe.resolve(), "--text", SYMBOL]) != data:
            raise ValueError(f"{exe}: mapped {SYMBOL} differs from ELF")
    build = Path("build")
    proof = build / "CheckLibrary.lean"
    proof.write_text(certificate(data), encoding="utf-8")
    subprocess.run(
        [
            "lake",
            "env",
            "lean",
            "-DwarningAsError=true",
            "-R",
            build,
            "-o",
            proof.with_suffix(".olean"),
            proof,
        ],
        check=True,
    )
    path = subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"], text=True
    ).strip()
    prefix = subprocess.check_output(["lean", "--print-prefix"], text=True).strip()
    subprocess.run(
        [Path(prefix) / "bin/leanchecker", "--fresh", "--verbose", "CheckLibrary"],
        env=dict(
            os.environ, LEAN_PATH=f"{build.resolve()}:{path}", LEAN_NUM_THREADS="1"
        ),
        check=True,
    )
    (build / f"{SYMBOL}.text").write_bytes(data)
    print(
        f"{SYMBOL}: {len(data)} bytes, SHA-256 {EXPECTED}, ELF + {len(args.executables)} mapped; "
        f"five decode facts, both tiles and full product, {len(CHANGES)} rejected mutations, "
        "one unreachable control"
    )


if __name__ == "__main__":
    main()
