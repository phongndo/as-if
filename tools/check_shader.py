"""Reflect the assembled little-endian shader, and optionally the Vulkan argument."""

import argparse
import os
import struct
import subprocess
from hashlib import sha256
from pathlib import Path

BUILD = Path("build")
SPV = BUILD / "bf16.spv"
SHADER = "9d17a49d4a8bf1143a4959a452316c22e58e80ab5244efd30dac2c24cae92300"


def replay(module, lines):
    proof = BUILD / f"{module}.lean"
    proof.write_text("\n".join(lines) + "\n", encoding="utf-8")
    subprocess.run(
        [
            "lake",
            "env",
            "lean",
            "-DwarningAsError=true",
            "-R",
            BUILD,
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
        [Path(prefix) / "bin/leanchecker", "--fresh", "--verbose", module],
        env=dict(
            os.environ, LEAN_PATH=f"{BUILD.resolve()}:{path}", LEAN_NUM_THREADS="1"
        ),
        check=True,
    )
    print(
        f"{module}: verified and replayed, file SHA-256 {sha256(proof.read_bytes()).hexdigest()}"
    )


def certificate(namespace, data):
    module = {"SPIRV": "Shader", "AMD": "Launch"}[namespace]
    return [
        "import Lean",
        f"import AsIf.GPU.{module}",
        "open AsIf AsIf.GPU",
        f"open AsIf.GPU.{namespace}",
        "set_option maxRecDepth 8192",
        "set_option maxHeartbeats 4000000",
        f"def captured : List X86.Byte := {list(data)}",
        "theorem seen : wordsLE captured = some image := by decide +kernel",
        "example : wordsLE captured.dropLast = none := by decide +kernel",
        "example : wordsLE (captured ++ [0]) = none := by decide +kernel",
    ]


def audit(name="checked"):
    return [
        f"#print axioms {name}",
        "run_cmd do",
        f"  for ax in ← Lean.collectAxioms `{name} do",
        "    unless [`propext, `Classical.choice, `Quot.sound].contains ax do",
        '      throwError "unexpected axiom: {ax}"',
    ]


def check_shader(argument=None, image_only=False):
    data = SPV.read_bytes()
    if len(data) != 956 or sha256(data).hexdigest() != SHADER:
        raise ValueError("unexpected assembled shader")
    if argument is not None:
        actual = argument.read_bytes()
        if actual != data:
            raise ValueError("Vulkan argument differs from assembled SPIR-V")
        data = actual
    words = struct.unpack("<239I", data)
    if image_only:
        proof = BUILD / "ShaderBytes.lean"
        proof.write_text("\n".join(certificate("SPIRV", data)) + "\n", encoding="utf-8")
        subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", proof], check=True
        )
        print(
            f"SPIR-V: {len(data)} bytes, {SHADER}, assembled bytes match the checked image"
        )
        return
    # Check the literal byte stream in Lean, including the last 4 bytes.
    lines = certificate("SPIRV", data) + [
        "theorem checked {d : Layout} (h : Valid d) (m : X86.Memory) {xs : List Nat}",
        "    (perm : xs.Perm (plan d)) :",
        "    RaceFree d (binary captured d) ∧",
        "    ∃ t, run ⟨m, binary captured d⟩ xs = some t ∧ Post d m t :=",
        "  loaded seen h m perm",
        *audit(),
    ]
    # Change the ID bound, count, workgroup size, interface, layout,
    # constants, selection merge, operand IDs, masks, write and return.
    changes = [
        (3, 41, 40),
        (5, 0x20011, 17),
        (19, 64, 32),
        (25, 28, 27),
        (29, 4, 8),
        (34, 0, 4),
        (45, 0, 1),
        (48, 24, 25),
        (56, 1, 0),
        (69, 32, 64),
        (116, 16, 32),
        (124, 0x7FFF, 0x7FFE),
        (152, 5, 6),
        (160, 27, 28),
        (164, 28, 27),
        (172, 15, 16),
        (187, 16, 18),
        (202, 17, 18),
        (212, 21, 20),
        (222, 38, 35),
        (231, 40, 29),
        (234, 27, 28),
        (237, 0x100FD, 0x100FC),
        (238, 0x10038, 0x20038),
    ]
    for i, old, new in changes:
        if words[i] != old:
            raise ValueError(f"mutation precondition at dword {i}")
        lines.append(
            f"example : decode (image.set {i} {new}) ≠ some program := by decide +kernel"
        )
    lines.extend(
        [
            "example : decode image.dropLast = none := by decide +kernel",
            "example : decode (image ++ [0x10038]) = none := by decide +kernel",
            # Executable semantic controls. Distinguish malformed code, a
            # wrong but well-typed bias, an invalid shift and a bad input range.
            "def tiny : Layout := ⟨0, 64, 4, 8, 2⟩",
            "example : Valid tiny := by constructor <;> decide +kernel",
            "def sample (data : List Nat) (i : Nat) (x : Word) : Option Nat :=",
            "  match invoke data tiny i with",
            "  | .load 0 resume => match resume x with",
            "    | .store 64 y .done => some y.toNat",
            "    | _ => none",
            "  | _ => none",
            "example : sample image 0 0x00018000 = some 2 := by decide +kernel",
            "example : sample (image.set 124 0x7ffe) 0 0x00018000 = some 1 := by decide +kernel",
            "example : sample (image.set 116 32) 0 0x00018000 = none := by decide +kernel",
            "def failed : GPU.Task → Bool | .fault => true | _ => false",
            "example : failed (invoke (image.set 152 6) tiny 1) = true := by decide +kernel",
        ]
    )
    replay("CheckSuppliedShader" if argument is not None else "CheckShader", lines)
    print(
        f"SPIR-V: {len(data)} bytes SHA-256 {SHADER}, {len(changes)} word mutations, "
        "truncation, trailing data and semantic controls"
        + (", Vulkan shader argument identical" if argument is not None else "")
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--argument", type=Path)
    parser.add_argument("--image-only", action="store_true")
    args = parser.parse_args()
    check_shader(args.argument, args.image_only)
