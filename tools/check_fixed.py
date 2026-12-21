"""Check generated BF16 functions independently of the schedule generator."""

import argparse
import hashlib
import os
import subprocess
from pathlib import Path

from check_library import EXPECTED, SYMBOL
from check_text import text

BUILD = Path("build")
# The expected set and argument layouts are kept separate from fixed.py.
LAYOUTS = [
    (m, n, k)
    for m, n in [(4, 2), (4, 3), (6, 2), (8, 1), (12, 1)]
    for k in (64, 576, 1536)
]
FINGERPRINT = "1011dc0da24278f22870f4bdfd5a9251299b6993bd628e3cbb25cd9705b44db5"


def images(executables):
    result = {}
    for d in LAYOUTS:
        m, n, k = d
        name = f"as_if_bf16_{m}x{n}_{k}"
        code = text(BUILD / "fixed.o", name)
        for exe in executables:
            live = subprocess.check_output([exe.resolve(), "--text", name])
            if text(exe, name, linked=True) != code or live != code:
                raise ValueError(f"{exe}: linked or mapped {name} differs from object")
        result[d] = code
    h = hashlib.sha256(b"".join(result.values())).hexdigest()
    if h != FINGERPRINT:
        raise ValueError(f"unrecognized fixed-pitch build: {h}")
    print(
        f"fixed: {len(result)} symbols, {sum(map(len, result.values()))} bytes, SHA-256 {h}, "
        f"ELF + {len(executables)} linked and mapped copies per symbol",
        flush=True,
    )
    return result


def audit(name):
    return [
        f"#print axioms {name}",
        "run_cmd do",
        f"  for ax in ← Lean.collectAxioms `{name} do",
        "    unless [`propext, `Classical.choice, `Quot.sound].contains ax do",
        '      throwError "unexpected axiom: {ax}"',
    ]


def certificate(data):
    lines = [
        "import Lean",
        "import AsIf",
        "open AsIf.X86 AsIf.X86.Dot",
        "namespace CheckFixed",
        "set_option maxHeartbeats 4000000",
    ]
    for (m, n, k), raw in data.items():
        id = f"{m}x{n}_{k}"
        lines += [
            f"def d{id} : Fixed.Layout := ⟨{m},{n},{k}⟩",
            f"def b{id} : Code := {list(raw)}",
            f"theorem image{id} : Fixed.Image d{id} b{id} (Fixed.inferProgram b{id}) := by",
            "  constructor <;> decide +kernel",
            f"theorem checked{id} {{s : State}} (h : Fixed.Args d{id} s) :",
            f"    ∃ t, Run x86 (Fixed.permissions d{id} s) b{id} 0 s t ∧ Fixed.Post d{id} s t :=",
            f"  image{id}.correct h",
            *audit("CheckFixed.checked" + id),
        ]
    # All of these are changes to reachable instructions. The load
    # displacements exercise both EVEX forms in the same loop body.
    for off, before, after, field in (
        (1, 0xC0, 0xC9, "entry"),  # clear a different GPR
        (7, 0xC0, 0xC8, "entry"),  # different zero destination
        (0x98, 0x06, 0x07, "schedule"),  # substitute the A base for B
        (0xA5, 0xC2, 0xCA, "schedule"),  # break the chain assignment
        (0xAD, 0x30, 0x31, "schedule"),  # disp8: move by 64 bytes
        (0xCB, 0x00, 0x01, "schedule"),  # disp32: read outside the last row
        (0xCC, 0x00, 0x80, "entry"),  # negative disp32
        (0x228, 0x80, 0x40, "entry"),  # RAX step
        (0x22F, 0x40, 0x20, "entry"),  # RDX decrement
        (0x232, 0x5C, 0x5D, "entry"),  # branch into an instruction
        (-27, 0x04, 0x44, "last"),  # lane selection
        (-4, 0x18, 0x48, "last"),  # ambient rounding
        (-1, 0xC3, 0x90, "last"),
    ):  # remove RET
        raw = data[12, 1, 1536]
        if raw[off] != before:
            raise ValueError(f"mutation precondition at {off:#x}")
        i = off % len(raw)
        lines += [
            f"def bad{i} := b12x1_1536.set {i} {after}",
            f"example : ¬ Fixed.Image d12x1_1536 bad{i} (Fixed.inferProgram bad{i}) := by",
            f"  intro h; have e := h.{field}; clear h; revert e; decide +kernel",
        ]
    lines += [
        "def loopOps := (Fixed.inferProgram b12x1_1536).ops",
        # A dead load of the last valid vector is fine. Moving it just one
        # byte further is unsafe even though no output expression changes.
        "example : Fixed.check d12x1_1536 (loopOps ++ [.load 31 rdi 33856]) = true := by",
        "  decide +kernel",
        "example : Fixed.check d12x1_1536 (loopOps ++ [.load 31 rdi 33857]) = false := by",
        "  decide +kernel",
        "example : Fixed.check d12x1_576 loopOps = false := by decide +kernel",
        "end CheckFixed",
    ]
    return lines


def library():
    lines = [
        "import CheckFixed",
        "import CheckLibrary",
        "open AsIf.X86 AsIf.X86.Dot CheckFixed",
        "open Panel (Index grid address Tile)",
        "open Fixed.Product.Workers (Snapshot Concurrent team writes drain)",
        "private def template (k : Nat) : State :=",
        "  { reg := fun r => BitVec.ofNat 64 (match r.val with",
        "      | 2 => k | 4 => 0x8000000 | 6 => 0x2000000 | 7 => 0x1000000 | _ => 0)",
        "    z := fun _ _ => 0, cf := false, zf := false, mxcsr := 0x1f80, rip := 0",
        "    mem := fun _ => 0 }",
    ]
    for m, n, k in LAYOUTS:
        id = f"{m}x{n}_{k}"
        lines += [
            f"theorem equivalent{id} {{tile lib : State}} {{i : Nat}}",
            f"    (ht : Fixed.Args d{id} tile) (hl : Library.Args lib {k // 64}) (hi : i < {m * n})",
            f"    (same : Fixed.SameInputs d{id} tile lib i) :",
            f"    ∃ u v, Run x86 (Fixed.permissions d{id} tile) b{id} 0 tile u ∧",
            "      Library.Run x86 (Library.permissions lib) ggml 0 lib v ∧",
            f"      Fixed.Post d{id} tile u ∧ Library.Post x86 lib v {k // 64} ∧",
            "      u.z 0 i = readD v.mem (Library.dst lib) :=",
            f"  image{id}.equivalent image ht hl hi same",
            *audit("equivalent" + id),
            f"example : Panel.Shared ⟨576,{1 if n == 1 else 7},{k // 64},0x4000000⟩",
            f"    (template {k}) {m} {n} := by",
            "  constructor",
            "  · constructor <;> decide +kernel",
            "  all_goals decide +kernel",
            f"theorem product{id} {{d : Panel.Shape}} {{s : State}} {{p : Nat}} {{xs : List Index}}",
            f"    (h : Panel.Shared d s {m} {n}) (pitch : count s = {k}) (hp : 0 < p)",
            "    (order : xs.Perm (grid d)) :",
            f"    ∃ out ref, Fixed.Product.Exec s d d{id} b{id}",
            f"        (Fixed.Product.schedule d d{id} p) s.mem out ∧",
            "      Panel.Rows x86 s d ggml xs s.mem ref ∧ Panel.Post x86 s d out ∧",
            "      Panel.Agree s out ref ∧ ∀ i, i < d.m → ∀ j, j < d.n →",
            "        readD out (address d i j) = readD ref (address d i j) :=",
            f"  Fixed.Product.matched image{id} image h pitch hp order",
            *audit("product" + id),
            f"theorem concurrent{id} {{d : Panel.Shape}} {{s : State}} {{p n : Nat}}",
            f"    (h : Panel.Shared d s {m} {n}) (pitch : count s = {k})",
            "    (hp : 0 < p) (hn : 0 < n) {snap : Tile → State}",
            f"    (ready : ∀ t ∈ team d d{id} p n, Snapshot d d{id} s (snap t))",
            "    {ys : List Index} (order : ys.Perm (grid d)) :",
            "    ∃ ref, Panel.Rows x86 s d ggml ys s.mem ref ∧",
            f"      ∀ xs, xs.Perm (writes d d{id} (team d d{id} p n)) → ∀ clock,",
            f"        (∃ r, Concurrent d d{id} b{id} snap r (team d d{id} p n) xs clock) ∧",
            f"        ∀ r, Concurrent d d{id} b{id} snap r (team d d{id} p n) xs clock →",
            f"          let out := drain d d{id} r s.mem xs",
            "          Panel.Post x86 s d out ∧ Panel.Agree s out ref ∧",
            "          ∀ i, i < d.m → ∀ j, j < d.n →",
            "            readD out (address d i j) = readD ref (address d i j) :=",
            f"  Fixed.Product.Workers.interleaved image{id} image h pitch hp hn ready order",
            *audit("concurrent" + id),
        ]
    return lines


def replay(module, lines):
    path = BUILD / f"{module}.lean"
    path.write_text("\n".join(lines) + "\n")
    lean_path = subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"], text=True
    ).strip()
    prefix = (
        Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
        / "bin"
    )
    env = dict(
        os.environ, LEAN_PATH=f"{BUILD.resolve()}:{lean_path}", LEAN_NUM_THREADS="1"
    )
    subprocess.run(
        [
            prefix / "lean",
            "-DwarningAsError=true",
            "-R",
            BUILD,
            "-o",
            path.with_suffix(".olean"),
            path,
        ],
        env=env,
        check=True,
    )
    subprocess.run(
        [prefix / "leanchecker", "--fresh", "--verbose", module], env=env, check=True
    )
    print(
        f"{module}: verified and replayed, file SHA-256 {hashlib.sha256(path.read_bytes()).hexdigest()}"
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--library", action="store_true")
    group.add_argument("--emit-text", action="store_true")
    group.add_argument("--mapped-only", action="store_true")
    parser.add_argument("executables", type=Path, nargs="+")
    args = parser.parse_args()
    data = images(args.executables)
    if args.library:
        for exe in args.executables:
            live = subprocess.check_output([exe.resolve(), "--text", SYMBOL])
            if hashlib.sha256(live).hexdigest() != EXPECTED:
                raise ValueError(f"{exe}: unexpected mapped row routine")
        replay("CheckFixedLibrary", library())
    elif args.emit_text:
        for (m, n, k), raw in data.items():
            (BUILD / f"as_if_bf16_{m}x{n}_{k}.text").write_bytes(raw)
    elif not args.mapped_only:
        replay("CheckFixed", certificate(data))


if __name__ == "__main__":
    main()
