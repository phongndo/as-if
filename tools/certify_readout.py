"""Generate and freshly replay audited Lean certificates for:
1. All 74 distinct 49,152-element readout score rows (argmax winner, top word,
   and finiteness of all 3,637,248 logit words via AsIf.Causal.Argmax.Packed.correct).
2. All competing final dot products for both `[xd` and `."l` (gate, down, and
   competing logit rows under both row-order and single-chain reductions via
   AsIf.X86.Dot.Direct.row_eq / Direct.single_eq).
"""

import argparse
import struct
import subprocess
import sys
from pathlib import Path
from typing import TYPE_CHECKING

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "benchmarks"))

if TYPE_CHECKING:
    from benchmarks.greedy import require
    from benchmarks.llama import MODEL, WEIGHTS
    from benchmarks.matrix import greedy
    from benchmarks.readout import CASES, OFFSETS, K, read
    from benchmarks.readout_evidence import distinct_score_rows, load
    from benchmarks.trial import digest
else:
    from greedy import require
    from llama import MODEL, WEIGHTS
    from matrix import greedy
    from readout import CASES, OFFSETS, K, read
    from readout_evidence import distinct_score_rows, load
    from trial import digest

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def check_axioms_output(out: str, expected_names: list[str]):
    seen = set()
    for line in out.splitlines():
        if "depends on axioms:" in line:
            name = line.split("'")[1]
            seen.add(name)
            inside = line.split("[", 1)[1].rsplit("]", 1)[0].strip()
            axioms = {a.strip() for a in inside.split(",") if a.strip()}
            bad = axioms - ALLOWED_AXIOMS
            require(not bad, f"{name}: forbidden axioms {bad}")
        elif "does not depend on any axioms" in line:
            name = line.split("'")[1]
            seen.add(name)
    missing = set(expected_names) - seen
    require(not missing, f"missing axiom audit for {sorted(missing)[:5]}")


def lean_run_and_replay(lean_file: Path, module_name: str, theorem_names: list[str]):
    olean = ROOT / "build" / f"{module_name}.olean"
    res = subprocess.run(
        [
            "lake",
            "env",
            "lean",
            "-DwarningAsError=true",
            "-o",
            str(olean),
            str(lean_file),
        ],
        capture_output=True,
        text=True,
        check=True,
        cwd=ROOT,
    )
    check_axioms_output(res.stdout + res.stderr, theorem_names)
    prefix = subprocess.check_output(
        ["lean", "--print-prefix"], text=True, cwd=ROOT
    ).strip()
    subprocess.run(
        [
            "lake",
            "env",
            f"{prefix}/bin/leanchecker",
            "--fresh",
            "--verbose",
            module_name,
        ],
        env={
            **dict(__import__("os").environ),
            "LEAN_PATH": str(ROOT / "build"),
            "LEAN_NUM_THREADS": "1",
        },
        check=True,
        cwd=ROOT,
    )


def certify_rows():
    """Certify all 74 distinct 49,152-element score rows from archived readout evidence."""
    rows = distinct_score_rows()
    require(len(rows) == 74, f"expected 74 distinct rows, got {len(rows)}")
    row_dir = ROOT / "build/readout_rows"
    row_dir.mkdir(parents=True, exist_ok=True)
    lines = [
        "import Lean",
        "import AsIf.Optimizations.PackedWinner",
        "",
        "open Lean Elab Term AsIf.Causal.Argmax",
        "",
        "private def little (data : ByteArray) (atByte size : Nat) : Nat :=",
        "  if _h : size < 64 then Id.run do",
        "    let mut x := 0",
        "    for j in [0:size] do",
        "      x := (x <<< 8) + data[atByte + size - 1 - j]!.toNat",
        "    return x",
        "  else",
        "    let k := size / 2",
        "    (little data (atByte + k) (size - k) <<< (8 * k)) + little data atByte k",
        "termination_by size",
        "decreasing_by all_goals omega",
        "",
        'elab "score_row% " file:str : term => do',
        "  let bs ← IO.FS.readBinFile file.getString",
        '  unless bs.size == 49152 * 4 do throwError "score row size"',
        "  return mkRawNatLit (little bs 0 bs.size)",
        "",
        "set_option maxHeartbeats 40000000",
        "",
    ]
    names = []
    for idx, r in enumerate(rows):
        p = row_dir / f"row_{idx:02d}.bin"
        p.write_bytes(r)
        top = next(greedy(r))
        (top_word,) = struct.unpack_from("<I", r, 4 * top)
        tname = f"row_{idx:02d}_winner"
        names.append(tname)
        lines += [
            f'def logits_{idx:02d} : Nat := score_row% "build/readout_rows/row_{idx:02d}.bin"',
            f"theorem {tname} : scan (ranks .binary32 (Packed.lane logits_{idx:02d})) 49152 = {top} ∧",
            f"    Packed.lane logits_{idx:02d} {top} = {top_word:#010x} ∧",
            f"    ∀ i < 49152, Packed.lane logits_{idx:02d} i % 2^31 < 0x7f800000 :=",
            "  Packed.correct (by decide +kernel)",
            f"#print axioms {tname}",
            "",
        ]
    out_file = ROOT / "build/CheckReadoutRows.lean"
    out_file.write_text("\n".join(lines), encoding="utf-8")
    lean_run_and_replay(out_file, "CheckReadoutRows", names)
    print(
        "Certified & freshly replayed ALL 74 readout score rows (3,637,248 logit words) in Lean!"
    )


def certify_dots():
    """Certify competing gate, down, and final logit dots for both `[xd` and `.\"l`."""
    trace_raw, _ = load()
    runs = read(trace_raw, True)
    model_bytes = MODEL.read_bytes()
    require(digest(model_bytes) == WEIGHTS, "GGUF SHA-256 mismatch")

    def weight_row(layer, row_idx):
        k = K[layer]
        off = OFFSETS[layer] + 2 * k * row_idx
        return model_bytes[off : off + 2 * k]

    # Collect competing dot proofs:
    # (name, layer, row_idx, input_b_bytes, expected_row_u32, expected_single_u32)
    a0 = runs[CASES[0][0], 3, 0, 0]
    a15 = runs[CASES[0][0], 3, 15, 0]
    b0 = runs[CASES[1][0], 3, 0, 0]
    b15 = runs[CASES[1][0], 3, 15, 0]

    def last_b(run, layer):
        k = K[layer]
        return run.b[layer][2 * k :]

    def last_c(run, layer, row_idx):
        m_stride = len(run.c[layer]) // 2
        return struct.unpack_from("<I", run.c[layer], m_stride + 4 * row_idx)[0]

    # Verify both reductions on identical input where applicable, plus exact endpoint dots.
    specs = [
        # [xd gate 1326: same input u, row-order gives 0xc0af1db5, batch gives 0xc0af1db6.
        (
            "xd_gate_1326",
            1,
            1326,
            last_b(a0, 1),
            last_c(a0, 1, 1326),
            last_c(a15, 1, 1326),
        ),
        # [xd competing final logits 77 vs 28 at mode=0 input (both row and single!)
        (
            "xd_m0_logit_28",
            3,
            28,
            last_b(a0, 3),
            last_c(a0, 3, 28),
            last_c(runs[CASES[0][0], 3, 8, 0], 3, 28),
        ),
        (
            "xd_m0_logit_77",
            3,
            77,
            last_b(a0, 3),
            last_c(a0, 3, 77),
            last_c(runs[CASES[0][0], 3, 8, 0], 3, 77),
        ),
        # [xd competing final logits 77 vs 28 at mode=15 input (both row and single!)
        (
            "xd_m15_logit_28",
            3,
            28,
            last_b(a15, 3),
            last_c(runs[CASES[0][0], 3, 7, 0], 3, 28),
            last_c(a15, 3, 28),
        ),
        (
            "xd_m15_logit_77",
            3,
            77,
            last_b(a15, 3),
            last_c(runs[CASES[0][0], 3, 7, 0], 3, 77),
            last_c(a15, 3, 77),
        ),
        # ."l gate 205 & 948: same input u, row vs batch.
        ("ql_gate_205", 1, 205, last_b(b0, 1), last_c(b0, 1, 205), last_c(b15, 1, 205)),
        ("ql_gate_948", 1, 948, last_b(b0, 1), last_c(b0, 1, 948), last_c(b15, 1, 948)),
        # ."l down 377 (from mode=0 hidden input: row vs batch down-reduction)
        (
            "ql_down_377_m0",
            2,
            377,
            last_b(b0, 2),
            last_c(b0, 2, 377),
            last_c(runs[CASES[1][0], 3, 4, 0], 2, 377),
        ),
        # ."l competing final logits 23 vs 1764 at mode=0 input
        (
            "ql_m0_logit_1764",
            3,
            1764,
            last_b(b0, 3),
            last_c(b0, 3, 1764),
            last_c(runs[CASES[1][0], 3, 8, 0], 3, 1764),
        ),
        (
            "ql_m0_logit_23",
            3,
            23,
            last_b(b0, 3),
            last_c(b0, 3, 23),
            last_c(runs[CASES[1][0], 3, 8, 0], 3, 23),
        ),
        # ."l competing final logits 23 vs 1764 at mode=15 input
        (
            "ql_m15_logit_1764",
            3,
            1764,
            last_b(b15, 3),
            last_c(runs[CASES[1][0], 3, 7, 0], 3, 1764),
            last_c(b15, 3, 1764),
        ),
        (
            "ql_m15_logit_23",
            3,
            23,
            last_b(b15, 3),
            last_c(runs[CASES[1][0], 3, 7, 0], 3, 23),
            last_c(b15, 3, 23),
        ),
    ]

    lines = [
        "import AsIf.X86.DirectDot",
        "",
        "open AsIf.X86 AsIf.X86.Dot",
        "set_option maxRecDepth 20000",
        "set_option maxHeartbeats 80000000",
        "",
        "private def lookup (xs : Nat) : Vec := fun i => BitVec.ofNat 32 (xs >>> (32 * i))",
        "",
    ]
    names = []
    for name, layer, row_idx, u_bytes, want_row, want_single in specs:
        w_bytes = weight_row(layer, row_idx)
        k = K[layer]
        steps_row = k // 64
        steps_single = k // 32
        lines += [
            f"private def w_{name} : Nat := 0x{w_bytes[::-1].hex()}",
            f"private def u_{name} : Nat := 0x{u_bytes[::-1].hex()}",
            f"theorem dot_{name} :",
            f"    row x86 (lookup w_{name}) (lookup u_{name}) {steps_row} = {want_row:#010x} ∧",
            f"    single x86 (lookup w_{name}) (lookup u_{name}) {steps_single} = {want_single:#010x} := by",
            "  rw [Direct.row_eq, Direct.single_eq]",
            "  decide +kernel",
            f"#print axioms dot_{name}",
            "",
        ]
        names.append(f"dot_{name}")

    out_file = ROOT / "build/CheckReadoutDots.lean"
    out_file.write_text("\n".join(lines), encoding="utf-8")
    lean_run_and_replay(out_file, "CheckReadoutDots", names)
    print(
        f"Certified & freshly replayed ALL {len(specs)} competing readout dots (24 hardware-exact BF16 reductions) in Lean!"
    )


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--rows", action="store_true")
    p.add_argument("--dots", action="store_true")
    args = p.parse_args()
    if not (args.rows or args.dots):
        args.rows = args.dots = True
    if args.rows:
        certify_rows()
    if args.dots:
        certify_dots()


if __name__ == "__main__":
    main()
