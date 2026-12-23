import AsIf.MathCore.LgammaUp32
import AsIf.MathCore.LgammaWalks
import AsIf.MathCore.LgammaEnd
import AsIf.MathCore.LgammaTable

/-!
The checks behind `lgammaf` reject wrong facts. Each case is one of the real computations with one thing changed, next to the unchanged one.
-/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks withLog ratioF)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

/-! ### A strip: `[16, 32)`, the first quarter -/

/-- The listed inputs of a part, changed by `f`. -/
def change (f : List (Nat × Nat × Nat) → List (Nat × Nat × Nat)) (l : Marks) : Marks := l.map fun ex => (ex.1, f ex.2)

noncomputable def stripAccepts (margin : Nat → Nat → Nat → Nat → Nat) (cuts : Marks) : Bool :=
  partOk (fun L => posG 64 18 L 0 7) ⟨64, 380, 151, 86, 5, 23, 475, margin⟩ 5 68 21 15 15 [(0, 15), (0, 14), (0, 13)] [] cuts 0 1

theorem strip_accepted : stripAccepts (byPair 0 46 0) (p131_0.take 1) = true := by decide +kernel
/-- Every listed input is needed: the first and the last one. -/
theorem strip_needs_listed : stripAccepts (byPair 0 46 0) (change (·.drop 1) (p131_0.take 1)) = false ∧
    stripAccepts (byPair 0 46 0) (change (·.dropLast) (p131_0.take 1)) = false := by decide +kernel
/-- The neighbor of a listed result is wrong. -/
theorem strip_needs_words : stripAccepts (byPair 0 46 0) (change (·.map fun h => (h.1, h.2.1+1, h.2.2)) (p131_0.take 1)) = false := by decide +kernel
/-- Sixteen times the error of the code is too much for these cuts. -/
theorem strip_needs_error : stripAccepts (byPair 0 736 0) (p131_0.take 1) = false := by decide +kernel
/-- The code has the listed results and no others. -/
theorem runs_need_words : codes false 68 0 (p131_0.take 1) = true ∧
    codes false 68 0 (change (·.map fun h => (h.1, h.2.1+1, h.2.2)) (p131_0.take 1)) = false ∧
    codes true 68 0 (p131_0.take 1) = false := by decide +kernel

/-! ### A lane: `-2^20 - 1 < x < -2^20`, without the last quarters of the unit interval -/

noncomputable def laneAccepts (margin : Nat → Nat → Nat → Nat → Nat) (K1 : Nat) (cuts : Marks) : Bool :=
  rowsOk ⟨80, 160, 235, 128, 7, 3, 296, margin⟩ K1 22 9 7 9 0 1 7 0 4 7 131064 14 1048576 1 2 4 [(11, 0), (12, 0), (13, 0), (14, 0)] [(0, 3)] [] cuts 0 1

theorem lane_accepted : laneAccepts (byPair 58 35 2) 4 [([], [(67153, 3410990421, 2)])] = true := by decide +kernel
theorem lane_needs_listed : laneAccepts (byPair 58 35 2) 4 [([], [])] = false := by decide +kernel
theorem lane_needs_words : laneAccepts (byPair 58 35 2) 4 [([], [(67153, 3410990422, 2)])] = false := by decide +kernel
/-- The listed input belongs to its block of fractions. -/
theorem lane_needs_block : laneAccepts (byPair 58 35 2) 4 [([], [(67153, 3410990421, 1)])] = false := by decide +kernel

/-! ### The table and the ends -/

noncomputable def entryAccepts (i : Nat) (d : W) : Bool := withLog 120 fun L => ((ASIF_HARD_LGAMMA.drop i).take 1).all fun l =>
  forceWord (at1 l 0#32) fun x => forceWord (at1 l 1#32 + d) fun y => forceInt (val y) fun p =>
  cond (decide (val x < 0)) (negTest 120 L 12 x p) (posTest 120 L 12 x p)

/-- The neighbors of a result in the table are wrong, for a positive and a negative input. -/
theorem table_needs_words : entryAccepts 40 0#32 = true ∧ entryAccepts 40 1#32 = false ∧ entryAccepts 40 0xffffffff#32 = false ∧
    entryAccepts 104 0#32 = true ∧ entryAccepts 104 1#32 = false ∧ entryAccepts 104 0xffffffff#32 = false := by decide +kernel

/-- The input before `0x7c44af8e` has a value below the last midpoint. -/
theorem over_is_first : (withLog 120 fun L => farG 120 1 L (2^149) 0 (val 0x7c44af8d#32).natAbs fun a =>
    decide ((((2^25-1)*2^103*2^120 : Nat) : Int) < a.lo)) = false := by decide +kernel

theorem ends_need_words : (withLog 120 fun L => posTest 120 L 0 (at1 (ends.getD 63 []) 0#32) (val (at1 (ends.getD 63 []) 1#32))) = true ∧
    (withLog 120 fun L => posTest 120 L 0 (at1 (ends.getD 63 []) 0#32) (val (at1 (ends.getD 63 []) 1#32 - 1#32))) = false := by decide +kernel

/-! ### Next to 0 -/

/-- A walk without its first input, and with a smaller list and the margin of another function. -/
theorem walk_needs_listed : ({ walk4 with hits := walk4.hits.drop 1 }).clear grain = false := by decide +kernel
theorem walk_needs_grain : walk4.clear (fun e => 4*grain e) = false := by decide +kernel
/-- The value of a listed input is that of the code, and not that of its neighbor. -/
theorem small_needs_words : (withLog 120 fun L => smallTest 120 L false 0x0080300f#32 (val 0x42aeab90#32)) = true ∧
    (withLog 120 fun L => smallTest 120 L false 0x0080300f#32 (val 0x42aeab91#32)) = false := by decide +kernel

/-- The polynomial next to 1 with the last but one coefficient changed by `2^-50`. -/
theorem nearOne_needs_words : (ratioF (2^135) 2 1 fun L => lgamF 135 26 L 50 7 128 1 128 fun m =>
    polyF 135 110 0 1 128 (nearOne.set (nearOne.length-2) (nearOne.getD (nearOne.length-2) 0 + 2^60)) ⟨[], 0⟩ fun p =>
    modelAxpyF m (-1) p fun d => Nat.ble d.hi (2^55) && decide (-(2^55) ≤ d.lo)) = false := by decide +kernel

end AsIf.Lgamma
