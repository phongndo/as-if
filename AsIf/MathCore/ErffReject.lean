import AsIf.MathCore.ErffAll

/-!
The checks behind `erff` reject wrong facts. Each case is one of the real computations with one thing
changed, next to the unchanged one.
-/

namespace AsIf.Erf
open Alg Packed Sweep MathCore EFT.Lane
open Cell (forceInts)
open Arc (lineFrom)

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

/-! ### The polynomials -/

/-- The coefficient `i` of a table with another last bit in its high word. -/
def nudge (T : List DF) (i : Nat) : List DF :=
  T.set i ⟨(T.getD i ⟨0#32, 0#32⟩).hi ^^^ 1#32, (T.getD i ⟨0#32, 0#32⟩).lo⟩

/-- One unit in the last place of a high word is too much, in each of the first five coefficients. -/
theorem head_needs_table_0 : headFit (nudge headT 0) headGap = false := by decide +kernel
theorem head_needs_table_1 : headFit (nudge headT 1) headGap = false := by decide +kernel
theorem head_needs_table_2 : headFit (nudge headT 2) headGap = false := by decide +kernel
theorem head_needs_table_3 : headFit (nudge headT 3) headGap = false := by decide +kernel
theorem head_needs_table_4 : headFit (nudge headT 4) headGap = false := by decide +kernel
theorem head_needs_gap : headOk (headGap/2) = false := by decide +kernel
theorem seg_needs_table_0 : segFit (nudge (segT 0) 0) 0 (segGap.getD 0 0) = false := by decide +kernel
theorem seg_needs_table_1 : segFit (nudge (segT 0) 1) 0 (segGap.getD 0 0) = false := by decide +kernel
theorem seg_needs_table_2 : segFit (nudge (segT 0) 2) 0 (segGap.getD 0 0) = false := by decide +kernel
theorem seg_needs_table_3 : segFit (nudge (segT 0) 3) 0 (segGap.getD 0 0) = false := by decide +kernel
theorem seg_needs_table_4 : segFit (nudge (segT 0) 4) 0 (segGap.getD 0 0) = false := by decide +kernel
/-- The polynomials belong to their segments. -/
theorem seg_needs_place : segFit (segT 3) 4 (segGap.getD 4 0) = false ∧ segFit (segT 4) 3 (segGap.getD 3 0) = false := by
  decide +kernel
/-- The series needs its terms and the right constant. -/
theorem series_needs_constant : kappa ≠ 357597632113414018393641866236 ∧ erfList.length = 90 := by decide +kernel
/-- A pair that is not normalized has no error bound. -/
theorem reach_needs_pairs : (reach (1/4) pairErr [⟨0x3f800000#32, 0x3f800000#32⟩]).1 = false ∧
    (reach (1/4) pairErr [⟨0x3f800000#32, 0x33000000#32⟩]).1 = true := by decide +kernel
theorem reach_needs_error : ¬ (reach (1/4) pairErr headT).2.2 ≤ 19290/2^60 := by decide +kernel

/-! ### The sweeps -/

/-- A piece of the binade 104 with one listed input. -/
def small : Piece := ⟨46, 23, ⟨8388608, 1619953, 47, 15, 4, 136, 4398049195460200191, 342010880555011276801, [9988852]⟩⟩

noncomputable def accepts (u : Piece) : Bool :=
  forceInts (lineFrom 46 21 (odd (ints headT))) fun L => u.ok L (149+21*46) 0 0 (headNeed*(u.band.lo+u.band.n))

theorem small_accepted : accepts small = true := by decide +kernel
/-- The listed input is really close to a midpoint. -/
theorem needs_listed : accepts { small with band := { small.band with skip := [] } } = false := by decide +kernel
/-- Eight times the distance is not true, and half of it is not enough. -/
theorem needs_distance : accepts { small with band := { small.band with D := 8*small.band.D } } = false ∧
    accepts { small with band := { small.band with D := small.band.D/2 } } = false := by decide +kernel
/-- Midpoints of the next binade are not midpoints here. -/
theorem needs_spacing : accepts { small with j := 24 } = false ∧ accepts { small with j := 22 } = false := by decide +kernel
/-- The bound for the dropped coefficients is needed. -/
theorem needs_cut : accepts { small with band := { small.band with c := 0 } } = false := by decide +kernel
/-- A binade without its first piece is not covered. -/
theorem cover_needs_pieces : chain (2^24) (headPieces 104) (2^23) = true ∧
    chain (2^24) ((headPieces 104).drop 1) (2^23) = false := by decide +kernel

/-! ### Single inputs -/

/-- The result for the listed input, and its neighbours. -/
theorem neighbours_rejected :
    (forceWord (wordOf 46 9988852) fun a => headF a fun y => exactOk 46 9988852 y) = true ∧
    (forceWord (wordOf 46 9988852) fun a => headF a fun y => exactOk 46 9988852 (y+1#32)) = false ∧
    (forceWord (wordOf 46 9988852) fun a => headF a fun y => exactOk 46 9988852 (y-1#32)) = false := by decide +kernel

/-- The rounded sum is wrong for every input in the table of the function. -/
theorem table_needed : (ASIF_HARD_ERF.all fun l => forceNat (150 - (at1 l 0#32).toNat/2^23) fun g =>
    !(cond (BitVec.ult (at1 l 0#32) 0x3f000000#32) (headF (at1 l 0#32) fun y => exactOk g (2^23 + (at1 l 0#32).toNat%2^23) y)
      (segF 0 (at1 l 0#32) fun y => exactOk g (2^23 + (at1 l 0#32).toNat%2^23) y))) = true := by decide +kernel

/-- The next segment's polynomial gives a wrong word. -/
theorem needs_segment : (segF 1 0x3f8fffff#32 fun y => exactOk 23 0x8fffff y) = true ∧
    (segF 2 0x3f8fffff#32 fun y => exactOk 23 0x8fffff y) = false := by decide +kernel

/-! ### Tiny arguments -/

/-- A listed significand is not clear of the multiples. -/
theorem tiny_needs_listed : (tinies.map fun u => tinyClear ({ u.1 with skip := [] }, u.2)) = [false, false, true, true] := by
  decide +kernel
/-- A tie is accepted only when the even word is on the side of the exact value. -/
theorem tie_sides : tinyInside (5*2^137) (5*2^137 - 2^112) (2^137) = true ∧
    tinyInside (7*2^137) (7*2^137 - 2^112) (2^137) = false ∧
    tinyInside (5*2^137) (5*2^137 + 2^112) (2^137) = false ∧ tinyInside (5*2^137) (5*2^137) (2^137) = false := by decide +kernel

end AsIf.Erf
