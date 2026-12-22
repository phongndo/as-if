import AsIf.MathCore.Log2Main

/-!
The checks behind `log2f` reject wrong facts. Each case is one of the real computations with
one thing changed, next to the unchanged one.
-/

namespace AsIf.Log2
open Program MathCore EFT.Lane LogTools

set_option maxRecDepth 100000
set_option exponentiation.threshold 600

/-! The sweep needs each exception, and the right one. -/

def shortRun (skip : List Nat) : Run := ⟨0, 36, 1420, 2840, 7, 12, skip⟩

theorem sweep_accepts : (shortRun ((ones.getD 11 (shortRun [])).skip)).clear = true := by decide +kernel
theorem sweep_needs_exception : (shortRun ((ones.getD 11 (shortRun [])).skip.drop 1)).clear = false := by
  decide +kernel
theorem sweep_needs_right_exception :
    (shortRun ((ones.getD 11 (shortRun [])).skip.map (· + 1))).clear = false := by decide +kernel

/-! The direct evaluation finds the inputs on which the arithmetic alone is wrong. -/

/-- The comparisons for the arithmetic result, without the table of hard cases. -/
noncomputable def bareOk (lo : W) (j m : Nat) (e : Int) : Bool :=
  runFast 8 10 reduction [ASIF_LOG2_INVC.getD j 0, BitVec.ofNat 32 (0x3f800000+m)] 2 fun a b =>
  runFast 107 109 body [b, a] 2 fun p q =>
  runFast 20 22 tail [expWord e, lo, ASIF_LOG2_HI.getD j 0, q, p] 5 fun h l =>
  sideOk (target j m e) (addFast h l)

/-- The hard input 0x3f7e3274 has exponent -1 and belongs to cell 63. -/
theorem hard_input_is_wrong : bareOk (ASIF_LOG2_LO.getD 63 0) 63 0x7e3274 (-1) = false := by
  decide +kernel
theorem next_input_is_right : bareOk (ASIF_LOG2_LO.getD 63 0) 63 0x7e3275 (-1) = true := by
  decide +kernel

/-! The error analysis needs every rounding error that the program keeps. -/

/-- Drop the low part of the leading coefficient. -/
def lostLow : Op → Op
  | .const 0x32a57060#32 => .const 0#32
  | op => op

/-- Change the last bit of the third coefficient. -/
def wrongCoefficient : Op → Op
  | .const 0x3ef6384f#32 => .const 0x3ef63850#32
  | op => op

theorem error_needs_low_part :
    analyze (2^90) (body.map lostLow) small (bodyOk (2^90) (3*2^109)) = false := by decide +kernel
theorem error_needs_coefficient :
    analyze (2^90) (body.map wrongCoefficient) small (bodyOk (2^90) (3*2^109)) = false := by decide +kernel
theorem error_bound_is_tight : analyze (2^90) body small (bodyOk (2^90) (2^110)) = false := by
  decide +kernel

/-! A table entry of `log2f` may not be a few units off. -/

theorem entry_needs_low_word : 2^110 <
    ((val (ASIF_LOG2_HI.getD 1 0) + val (ASIF_LOG2_LO.getD 1 0 + 0x100#32))*2^11 -
      table.getD 1 0*2^60).natAbs := by decide +kernel

/-! The runs must cover every input. -/

theorem gap_in_runs : chain 1 (ones.drop 1) (2^23) = false := by decide +kernel

/-! The table of hard cases needs exactly its results. -/

def hardOk (x y : W) : Bool :=
  let m := ((decode x).1 &&& 0x7fffff#32).toNat
  sideOk (target ((m+2^16)/2^17) m (decode x).2.toInt) y

theorem hard_accepts : (ASIF_HARD_LOG2.all fun l => hardOk (at1 l 0#32) (at1 l 1#32)) = true := by
  decide +kernel
theorem hard_rejects : (ASIF_HARD_LOG2.all fun l => !hardOk (at1 l 0#32) (at1 l 1#32 + 1#32) &&
    !hardOk (at1 l 0#32) (at1 l 1#32 - 1#32)) = true := by decide +kernel

end AsIf.Log2
