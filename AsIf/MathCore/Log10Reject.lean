import AsIf.MathCore.Log10Main
import AsIf.MathCore.Log10Walks

/-!
The checks behind `log10f` reject wrong facts. Each case is one of the real computations with
one thing changed, next to the unchanged one.
-/

namespace AsIf.Log10
open Program MathCore EFT.Lane LogTools Cross

set_option maxRecDepth 100000
set_option exponentiation.threshold 600
set_option Elab.async false

/-! A walk needs each of its exceptions, and the right one. -/

/-- The first blocks of `up0`. -/
def short (hits : List (Nat × Nat × Int)) : Walk :=
  { up0 with blocks := 32, hits := hits.takeWhile fun x => Nat.blt x.1 (32*2^15) }

theorem walk_has_exceptions : 2 ≤ (short up0.hits).hits.length := by decide +kernel
theorem walk_accepts : (short up0.hits).clear grain = true := by decide +kernel
theorem walk_needs_exception : (short (up0.hits.drop 1)).clear grain = false := by decide +kernel
theorem walk_needs_right_input :
    (short (up0.hits.map fun x => (x.1, x.2.1+1, x.2.2))).clear grain = false := by decide +kernel
theorem walk_needs_right_midpoint :
    (short (up0.hits.map fun x => (x.1+1, x.2.1, x.2.2))).clear grain = false := by decide +kernel

/-! The constants of a walk have to be the powers of ten, and each table entry the square of the one before. -/

theorem constants_accepted : up0.fits (upPowers.getD · ⟨0, 0⟩) 16 = true := by decide +kernel
theorem start_is_checked : ({ up0 with c := up0.c+2 } : Walk).fits (upPowers.getD · ⟨0, 0⟩) 16 = false := by
  decide +kernel
theorem step_is_checked : ({ up0 with step := up0.step+2 } : Walk).fits (upPowers.getD · ⟨0, 0⟩) 16 = false := by
  decide +kernel
theorem scale_is_checked : up0.fits (upPowers.getD · ⟨0, 0⟩) 17 = false := by decide +kernel
theorem sign_is_checked : up0.fits (downPowers.getD · ⟨0, 0⟩) 16 = false := by decide +kernel
theorem powers_are_checked : squares (upPowers.set 20 ⟨(upPowers.getD 20 ⟨0, 0⟩).M+8, 0⟩) = false := by decide +kernel

/-! The direct evaluation finds the inputs on which the arithmetic alone is wrong. -/

theorem table_is_needed : (hardWords.all fun x =>
    let m := ((Log2.decode x).1 &&& 0x7fffff#32).toNat
    !pointOk m (Log2.decode x).2.toInt) = true := by decide +kernel

theorem ordinary_inputs_pass : ((List.range 20).all fun i => pointOk (0x123456+i) 5) = true := by decide +kernel

/-! The error analysis needs the low word of `log10 2`, and its bound is not far from the smallest one. -/

/-- Drop the low part of `log10 2`. -/
def lostLow : Macro → Macro
  | .op (.const 0xb2760860#32) => .op (.const 0#32)
  | m => m

theorem error_accepts : analyzeM (2^90) tailM (wide 5 (2^159, 2^159)) (tailOk (2^90) (gap 5)) = true := by
  decide +kernel
theorem error_needs_low_part :
    analyzeM (2^90) (tailM.map lostLow) (wide 5 (2^159, 2^159)) (tailOk (2^90) (gap 5)) = false := by decide +kernel
theorem error_bound_is_tight :
    analyzeM (2^90) tailM (wide 5 (2^159, 2^159)) (tailOk (2^90) (gap 5/2)) = false := by decide +kernel

/-! The table of hard cases needs exactly its results. -/

def hardOk (x y : W) : Bool :=
  let m := ((Log2.decode x).1 &&& 0x7fffff#32).toNat
  sideOk (target ((m+2^16)/2^17) m (Log2.decode x).2.toInt) y

theorem hard_accepts : (ASIF_HARD_LOG10.all fun l => hardOk (at1 l 0#32) (at1 l 1#32)) = true := by
  decide +kernel
theorem hard_rejects : (ASIF_HARD_LOG10.all fun l => !hardOk (at1 l 0#32) (at1 l 1#32 + 1#32) &&
    !hardOk (at1 l 0#32) (at1 l 1#32 - 1#32)) = true := by decide +kernel

end AsIf.Log10
