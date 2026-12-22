import AsIf.MathCore.Exp10Runs
import AsIf.MathCore.Exp10Main
import AsIf.MathCore.ExpReject

/-!
The checks behind `exp10f` reject wrong facts. `ExpReject` covers the parts that `expf` shares.
-/

namespace AsIf.Exp10
open Program MathCore EFT EFT.Lane
open AsIf.Exp (Run cellWith pointOk hardOk)

set_option maxRecDepth 100000
set_option Elab.async false

/-! The sweep needs each exception, the right one, and the right step. -/

theorem step_accepts : cellWith p5 14 [33607] = true := by decide +kernel
theorem step_needs_exception : cellWith p5 14 [] = false := by decide +kernel
theorem step_needs_right_exception : cellWith p5 14 [33608] = false := by decide +kernel

theorem blocks_accept : cellWith p0 0 [13894] = true := by decide +kernel
theorem blocks_need_exception : cellWith p0 0 [] = false := by decide +kernel
theorem blocks_need_right_exception : cellWith p0 0 [13895] = false := by decide +kernel

/-! The point checks notice one unit in the last place of the reduced argument. -/

theorem point_accepts : pointOk base hardWords argFast p5.g (p5.lo + 33607) = true := by decide +kernel
theorem point_needs_argument : pointOk base hardWords (fun x f => argFast x fun h l => f (h + 1#32) l)
    p5.g (p5.lo + 33607) = false := by decide +kernel

/-- `10^x` is not `e^x`. -/
theorem point_needs_base : pointOk (2^100) hardWords argFast p5.g (p5.lo + 33607) = false := by
  decide +kernel

/-- A hard input, without its exemption from the point checks. -/
noncomputable def hardPoint (x : W) : Bool :=
  let m : Nat := 2^23 + x.toNat % 2^23
  pointOk base [] argFast (150 - x.toNat % 2^31 / 2^23)
    (if 2^31 ≤ x.toNat then -(m : Int) else (m : Int))

/-- The arithmetic alone is wrong on the first 26 entries of the table. -/
theorem hard_inputs_are_wrong : ((hardWords.take 26).all fun x => !hardPoint x) = true := by
  decide +kernel

/-- It is right on the last one, so the table does not need `0xc2349e35`. -/
theorem last_entry_is_redundant : hardWords.drop 26 = [0xc2349e35#32] ∧
    hardPoint 0xc2349e35#32 = true := by decide +kernel

/-- An entry may not be one unit off. -/
theorem hard_rejects : (ASIF_HARD_EXP10.all fun l => hardOk base (at1 l 0#32) (at1 l 1#32) &&
    !hardOk base (at1 l 0#32) (at1 l 1#32 + 1#32) &&
    !hardOk base (at1 l 0#32) (at1 l 1#32 - 1#32)) = true := by decide +kernel

/-! The error analysis of the product. -/

/-- Drop the low part of `log2 10`. -/
def lostRate : Op → Op
  | .const 0x33979a37#32 => .const 0#32
  | op => op

theorem product_needs_low_part : check (2^80) (reduction.map lostRate) (binade false 150)
    (productClose false 150) = false := by decide +kernel

/-! The ends of the range are sharp. -/

theorem ends_are_sharp : as_if_exp10f_cr 0x421a209a#32 = 0x7f7fffb3#32 ∧
    as_if_exp10f_cr 0xc2349e35#32 = 1#32 ∧ as_if_exp10f_cr 0xc2349e36#32 = 0#32 := by decide +kernel

end AsIf.Exp10
