import AsIf.MathCore.ExpGridRuns
import AsIf.MathCore.ExpMain

/-!
The checks behind `expf` reject wrong facts. Each case is one of the real computations with
one thing changed, next to the unchanged one.
-/

namespace AsIf.Exp
open Program MathCore EFT EFT.Lane

set_option maxRecDepth 100000
set_option Elab.async false

/-! Both sweep engines need each exception, and the right one. -/

/-- One cell of a run, with another list of exceptions. -/
noncomputable def cellWith (r : Run) (i : Nat) (skip : List Nat) : Bool :=
  Run.part { r with skip := skip } i 1

theorem step_accepts : cellWith p6 7 [20483] = true := by decide +kernel
theorem step_needs_exception : cellWith p6 7 [] = false := by decide +kernel
theorem step_needs_right_exception : cellWith p6 7 [20484] = false := by decide +kernel

theorem blocks_accept : cellWith p0 4 [781414] = true := by decide +kernel
theorem blocks_need_exception : cellWith p0 4 [] = false := by decide +kernel
theorem blocks_need_right_exception : cellWith p0 4 [781415] = false := by decide +kernel

/-- A run must cover its inputs: neither the first nor the last cell may be missing. -/
theorem run_needs_every_cell : (p6.sound && !Run.sound { p6 with c0 := p6.c0+1, count := p6.count-1 } &&
    !Run.sound { p6 with count := p6.count-1 }) = true := by decide +kernel

/-! The point checks notice one unit in the last place of the reduced argument. -/

theorem point_accepts : pointOk (2^100) hardWords argFast p6.g (p6.lo + 20483) = true := by
  decide +kernel
theorem point_needs_argument : pointOk (2^100) hardWords
    (fun x f => argFast x fun h l => f (h + 1#32) l) p6.g (p6.lo + 20483) = false := by decide +kernel

/-- A hard input, without its exemption from the point checks. -/
noncomputable def hardPoint (x : W) : Bool :=
  let m : Nat := 2^23 + x.toNat % 2^23
  pointOk (2^100) [] argFast (150 - x.toNat % 2^31 / 2^23)
    (if 2^31 ≤ x.toNat then -(m : Int) else (m : Int))

/-- The arithmetic alone is wrong on every entry of the table. -/
theorem hard_inputs_are_wrong : (hardWords.all fun x => !hardPoint x) = true := by decide +kernel

/-- An entry may not be one unit off. -/
theorem hard_rejects : (ASIF_HARD_EXP.all fun l => hardOk (2^100) (at1 l 0#32) (at1 l 1#32) &&
    !hardOk (2^100) (at1 l 0#32) (at1 l 1#32 + 1#32) &&
    !hardOk (2^100) (at1 l 0#32) (at1 l 1#32 - 1#32)) = true := by decide +kernel

/-! The error analysis needs every low word and every coefficient. -/

/-- Drop the low part of `ln 2` in the polynomial. -/
def lostLow : Op → Op
  | .const 0xb102e308#32 => .const 0#32
  | op => op

/-- Change the last bit of the third coefficient. -/
def wrongCoefficient : Op → Op
  | .const 0x3e75fdf0#32 => .const 0x3e75fdf1#32
  | op => op

/-- Drop the low part of `1/ln 2` in the reduction. -/
def lostRate : Op → Op
  | .const 0x32a57060#32 => .const 0#32
  | op => op

theorem error_needs_low_part :
    check (2^90) (program.map lostLow) start (close (2^90) (2^116)) = false := by decide +kernel
theorem error_needs_coefficient :
    check (2^90) (program.map wrongCoefficient) start (close (2^90) (2^116)) = false := by
  decide +kernel
theorem error_bound_is_tight :
    check (2^90) program start (close (2^90) (2^115)) = false := by decide +kernel
theorem product_needs_low_part : check (2^80) (reduction.map lostRate) (binade false 150)
    (productClose false 150) = false := by decide +kernel

/-! The ends of the range are sharp. -/

theorem ends_are_sharp : as_if_expf_cr 0x42b17217#32 = 0x7f7fff84#32 ∧
    as_if_expf_cr 0xc2cff1b4#32 = 1#32 ∧ as_if_expf_cr 0xc2cff1b5#32 = 0#32 := by decide +kernel

end AsIf.Exp
