import AsIf.MathCore.Exp2Main

/-!
The checks behind `exp2f` reject wrong facts. Each case is one of the real computations with
one thing changed, next to the unchanged one.
-/

namespace AsIf.Exp2
open Program MathCore EFT EFT.Lane

set_option maxRecDepth 100000

/-! The sweep needs each exception, and the right one. -/

def shortRun (skip : List Nat) : Run := ⟨5, true, 27, 0, 33, skip⟩

theorem sweep_accepts : allClear [shortRun [125840]] = true := by decide +kernel
theorem sweep_needs_exception : allClear [shortRun []] = false := by decide +kernel
theorem sweep_needs_right_exception : allClear [shortRun [125841]] = false := by decide +kernel

/-! The direct evaluation finds the inputs on which the arithmetic alone is wrong. -/

noncomputable def pointWith (lo : W) (r : W) (u : Run) (n : Nat) : Bool :=
  runFast 83 85 program [lo, ASIF_EXP2_HI.getD u.j 0, r] 3 fun h l =>
  between (Poly.eval (line u.j u.neg u.g) (u.m0+n : Nat)) ((val h + val l)*((2^(51+8*u.g) : Nat) : Int))
    ((2^(200+8*u.g - half u) : Nat) : Int) ((2^(120+8*u.g) : Nat) : Int)

/-- Reduced argument 0x3b9abe20 of cell 6 belongs to the hard input 0x3dc9abe2. -/
theorem hard_input_is_wrong :
    pointWith (ASIF_EXP2_LO.getD 6 0) 0x3b9abe20#32 ⟨6, false, 27, 0, 33, []⟩ 633826 = false := by
  decide +kernel
theorem listed_input_is_right :
    pointWith (ASIF_EXP2_LO.getD 5 0) (argument true 27 125840) (shortRun []) 125840 = true := by
  decide +kernel

/-! The error analysis needs every rounding error that the program keeps. -/

/-- Drop the low part of the second coefficient. -/
def lostLow : Op → Op
  | .const 0xb102e308#32 => .const 0#32
  | op => op

/-- Use the third coefficient without its last bit. -/
def wrongCoefficient : Op → Op
  | .const 0x3e75fdf0#32 => .const 0x3e75fdf1#32
  | op => op

theorem error_needs_low_part :
    check (2^90) (program.map lostLow) start (close (2^90) (2^116)) = false := by decide +kernel
theorem error_needs_coefficient :
    check (2^90) (program.map wrongCoefficient) start (close (2^90) (2^116)) = false := by
  decide +kernel
theorem error_bound_is_tight :
    check (2^90) program start (close (2^90) (2^115)) = false := by decide +kernel

/-! A table entry of `exp2f` may not be one unit off. -/

theorem entry_needs_low_word :
    (31*2^95 < (val (ASIF_EXP2_HI.getD 1 0) + val (ASIF_EXP2_LO.getD 1 0 + 4#32) -
      entry 1*2^49).natAbs) := by decide +kernel

/-- The two midpoint comparisons for a hard input and a proposed result. -/
def hardOk (x y : W) : Bool :=
  let n := nearestInt (val x) (2^143)
  let r := val x - n*2^143
  let P := Poly.eval (line (n%64).toNat (decide (r < 0)) 149) r.natAbs
  let p := (n/64).toNat
  let q := (-(n/64)).toNat
  decide (((mid (y.toNat-1)*2^(q+50+8*149) : Nat) : Int) + ((2^(120+8*149+p) : Nat) : Int) <
    P*((2^p : Nat) : Int)) &&
  decide (P*((2^p : Nat) : Int) + ((2^(120+8*149+p) : Nat) : Int) <
    ((mid y.toNat*2^(q+50+8*149) : Nat) : Int))

theorem hard_accepts : (ASIF_HARD_EXP2.all fun l => hardOk (at1 l 0#32) (at1 l 1#32)) = true := by
  decide +kernel
theorem hard_rejects : (ASIF_HARD_EXP2.all fun l => !hardOk (at1 l 0#32) (at1 l 1#32 + 1#32) &&
    !hardOk (at1 l 0#32) (at1 l 1#32 - 1#32)) = true := by decide +kernel

end AsIf.Exp2
