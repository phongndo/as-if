import AsIf.MathCore.SinpiMain
import AsIf.MathCore.SincosCells

/-!
The checks behind `sinpif` reject wrong facts. Each case is one of the real computations with
one thing changed, next to the unchanged one.
-/

namespace AsIf.Sincos
open Program MathCore EFT EFT.Lane Model Stage

set_option maxRecDepth 100000
set_option Elab.async false

/-! A sweep needs each exception, and the right one. -/

def shortRun (skip : List Nat) : Run := ⟨false, 26, 8388608, 8404992, 1, 14, 26, 94, 50, skip⟩

theorem sweep_accepts : (shortRun [5194, 6369]).clear = true := by decide +kernel
theorem sweep_needs_exception : (shortRun [5194]).clear = false := by decide +kernel
theorem sweep_needs_right_exception : (shortRun [5194, 6370]).clear = false := by decide +kernel

def shortTiny (skip : List Nat) : Tiny := ⟨8617984, 8650752, 1, 1, 23, false, skip⟩

theorem tiny_accepts : (shortTiny [7181]).clear = true := by decide +kernel
theorem tiny_needs_exception : (shortTiny []).clear = false := by decide +kernel
theorem tiny_needs_right_exception : (shortTiny [7182]).clear = false := by decide +kernel

/-! The direct evaluation finds the inputs on which the arithmetic alone is wrong. -/

noncomputable def arithmetic (w g h m : Nat) : Bool :=
  signPoint true 1 ⟨false, g, 0, 0, 0, 0, h, 0, 0, []⟩ w
    (Poly.eval (line false g) (m:Nat))

/-- The hard input 0x3d80c8a4, and the first exception of the first sweep. -/
theorem hard_input_is_wrong : arithmetic 0x3d80c8a4 27 27 8439972 = false := by decide +kernel
theorem exception_is_right : arithmetic (0x3e000000 + 5194) 26 26 (8388608 + 5194) = true := by
  decide +kernel

/-! The table has the right results: one unit more or less fails. -/

def entryOk (d : Int) (e : Nat × Nat × Nat × Nat) : Bool :=
  let r := (e.2.1 + d).toNat
  let P := Poly.eval (line false e.2.2.1) (e.2.2.2:Nat)
  decide (((mid (r-1)*2^(50+24*e.2.2.1) : Nat) : Int) < P) &&
    decide (P < ((mid r*2^(50+24*e.2.2.1) : Nat) : Int))

theorem table_accepts : hardSine.all (entryOk 0) = true := by decide +kernel
theorem table_rejects : (hardSine.all fun e => !entryOk 1 e && !entryOk (-1) e) = true := by
  decide +kernel

/-! The error analysis needs every term that the program keeps. -/

/-- Drop the second word of `π`. -/
def lostWord : Op → Op
  | .const 0xb3bbbd2e#32 => .const 0#32
  | op => op

noncomputable def productWith (f : Op → Op) (e : Nat) : Bool :=
  analyze (2^92) (argOps3.map f) [(3*2^157, 2^157)] [(Run.product 15 17, (0, e))]

theorem product_accepts : productWith id (2^117) = true := by decide +kernel
theorem product_needs_second_word : productWith lostWord (2^117) = false := by decide +kernel

/-- Change the last bit of the coefficient `-1/6`. -/
def wrongCoefficient : Op → Op
  | .const 0xbe2aaaab#32 => .const 0xbe2aaaac#32
  | op => op

/-- Drop the low word of `-1/6`. -/
def lostLow : Op → Op
  | .const 0x31aaaaab#32 => .const 0#32
  | op => op

noncomputable def sineWith (f : Op → Op) : Bool :=
  analyze T (sinOps.map f) [dHi, dLo, qHi, qLo]
    [(.sub (pair 61 63) (.mul (pair 0 1) (.poly sinHalf (pair 2 3))), sinErr)]

theorem sine_accepts : sineWith id = true := by decide +kernel
theorem sine_needs_coefficient : sineWith wrongCoefficient = false := by decide +kernel
theorem sine_needs_low_word : sineWith lostLow = false := by decide +kernel

end AsIf.Sincos
