import AsIf.MathCore.CospiMain
import AsIf.MathCore.SincosCells

/-!
The checks behind `cospif` reject wrong facts. Each case is one of the real computations with
one thing changed, next to the unchanged one.
-/

namespace AsIf.Sincos.Cosine
open Program MathCore EFT EFT.Lane Model Stage

set_option maxRecDepth 100000
set_option Elab.async false

/-! The direct evaluation finds the inputs on which the arithmetic alone is wrong. -/

noncomputable def arithmetic (w g m : Nat) : Bool :=
  signPoint false 1 ⟨true, g, 0, 0, 0, 0, 25, 0, 0, []⟩ w (Poly.eval (line true g) (m:Nat))

theorem hard_inputs_are_wrong : arithmetic 0x390d23e4 36 9249764 = false ∧
    arithmetic 0x398721a7 35 8855975 = false := by decide +kernel

/-! The table has the right results: one unit more or less fails. -/

def entryOk (d : Int) (e : Nat × Nat × Nat × Nat) : Bool :=
  let r := (e.2.1 + d).toNat
  let P := Poly.eval (line true e.2.2.1) (e.2.2.2:Nat)
  decide (((mid (r-1)*2^(50+24*e.2.2.1) : Nat) : Int) < P) &&
    decide (P < ((mid r*2^(50+24*e.2.2.1) : Nat) : Int))

theorem table_accepts : hardCosines.all (entryOk 0) = true := by decide +kernel
theorem table_rejects : (hardCosines.all fun e => !entryOk 1 e && !entryOk (-1) e) = true := by
  decide +kernel

/-! The error analysis needs every term that the program keeps. -/

/-- Change the last bit of the coefficient `1/24`, and drop the low word. -/
def wrongCoefficient : Op → Op
  | .const 0x3d2aaaab#32 => .const 0x3d2aaaac#32
  | op => op
def lostLow : Op → Op
  | .const 0xb0aaaaab#32 => .const 0#32
  | op => op

noncomputable def cosineWith (f : Op → Op) : Bool :=
  analyze T (cosOps.map f) [qHi, qLo] [(.sub (pair 52 54) (.poly cosHalf (pair 0 1)), cosErr)]

theorem cosine_accepts : cosineWith id = true := by decide +kernel
theorem cosine_needs_coefficient : cosineWith wrongCoefficient = false := by decide +kernel
theorem cosine_needs_low_word : cosineWith lostLow = false := by decide +kernel

/-- An entry of the table of `cos (n/16)` may not be one unit off. -/
noncomputable def entryWith (d : W) : Bool :=
  relate T (errors 5 (difErr 5)) [(.sub (.add (.sub (.mul (entry (cosHi 5) (cosLo 5 + d)) cosOf)
    (.mul (entry (sinHi 5) (sinLo 5)) sinOf)) (v 5)) (.poly cosCoeffs (arg 5)), (0, 29*2^112))]

theorem entry_accepts : entryWith 0 = true := by decide +kernel
theorem entry_needs_low_word : entryWith 0x80000#32 = false := by decide +kernel

end AsIf.Sincos.Cosine
