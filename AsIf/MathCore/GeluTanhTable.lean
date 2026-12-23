import AsIf.MathCore.GeluTanhAll
import AsIf.MathCore.Sigmoid1Table

/-! The table of `as_if_gelu_tanhf_cr`, and the ranges of its inputs. -/

namespace AsIf.GeluTanh
open MathCore EFT EFT.Lane Grid Sigmoid1
open Silu (signed)

/-- `y` is the rounded value at the word `x`, with the sign of `x`. -/
noncomputable def hardOk (x : W) (y : W) : Bool :=
  let g := 150 - x.toNat % 2^31 / 2^23
  let m : Nat := 2^23 + x.toNat % 2^23
  let s : Int := cond (Nat.ble (2^31) x.toNat) (-(m : Int)) (m : Int)
  decide (val x = s*2^(149-g)) && Nat.ble g 60 &&
    signed (decide (s < 0)) (fun n => pointIs (geluAt (decide (s < 0)) 1 12) g s n) y

theorem entries_ok : (hardWords.all fun x => hardOk x (as_if_gelu_tanhf_cr x)) = true := by decide +kernel

/-- `r` is at least the separation that the error bounds need, in units of `2^-80` of the value, for `|x| ≤ m/2^g`:
`28 + 36.1*|x| + 1.62*|x|^3` units of `2^-48` for `x < 0`. -/
def enough (neg : Bool) (g m r : Nat) : Bool :=
  cond (Nat.ble 37 g) (Nat.ble (([75, 10].getD (g-37) 2)*2^32) r) <|
  cond neg (Nat.ble ((2800*2^(3*g) + 3610*m*2^(2*g) + 162*m^3)*2^32) (100*r*2^(3*g))) (Nat.ble (26*2^32) r)

/-- The parameters that the error bounds rely on. -/
def spanFits (r : Span) : Bool :=
  r.sound && decide (17 ≤ r.g) && enough (decide (r.lo < 0)) r.g (max r.lo.natAbs r.hi.natAbs) r.rel &&
    decide (r.lo < 0 ↔ r.hi ≤ 0)

theorem spans_fit : spans.all spanFits = true := by decide +kernel

/-- `2^-25 ≤ x < 7`, and `-12 < x ≤ -2^-25`. -/
theorem spans_cover : coverOk spans false 0x33000000 0x40e00000 = true ∧ coverOk spans true 0x33000000 0x41400000 = true := by
  decide +kernel

end AsIf.GeluTanh
