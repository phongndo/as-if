import AsIf.MathCore.MishAll
import AsIf.MathCore.Sigmoid1Table

/-! The table of `as_if_mishf_cr`, and the ranges of its inputs. -/

namespace AsIf.Mish
open MathCore EFT EFT.Lane Grid Sigmoid1
open Silu (signed)

/-- `y` is the rounded value at the word `x`, with the sign of `x`. -/
noncomputable def hardOk (x : W) (y : W) : Bool :=
  let g := 150 - x.toNat % 2^31 / 2^23
  let m : Nat := 2^23 + x.toNat % 2^23
  let s : Int := cond (Nat.ble (2^31) x.toNat) (-(m : Int)) (m : Int)
  decide (val x = s*2^(149-g)) && Nat.ble g 60 &&
    signed (decide (s < 0)) (fun n => pointIs (mishAt (decide (s < 0)) 1 12) g s n) y

theorem entries_ok : (hardWords.all fun x => hardOk x (as_if_mishf_cr x)) = true := by decide +kernel

/-- The separation that the error bounds need, in units of `2^-48` of the value, from `x = s/2^17` on. -/
def rates : Bool → List Nat
  | true => [279, 177, 108, 70, 53, 45, 40, 38, 37]
  | false => [0, 0, 0, 36, 33, 28, 26, 26, 26]

/-- The same for every scale `g`. -/
def rateOf (neg : Bool) (g : Nat) : Nat := cond (Nat.ble 26 g) 26 ((rates neg).getD (g-17) 0)

/-- The parameters that the error bounds rely on. -/
def spanFits (r : Span) : Bool :=
  r.sound && decide (17 ≤ r.g) && Nat.beq r.rel (rateOf (decide (r.lo < 0)) r.g*2^32) && decide (r.lo < 0 ↔ r.hi ≤ 0)

theorem spans_fit : spans.all spanFits = true := by decide +kernel

/-- `2^-31 ≤ x < 10.5`, and `-111 < x ≤ -2^-31`. -/
theorem spans_cover : coverOk spans false 0x30000000 0x41280000 = true ∧ coverOk spans true 0x30000000 0x42de0000 = true := by
  decide +kernel

end AsIf.Mish
