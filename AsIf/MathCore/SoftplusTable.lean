import AsIf.MathCore.SoftplusAll
import AsIf.MathCore.SoftplusLow
import AsIf.MathCore.Sigmoid1Table

/-! The table of `as_if_softplusf_cr`, and the ranges of its inputs. -/

namespace AsIf.Softplus
open MathCore EFT EFT.Lane Grid Sigmoid1

theorem entries_ok : (hardWords.all fun x => hardOk softplusOne x (as_if_softplusf_cr x).toNat) = true := by
  decide +kernel

/-- The separation that the error bounds need, in units of `2^-48` of the value, from `x = s/2^17` on. -/
def rates : Bool → List Nat
  | true => [0, 106, 93, 58, 41, 60, 200, 91, 65, 57]
  | false => [0, 0, 1, 1, 1, 5, 24, 37, 45, 48]

/-- The same for every scale `g`. The logarithm is less accurate next to 2, and so for `|x| < 2^-21`. -/
def rateOf (neg : Bool) (g : Nat) : Nat :=
  cond (Nat.ble 45 g) 80 (cond (Nat.ble 26 g) (cond neg 57 48) ((rates neg).getD (g-17) 0))

/-- The parameters that the error bounds rely on. -/
def spanFits (r : Span) : Bool :=
  r.sound && decide (18 ≤ r.g) && decide (19 ≤ r.g ∨ r.lo < 0) && Nat.beq r.rel (rateOf (decide (r.lo < 0)) r.g*2^32) &&
    decide (r.lo < 0 ↔ r.hi ≤ 0)

theorem spans_fit : spans.all spanFits = true := by decide +kernel

/-- `2^-27 ≤ x < 17.5`, and `-38 < x ≤ -2^-27`. -/
theorem spans_cover : coverOk spans false 0x32000000 0x418c0000 = true ∧ coverOk spans true 0x32000000 0x42180000 = true := by
  decide +kernel

theorem low_sound : low0.sound = true ∧ low1.sound = true := by decide +kernel

end AsIf.Softplus
