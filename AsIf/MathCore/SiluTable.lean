import AsIf.MathCore.SiluAll
import AsIf.MathCore.Sigmoid1Table

/-! The table of `as_if_siluf_cr`, and the ranges of its inputs. -/

namespace AsIf.Silu
open MathCore EFT EFT.Lane Grid Sigmoid1

/-- `y` is the rounded value at the word `x`, with the sign of `x`. -/
noncomputable def hardOk (x : W) (y : W) : Bool :=
  let g := 150 - x.toNat % 2^31 / 2^23
  let m : Nat := 2^23 + x.toNat % 2^23
  let s : Int := cond (Nat.ble (2^31) x.toNat) (-(m : Int)) (m : Int)
  decide (val x = s*2^(149-g)) && Nat.ble g 60 &&
    signed (decide (s < 0)) (fun n => pointIs (siluAt (decide (s < 0)) 1 12) g s n) y

theorem entries_ok : (hardWords.all fun x => hardOk x (as_if_siluf_cr x)) = true := by decide +kernel

/-- The separation that the error bounds need, in units of `2^-48` of the value, from `x = s/2^17` on. -/
def rates : Bool → List Nat
  | true => [262, 161, 92, 58, 41, 32, 28, 26, 25, 24, 24]
  | false => [0, 0, 33, 31, 23, 18, 16, 15, 15, 14, 14]

/-- The separation of a span, in units of `2^-80` of the value. -/
def need (g : Nat) (neg : Bool) : Nat :=
  cond (Nat.ble 28 g) (2^28) ((rates neg).getD (g-17) 0*2^32)

/-- The parameters that the error bounds rely on. -/
def spanFits (r : Span) : Bool :=
  r.sound && decide (17 ≤ r.g) && Nat.beq r.rel (need r.g (decide (r.lo < 0))) && decide (r.lo < 0 ↔ r.hi ≤ 0)

theorem spans_fit : spans.all spanFits = true := by decide +kernel

/-- `2^-24 ≤ x < 17.5`, and `-111 < x ≤ -2^-24`. -/
theorem spans_cover : coverOk spans false 0x33800000 0x418c0000 = true ∧ coverOk spans true 0x33800000 0x42de0000 = true := by
  decide +kernel

end AsIf.Silu
