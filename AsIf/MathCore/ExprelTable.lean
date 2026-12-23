import AsIf.MathCore.ExprelAll
import AsIf.MathCore.Sigmoid1Table

/-! The table of `as_if_exprelf_cr`, and the ranges of its inputs. -/

namespace AsIf.Exprel
open MathCore EFT EFT.Lane Grid Sigmoid1

theorem entries_ok : (hardWords.all fun x => hardOk (exprelAt 1 12) x (as_if_exprelf_cr x).toNat) = true := by
  decide +kernel

/-- `r` is at least the separation that the error bounds need, in units of `2^-80` of the value, for `a/2^g ≤ |x| ≤ b/2^g`.
In units of `2^-48`: 2 for `|x| < 1/32`, `(18.011 + 2.15*x)*(1 + 1/x) + 8.2` for `x > 0`, and
`(18.011 + 2.15*|x|)/(|x| + x^2/2) + 8.2` for `x < 0`. From 30 on it covers `e^-|x|` too, which the C code leaves out. -/
def enough (neg : Bool) (g a b r : Nat) : Bool :=
  cond (Nat.ble 29 g) (Nat.ble (2*2^32) r) <|
  cond (Nat.ble (30*2^g) a)
    (cond neg (Nat.ble (53*2^32) (2*r) || (Nat.ble (32*2^g) a && Nat.ble (18*2^32) (5*r)))
      (Nat.ble ((506*2^g + 22*b)*2^32) (10*2^g*r) || (Nat.ble (32*2^g) a && Nat.ble ((278*2^g + 22*b)*2^32) (10*2^g*r)))) <|
  cond neg (Nat.ble (((18011*2^g + 2150*b)*(2*2^g) + 8200*(2*a*2^g + a*a))*2^32) (1000*(2*a*2^g + a*a)*r))
    (Nat.ble (((18011*2^g + 2150*b)*(a + 2^g) + 8200*2^g*a)*2^32) (1000*2^g*a*r))

/-- The parameters that the error bounds rely on. A span lies on one side of 30. -/
def spanFits (r : Span) : Bool :=
  r.sound && decide (17 ≤ r.g) && decide (r.lo < 0 ↔ r.hi ≤ 0) &&
    enough (decide (r.lo < 0)) r.g (min r.lo.natAbs (r.hi-1).natAbs) (max r.lo.natAbs (r.hi-1).natAbs) r.rel &&
    (Nat.ble (30*2^r.g) (min r.lo.natAbs (r.hi-1).natAbs) || Nat.blt (max r.lo.natAbs (r.hi-1).natAbs) (30*2^r.g))

theorem spans_fit : spans.all spanFits = true := by decide +kernel

/-- `2^-25 ≤ x < 93.3`, and `-34 < x ≤ -2^-25`. -/
theorem spans_cover : coverOk spans false 0x33000000 0x42ba999a = true ∧ coverOk spans true 0x33000000 0x42080000 = true := by
  decide +kernel

end AsIf.Exprel
