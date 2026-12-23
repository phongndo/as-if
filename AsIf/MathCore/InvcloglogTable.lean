import AsIf.MathCore.InvcloglogAll
import AsIf.MathCore.Sigmoid1Table

/-! The table of `as_if_invcloglogf_cr`, and the ranges of its inputs. -/

namespace AsIf.Invcloglog
open MathCore EFT EFT.Lane Grid Sigmoid1

theorem entries_ok : (hardWords.all fun x => hardOk (cloglogAt 1 12 14) x (as_if_invcloglogf_cr x).toNat) = true := by
  decide +kernel

/-- The error bound without its part `2.15*|x|`, in units of `2^-48/100` of the value, for `a/2^g ≤ |x| ≤ b/2^g`. The ends are
multiples of `ln 2`, where `e^x` is a power of 2. The branches of the C code meet at `4*ln 2 = 2.7726`. -/
def units (neg : Bool) (g a b : Nat) : Nat :=
  cond neg
    (cond (Nat.ble (48521*2^g) (10000*a)) 2580 <| cond (Nat.ble (41589*2^g) (10000*a)) 3460 <|
     cond (Nat.ble (34658*2^g) (10000*a)) 10760 <| cond (Nat.ble (64*b) (2^g)) 2555 <|
     cond (Nat.ble (10000*b) (6931*2^g)) 5335 <| cond (Nat.ble (10000*b) (13862*2^g)) 8855 <|
     cond (Nat.ble (10000*b) (20794*2^g)) 16020 <| cond (Nat.ble (10000*b) (27725*2^g)) 30410 75800)
    2515

/-- `r` is at least the separation that the error bounds need, in units of `2^-80` of the value. -/
def enough (neg : Bool) (g a b r : Nat) : Bool := Nat.ble ((units neg g a b + 215*b/2^g + 1)*2^32) (100*r)

/-- The parameters that the error bounds rely on. -/
def spanFits (r : Span) : Bool :=
  r.sound && decide (17 ≤ r.g) && decide (r.lo < 0 ↔ r.hi ≤ 0) &&
    enough (decide (r.lo < 0)) r.g (min r.lo.natAbs (r.hi-1).natAbs) (max r.lo.natAbs (r.hi-1).natAbs) r.rel

theorem spans_fit : spans.all spanFits = true := by decide +kernel

/-- `2^-25 ≤ x < 3`, and `-104 < x ≤ -2^-25`. -/
theorem spans_cover : coverOk spans false 0x33000000 0x40400000 = true ∧ coverOk spans true 0x33000000 0x42d00000 = true := by
  decide +kernel

end AsIf.Invcloglog
