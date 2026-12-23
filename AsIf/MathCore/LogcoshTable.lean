import AsIf.MathCore.LogcoshPoint
import AsIf.MathCore.LogcoshAll
import AsIf.MathCore.Sigmoid1Table

/-! The table of `as_if_logcoshf_cr`, and the ranges of its inputs. -/

namespace AsIf.Logcosh
open MathCore EFT EFT.Lane Grid Sigmoid1

/-- `x = s/2^g` for a word `x` with a 24-bit `s`. -/
def scaleOf (x : W) : Nat := 150 - x.toNat % 2^31 / 2^23

theorem entries_ok : (hardMags.all fun x => hardOk (pointAt (scaleOf x)) x (as_if_logcoshf_cr x).toNat) = true := by
  decide +kernel

/-- The table is the same for both signs. -/
theorem entries_even : (hardWords.all fun x => as_if_logcoshf_cr x == as_if_logcoshf_cr (x &&& 0x7fffffff#32)) = true := by
  decide +kernel

/-- The absolute error of the branch above `1/8`, in units of `2^-48`. -/
def allowed (g : Nat) : Nat := cond (Nat.ble 24 g) 25 (25 + 6*2^(24-g))

/-- The separation of a span is large enough. Below 2 the value is at least `x^2/2 - x^4/12`, and from there on `x - ln 2`. -/
def enough (r : Span) : Bool :=
  cond (Nat.ble 37 r.g) (Nat.beq r.rel (2^(104-2*r.g))) <|
  cond (Nat.ble 27 r.g) (Nat.beq r.rel (24*2^32)) <|
  cond (Nat.ble 23 r.g)
    (decide (((allowed r.g*2^32*(12*2^(4*r.g)) : Nat) : Int) ≤ (r.rel : Int)*(6*r.lo^2*((2^(2*r.g) : Nat) : Int) - r.lo^4)))
    (decide (((allowed r.g*2^32*(10000*2^r.g) : Nat) : Int) ≤ (r.rel : Int)*(10000*r.lo - ((6932*2^r.g : Nat) : Int))))

/-- The parameters that the error bounds rely on. -/
def spanFits (r : Span) : Bool :=
  r.sound && decide (19 ≤ r.g ∧ r.g ≤ 46) && decide (2^23 ≤ r.lo ∧ r.hi ≤ 2^24) && enough r

theorem spans_fit : spans.all spanFits = true := by decide +kernel

/-- `2^-23 ≤ x < 18`. -/
theorem spans_cover : coverOk spans false 0x34000000 0x41900000 = true := by decide +kernel

end AsIf.Logcosh
