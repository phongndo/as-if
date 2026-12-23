import AsIf.MathCore.TrigCis
import AsIf.MathCore.Cut

/-!
A certificate that a positive word `y` is `|cos α|` or `|sin α|` rounded to nearest, `α = A/2^330`:
60 terms of the Taylor series, within `2^-140`, lie strictly between the midpoints around `y`.
-/

namespace AsIf.Trig
open MathCore

/-- `|trig α|` rounds to `y`, with a margin of `2^-140` on each side. -/
def roundOk (A N : Nat) (cos : Bool) (y : Nat) : Bool :=
  let neg := Nat.blt A (2*N*pi330)
  let aT := cond neg (2*N*pi330 - A) (A - 2*N*pi330)
  let S := (taylor aT neg 60 cos 60).natAbs
  Nat.blt N (2^130) && Nat.ble aT (4*2^330) && Nat.blt 0 y && Nat.blt y 0x7f800000 &&
    Nat.blt (mid (y-1) * tscale 60 + 2^10 * tscale 60) (2^150 * S) &&
    Nat.blt (2^150 * S + 2^10 * tscale 60) (mid y * tscale 60)

/-- `trig α` rounds to the signed word `y`: its magnitude rounds to `y % 2^31`, and the series, above
`2^-139`, has the sign of `y`. -/
def roundSigned (A N : Nat) (cos : Bool) (y : Nat) : Bool :=
  let neg := Nat.blt A (2*N*pi330)
  let aT := cond neg (2*N*pi330 - A) (A - 2*N*pi330)
  let S := taylor aT neg 60 cos 60
  roundOk A N cos (y % 2^31) && Nat.blt (2^11 * tscale 60) (2^150 * S.natAbs) &&
    (decide (S < 0) == decide (2^31 ≤ y))

end AsIf.Trig
