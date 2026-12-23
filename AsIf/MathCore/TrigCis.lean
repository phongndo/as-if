import AsIf.MathCore.TrigConst

/-!
A check that integers `c, s` are `2^80*cos α` and `2^80*sin α` within `5/8` each, for `α = A/2^330`.
The angle is moved by `2πN` with the 330-bit `π`; then 44 terms of the Taylor series are summed exactly.
-/

namespace AsIf.Trig

/-- `n!`. -/
def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fact n

/-- The size of term `j` of the series at `aT/2^330`, times `(n-1)!*2^(330*(n-1))`. -/
def term (aT n j : Nat) : Nat := aT^j * 2^(330*(n-1-j)) * (fact (n-1) / fact j)

/-- The sign of term `j`: `(-1)^(j/2)`, times `(-1)^j` if the angle is negative. -/
def sgn (neg : Bool) (j : Nat) : Int := cond ((j/2 + cond neg j 0) % 2 == 0) 1 (-1)

/-- The first `m` terms of the series of `cos` (or `sin`), times `(n-1)!*2^(330*(n-1))`. -/
def taylor (aT : Nat) (neg : Bool) (n : Nat) (cos : Bool) : Nat → Int
  | 0 => 0
  | j+1 => taylor aT neg n cos j + cond ((j % 2 == 0) == cos) (sgn neg j * (term aT n j : Int)) 0

/-- The scale of `taylor` for `n` terms. -/
def tscale (n : Nat) : Nat := fact (n-1) * 2^(330*(n-1))

/-- `(c, s)` is `2^80*(cos, sin)(A/2^330)` within `5/8` in each part; `N` turns are taken off first. -/
def cisOk (A N : Nat) (c s : Int) : Bool :=
  let neg := Nat.blt A (2*N*pi330)
  let aT := cond neg (2*N*pi330 - A) (A - 2*N*pi330)
  Nat.blt N (2^200) && Nat.ble aT (4*2^330) &&
    Nat.ble (8*(c*tscale 44 - 2^80*taylor aT neg 44 true 44).natAbs) (5*tscale 44) &&
    Nat.ble (8*(s*tscale 44 - 2^80*taylor aT neg 44 false 44).natAbs) (5*tscale 44)

end AsIf.Trig
