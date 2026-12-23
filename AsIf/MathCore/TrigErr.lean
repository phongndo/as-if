import AsIf.MathCore.SincosCore

/-!
The error bound of the sweeps of `sinf` and `cosf`, in units of `2^-80`, for a result `y` with
`|y| ≤ 2^-j`. The reduced angle `t` has `|t| ≤ 0.79` and the reduction is within `|t|/2^45 + 2^-56`.
-/

namespace AsIf.Trig

/-- A bound of `|t|` when `|sin t| ≤ 2^-j`. -/
def uQ (j : Nat) : Rat := if j = 0 then 79/100 else min (79/100) (119/100/2^j)

/-- The error of the reduction. -/
def rhoQ (j : Nat) : Rat := uQ j/2^45 + 1/2^56

/-- The core error, the polynomial error and the move of the angle, for the sine (and for the
cosine at level 0). -/
def boundQ (j : Nat) : Rat :=
  let s := 2^80*(Sincos.sinError ((uQ j + rhoQ j)*(1+1/2^23)) + (uQ j + rhoQ j)/2^74 + rhoQ j*(1 + rhoQ j))
  if j = 0 then max s (2^80*(29/2^48 + 1/2^74 + rhoQ 0*(1 + rhoQ 0))) else s

def Dtab : List Nat := [151715022175, 103954994043, 59233642942, 36872967391, 25692629616, 20102460728,
  7044418217, 3530597717, 1773687467, 895232342, 456004779, 236390998, 126584107, 71680662, 44228939,
  30503078, 23640147, 20208682, 18492949, 17635083, 17206150, 16991683, 16884450, 16830833, 16804025,
  16790621, 16783919, 16780568, 16778892, 16778054, 16777635, 16777426, 16777321, 16777269, 16777243,
  16777230, 16777223, 16777220]

/-- The bound used by the classes. -/
def errD (j : Nat) : Nat := Dtab.getD j (2^60)

theorem errD_ok : (List.range 38).all (fun j => decide (boundQ j ≤ errD j)) = true := by decide +kernel

end AsIf.Trig
