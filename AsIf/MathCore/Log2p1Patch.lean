import AsIf.MathCore.ErffPoly
import AsIf.MathCore.LogfCore

/-!
The Taylor polynomials of `log2(1+x)` and `-log2(1-x)` near 0, for the sweeps over the inputs of `log2p1f`
from `2^-51` to `1/8`.
-/

namespace AsIf.Log2p1

/-- The coefficients of `log2(1+x)`, or of `-log2(1-x)` when `neg`, up to `x^20` in units of `2^-100`.
`Logf.ln2` is `log 2` in units of `2^-100`. -/
def coeffs (neg : Bool) : List Int :=
  0 :: (List.range 20).map fun i : Nat => (if !neg && i % 2 = 1 then -1 else 1) * (2^200/(((i+1 : Nat) : Int)*Logf.ln2))

end AsIf.Log2p1
