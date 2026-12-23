import AsIf.MathCore.TrigSincShape

/-!
The inputs of the main branch of `sincf` as `x = M/2^t`, and `rint(x)`.
-/

namespace AsIf.TrigSinc
open MathCore

/-- The word `M/2^t`, for `2^23 ≤ M < 2^24`. -/
def word (t M : Nat) : W := BitVec.ofNat 32 ((149-t)*2^23 + M)

/-- The nearest integer to `M/2^t`, as `rintf` computes it. -/
def nOf (t M : Nat) : Int := nearestInt ((M:Int)*2^(149-t)) (2^149)

end AsIf.TrigSinc
