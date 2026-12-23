import AsIf.MathCore.SoftplusModel

/-! The softplus as a maker for single points. -/

namespace AsIf.Softplus
open Sigmoid1

/-- `softplusAt` with one coefficient, as `within` asks: for `x ≥ 0` the sum `x + log(1 + e^-x)` has two. -/
noncomputable def softplusOne : Make := fun R z f => softplusAt 1 12 14 R z fun m k =>
  trim R 1 (scaleP ((2^100 : Nat) : Int) m.p) m.e fun m => f m k

end AsIf.Softplus
