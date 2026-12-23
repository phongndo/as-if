import AsIf.MathCore.LogcoshModel

/-! The maker of `logcoshf` for single inputs. -/

namespace AsIf.Logcosh
open Sigmoid1

/-- `makeAt` with one coefficient, as `within` asks: the sum `x - ln 2 + log (1 + e^(-2x))` has two. -/
noncomputable def pointAt (g : Nat) : Make := fun R z f => makeAt g 1 12 14 R z fun m k =>
  trim R 1 (scaleP ((2^100 : Nat) : Int) m.p) m.e fun m => f m k

end AsIf.Logcosh
