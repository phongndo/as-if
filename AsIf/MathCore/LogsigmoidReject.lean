import AsIf.MathCore.Logsigmoid
import AsIf.MathCore.SoftplusTable

/-!
`as_if_logsigmoidf_cr` has no check of its own: it is `-softplusf(-x)`. These are the wrong ways to write that, each
rejected at an input of the table of `softplusf` by the check of `softplusf`.
-/

namespace AsIf.Logsigmoid
open MathCore EFT EFT.Lane Grid Sigmoid1
open Softplus (softplusOne)

/-- `y` is the rounded magnitude of the function at `x`, and has a minus sign. -/
noncomputable def ok (x y : W) : Bool :=
  Nat.ble (2^31) y.toNat && hardOk softplusOne (fneg x) (y &&& 0x7fffffff#32).toNat

theorem accepts : ((Softplus.hardWords.map fneg).all fun x => ok x (as_if_logsigmoidf_cr x)) = true := by decide +kernel

/-- Without the sign of the argument, without the sign of the result, and off by one. -/
theorem rejects : ((Softplus.hardWords.map fneg).all fun x => !ok x (fneg (as_if_softplusf_cr x)) && !ok x (as_if_softplusf_cr (fneg x)) &&
    !ok x (as_if_logsigmoidf_cr x + 1#32) && !ok x (as_if_logsigmoidf_cr x - 1#32)) = true := by decide +kernel

end AsIf.Logsigmoid
