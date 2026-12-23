import AsIf.MathCore.SoftplusLow1
import AsIf.MathCore.SoftplusLow2

/-! `softplusf` for `x ≤ -38`: no midpoint lies between `log(1 + e^x)` and `e^x`. -/

namespace AsIf.Softplus
open MathCore EFT EFT.Lane Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- The rounded values at the skipped inputs. -/
def lowWords : List (Nat × W) :=
    [(1906791, 0x000f6dce#32)]

/-- Both functions round to the same word. -/
noncomputable def sameAt (g : Nat) (s : Int) (y : W) : Bool :=
  pointIs (expAt 1 12) g s y.toNat && pointIs (softplusAt 1 12 14) g s y.toNat

theorem low0_points : (low0.skip.all fun j => sameAt low0.g (low0.lo + (j : Int)) ((lowWords.lookup j).getD 0#32)) = true := by decide +kernel
theorem low1_points : (low1.skip.all fun j => sameAt low1.g (low1.lo + (j : Int)) ((lowWords.lookup j).getD 0#32)) = true := by decide +kernel

end AsIf.Softplus
