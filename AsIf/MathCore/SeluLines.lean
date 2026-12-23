import AsIf.MathCore.Exp2m1Grid

/-!
The multiples of `lambda` and `lambda*alpha` against the midpoints. The constants are in units of `2^-101`. For a
significand `m` the midpoints are the odd multiples of `1/2` while the product is below `2^24`, and the odd numbers
after that. For a subnormal input they are the odd multiples of `1/2`.
-/

namespace AsIf.Selu
open Power

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- `lambda` and `lambda*alpha`, rounded. -/
def lamQ : Nat := 2663843474563136236534904962202
def laQ : Nat := 4457311369372063490525355871043

def lamMid : Line := ⟨lamQ, 8388608, 15967641, 100, 2^72, 15, 78, []⟩
def lamHigh : Line := ⟨lamQ, 15967641, 16777216, 101, 2^80, 15, 78, []⟩
def lamLow : Line := ⟨lamQ, 1, 8388608, 100, 2^78, 15, 78, [3510690]⟩
def laMid : Line := ⟨laQ, 8388608, 9542815, 100, 2^78, 15, 78, []⟩
def laHigh : Line := ⟨laQ, 9542815, 16777216, 101, 2^77, 15, 78, []⟩
def laLow : Line := ⟨laQ, 1, 8388608, 100, 2^78, 15, 78, [3758916]⟩

theorem lamMid_clear : lamMid.swept = true := by decide +kernel
theorem lamHigh_clear : lamHigh.swept = true := by decide +kernel
theorem lamLow_clear : lamLow.swept = true := by decide +kernel
theorem laMid_clear : laMid.swept = true := by decide +kernel
theorem laHigh_clear : laHigh.swept = true := by decide +kernel
theorem laLow_clear : laLow.swept = true := by decide +kernel

end AsIf.Selu
