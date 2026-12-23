import AsIf.MathCore.TrigSincSmall

/-! The walk of `sincf`'s small branch, binades `t = 31..36` (`2^-13 ≤ x < 2^-7`), and the table words of the branch. -/

set_option Elab.async false

namespace AsIf.TrigSinc

theorem small_31 : piece 31 421 8388608 16777216 1265 = true := by decide +kernel
theorem small_32 : piece 32 105 8388608 16777216 318 = true := by decide +kernel
theorem small_33 : piece 33 26 8388608 16777216 81 = true := by decide +kernel
theorem small_34 : piece 34 7 8388608 16777216 21 = true := by decide +kernel
theorem small_35 : piece 35 2 8388608 16777216 7 = true := by decide +kernel
theorem small_36 : piece 36 0 8388608 16777216 4 = true := by decide +kernel

theorem hard_small_ok : hardSmall.all (fun e => hardSmallOk e.1 e.2.1 (BitVec.ofNat 32 e.2.2)) = true := by decide +kernel

end AsIf.TrigSinc
