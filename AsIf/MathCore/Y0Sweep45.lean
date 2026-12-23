import AsIf.MathCore.Y0Far

/-! The sweep of `y0f` from 8 on: the inputs `M*2^(e-20)` for `124 ≤ e < 125`. -/

namespace AsIf.Y0
open MathCore BesselJ

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem s124_0 : slab false (cut 124 ds0) (share 1 0 deepFar) 124 [0] = true := by decide +kernel
theorem s124_1 : slab false (cut 124 ds0) (share 1 0 deepFar) 124 [1] = true := by decide +kernel
theorem s124_2 : slab false (cut 124 ds0) (share 1 0 deepFar) 124 [2] = true := by decide +kernel
theorem s124_3 : slab false (cut 124 ds0) (share 1 0 deepFar) 124 [3] = true := by decide +kernel
theorem s124_4 : slab false (cut 124 ds0) (share 1 0 deepFar) 124 [4] = true := by decide +kernel
theorem s124_5 : slab false (cut 124 ds0) (share 1 0 deepFar) 124 [5] = true := by decide +kernel
theorem s124_6 : slab false (cut 124 ds0) (share 1 0 deepFar) 124 [6] = true := by decide +kernel
theorem s124_7 : slab false (cut 124 ds0) (share 1 0 deepFar) 124 [7] = true := by decide +kernel
theorem s124_8 : slab false (cut 124 ds0) (share 1 0 deepFar) 124 [8] = true := by decide +kernel
theorem s124_9 : slab false (cut 124 ds0) (share 1 0 deepFar) 124 [9] = true := by decide +kernel
theorem s124_10 : slab false (cut 124 ds0) (share 1 0 deepFar) 124 [10] = true := by decide +kernel
theorem s124_11 : slab false (cut 124 ds0) (share 1 0 deepFar) 124 [11] = true := by decide +kernel
theorem s124_12 : slab false (cut 124 ds0) (share 1 0 deepFar) 124 [12] = true := by decide +kernel
theorem s124_13 : slab false (cut 124 ds0) (share 1 0 deepFar) 124 [13] = true := by decide +kernel
theorem s124_14 : slab false (cut 124 ds0) (share 1 0 deepFar) 124 [14] = true := by decide +kernel
theorem s124_15 : slab false (cut 124 ds0) (share 1 0 deepFar) 124 [15] = true := by decide +kernel
theorem s124_16 : slab false (cut 124 ds0) (share 1 0 deepFar) 124 [16] = true := by decide +kernel
theorem s124_17 : slab false (cut 124 ds0) (share 1 0 deepFar) 124 [17] = true := by decide +kernel
theorem s124_18 : slab false (cut 124 ds0) (share 1 0 deepFar) 124 [18] = true := by decide +kernel
theorem s124_19 : slab false (cut 124 ds0) (share 1 0 deepFar) 124 [19] = true := by decide +kernel
theorem s124_20 : slab false (cut 124 ds0) (share 1 0 deepFar) 124 [20] = true := by decide +kernel
theorem s124_21 : slab false (cut 124 ds0) (share 1 0 deepFar) 124 [21] = true := by decide +kernel
theorem s124_22 : slab false (cut 124 ds0) (share 1 0 deepFar) 124 [22] = true := by decide +kernel
theorem s124_23 : slab false (cut 124 ds0) (share 1 0 deepFar) 124 [23] = true := by decide +kernel
theorem s124_24 : slab false (cut 124 ds0) (share 1 0 deepFar) 124 [24] = true := by decide +kernel
theorem s124_25 : slab false (cut 124 ds0) (share 1 0 deepFar) 124 [25] = true := by decide +kernel
theorem s124_26 : slab false (cut 124 ds0) (share 1 0 deepFar) 124 [26] = true := by decide +kernel
theorem s124_27 : slab false (cut 124 ds0) (share 1 0 deepFar) 124 [27] = true := by decide +kernel
theorem s124_28 : slab false (cut 124 ds0) (share 1 0 deepFar) 124 [28] = true := by decide +kernel
theorem s124_29 : slab false (cut 124 ds0) (share 1 0 deepFar) 124 [29] = true := by decide +kernel
theorem s124_30 : slab false (cut 124 ds0) (share 1 0 deepFar) 124 [30] = true := by decide +kernel
theorem s124_31 : slab false (cut 124 ds0) (share 1 0 deepFar) 124 [31] = true := by decide +kernel
theorem sweep124 : ∀ p < 32, Swept false (cut 124 ds0) deepFar 124 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s124_0)) (.one s124_1)) (.one s124_2)) (.one s124_3)) (.one s124_4)) (.one s124_5)) (.one s124_6)) (.one s124_7)) (.one s124_8)) (.one s124_9)) (.one s124_10)) (.one s124_11)) (.one s124_12)) (.one s124_13)) (.one s124_14)) (.one s124_15)) (.one s124_16)) (.one s124_17)) (.one s124_18)) (.one s124_19)) (.one s124_20)) (.one s124_21)) (.one s124_22)) (.one s124_23)) (.one s124_24)) (.one s124_25)) (.one s124_26)) (.one s124_27)) (.one s124_28)) (.one s124_29)) (.one s124_30)) (.one s124_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 124 ds0) deepFar 124 p) p (Nat.zero_le p) hp

theorem sweeps45 : ∀ e, 124 ≤ e → e < 125 → ∀ p < 32, Swept false (cut e ds0) deepFar e p :=
  rows_add (rows_none 124) sweep124

end AsIf.Y0
