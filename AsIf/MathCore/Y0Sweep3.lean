import AsIf.MathCore.Y0Far

/-! The sweep of `y0f` from 8 on: the inputs `M*2^(e-20)` for `2 ≤ e < 3`. -/

namespace AsIf.Y0
open MathCore BesselJ

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem s2_0 : slab false (cut 2 ds0) (share 1 0 deepFar) 2 [0] = true := by decide +kernel
theorem s2_1 : slab false (cut 2 ds0) (share 1 0 deepFar) 2 [1] = true := by decide +kernel
theorem s2_2 : slab false (cut 2 ds0) (share 1 0 deepFar) 2 [2] = true := by decide +kernel
theorem s2_3 : slab false (cut 2 ds0) (share 1 0 deepFar) 2 [3] = true := by decide +kernel
theorem s2_4 : slab false (cut 2 ds0) (share 1 0 deepFar) 2 [4] = true := by decide +kernel
theorem s2_5 : slab false (cut 2 ds0) (share 1 0 deepFar) 2 [5] = true := by decide +kernel
theorem s2_6 : slab false (cut 2 ds0) (share 1 0 deepFar) 2 [6] = true := by decide +kernel
theorem s2_7 : slab false (cut 2 ds0) (share 1 0 deepFar) 2 [7] = true := by decide +kernel
theorem s2_8 : slab false (cut 2 ds0) (share 1 0 deepFar) 2 [8] = true := by decide +kernel
theorem s2_9 : slab false (cut 2 ds0) (share 1 0 deepFar) 2 [9] = true := by decide +kernel
theorem s2_10 : slab false (cut 2 ds0) (share 1 0 deepFar) 2 [10] = true := by decide +kernel
theorem s2_11 : slab false (cut 2 ds0) (share 1 0 deepFar) 2 [11] = true := by decide +kernel
theorem s2_12 : slab false (cut 2 ds0) (share 1 0 deepFar) 2 [12] = true := by decide +kernel
theorem s2_13 : slab false (cut 2 ds0) (share 1 0 deepFar) 2 [13] = true := by decide +kernel
theorem s2_14 : slab false (cut 2 ds0) (share 1 0 deepFar) 2 [14] = true := by decide +kernel
theorem s2_15 : slab false (cut 2 ds0) (share 1 0 deepFar) 2 [15] = true := by decide +kernel
theorem s2_16 : slab false (cut 2 ds0) (share 1 0 deepFar) 2 [16] = true := by decide +kernel
theorem s2_17 : slab false (cut 2 ds0) (share 1 0 deepFar) 2 [17] = true := by decide +kernel
theorem s2_18 : slab false (cut 2 ds0) (share 1 0 deepFar) 2 [18] = true := by decide +kernel
theorem s2_19 : slab false (cut 2 ds0) (share 1 0 deepFar) 2 [19] = true := by decide +kernel
theorem s2_20 : slab false (cut 2 ds0) (share 1 0 deepFar) 2 [20] = true := by decide +kernel
theorem s2_21 : slab false (cut 2 ds0) (share 1 0 deepFar) 2 [21] = true := by decide +kernel
theorem s2_22 : slab false (cut 2 ds0) (share 1 0 deepFar) 2 [22] = true := by decide +kernel
theorem s2_23 : slab false (cut 2 ds0) (share 1 0 deepFar) 2 [23] = true := by decide +kernel
theorem s2_24 : slab false (cut 2 ds0) (share 1 0 deepFar) 2 [24] = true := by decide +kernel
theorem s2_25 : slab false (cut 2 ds0) (share 1 0 deepFar) 2 [25] = true := by decide +kernel
theorem s2_26 : slab false (cut 2 ds0) (share 1 0 deepFar) 2 [26] = true := by decide +kernel
theorem s2_27 : slab false (cut 2 ds0) (share 1 0 deepFar) 2 [27] = true := by decide +kernel
theorem s2_28 : slab false (cut 2 ds0) (share 1 0 deepFar) 2 [28] = true := by decide +kernel
theorem s2_29 : slab false (cut 2 ds0) (share 1 0 deepFar) 2 [29] = true := by decide +kernel
theorem s2_30 : slab false (cut 2 ds0) (share 1 0 deepFar) 2 [30] = true := by decide +kernel
theorem s2_31 : slab false (cut 2 ds0) (share 1 0 deepFar) 2 [31] = true := by decide +kernel
theorem sweep2 : ∀ p < 32, Swept false (cut 2 ds0) deepFar 2 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s2_0)) (.one s2_1)) (.one s2_2)) (.one s2_3)) (.one s2_4)) (.one s2_5)) (.one s2_6)) (.one s2_7)) (.one s2_8)) (.one s2_9)) (.one s2_10)) (.one s2_11)) (.one s2_12)) (.one s2_13)) (.one s2_14)) (.one s2_15)) (.one s2_16)) (.one s2_17)) (.one s2_18)) (.one s2_19)) (.one s2_20)) (.one s2_21)) (.one s2_22)) (.one s2_23)) (.one s2_24)) (.one s2_25)) (.one s2_26)) (.one s2_27)) (.one s2_28)) (.one s2_29)) (.one s2_30)) (.one s2_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 2 ds0) deepFar 2 p) p (Nat.zero_le p) hp

theorem sweeps3 : ∀ e, 2 ≤ e → e < 3 → ∀ p < 32, Swept false (cut e ds0) deepFar e p :=
  rows_add (rows_none 2) sweep2

end AsIf.Y0
