import AsIf.MathCore.Y0Far

/-! The sweep of `y0f` from 8 on: the inputs `M*2^(e-20)` for `3 ≤ e < 5`. -/

namespace AsIf.Y0
open MathCore BesselJ

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem s3_0 : slab false (cut 3 ds0) (share 1 0 deepFar) 3 [0] = true := by decide +kernel
theorem s3_1 : slab false (cut 3 ds0) (share 1 0 deepFar) 3 [1] = true := by decide +kernel
theorem s3_2 : slab false (cut 3 ds0) (share 1 0 deepFar) 3 [2] = true := by decide +kernel
theorem s3_3 : slab false (cut 3 ds0) (share 1 0 deepFar) 3 [3] = true := by decide +kernel
theorem s3_4 : slab false (cut 3 ds0) (share 1 0 deepFar) 3 [4] = true := by decide +kernel
theorem s3_5 : slab false (cut 3 ds0) (share 1 0 deepFar) 3 [5] = true := by decide +kernel
theorem s3_6 : slab false (cut 3 ds0) (share 1 0 deepFar) 3 [6] = true := by decide +kernel
theorem s3_7 : slab false (cut 3 ds0) (share 1 0 deepFar) 3 [7] = true := by decide +kernel
theorem s3_8 : slab false (cut 3 ds0) (share 1 0 deepFar) 3 [8] = true := by decide +kernel
theorem s3_9 : slab false (cut 3 ds0) (share 1 0 deepFar) 3 [9] = true := by decide +kernel
theorem s3_10 : slab false (cut 3 ds0) (share 1 0 deepFar) 3 [10] = true := by decide +kernel
theorem s3_11 : slab false (cut 3 ds0) (share 1 0 deepFar) 3 [11] = true := by decide +kernel
theorem s3_12 : slab false (cut 3 ds0) (share 1 0 deepFar) 3 [12] = true := by decide +kernel
theorem s3_13 : slab false (cut 3 ds0) (share 1 0 deepFar) 3 [13] = true := by decide +kernel
theorem s3_14 : slab false (cut 3 ds0) (share 1 0 deepFar) 3 [14] = true := by decide +kernel
theorem s3_15 : slab false (cut 3 ds0) (share 1 0 deepFar) 3 [15] = true := by decide +kernel
theorem s3_16 : slab false (cut 3 ds0) (share 1 0 deepFar) 3 [16] = true := by decide +kernel
theorem s3_17 : slab false (cut 3 ds0) (share 1 0 deepFar) 3 [17] = true := by decide +kernel
theorem s3_18 : slab false (cut 3 ds0) (share 1 0 deepFar) 3 [18] = true := by decide +kernel
theorem s3_19 : slab false (cut 3 ds0) (share 1 0 deepFar) 3 [19] = true := by decide +kernel
theorem s3_20 : slab false (cut 3 ds0) (share 1 0 deepFar) 3 [20] = true := by decide +kernel
theorem s3_21 : slab false (cut 3 ds0) (share 1 0 deepFar) 3 [21] = true := by decide +kernel
theorem s3_22 : slab false (cut 3 ds0) (share 1 0 deepFar) 3 [22] = true := by decide +kernel
theorem s3_23 : slab false (cut 3 ds0) (share 1 0 deepFar) 3 [23] = true := by decide +kernel
theorem s3_24 : slab false (cut 3 ds0) (share 1 0 deepFar) 3 [24] = true := by decide +kernel
theorem s3_25 : slab false (cut 3 ds0) (share 1 0 deepFar) 3 [25] = true := by decide +kernel
theorem s3_26 : slab false (cut 3 ds0) (share 1 0 deepFar) 3 [26] = true := by decide +kernel
theorem s3_27 : slab false (cut 3 ds0) (share 1 0 deepFar) 3 [27] = true := by decide +kernel
theorem s3_28 : slab false (cut 3 ds0) (share 1 0 deepFar) 3 [28] = true := by decide +kernel
theorem s3_29 : slab false (cut 3 ds0) (share 1 0 deepFar) 3 [29] = true := by decide +kernel
theorem s3_30 : slab false (cut 3 ds0) (share 1 0 deepFar) 3 [30] = true := by decide +kernel
theorem s3_31 : slab false (cut 3 ds0) (share 1 0 deepFar) 3 [31] = true := by decide +kernel
theorem sweep3 : ∀ p < 32, Swept false (cut 3 ds0) deepFar 3 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s3_0)) (.one s3_1)) (.one s3_2)) (.one s3_3)) (.one s3_4)) (.one s3_5)) (.one s3_6)) (.one s3_7)) (.one s3_8)) (.one s3_9)) (.one s3_10)) (.one s3_11)) (.one s3_12)) (.one s3_13)) (.one s3_14)) (.one s3_15)) (.one s3_16)) (.one s3_17)) (.one s3_18)) (.one s3_19)) (.one s3_20)) (.one s3_21)) (.one s3_22)) (.one s3_23)) (.one s3_24)) (.one s3_25)) (.one s3_26)) (.one s3_27)) (.one s3_28)) (.one s3_29)) (.one s3_30)) (.one s3_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 3 ds0) deepFar 3 p) p (Nat.zero_le p) hp
theorem s4_0 : slab false (cut 4 ds0) (share 1 0 deepFar) 4 [0] = true := by decide +kernel
theorem s4_1 : slab false (cut 4 ds0) (share 1 0 deepFar) 4 [1] = true := by decide +kernel
theorem s4_2 : slab false (cut 4 ds0) (share 1 0 deepFar) 4 [2] = true := by decide +kernel
theorem s4_3 : slab false (cut 4 ds0) (share 1 0 deepFar) 4 [3] = true := by decide +kernel
theorem s4_4 : slab false (cut 4 ds0) (share 1 0 deepFar) 4 [4] = true := by decide +kernel
theorem s4_5 : slab false (cut 4 ds0) (share 1 0 deepFar) 4 [5] = true := by decide +kernel
theorem s4_6 : slab false (cut 4 ds0) (share 1 0 deepFar) 4 [6] = true := by decide +kernel
theorem s4_7 : slab false (cut 4 ds0) (share 1 0 deepFar) 4 [7] = true := by decide +kernel
theorem s4_8 : slab false (cut 4 ds0) (share 1 0 deepFar) 4 [8] = true := by decide +kernel
theorem s4_9 : slab false (cut 4 ds0) (share 1 0 deepFar) 4 [9] = true := by decide +kernel
theorem s4_10 : slab false (cut 4 ds0) (share 1 0 deepFar) 4 [10] = true := by decide +kernel
theorem s4_11 : slab false (cut 4 ds0) (share 1 0 deepFar) 4 [11] = true := by decide +kernel
theorem s4_12 : slab false (cut 4 ds0) (share 1 0 deepFar) 4 [12] = true := by decide +kernel
theorem s4_13 : slab false (cut 4 ds0) (share 1 0 deepFar) 4 [13] = true := by decide +kernel
theorem s4_14 : slab false (cut 4 ds0) (share 1 0 deepFar) 4 [14] = true := by decide +kernel
theorem s4_15 : slab false (cut 4 ds0) (share 1 0 deepFar) 4 [15] = true := by decide +kernel
theorem s4_16 : slab false (cut 4 ds0) (share 1 0 deepFar) 4 [16] = true := by decide +kernel
theorem s4_17 : slab false (cut 4 ds0) (share 1 0 deepFar) 4 [17] = true := by decide +kernel
theorem s4_18 : slab false (cut 4 ds0) (share 1 0 deepFar) 4 [18] = true := by decide +kernel
theorem s4_19 : slab false (cut 4 ds0) (share 1 0 deepFar) 4 [19] = true := by decide +kernel
theorem s4_20 : slab false (cut 4 ds0) (share 1 0 deepFar) 4 [20] = true := by decide +kernel
theorem s4_21 : slab false (cut 4 ds0) (share 1 0 deepFar) 4 [21] = true := by decide +kernel
theorem s4_22 : slab false (cut 4 ds0) (share 1 0 deepFar) 4 [22] = true := by decide +kernel
theorem s4_23 : slab false (cut 4 ds0) (share 1 0 deepFar) 4 [23] = true := by decide +kernel
theorem s4_24 : slab false (cut 4 ds0) (share 1 0 deepFar) 4 [24] = true := by decide +kernel
theorem s4_25 : slab false (cut 4 ds0) (share 1 0 deepFar) 4 [25] = true := by decide +kernel
theorem s4_26 : slab false (cut 4 ds0) (share 1 0 deepFar) 4 [26] = true := by decide +kernel
theorem s4_27 : slab false (cut 4 ds0) (share 1 0 deepFar) 4 [27] = true := by decide +kernel
theorem s4_28 : slab false (cut 4 ds0) (share 1 0 deepFar) 4 [28] = true := by decide +kernel
theorem s4_29 : slab false (cut 4 ds0) (share 1 0 deepFar) 4 [29] = true := by decide +kernel
theorem s4_30 : slab false (cut 4 ds0) (share 1 0 deepFar) 4 [30] = true := by decide +kernel
theorem s4_31 : slab false (cut 4 ds0) (share 1 0 deepFar) 4 [31] = true := by decide +kernel
theorem sweep4 : ∀ p < 32, Swept false (cut 4 ds0) deepFar 4 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s4_0)) (.one s4_1)) (.one s4_2)) (.one s4_3)) (.one s4_4)) (.one s4_5)) (.one s4_6)) (.one s4_7)) (.one s4_8)) (.one s4_9)) (.one s4_10)) (.one s4_11)) (.one s4_12)) (.one s4_13)) (.one s4_14)) (.one s4_15)) (.one s4_16)) (.one s4_17)) (.one s4_18)) (.one s4_19)) (.one s4_20)) (.one s4_21)) (.one s4_22)) (.one s4_23)) (.one s4_24)) (.one s4_25)) (.one s4_26)) (.one s4_27)) (.one s4_28)) (.one s4_29)) (.one s4_30)) (.one s4_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 4 ds0) deepFar 4 p) p (Nat.zero_le p) hp

theorem sweeps4 : ∀ e, 3 ≤ e → e < 5 → ∀ p < 32, Swept false (cut e ds0) deepFar e p :=
  rows_add (rows_add (rows_none 3) sweep3) sweep4

end AsIf.Y0
