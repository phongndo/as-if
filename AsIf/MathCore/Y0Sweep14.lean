import AsIf.MathCore.Y0Far

/-! The sweep of `y0f` from 8 on: the inputs `M*2^(e-20)` for `31 ≤ e < 34`. -/

namespace AsIf.Y0
open MathCore BesselJ

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem s31_0 : slab false (cut 31 ds0) (share 1 0 deepFar) 31 [0] = true := by decide +kernel
theorem s31_1 : slab false (cut 31 ds0) (share 1 0 deepFar) 31 [1] = true := by decide +kernel
theorem s31_2 : slab false (cut 31 ds0) (share 1 0 deepFar) 31 [2] = true := by decide +kernel
theorem s31_3 : slab false (cut 31 ds0) (share 1 0 deepFar) 31 [3] = true := by decide +kernel
theorem s31_4 : slab false (cut 31 ds0) (share 1 0 deepFar) 31 [4] = true := by decide +kernel
theorem s31_5 : slab false (cut 31 ds0) (share 1 0 deepFar) 31 [5] = true := by decide +kernel
theorem s31_6 : slab false (cut 31 ds0) (share 1 0 deepFar) 31 [6] = true := by decide +kernel
theorem s31_7 : slab false (cut 31 ds0) (share 1 0 deepFar) 31 [7] = true := by decide +kernel
theorem s31_8 : slab false (cut 31 ds0) (share 1 0 deepFar) 31 [8] = true := by decide +kernel
theorem s31_9 : slab false (cut 31 ds0) (share 1 0 deepFar) 31 [9] = true := by decide +kernel
theorem s31_10 : slab false (cut 31 ds0) (share 1 0 deepFar) 31 [10] = true := by decide +kernel
theorem s31_11 : slab false (cut 31 ds0) (share 1 0 deepFar) 31 [11] = true := by decide +kernel
theorem s31_12 : slab false (cut 31 ds0) (share 1 0 deepFar) 31 [12] = true := by decide +kernel
theorem s31_13 : slab false (cut 31 ds0) (share 1 0 deepFar) 31 [13] = true := by decide +kernel
theorem s31_14 : slab false (cut 31 ds0) (share 1 0 deepFar) 31 [14] = true := by decide +kernel
theorem s31_15 : slab false (cut 31 ds0) (share 1 0 deepFar) 31 [15] = true := by decide +kernel
theorem s31_16 : slab false (cut 31 ds0) (share 1 0 deepFar) 31 [16] = true := by decide +kernel
theorem s31_17 : slab false (cut 31 ds0) (share 1 0 deepFar) 31 [17] = true := by decide +kernel
theorem s31_18 : slab false (cut 31 ds0) (share 1 0 deepFar) 31 [18] = true := by decide +kernel
theorem s31_19 : slab false (cut 31 ds0) (share 1 0 deepFar) 31 [19] = true := by decide +kernel
theorem s31_20 : slab false (cut 31 ds0) (share 1 0 deepFar) 31 [20] = true := by decide +kernel
theorem s31_21 : slab false (cut 31 ds0) (share 1 0 deepFar) 31 [21] = true := by decide +kernel
theorem s31_22 : slab false (cut 31 ds0) (share 1 0 deepFar) 31 [22] = true := by decide +kernel
theorem s31_23 : slab false (cut 31 ds0) (share 1 0 deepFar) 31 [23] = true := by decide +kernel
theorem s31_24 : slab false (cut 31 ds0) (share 1 0 deepFar) 31 [24] = true := by decide +kernel
theorem s31_25 : slab false (cut 31 ds0) (share 1 0 deepFar) 31 [25] = true := by decide +kernel
theorem s31_26 : slab false (cut 31 ds0) (share 1 0 deepFar) 31 [26] = true := by decide +kernel
theorem s31_27 : slab false (cut 31 ds0) (share 1 0 deepFar) 31 [27] = true := by decide +kernel
theorem s31_28 : slab false (cut 31 ds0) (share 1 0 deepFar) 31 [28] = true := by decide +kernel
theorem s31_29 : slab false (cut 31 ds0) (share 1 0 deepFar) 31 [29] = true := by decide +kernel
theorem s31_30 : slab false (cut 31 ds0) (share 1 0 deepFar) 31 [30] = true := by decide +kernel
theorem s31_31 : slab false (cut 31 ds0) (share 1 0 deepFar) 31 [31] = true := by decide +kernel
theorem sweep31 : ∀ p < 32, Swept false (cut 31 ds0) deepFar 31 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s31_0)) (.one s31_1)) (.one s31_2)) (.one s31_3)) (.one s31_4)) (.one s31_5)) (.one s31_6)) (.one s31_7)) (.one s31_8)) (.one s31_9)) (.one s31_10)) (.one s31_11)) (.one s31_12)) (.one s31_13)) (.one s31_14)) (.one s31_15)) (.one s31_16)) (.one s31_17)) (.one s31_18)) (.one s31_19)) (.one s31_20)) (.one s31_21)) (.one s31_22)) (.one s31_23)) (.one s31_24)) (.one s31_25)) (.one s31_26)) (.one s31_27)) (.one s31_28)) (.one s31_29)) (.one s31_30)) (.one s31_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 31 ds0) deepFar 31 p) p (Nat.zero_le p) hp
theorem s32_0 : slab false (cut 32 ds0) (share 1 0 deepFar) 32 [0] = true := by decide +kernel
theorem s32_1 : slab false (cut 32 ds0) (share 1 0 deepFar) 32 [1] = true := by decide +kernel
theorem s32_2 : slab false (cut 32 ds0) (share 1 0 deepFar) 32 [2] = true := by decide +kernel
theorem s32_3 : slab false (cut 32 ds0) (share 1 0 deepFar) 32 [3] = true := by decide +kernel
theorem s32_4 : slab false (cut 32 ds0) (share 1 0 deepFar) 32 [4] = true := by decide +kernel
theorem s32_5 : slab false (cut 32 ds0) (share 1 0 deepFar) 32 [5] = true := by decide +kernel
theorem s32_6 : slab false (cut 32 ds0) (share 1 0 deepFar) 32 [6] = true := by decide +kernel
theorem s32_7 : slab false (cut 32 ds0) (share 1 0 deepFar) 32 [7] = true := by decide +kernel
theorem s32_8 : slab false (cut 32 ds0) (share 1 0 deepFar) 32 [8] = true := by decide +kernel
theorem s32_9 : slab false (cut 32 ds0) (share 1 0 deepFar) 32 [9] = true := by decide +kernel
theorem s32_10 : slab false (cut 32 ds0) (share 1 0 deepFar) 32 [10] = true := by decide +kernel
theorem s32_11 : slab false (cut 32 ds0) (share 1 0 deepFar) 32 [11] = true := by decide +kernel
theorem s32_12 : slab false (cut 32 ds0) (share 1 0 deepFar) 32 [12] = true := by decide +kernel
theorem s32_13 : slab false (cut 32 ds0) (share 1 0 deepFar) 32 [13] = true := by decide +kernel
theorem s32_14 : slab false (cut 32 ds0) (share 1 0 deepFar) 32 [14] = true := by decide +kernel
theorem s32_15 : slab false (cut 32 ds0) (share 1 0 deepFar) 32 [15] = true := by decide +kernel
theorem s32_16 : slab false (cut 32 ds0) (share 1 0 deepFar) 32 [16] = true := by decide +kernel
theorem s32_17 : slab false (cut 32 ds0) (share 1 0 deepFar) 32 [17] = true := by decide +kernel
theorem s32_18 : slab false (cut 32 ds0) (share 1 0 deepFar) 32 [18] = true := by decide +kernel
theorem s32_19 : slab false (cut 32 ds0) (share 1 0 deepFar) 32 [19] = true := by decide +kernel
theorem s32_20 : slab false (cut 32 ds0) (share 1 0 deepFar) 32 [20] = true := by decide +kernel
theorem s32_21 : slab false (cut 32 ds0) (share 1 0 deepFar) 32 [21] = true := by decide +kernel
theorem s32_22 : slab false (cut 32 ds0) (share 1 0 deepFar) 32 [22] = true := by decide +kernel
theorem s32_23 : slab false (cut 32 ds0) (share 1 0 deepFar) 32 [23] = true := by decide +kernel
theorem s32_24 : slab false (cut 32 ds0) (share 1 0 deepFar) 32 [24] = true := by decide +kernel
theorem s32_25 : slab false (cut 32 ds0) (share 1 0 deepFar) 32 [25] = true := by decide +kernel
theorem s32_26 : slab false (cut 32 ds0) (share 1 0 deepFar) 32 [26] = true := by decide +kernel
theorem s32_27 : slab false (cut 32 ds0) (share 1 0 deepFar) 32 [27] = true := by decide +kernel
theorem s32_28 : slab false (cut 32 ds0) (share 1 0 deepFar) 32 [28] = true := by decide +kernel
theorem s32_29 : slab false (cut 32 ds0) (share 1 0 deepFar) 32 [29] = true := by decide +kernel
theorem s32_30 : slab false (cut 32 ds0) (share 1 0 deepFar) 32 [30] = true := by decide +kernel
theorem s32_31 : slab false (cut 32 ds0) (share 1 0 deepFar) 32 [31] = true := by decide +kernel
theorem sweep32 : ∀ p < 32, Swept false (cut 32 ds0) deepFar 32 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s32_0)) (.one s32_1)) (.one s32_2)) (.one s32_3)) (.one s32_4)) (.one s32_5)) (.one s32_6)) (.one s32_7)) (.one s32_8)) (.one s32_9)) (.one s32_10)) (.one s32_11)) (.one s32_12)) (.one s32_13)) (.one s32_14)) (.one s32_15)) (.one s32_16)) (.one s32_17)) (.one s32_18)) (.one s32_19)) (.one s32_20)) (.one s32_21)) (.one s32_22)) (.one s32_23)) (.one s32_24)) (.one s32_25)) (.one s32_26)) (.one s32_27)) (.one s32_28)) (.one s32_29)) (.one s32_30)) (.one s32_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 32 ds0) deepFar 32 p) p (Nat.zero_le p) hp
theorem s33_0 : slab false (cut 33 ds0) (share 1 0 deepFar) 33 [0] = true := by decide +kernel
theorem s33_1 : slab false (cut 33 ds0) (share 1 0 deepFar) 33 [1] = true := by decide +kernel
theorem s33_2 : slab false (cut 33 ds0) (share 1 0 deepFar) 33 [2] = true := by decide +kernel
theorem s33_3 : slab false (cut 33 ds0) (share 1 0 deepFar) 33 [3] = true := by decide +kernel
theorem s33_4 : slab false (cut 33 ds0) (share 1 0 deepFar) 33 [4] = true := by decide +kernel
theorem s33_5 : slab false (cut 33 ds0) (share 1 0 deepFar) 33 [5] = true := by decide +kernel
theorem s33_6 : slab false (cut 33 ds0) (share 1 0 deepFar) 33 [6] = true := by decide +kernel
theorem s33_7 : slab false (cut 33 ds0) (share 1 0 deepFar) 33 [7] = true := by decide +kernel
theorem s33_8 : slab false (cut 33 ds0) (share 1 0 deepFar) 33 [8] = true := by decide +kernel
theorem s33_9 : slab false (cut 33 ds0) (share 1 0 deepFar) 33 [9] = true := by decide +kernel
theorem s33_10 : slab false (cut 33 ds0) (share 1 0 deepFar) 33 [10] = true := by decide +kernel
theorem s33_11 : slab false (cut 33 ds0) (share 1 0 deepFar) 33 [11] = true := by decide +kernel
theorem s33_12 : slab false (cut 33 ds0) (share 1 0 deepFar) 33 [12] = true := by decide +kernel
theorem s33_13 : slab false (cut 33 ds0) (share 1 0 deepFar) 33 [13] = true := by decide +kernel
theorem s33_14 : slab false (cut 33 ds0) (share 1 0 deepFar) 33 [14] = true := by decide +kernel
theorem s33_15 : slab false (cut 33 ds0) (share 1 0 deepFar) 33 [15] = true := by decide +kernel
theorem s33_16 : slab false (cut 33 ds0) (share 1 0 deepFar) 33 [16] = true := by decide +kernel
theorem s33_17 : slab false (cut 33 ds0) (share 1 0 deepFar) 33 [17] = true := by decide +kernel
theorem s33_18 : slab false (cut 33 ds0) (share 1 0 deepFar) 33 [18] = true := by decide +kernel
theorem s33_19 : slab false (cut 33 ds0) (share 1 0 deepFar) 33 [19] = true := by decide +kernel
theorem s33_20 : slab false (cut 33 ds0) (share 1 0 deepFar) 33 [20] = true := by decide +kernel
theorem s33_21 : slab false (cut 33 ds0) (share 1 0 deepFar) 33 [21] = true := by decide +kernel
theorem s33_22 : slab false (cut 33 ds0) (share 1 0 deepFar) 33 [22] = true := by decide +kernel
theorem s33_23 : slab false (cut 33 ds0) (share 1 0 deepFar) 33 [23] = true := by decide +kernel
theorem s33_24 : slab false (cut 33 ds0) (share 1 0 deepFar) 33 [24] = true := by decide +kernel
theorem s33_25 : slab false (cut 33 ds0) (share 1 0 deepFar) 33 [25] = true := by decide +kernel
theorem s33_26 : slab false (cut 33 ds0) (share 1 0 deepFar) 33 [26] = true := by decide +kernel
theorem s33_27 : slab false (cut 33 ds0) (share 1 0 deepFar) 33 [27] = true := by decide +kernel
theorem s33_28 : slab false (cut 33 ds0) (share 1 0 deepFar) 33 [28] = true := by decide +kernel
theorem s33_29 : slab false (cut 33 ds0) (share 1 0 deepFar) 33 [29] = true := by decide +kernel
theorem s33_30 : slab false (cut 33 ds0) (share 1 0 deepFar) 33 [30] = true := by decide +kernel
theorem s33_31 : slab false (cut 33 ds0) (share 1 0 deepFar) 33 [31] = true := by decide +kernel
theorem sweep33 : ∀ p < 32, Swept false (cut 33 ds0) deepFar 33 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s33_0)) (.one s33_1)) (.one s33_2)) (.one s33_3)) (.one s33_4)) (.one s33_5)) (.one s33_6)) (.one s33_7)) (.one s33_8)) (.one s33_9)) (.one s33_10)) (.one s33_11)) (.one s33_12)) (.one s33_13)) (.one s33_14)) (.one s33_15)) (.one s33_16)) (.one s33_17)) (.one s33_18)) (.one s33_19)) (.one s33_20)) (.one s33_21)) (.one s33_22)) (.one s33_23)) (.one s33_24)) (.one s33_25)) (.one s33_26)) (.one s33_27)) (.one s33_28)) (.one s33_29)) (.one s33_30)) (.one s33_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 33 ds0) deepFar 33 p) p (Nat.zero_le p) hp

theorem sweeps14 : ∀ e, 31 ≤ e → e < 34 → ∀ p < 32, Swept false (cut e ds0) deepFar e p :=
  rows_add (rows_add (rows_add (rows_none 31) sweep31) sweep32) sweep33

end AsIf.Y0
