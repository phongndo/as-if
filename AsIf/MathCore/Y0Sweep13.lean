import AsIf.MathCore.Y0Far

/-! The sweep of `y0f` from 8 on: the inputs `M*2^(e-20)` for `28 ≤ e < 31`. -/

namespace AsIf.Y0
open MathCore BesselJ

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem s28_0 : slab false (cut 28 ds0) (share 1 0 deepFar) 28 [0] = true := by decide +kernel
theorem s28_1 : slab false (cut 28 ds0) (share 1 0 deepFar) 28 [1] = true := by decide +kernel
theorem s28_2 : slab false (cut 28 ds0) (share 1 0 deepFar) 28 [2] = true := by decide +kernel
theorem s28_3 : slab false (cut 28 ds0) (share 1 0 deepFar) 28 [3] = true := by decide +kernel
theorem s28_4 : slab false (cut 28 ds0) (share 1 0 deepFar) 28 [4] = true := by decide +kernel
theorem s28_5 : slab false (cut 28 ds0) (share 1 0 deepFar) 28 [5] = true := by decide +kernel
theorem s28_6 : slab false (cut 28 ds0) (share 1 0 deepFar) 28 [6] = true := by decide +kernel
theorem s28_7 : slab false (cut 28 ds0) (share 1 0 deepFar) 28 [7] = true := by decide +kernel
theorem s28_8 : slab false (cut 28 ds0) (share 1 0 deepFar) 28 [8] = true := by decide +kernel
theorem s28_9 : slab false (cut 28 ds0) (share 1 0 deepFar) 28 [9] = true := by decide +kernel
theorem s28_10 : slab false (cut 28 ds0) (share 1 0 deepFar) 28 [10] = true := by decide +kernel
theorem s28_11 : slab false (cut 28 ds0) (share 1 0 deepFar) 28 [11] = true := by decide +kernel
theorem s28_12 : slab false (cut 28 ds0) (share 1 0 deepFar) 28 [12] = true := by decide +kernel
theorem s28_13 : slab false (cut 28 ds0) (share 1 0 deepFar) 28 [13] = true := by decide +kernel
theorem s28_14 : slab false (cut 28 ds0) (share 1 0 deepFar) 28 [14] = true := by decide +kernel
theorem s28_15 : slab false (cut 28 ds0) (share 1 0 deepFar) 28 [15] = true := by decide +kernel
theorem s28_16 : slab false (cut 28 ds0) (share 1 0 deepFar) 28 [16] = true := by decide +kernel
theorem s28_17 : slab false (cut 28 ds0) (share 1 0 deepFar) 28 [17] = true := by decide +kernel
theorem s28_18 : slab false (cut 28 ds0) (share 1 0 deepFar) 28 [18] = true := by decide +kernel
theorem s28_19 : slab false (cut 28 ds0) (share 1 0 deepFar) 28 [19] = true := by decide +kernel
theorem s28_20 : slab false (cut 28 ds0) (share 1 0 deepFar) 28 [20] = true := by decide +kernel
theorem s28_21 : slab false (cut 28 ds0) (share 1 0 deepFar) 28 [21] = true := by decide +kernel
theorem s28_22 : slab false (cut 28 ds0) (share 1 0 deepFar) 28 [22] = true := by decide +kernel
theorem s28_23 : slab false (cut 28 ds0) (share 1 0 deepFar) 28 [23] = true := by decide +kernel
theorem s28_24 : slab false (cut 28 ds0) (share 1 0 deepFar) 28 [24] = true := by decide +kernel
theorem s28_25 : slab false (cut 28 ds0) (share 1 0 deepFar) 28 [25] = true := by decide +kernel
theorem s28_26 : slab false (cut 28 ds0) (share 1 0 deepFar) 28 [26] = true := by decide +kernel
theorem s28_27 : slab false (cut 28 ds0) (share 1 0 deepFar) 28 [27] = true := by decide +kernel
theorem s28_28 : slab false (cut 28 ds0) (share 1 0 deepFar) 28 [28] = true := by decide +kernel
theorem s28_29 : slab false (cut 28 ds0) (share 1 0 deepFar) 28 [29] = true := by decide +kernel
theorem s28_30 : slab false (cut 28 ds0) (share 1 0 deepFar) 28 [30] = true := by decide +kernel
theorem s28_31 : slab false (cut 28 ds0) (share 1 0 deepFar) 28 [31] = true := by decide +kernel
theorem sweep28 : ∀ p < 32, Swept false (cut 28 ds0) deepFar 28 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s28_0)) (.one s28_1)) (.one s28_2)) (.one s28_3)) (.one s28_4)) (.one s28_5)) (.one s28_6)) (.one s28_7)) (.one s28_8)) (.one s28_9)) (.one s28_10)) (.one s28_11)) (.one s28_12)) (.one s28_13)) (.one s28_14)) (.one s28_15)) (.one s28_16)) (.one s28_17)) (.one s28_18)) (.one s28_19)) (.one s28_20)) (.one s28_21)) (.one s28_22)) (.one s28_23)) (.one s28_24)) (.one s28_25)) (.one s28_26)) (.one s28_27)) (.one s28_28)) (.one s28_29)) (.one s28_30)) (.one s28_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 28 ds0) deepFar 28 p) p (Nat.zero_le p) hp
theorem s29_0 : slab false (cut 29 ds0) (share 1 0 deepFar) 29 [0] = true := by decide +kernel
theorem s29_1 : slab false (cut 29 ds0) (share 1 0 deepFar) 29 [1] = true := by decide +kernel
theorem s29_2 : slab false (cut 29 ds0) (share 1 0 deepFar) 29 [2] = true := by decide +kernel
theorem s29_3 : slab false (cut 29 ds0) (share 1 0 deepFar) 29 [3] = true := by decide +kernel
theorem s29_4 : slab false (cut 29 ds0) (share 1 0 deepFar) 29 [4] = true := by decide +kernel
theorem s29_5 : slab false (cut 29 ds0) (share 1 0 deepFar) 29 [5] = true := by decide +kernel
theorem s29_6 : slab false (cut 29 ds0) (share 1 0 deepFar) 29 [6] = true := by decide +kernel
theorem s29_7 : slab false (cut 29 ds0) (share 1 0 deepFar) 29 [7] = true := by decide +kernel
theorem s29_8 : slab false (cut 29 ds0) (share 1 0 deepFar) 29 [8] = true := by decide +kernel
theorem s29_9 : slab false (cut 29 ds0) (share 1 0 deepFar) 29 [9] = true := by decide +kernel
theorem s29_10 : slab false (cut 29 ds0) (share 1 0 deepFar) 29 [10] = true := by decide +kernel
theorem s29_11 : slab false (cut 29 ds0) (share 1 0 deepFar) 29 [11] = true := by decide +kernel
theorem s29_12 : slab false (cut 29 ds0) (share 1 0 deepFar) 29 [12] = true := by decide +kernel
theorem s29_13 : slab false (cut 29 ds0) (share 1 0 deepFar) 29 [13] = true := by decide +kernel
theorem s29_14 : slab false (cut 29 ds0) (share 1 0 deepFar) 29 [14] = true := by decide +kernel
theorem s29_15 : slab false (cut 29 ds0) (share 1 0 deepFar) 29 [15] = true := by decide +kernel
theorem s29_16 : slab false (cut 29 ds0) (share 1 0 deepFar) 29 [16] = true := by decide +kernel
theorem s29_17 : slab false (cut 29 ds0) (share 1 0 deepFar) 29 [17] = true := by decide +kernel
theorem s29_18 : slab false (cut 29 ds0) (share 1 0 deepFar) 29 [18] = true := by decide +kernel
theorem s29_19 : slab false (cut 29 ds0) (share 1 0 deepFar) 29 [19] = true := by decide +kernel
theorem s29_20 : slab false (cut 29 ds0) (share 1 0 deepFar) 29 [20] = true := by decide +kernel
theorem s29_21 : slab false (cut 29 ds0) (share 1 0 deepFar) 29 [21] = true := by decide +kernel
theorem s29_22 : slab false (cut 29 ds0) (share 1 0 deepFar) 29 [22] = true := by decide +kernel
theorem s29_23 : slab false (cut 29 ds0) (share 1 0 deepFar) 29 [23] = true := by decide +kernel
theorem s29_24 : slab false (cut 29 ds0) (share 1 0 deepFar) 29 [24] = true := by decide +kernel
theorem s29_25 : slab false (cut 29 ds0) (share 1 0 deepFar) 29 [25] = true := by decide +kernel
theorem s29_26 : slab false (cut 29 ds0) (share 1 0 deepFar) 29 [26] = true := by decide +kernel
theorem s29_27 : slab false (cut 29 ds0) (share 1 0 deepFar) 29 [27] = true := by decide +kernel
theorem s29_28 : slab false (cut 29 ds0) (share 1 0 deepFar) 29 [28] = true := by decide +kernel
theorem s29_29 : slab false (cut 29 ds0) (share 1 0 deepFar) 29 [29] = true := by decide +kernel
theorem s29_30 : slab false (cut 29 ds0) (share 1 0 deepFar) 29 [30] = true := by decide +kernel
theorem s29_31 : slab false (cut 29 ds0) (share 1 0 deepFar) 29 [31] = true := by decide +kernel
theorem sweep29 : ∀ p < 32, Swept false (cut 29 ds0) deepFar 29 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s29_0)) (.one s29_1)) (.one s29_2)) (.one s29_3)) (.one s29_4)) (.one s29_5)) (.one s29_6)) (.one s29_7)) (.one s29_8)) (.one s29_9)) (.one s29_10)) (.one s29_11)) (.one s29_12)) (.one s29_13)) (.one s29_14)) (.one s29_15)) (.one s29_16)) (.one s29_17)) (.one s29_18)) (.one s29_19)) (.one s29_20)) (.one s29_21)) (.one s29_22)) (.one s29_23)) (.one s29_24)) (.one s29_25)) (.one s29_26)) (.one s29_27)) (.one s29_28)) (.one s29_29)) (.one s29_30)) (.one s29_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 29 ds0) deepFar 29 p) p (Nat.zero_le p) hp
theorem s30_0 : slab false (cut 30 ds0) (share 1 0 deepFar) 30 [0] = true := by decide +kernel
theorem s30_1 : slab false (cut 30 ds0) (share 1 0 deepFar) 30 [1] = true := by decide +kernel
theorem s30_2 : slab false (cut 30 ds0) (share 1 0 deepFar) 30 [2] = true := by decide +kernel
theorem s30_3 : slab false (cut 30 ds0) (share 1 0 deepFar) 30 [3] = true := by decide +kernel
theorem s30_4 : slab false (cut 30 ds0) (share 1 0 deepFar) 30 [4] = true := by decide +kernel
theorem s30_5 : slab false (cut 30 ds0) (share 1 0 deepFar) 30 [5] = true := by decide +kernel
theorem s30_6 : slab false (cut 30 ds0) (share 1 0 deepFar) 30 [6] = true := by decide +kernel
theorem s30_7 : slab false (cut 30 ds0) (share 1 0 deepFar) 30 [7] = true := by decide +kernel
theorem s30_8 : slab false (cut 30 ds0) (share 1 0 deepFar) 30 [8] = true := by decide +kernel
theorem s30_9 : slab false (cut 30 ds0) (share 1 0 deepFar) 30 [9] = true := by decide +kernel
theorem s30_10 : slab false (cut 30 ds0) (share 1 0 deepFar) 30 [10] = true := by decide +kernel
theorem s30_11 : slab false (cut 30 ds0) (share 1 0 deepFar) 30 [11] = true := by decide +kernel
theorem s30_12 : slab false (cut 30 ds0) (share 1 0 deepFar) 30 [12] = true := by decide +kernel
theorem s30_13 : slab false (cut 30 ds0) (share 1 0 deepFar) 30 [13] = true := by decide +kernel
theorem s30_14 : slab false (cut 30 ds0) (share 1 0 deepFar) 30 [14] = true := by decide +kernel
theorem s30_15 : slab false (cut 30 ds0) (share 1 0 deepFar) 30 [15] = true := by decide +kernel
theorem s30_16 : slab false (cut 30 ds0) (share 1 0 deepFar) 30 [16] = true := by decide +kernel
theorem s30_17 : slab false (cut 30 ds0) (share 1 0 deepFar) 30 [17] = true := by decide +kernel
theorem s30_18 : slab false (cut 30 ds0) (share 1 0 deepFar) 30 [18] = true := by decide +kernel
theorem s30_19 : slab false (cut 30 ds0) (share 1 0 deepFar) 30 [19] = true := by decide +kernel
theorem s30_20 : slab false (cut 30 ds0) (share 1 0 deepFar) 30 [20] = true := by decide +kernel
theorem s30_21 : slab false (cut 30 ds0) (share 1 0 deepFar) 30 [21] = true := by decide +kernel
theorem s30_22 : slab false (cut 30 ds0) (share 1 0 deepFar) 30 [22] = true := by decide +kernel
theorem s30_23 : slab false (cut 30 ds0) (share 1 0 deepFar) 30 [23] = true := by decide +kernel
theorem s30_24 : slab false (cut 30 ds0) (share 1 0 deepFar) 30 [24] = true := by decide +kernel
theorem s30_25 : slab false (cut 30 ds0) (share 1 0 deepFar) 30 [25] = true := by decide +kernel
theorem s30_26 : slab false (cut 30 ds0) (share 1 0 deepFar) 30 [26] = true := by decide +kernel
theorem s30_27 : slab false (cut 30 ds0) (share 1 0 deepFar) 30 [27] = true := by decide +kernel
theorem s30_28 : slab false (cut 30 ds0) (share 1 0 deepFar) 30 [28] = true := by decide +kernel
theorem s30_29 : slab false (cut 30 ds0) (share 1 0 deepFar) 30 [29] = true := by decide +kernel
theorem s30_30 : slab false (cut 30 ds0) (share 1 0 deepFar) 30 [30] = true := by decide +kernel
theorem s30_31 : slab false (cut 30 ds0) (share 1 0 deepFar) 30 [31] = true := by decide +kernel
theorem sweep30 : ∀ p < 32, Swept false (cut 30 ds0) deepFar 30 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s30_0)) (.one s30_1)) (.one s30_2)) (.one s30_3)) (.one s30_4)) (.one s30_5)) (.one s30_6)) (.one s30_7)) (.one s30_8)) (.one s30_9)) (.one s30_10)) (.one s30_11)) (.one s30_12)) (.one s30_13)) (.one s30_14)) (.one s30_15)) (.one s30_16)) (.one s30_17)) (.one s30_18)) (.one s30_19)) (.one s30_20)) (.one s30_21)) (.one s30_22)) (.one s30_23)) (.one s30_24)) (.one s30_25)) (.one s30_26)) (.one s30_27)) (.one s30_28)) (.one s30_29)) (.one s30_30)) (.one s30_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 30 ds0) deepFar 30 p) p (Nat.zero_le p) hp

theorem sweeps13 : ∀ e, 28 ≤ e → e < 31 → ∀ p < 32, Swept false (cut e ds0) deepFar e p :=
  rows_add (rows_add (rows_add (rows_none 28) sweep28) sweep29) sweep30

end AsIf.Y0
