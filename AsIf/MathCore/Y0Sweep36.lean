import AsIf.MathCore.Y0Far

/-! The sweep of `y0f` from 8 on: the inputs `M*2^(e-20)` for `97 ≤ e < 100`. -/

namespace AsIf.Y0
open MathCore BesselJ

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem s97_0 : slab false (cut 97 ds0) (share 1 0 deepFar) 97 [0] = true := by decide +kernel
theorem s97_1 : slab false (cut 97 ds0) (share 1 0 deepFar) 97 [1] = true := by decide +kernel
theorem s97_2 : slab false (cut 97 ds0) (share 1 0 deepFar) 97 [2] = true := by decide +kernel
theorem s97_3 : slab false (cut 97 ds0) (share 1 0 deepFar) 97 [3] = true := by decide +kernel
theorem s97_4 : slab false (cut 97 ds0) (share 1 0 deepFar) 97 [4] = true := by decide +kernel
theorem s97_5 : slab false (cut 97 ds0) (share 1 0 deepFar) 97 [5] = true := by decide +kernel
theorem s97_6 : slab false (cut 97 ds0) (share 1 0 deepFar) 97 [6] = true := by decide +kernel
theorem s97_7 : slab false (cut 97 ds0) (share 1 0 deepFar) 97 [7] = true := by decide +kernel
theorem s97_8 : slab false (cut 97 ds0) (share 1 0 deepFar) 97 [8] = true := by decide +kernel
theorem s97_9 : slab false (cut 97 ds0) (share 1 0 deepFar) 97 [9] = true := by decide +kernel
theorem s97_10 : slab false (cut 97 ds0) (share 1 0 deepFar) 97 [10] = true := by decide +kernel
theorem s97_11 : slab false (cut 97 ds0) (share 1 0 deepFar) 97 [11] = true := by decide +kernel
theorem s97_12 : slab false (cut 97 ds0) (share 1 0 deepFar) 97 [12] = true := by decide +kernel
theorem s97_13 : slab false (cut 97 ds0) (share 1 0 deepFar) 97 [13] = true := by decide +kernel
theorem s97_14 : slab false (cut 97 ds0) (share 1 0 deepFar) 97 [14] = true := by decide +kernel
theorem s97_15 : slab false (cut 97 ds0) (share 1 0 deepFar) 97 [15] = true := by decide +kernel
theorem s97_16 : slab false (cut 97 ds0) (share 1 0 deepFar) 97 [16] = true := by decide +kernel
theorem s97_17 : slab false (cut 97 ds0) (share 1 0 deepFar) 97 [17] = true := by decide +kernel
theorem s97_18 : slab false (cut 97 ds0) (share 1 0 deepFar) 97 [18] = true := by decide +kernel
theorem s97_19 : slab false (cut 97 ds0) (share 1 0 deepFar) 97 [19] = true := by decide +kernel
theorem s97_20 : slab false (cut 97 ds0) (share 1 0 deepFar) 97 [20] = true := by decide +kernel
theorem s97_21 : slab false (cut 97 ds0) (share 1 0 deepFar) 97 [21] = true := by decide +kernel
theorem s97_22 : slab false (cut 97 ds0) (share 1 0 deepFar) 97 [22] = true := by decide +kernel
theorem s97_23 : slab false (cut 97 ds0) (share 1 0 deepFar) 97 [23] = true := by decide +kernel
theorem s97_24 : slab false (cut 97 ds0) (share 1 0 deepFar) 97 [24] = true := by decide +kernel
theorem s97_25 : slab false (cut 97 ds0) (share 1 0 deepFar) 97 [25] = true := by decide +kernel
theorem s97_26 : slab false (cut 97 ds0) (share 1 0 deepFar) 97 [26] = true := by decide +kernel
theorem s97_27 : slab false (cut 97 ds0) (share 1 0 deepFar) 97 [27] = true := by decide +kernel
theorem s97_28 : slab false (cut 97 ds0) (share 1 0 deepFar) 97 [28] = true := by decide +kernel
theorem s97_29 : slab false (cut 97 ds0) (share 1 0 deepFar) 97 [29] = true := by decide +kernel
theorem s97_30 : slab false (cut 97 ds0) (share 1 0 deepFar) 97 [30] = true := by decide +kernel
theorem s97_31 : slab false (cut 97 ds0) (share 1 0 deepFar) 97 [31] = true := by decide +kernel
theorem sweep97 : ∀ p < 32, Swept false (cut 97 ds0) deepFar 97 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s97_0)) (.one s97_1)) (.one s97_2)) (.one s97_3)) (.one s97_4)) (.one s97_5)) (.one s97_6)) (.one s97_7)) (.one s97_8)) (.one s97_9)) (.one s97_10)) (.one s97_11)) (.one s97_12)) (.one s97_13)) (.one s97_14)) (.one s97_15)) (.one s97_16)) (.one s97_17)) (.one s97_18)) (.one s97_19)) (.one s97_20)) (.one s97_21)) (.one s97_22)) (.one s97_23)) (.one s97_24)) (.one s97_25)) (.one s97_26)) (.one s97_27)) (.one s97_28)) (.one s97_29)) (.one s97_30)) (.one s97_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 97 ds0) deepFar 97 p) p (Nat.zero_le p) hp
theorem s98_0 : slab false (cut 98 ds0) (share 1 0 deepFar) 98 [0] = true := by decide +kernel
theorem s98_1 : slab false (cut 98 ds0) (share 1 0 deepFar) 98 [1] = true := by decide +kernel
theorem s98_2 : slab false (cut 98 ds0) (share 1 0 deepFar) 98 [2] = true := by decide +kernel
theorem s98_3 : slab false (cut 98 ds0) (share 1 0 deepFar) 98 [3] = true := by decide +kernel
theorem s98_4 : slab false (cut 98 ds0) (share 1 0 deepFar) 98 [4] = true := by decide +kernel
theorem s98_5 : slab false (cut 98 ds0) (share 1 0 deepFar) 98 [5] = true := by decide +kernel
theorem s98_6 : slab false (cut 98 ds0) (share 1 0 deepFar) 98 [6] = true := by decide +kernel
theorem s98_7 : slab false (cut 98 ds0) (share 1 0 deepFar) 98 [7] = true := by decide +kernel
theorem s98_8 : slab false (cut 98 ds0) (share 1 0 deepFar) 98 [8] = true := by decide +kernel
theorem s98_9 : slab false (cut 98 ds0) (share 1 0 deepFar) 98 [9] = true := by decide +kernel
theorem s98_10 : slab false (cut 98 ds0) (share 1 0 deepFar) 98 [10] = true := by decide +kernel
theorem s98_11 : slab false (cut 98 ds0) (share 1 0 deepFar) 98 [11] = true := by decide +kernel
theorem s98_12 : slab false (cut 98 ds0) (share 1 0 deepFar) 98 [12] = true := by decide +kernel
theorem s98_13 : slab false (cut 98 ds0) (share 1 0 deepFar) 98 [13] = true := by decide +kernel
theorem s98_14 : slab false (cut 98 ds0) (share 1 0 deepFar) 98 [14] = true := by decide +kernel
theorem s98_15 : slab false (cut 98 ds0) (share 1 0 deepFar) 98 [15] = true := by decide +kernel
theorem s98_16 : slab false (cut 98 ds0) (share 1 0 deepFar) 98 [16] = true := by decide +kernel
theorem s98_17 : slab false (cut 98 ds0) (share 1 0 deepFar) 98 [17] = true := by decide +kernel
theorem s98_18 : slab false (cut 98 ds0) (share 1 0 deepFar) 98 [18] = true := by decide +kernel
theorem s98_19 : slab false (cut 98 ds0) (share 1 0 deepFar) 98 [19] = true := by decide +kernel
theorem s98_20 : slab false (cut 98 ds0) (share 1 0 deepFar) 98 [20] = true := by decide +kernel
theorem s98_21 : slab false (cut 98 ds0) (share 1 0 deepFar) 98 [21] = true := by decide +kernel
theorem s98_22 : slab false (cut 98 ds0) (share 1 0 deepFar) 98 [22] = true := by decide +kernel
theorem s98_23 : slab false (cut 98 ds0) (share 1 0 deepFar) 98 [23] = true := by decide +kernel
theorem s98_24 : slab false (cut 98 ds0) (share 1 0 deepFar) 98 [24] = true := by decide +kernel
theorem s98_25 : slab false (cut 98 ds0) (share 1 0 deepFar) 98 [25] = true := by decide +kernel
theorem s98_26 : slab false (cut 98 ds0) (share 1 0 deepFar) 98 [26] = true := by decide +kernel
theorem s98_27 : slab false (cut 98 ds0) (share 1 0 deepFar) 98 [27] = true := by decide +kernel
theorem s98_28 : slab false (cut 98 ds0) (share 1 0 deepFar) 98 [28] = true := by decide +kernel
theorem s98_29 : slab false (cut 98 ds0) (share 1 0 deepFar) 98 [29] = true := by decide +kernel
theorem s98_30 : slab false (cut 98 ds0) (share 1 0 deepFar) 98 [30] = true := by decide +kernel
theorem s98_31 : slab false (cut 98 ds0) (share 1 0 deepFar) 98 [31] = true := by decide +kernel
theorem sweep98 : ∀ p < 32, Swept false (cut 98 ds0) deepFar 98 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s98_0)) (.one s98_1)) (.one s98_2)) (.one s98_3)) (.one s98_4)) (.one s98_5)) (.one s98_6)) (.one s98_7)) (.one s98_8)) (.one s98_9)) (.one s98_10)) (.one s98_11)) (.one s98_12)) (.one s98_13)) (.one s98_14)) (.one s98_15)) (.one s98_16)) (.one s98_17)) (.one s98_18)) (.one s98_19)) (.one s98_20)) (.one s98_21)) (.one s98_22)) (.one s98_23)) (.one s98_24)) (.one s98_25)) (.one s98_26)) (.one s98_27)) (.one s98_28)) (.one s98_29)) (.one s98_30)) (.one s98_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 98 ds0) deepFar 98 p) p (Nat.zero_le p) hp
theorem s99_0 : slab false (cut 99 ds0) (share 1 0 deepFar) 99 [0] = true := by decide +kernel
theorem s99_1 : slab false (cut 99 ds0) (share 1 0 deepFar) 99 [1] = true := by decide +kernel
theorem s99_2 : slab false (cut 99 ds0) (share 1 0 deepFar) 99 [2] = true := by decide +kernel
theorem s99_3 : slab false (cut 99 ds0) (share 1 0 deepFar) 99 [3] = true := by decide +kernel
theorem s99_4 : slab false (cut 99 ds0) (share 1 0 deepFar) 99 [4] = true := by decide +kernel
theorem s99_5 : slab false (cut 99 ds0) (share 1 0 deepFar) 99 [5] = true := by decide +kernel
theorem s99_6 : slab false (cut 99 ds0) (share 1 0 deepFar) 99 [6] = true := by decide +kernel
theorem s99_7 : slab false (cut 99 ds0) (share 1 0 deepFar) 99 [7] = true := by decide +kernel
theorem s99_8 : slab false (cut 99 ds0) (share 1 0 deepFar) 99 [8] = true := by decide +kernel
theorem s99_9 : slab false (cut 99 ds0) (share 1 0 deepFar) 99 [9] = true := by decide +kernel
theorem s99_10 : slab false (cut 99 ds0) (share 1 0 deepFar) 99 [10] = true := by decide +kernel
theorem s99_11 : slab false (cut 99 ds0) (share 1 0 deepFar) 99 [11] = true := by decide +kernel
theorem s99_12 : slab false (cut 99 ds0) (share 1 0 deepFar) 99 [12] = true := by decide +kernel
theorem s99_13 : slab false (cut 99 ds0) (share 1 0 deepFar) 99 [13] = true := by decide +kernel
theorem s99_14 : slab false (cut 99 ds0) (share 1 0 deepFar) 99 [14] = true := by decide +kernel
theorem s99_15 : slab false (cut 99 ds0) (share 1 0 deepFar) 99 [15] = true := by decide +kernel
theorem s99_16 : slab false (cut 99 ds0) (share 1 0 deepFar) 99 [16] = true := by decide +kernel
theorem s99_17 : slab false (cut 99 ds0) (share 1 0 deepFar) 99 [17] = true := by decide +kernel
theorem s99_18 : slab false (cut 99 ds0) (share 1 0 deepFar) 99 [18] = true := by decide +kernel
theorem s99_19 : slab false (cut 99 ds0) (share 1 0 deepFar) 99 [19] = true := by decide +kernel
theorem s99_20 : slab false (cut 99 ds0) (share 1 0 deepFar) 99 [20] = true := by decide +kernel
theorem s99_21 : slab false (cut 99 ds0) (share 1 0 deepFar) 99 [21] = true := by decide +kernel
theorem s99_22 : slab false (cut 99 ds0) (share 1 0 deepFar) 99 [22] = true := by decide +kernel
theorem s99_23 : slab false (cut 99 ds0) (share 1 0 deepFar) 99 [23] = true := by decide +kernel
theorem s99_24 : slab false (cut 99 ds0) (share 1 0 deepFar) 99 [24] = true := by decide +kernel
theorem s99_25 : slab false (cut 99 ds0) (share 1 0 deepFar) 99 [25] = true := by decide +kernel
theorem s99_26 : slab false (cut 99 ds0) (share 1 0 deepFar) 99 [26] = true := by decide +kernel
theorem s99_27 : slab false (cut 99 ds0) (share 1 0 deepFar) 99 [27] = true := by decide +kernel
theorem s99_28 : slab false (cut 99 ds0) (share 1 0 deepFar) 99 [28] = true := by decide +kernel
theorem s99_29 : slab false (cut 99 ds0) (share 1 0 deepFar) 99 [29] = true := by decide +kernel
theorem s99_30 : slab false (cut 99 ds0) (share 1 0 deepFar) 99 [30] = true := by decide +kernel
theorem s99_31 : slab false (cut 99 ds0) (share 1 0 deepFar) 99 [31] = true := by decide +kernel
theorem sweep99 : ∀ p < 32, Swept false (cut 99 ds0) deepFar 99 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s99_0)) (.one s99_1)) (.one s99_2)) (.one s99_3)) (.one s99_4)) (.one s99_5)) (.one s99_6)) (.one s99_7)) (.one s99_8)) (.one s99_9)) (.one s99_10)) (.one s99_11)) (.one s99_12)) (.one s99_13)) (.one s99_14)) (.one s99_15)) (.one s99_16)) (.one s99_17)) (.one s99_18)) (.one s99_19)) (.one s99_20)) (.one s99_21)) (.one s99_22)) (.one s99_23)) (.one s99_24)) (.one s99_25)) (.one s99_26)) (.one s99_27)) (.one s99_28)) (.one s99_29)) (.one s99_30)) (.one s99_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 99 ds0) deepFar 99 p) p (Nat.zero_le p) hp

theorem sweeps36 : ∀ e, 97 ≤ e → e < 100 → ∀ p < 32, Swept false (cut e ds0) deepFar e p :=
  rows_add (rows_add (rows_add (rows_none 97) sweep97) sweep98) sweep99

end AsIf.Y0
