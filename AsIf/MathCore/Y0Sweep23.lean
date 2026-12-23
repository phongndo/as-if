import AsIf.MathCore.Y0Far

/-! The sweep of `y0f` from 8 on: the inputs `M*2^(e-20)` for `58 ≤ e < 61`. -/

namespace AsIf.Y0
open MathCore BesselJ

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem s58_0 : slab false (cut 58 ds0) (share 1 0 deepFar) 58 [0] = true := by decide +kernel
theorem s58_1 : slab false (cut 58 ds0) (share 1 0 deepFar) 58 [1] = true := by decide +kernel
theorem s58_2 : slab false (cut 58 ds0) (share 1 0 deepFar) 58 [2] = true := by decide +kernel
theorem s58_3 : slab false (cut 58 ds0) (share 1 0 deepFar) 58 [3] = true := by decide +kernel
theorem s58_4 : slab false (cut 58 ds0) (share 1 0 deepFar) 58 [4] = true := by decide +kernel
theorem s58_5 : slab false (cut 58 ds0) (share 1 0 deepFar) 58 [5] = true := by decide +kernel
theorem s58_6 : slab false (cut 58 ds0) (share 1 0 deepFar) 58 [6] = true := by decide +kernel
theorem s58_7 : slab false (cut 58 ds0) (share 1 0 deepFar) 58 [7] = true := by decide +kernel
theorem s58_8 : slab false (cut 58 ds0) (share 1 0 deepFar) 58 [8] = true := by decide +kernel
theorem s58_9 : slab false (cut 58 ds0) (share 1 0 deepFar) 58 [9] = true := by decide +kernel
theorem s58_10 : slab false (cut 58 ds0) (share 1 0 deepFar) 58 [10] = true := by decide +kernel
theorem s58_11 : slab false (cut 58 ds0) (share 1 0 deepFar) 58 [11] = true := by decide +kernel
theorem s58_12 : slab false (cut 58 ds0) (share 1 0 deepFar) 58 [12] = true := by decide +kernel
theorem s58_13 : slab false (cut 58 ds0) (share 1 0 deepFar) 58 [13] = true := by decide +kernel
theorem s58_14 : slab false (cut 58 ds0) (share 1 0 deepFar) 58 [14] = true := by decide +kernel
theorem s58_15 : slab false (cut 58 ds0) (share 1 0 deepFar) 58 [15] = true := by decide +kernel
theorem s58_16 : slab false (cut 58 ds0) (share 1 0 deepFar) 58 [16] = true := by decide +kernel
theorem s58_17 : slab false (cut 58 ds0) (share 1 0 deepFar) 58 [17] = true := by decide +kernel
theorem s58_18 : slab false (cut 58 ds0) (share 1 0 deepFar) 58 [18] = true := by decide +kernel
theorem s58_19 : slab false (cut 58 ds0) (share 1 0 deepFar) 58 [19] = true := by decide +kernel
theorem s58_20 : slab false (cut 58 ds0) (share 1 0 deepFar) 58 [20] = true := by decide +kernel
theorem s58_21 : slab false (cut 58 ds0) (share 1 0 deepFar) 58 [21] = true := by decide +kernel
theorem s58_22 : slab false (cut 58 ds0) (share 1 0 deepFar) 58 [22] = true := by decide +kernel
theorem s58_23 : slab false (cut 58 ds0) (share 1 0 deepFar) 58 [23] = true := by decide +kernel
theorem s58_24 : slab false (cut 58 ds0) (share 1 0 deepFar) 58 [24] = true := by decide +kernel
theorem s58_25 : slab false (cut 58 ds0) (share 1 0 deepFar) 58 [25] = true := by decide +kernel
theorem s58_26 : slab false (cut 58 ds0) (share 1 0 deepFar) 58 [26] = true := by decide +kernel
theorem s58_27 : slab false (cut 58 ds0) (share 1 0 deepFar) 58 [27] = true := by decide +kernel
theorem s58_28 : slab false (cut 58 ds0) (share 1 0 deepFar) 58 [28] = true := by decide +kernel
theorem s58_29 : slab false (cut 58 ds0) (share 1 0 deepFar) 58 [29] = true := by decide +kernel
theorem s58_30 : slab false (cut 58 ds0) (share 1 0 deepFar) 58 [30] = true := by decide +kernel
theorem s58_31 : slab false (cut 58 ds0) (share 1 0 deepFar) 58 [31] = true := by decide +kernel
theorem sweep58 : ∀ p < 32, Swept false (cut 58 ds0) deepFar 58 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s58_0)) (.one s58_1)) (.one s58_2)) (.one s58_3)) (.one s58_4)) (.one s58_5)) (.one s58_6)) (.one s58_7)) (.one s58_8)) (.one s58_9)) (.one s58_10)) (.one s58_11)) (.one s58_12)) (.one s58_13)) (.one s58_14)) (.one s58_15)) (.one s58_16)) (.one s58_17)) (.one s58_18)) (.one s58_19)) (.one s58_20)) (.one s58_21)) (.one s58_22)) (.one s58_23)) (.one s58_24)) (.one s58_25)) (.one s58_26)) (.one s58_27)) (.one s58_28)) (.one s58_29)) (.one s58_30)) (.one s58_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 58 ds0) deepFar 58 p) p (Nat.zero_le p) hp
theorem s59_0 : slab false (cut 59 ds0) (share 1 0 deepFar) 59 [0] = true := by decide +kernel
theorem s59_1 : slab false (cut 59 ds0) (share 1 0 deepFar) 59 [1] = true := by decide +kernel
theorem s59_2 : slab false (cut 59 ds0) (share 1 0 deepFar) 59 [2] = true := by decide +kernel
theorem s59_3 : slab false (cut 59 ds0) (share 1 0 deepFar) 59 [3] = true := by decide +kernel
theorem s59_4 : slab false (cut 59 ds0) (share 1 0 deepFar) 59 [4] = true := by decide +kernel
theorem s59_5 : slab false (cut 59 ds0) (share 1 0 deepFar) 59 [5] = true := by decide +kernel
theorem s59_6 : slab false (cut 59 ds0) (share 1 0 deepFar) 59 [6] = true := by decide +kernel
theorem s59_7 : slab false (cut 59 ds0) (share 1 0 deepFar) 59 [7] = true := by decide +kernel
theorem s59_8 : slab false (cut 59 ds0) (share 1 0 deepFar) 59 [8] = true := by decide +kernel
theorem s59_9 : slab false (cut 59 ds0) (share 1 0 deepFar) 59 [9] = true := by decide +kernel
theorem s59_10 : slab false (cut 59 ds0) (share 1 0 deepFar) 59 [10] = true := by decide +kernel
theorem s59_11 : slab false (cut 59 ds0) (share 1 0 deepFar) 59 [11] = true := by decide +kernel
theorem s59_12 : slab false (cut 59 ds0) (share 1 0 deepFar) 59 [12] = true := by decide +kernel
theorem s59_13 : slab false (cut 59 ds0) (share 1 0 deepFar) 59 [13] = true := by decide +kernel
theorem s59_14 : slab false (cut 59 ds0) (share 1 0 deepFar) 59 [14] = true := by decide +kernel
theorem s59_15 : slab false (cut 59 ds0) (share 1 0 deepFar) 59 [15] = true := by decide +kernel
theorem s59_16 : slab false (cut 59 ds0) (share 1 0 deepFar) 59 [16] = true := by decide +kernel
theorem s59_17 : slab false (cut 59 ds0) (share 1 0 deepFar) 59 [17] = true := by decide +kernel
theorem s59_18 : slab false (cut 59 ds0) (share 1 0 deepFar) 59 [18] = true := by decide +kernel
theorem s59_19 : slab false (cut 59 ds0) (share 1 0 deepFar) 59 [19] = true := by decide +kernel
theorem s59_20 : slab false (cut 59 ds0) (share 1 0 deepFar) 59 [20] = true := by decide +kernel
theorem s59_21 : slab false (cut 59 ds0) (share 1 0 deepFar) 59 [21] = true := by decide +kernel
theorem s59_22 : slab false (cut 59 ds0) (share 1 0 deepFar) 59 [22] = true := by decide +kernel
theorem s59_23 : slab false (cut 59 ds0) (share 1 0 deepFar) 59 [23] = true := by decide +kernel
theorem s59_24 : slab false (cut 59 ds0) (share 1 0 deepFar) 59 [24] = true := by decide +kernel
theorem s59_25 : slab false (cut 59 ds0) (share 1 0 deepFar) 59 [25] = true := by decide +kernel
theorem s59_26 : slab false (cut 59 ds0) (share 1 0 deepFar) 59 [26] = true := by decide +kernel
theorem s59_27 : slab false (cut 59 ds0) (share 1 0 deepFar) 59 [27] = true := by decide +kernel
theorem s59_28 : slab false (cut 59 ds0) (share 1 0 deepFar) 59 [28] = true := by decide +kernel
theorem s59_29 : slab false (cut 59 ds0) (share 1 0 deepFar) 59 [29] = true := by decide +kernel
theorem s59_30 : slab false (cut 59 ds0) (share 1 0 deepFar) 59 [30] = true := by decide +kernel
theorem s59_31 : slab false (cut 59 ds0) (share 1 0 deepFar) 59 [31] = true := by decide +kernel
theorem sweep59 : ∀ p < 32, Swept false (cut 59 ds0) deepFar 59 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s59_0)) (.one s59_1)) (.one s59_2)) (.one s59_3)) (.one s59_4)) (.one s59_5)) (.one s59_6)) (.one s59_7)) (.one s59_8)) (.one s59_9)) (.one s59_10)) (.one s59_11)) (.one s59_12)) (.one s59_13)) (.one s59_14)) (.one s59_15)) (.one s59_16)) (.one s59_17)) (.one s59_18)) (.one s59_19)) (.one s59_20)) (.one s59_21)) (.one s59_22)) (.one s59_23)) (.one s59_24)) (.one s59_25)) (.one s59_26)) (.one s59_27)) (.one s59_28)) (.one s59_29)) (.one s59_30)) (.one s59_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 59 ds0) deepFar 59 p) p (Nat.zero_le p) hp
theorem s60_0 : slab false (cut 60 ds0) (share 1 0 deepFar) 60 [0] = true := by decide +kernel
theorem s60_1 : slab false (cut 60 ds0) (share 1 0 deepFar) 60 [1] = true := by decide +kernel
theorem s60_2 : slab false (cut 60 ds0) (share 1 0 deepFar) 60 [2] = true := by decide +kernel
theorem s60_3 : slab false (cut 60 ds0) (share 1 0 deepFar) 60 [3] = true := by decide +kernel
theorem s60_4 : slab false (cut 60 ds0) (share 1 0 deepFar) 60 [4] = true := by decide +kernel
theorem s60_5 : slab false (cut 60 ds0) (share 1 0 deepFar) 60 [5] = true := by decide +kernel
theorem s60_6 : slab false (cut 60 ds0) (share 1 0 deepFar) 60 [6] = true := by decide +kernel
theorem s60_7 : slab false (cut 60 ds0) (share 1 0 deepFar) 60 [7] = true := by decide +kernel
theorem s60_8 : slab false (cut 60 ds0) (share 1 0 deepFar) 60 [8] = true := by decide +kernel
theorem s60_9 : slab false (cut 60 ds0) (share 1 0 deepFar) 60 [9] = true := by decide +kernel
theorem s60_10 : slab false (cut 60 ds0) (share 1 0 deepFar) 60 [10] = true := by decide +kernel
theorem s60_11 : slab false (cut 60 ds0) (share 1 0 deepFar) 60 [11] = true := by decide +kernel
theorem s60_12 : slab false (cut 60 ds0) (share 1 0 deepFar) 60 [12] = true := by decide +kernel
theorem s60_13 : slab false (cut 60 ds0) (share 1 0 deepFar) 60 [13] = true := by decide +kernel
theorem s60_14 : slab false (cut 60 ds0) (share 1 0 deepFar) 60 [14] = true := by decide +kernel
theorem s60_15 : slab false (cut 60 ds0) (share 1 0 deepFar) 60 [15] = true := by decide +kernel
theorem s60_16 : slab false (cut 60 ds0) (share 1 0 deepFar) 60 [16] = true := by decide +kernel
theorem s60_17 : slab false (cut 60 ds0) (share 1 0 deepFar) 60 [17] = true := by decide +kernel
theorem s60_18 : slab false (cut 60 ds0) (share 1 0 deepFar) 60 [18] = true := by decide +kernel
theorem s60_19 : slab false (cut 60 ds0) (share 1 0 deepFar) 60 [19] = true := by decide +kernel
theorem s60_20 : slab false (cut 60 ds0) (share 1 0 deepFar) 60 [20] = true := by decide +kernel
theorem s60_21 : slab false (cut 60 ds0) (share 1 0 deepFar) 60 [21] = true := by decide +kernel
theorem s60_22 : slab false (cut 60 ds0) (share 1 0 deepFar) 60 [22] = true := by decide +kernel
theorem s60_23 : slab false (cut 60 ds0) (share 1 0 deepFar) 60 [23] = true := by decide +kernel
theorem s60_24 : slab false (cut 60 ds0) (share 1 0 deepFar) 60 [24] = true := by decide +kernel
theorem s60_25 : slab false (cut 60 ds0) (share 1 0 deepFar) 60 [25] = true := by decide +kernel
theorem s60_26 : slab false (cut 60 ds0) (share 1 0 deepFar) 60 [26] = true := by decide +kernel
theorem s60_27 : slab false (cut 60 ds0) (share 1 0 deepFar) 60 [27] = true := by decide +kernel
theorem s60_28 : slab false (cut 60 ds0) (share 1 0 deepFar) 60 [28] = true := by decide +kernel
theorem s60_29 : slab false (cut 60 ds0) (share 1 0 deepFar) 60 [29] = true := by decide +kernel
theorem s60_30 : slab false (cut 60 ds0) (share 1 0 deepFar) 60 [30] = true := by decide +kernel
theorem s60_31 : slab false (cut 60 ds0) (share 1 0 deepFar) 60 [31] = true := by decide +kernel
theorem sweep60 : ∀ p < 32, Swept false (cut 60 ds0) deepFar 60 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s60_0)) (.one s60_1)) (.one s60_2)) (.one s60_3)) (.one s60_4)) (.one s60_5)) (.one s60_6)) (.one s60_7)) (.one s60_8)) (.one s60_9)) (.one s60_10)) (.one s60_11)) (.one s60_12)) (.one s60_13)) (.one s60_14)) (.one s60_15)) (.one s60_16)) (.one s60_17)) (.one s60_18)) (.one s60_19)) (.one s60_20)) (.one s60_21)) (.one s60_22)) (.one s60_23)) (.one s60_24)) (.one s60_25)) (.one s60_26)) (.one s60_27)) (.one s60_28)) (.one s60_29)) (.one s60_30)) (.one s60_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 60 ds0) deepFar 60 p) p (Nat.zero_le p) hp

theorem sweeps23 : ∀ e, 58 ≤ e → e < 61 → ∀ p < 32, Swept false (cut e ds0) deepFar e p :=
  rows_add (rows_add (rows_add (rows_none 58) sweep58) sweep59) sweep60

end AsIf.Y0
