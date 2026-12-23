import AsIf.MathCore.Y0Far

/-! The sweep of `y0f` from 8 on: the inputs `M*2^(e-20)` for `64 ≤ e < 67`. -/

namespace AsIf.Y0
open MathCore BesselJ

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem s64_0 : slab false (cut 64 ds0) (share 1 0 deepFar) 64 [0] = true := by decide +kernel
theorem s64_1 : slab false (cut 64 ds0) (share 1 0 deepFar) 64 [1] = true := by decide +kernel
theorem s64_2 : slab false (cut 64 ds0) (share 1 0 deepFar) 64 [2] = true := by decide +kernel
theorem s64_3 : slab false (cut 64 ds0) (share 1 0 deepFar) 64 [3] = true := by decide +kernel
theorem s64_4 : slab false (cut 64 ds0) (share 1 0 deepFar) 64 [4] = true := by decide +kernel
theorem s64_5 : slab false (cut 64 ds0) (share 1 0 deepFar) 64 [5] = true := by decide +kernel
theorem s64_6 : slab false (cut 64 ds0) (share 1 0 deepFar) 64 [6] = true := by decide +kernel
theorem s64_7 : slab false (cut 64 ds0) (share 1 0 deepFar) 64 [7] = true := by decide +kernel
theorem s64_8 : slab false (cut 64 ds0) (share 1 0 deepFar) 64 [8] = true := by decide +kernel
theorem s64_9 : slab false (cut 64 ds0) (share 1 0 deepFar) 64 [9] = true := by decide +kernel
theorem s64_10 : slab false (cut 64 ds0) (share 1 0 deepFar) 64 [10] = true := by decide +kernel
theorem s64_11 : slab false (cut 64 ds0) (share 1 0 deepFar) 64 [11] = true := by decide +kernel
theorem s64_12 : slab false (cut 64 ds0) (share 1 0 deepFar) 64 [12] = true := by decide +kernel
theorem s64_13 : slab false (cut 64 ds0) (share 1 0 deepFar) 64 [13] = true := by decide +kernel
theorem s64_14 : slab false (cut 64 ds0) (share 1 0 deepFar) 64 [14] = true := by decide +kernel
theorem s64_15 : slab false (cut 64 ds0) (share 1 0 deepFar) 64 [15] = true := by decide +kernel
theorem s64_16 : slab false (cut 64 ds0) (share 1 0 deepFar) 64 [16] = true := by decide +kernel
theorem s64_17 : slab false (cut 64 ds0) (share 1 0 deepFar) 64 [17] = true := by decide +kernel
theorem s64_18 : slab false (cut 64 ds0) (share 1 0 deepFar) 64 [18] = true := by decide +kernel
theorem s64_19 : slab false (cut 64 ds0) (share 1 0 deepFar) 64 [19] = true := by decide +kernel
theorem s64_20 : slab false (cut 64 ds0) (share 1 0 deepFar) 64 [20] = true := by decide +kernel
theorem s64_21 : slab false (cut 64 ds0) (share 1 0 deepFar) 64 [21] = true := by decide +kernel
theorem s64_22 : slab false (cut 64 ds0) (share 1 0 deepFar) 64 [22] = true := by decide +kernel
theorem s64_23 : slab false (cut 64 ds0) (share 1 0 deepFar) 64 [23] = true := by decide +kernel
theorem s64_24 : slab false (cut 64 ds0) (share 1 0 deepFar) 64 [24] = true := by decide +kernel
theorem s64_25 : slab false (cut 64 ds0) (share 1 0 deepFar) 64 [25] = true := by decide +kernel
theorem s64_26 : slab false (cut 64 ds0) (share 1 0 deepFar) 64 [26] = true := by decide +kernel
theorem s64_27 : slab false (cut 64 ds0) (share 1 0 deepFar) 64 [27] = true := by decide +kernel
theorem s64_28 : slab false (cut 64 ds0) (share 1 0 deepFar) 64 [28] = true := by decide +kernel
theorem s64_29 : slab false (cut 64 ds0) (share 1 0 deepFar) 64 [29] = true := by decide +kernel
theorem s64_30 : slab false (cut 64 ds0) (share 1 0 deepFar) 64 [30] = true := by decide +kernel
theorem s64_31 : slab false (cut 64 ds0) (share 1 0 deepFar) 64 [31] = true := by decide +kernel
theorem sweep64 : ∀ p < 32, Swept false (cut 64 ds0) deepFar 64 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s64_0)) (.one s64_1)) (.one s64_2)) (.one s64_3)) (.one s64_4)) (.one s64_5)) (.one s64_6)) (.one s64_7)) (.one s64_8)) (.one s64_9)) (.one s64_10)) (.one s64_11)) (.one s64_12)) (.one s64_13)) (.one s64_14)) (.one s64_15)) (.one s64_16)) (.one s64_17)) (.one s64_18)) (.one s64_19)) (.one s64_20)) (.one s64_21)) (.one s64_22)) (.one s64_23)) (.one s64_24)) (.one s64_25)) (.one s64_26)) (.one s64_27)) (.one s64_28)) (.one s64_29)) (.one s64_30)) (.one s64_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 64 ds0) deepFar 64 p) p (Nat.zero_le p) hp
theorem s65_0 : slab false (cut 65 ds0) (share 1 0 deepFar) 65 [0] = true := by decide +kernel
theorem s65_1 : slab false (cut 65 ds0) (share 1 0 deepFar) 65 [1] = true := by decide +kernel
theorem s65_2 : slab false (cut 65 ds0) (share 1 0 deepFar) 65 [2] = true := by decide +kernel
theorem s65_3 : slab false (cut 65 ds0) (share 1 0 deepFar) 65 [3] = true := by decide +kernel
theorem s65_4 : slab false (cut 65 ds0) (share 1 0 deepFar) 65 [4] = true := by decide +kernel
theorem s65_5 : slab false (cut 65 ds0) (share 1 0 deepFar) 65 [5] = true := by decide +kernel
theorem s65_6 : slab false (cut 65 ds0) (share 1 0 deepFar) 65 [6] = true := by decide +kernel
theorem s65_7 : slab false (cut 65 ds0) (share 1 0 deepFar) 65 [7] = true := by decide +kernel
theorem s65_8 : slab false (cut 65 ds0) (share 1 0 deepFar) 65 [8] = true := by decide +kernel
theorem s65_9 : slab false (cut 65 ds0) (share 1 0 deepFar) 65 [9] = true := by decide +kernel
theorem s65_10 : slab false (cut 65 ds0) (share 1 0 deepFar) 65 [10] = true := by decide +kernel
theorem s65_11 : slab false (cut 65 ds0) (share 1 0 deepFar) 65 [11] = true := by decide +kernel
theorem s65_12 : slab false (cut 65 ds0) (share 1 0 deepFar) 65 [12] = true := by decide +kernel
theorem s65_13 : slab false (cut 65 ds0) (share 1 0 deepFar) 65 [13] = true := by decide +kernel
theorem s65_14 : slab false (cut 65 ds0) (share 1 0 deepFar) 65 [14] = true := by decide +kernel
theorem s65_15 : slab false (cut 65 ds0) (share 1 0 deepFar) 65 [15] = true := by decide +kernel
theorem s65_16 : slab false (cut 65 ds0) (share 1 0 deepFar) 65 [16] = true := by decide +kernel
theorem s65_17 : slab false (cut 65 ds0) (share 1 0 deepFar) 65 [17] = true := by decide +kernel
theorem s65_18 : slab false (cut 65 ds0) (share 1 0 deepFar) 65 [18] = true := by decide +kernel
theorem s65_19 : slab false (cut 65 ds0) (share 1 0 deepFar) 65 [19] = true := by decide +kernel
theorem s65_20 : slab false (cut 65 ds0) (share 1 0 deepFar) 65 [20] = true := by decide +kernel
theorem s65_21 : slab false (cut 65 ds0) (share 1 0 deepFar) 65 [21] = true := by decide +kernel
theorem s65_22 : slab false (cut 65 ds0) (share 1 0 deepFar) 65 [22] = true := by decide +kernel
theorem s65_23 : slab false (cut 65 ds0) (share 1 0 deepFar) 65 [23] = true := by decide +kernel
theorem s65_24 : slab false (cut 65 ds0) (share 1 0 deepFar) 65 [24] = true := by decide +kernel
theorem s65_25 : slab false (cut 65 ds0) (share 1 0 deepFar) 65 [25] = true := by decide +kernel
theorem s65_26 : slab false (cut 65 ds0) (share 1 0 deepFar) 65 [26] = true := by decide +kernel
theorem s65_27 : slab false (cut 65 ds0) (share 1 0 deepFar) 65 [27] = true := by decide +kernel
theorem s65_28 : slab false (cut 65 ds0) (share 1 0 deepFar) 65 [28] = true := by decide +kernel
theorem s65_29 : slab false (cut 65 ds0) (share 1 0 deepFar) 65 [29] = true := by decide +kernel
theorem s65_30 : slab false (cut 65 ds0) (share 1 0 deepFar) 65 [30] = true := by decide +kernel
theorem s65_31 : slab false (cut 65 ds0) (share 1 0 deepFar) 65 [31] = true := by decide +kernel
theorem sweep65 : ∀ p < 32, Swept false (cut 65 ds0) deepFar 65 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s65_0)) (.one s65_1)) (.one s65_2)) (.one s65_3)) (.one s65_4)) (.one s65_5)) (.one s65_6)) (.one s65_7)) (.one s65_8)) (.one s65_9)) (.one s65_10)) (.one s65_11)) (.one s65_12)) (.one s65_13)) (.one s65_14)) (.one s65_15)) (.one s65_16)) (.one s65_17)) (.one s65_18)) (.one s65_19)) (.one s65_20)) (.one s65_21)) (.one s65_22)) (.one s65_23)) (.one s65_24)) (.one s65_25)) (.one s65_26)) (.one s65_27)) (.one s65_28)) (.one s65_29)) (.one s65_30)) (.one s65_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 65 ds0) deepFar 65 p) p (Nat.zero_le p) hp
theorem s66_0 : slab false (cut 66 ds0) (share 1 0 deepFar) 66 [0] = true := by decide +kernel
theorem s66_1 : slab false (cut 66 ds0) (share 1 0 deepFar) 66 [1] = true := by decide +kernel
theorem s66_2 : slab false (cut 66 ds0) (share 1 0 deepFar) 66 [2] = true := by decide +kernel
theorem s66_3 : slab false (cut 66 ds0) (share 1 0 deepFar) 66 [3] = true := by decide +kernel
theorem s66_4 : slab false (cut 66 ds0) (share 1 0 deepFar) 66 [4] = true := by decide +kernel
theorem s66_5 : slab false (cut 66 ds0) (share 1 0 deepFar) 66 [5] = true := by decide +kernel
theorem s66_6 : slab false (cut 66 ds0) (share 1 0 deepFar) 66 [6] = true := by decide +kernel
theorem s66_7 : slab false (cut 66 ds0) (share 1 0 deepFar) 66 [7] = true := by decide +kernel
theorem s66_8 : slab false (cut 66 ds0) (share 1 0 deepFar) 66 [8] = true := by decide +kernel
theorem s66_9 : slab false (cut 66 ds0) (share 1 0 deepFar) 66 [9] = true := by decide +kernel
theorem s66_10 : slab false (cut 66 ds0) (share 1 0 deepFar) 66 [10] = true := by decide +kernel
theorem s66_11 : slab false (cut 66 ds0) (share 1 0 deepFar) 66 [11] = true := by decide +kernel
theorem s66_12 : slab false (cut 66 ds0) (share 1 0 deepFar) 66 [12] = true := by decide +kernel
theorem s66_13 : slab false (cut 66 ds0) (share 1 0 deepFar) 66 [13] = true := by decide +kernel
theorem s66_14 : slab false (cut 66 ds0) (share 1 0 deepFar) 66 [14] = true := by decide +kernel
theorem s66_15 : slab false (cut 66 ds0) (share 1 0 deepFar) 66 [15] = true := by decide +kernel
theorem s66_16 : slab false (cut 66 ds0) (share 1 0 deepFar) 66 [16] = true := by decide +kernel
theorem s66_17 : slab false (cut 66 ds0) (share 1 0 deepFar) 66 [17] = true := by decide +kernel
theorem s66_18 : slab false (cut 66 ds0) (share 1 0 deepFar) 66 [18] = true := by decide +kernel
theorem s66_19 : slab false (cut 66 ds0) (share 1 0 deepFar) 66 [19] = true := by decide +kernel
theorem s66_20 : slab false (cut 66 ds0) (share 1 0 deepFar) 66 [20] = true := by decide +kernel
theorem s66_21 : slab false (cut 66 ds0) (share 1 0 deepFar) 66 [21] = true := by decide +kernel
theorem s66_22 : slab false (cut 66 ds0) (share 1 0 deepFar) 66 [22] = true := by decide +kernel
theorem s66_23 : slab false (cut 66 ds0) (share 1 0 deepFar) 66 [23] = true := by decide +kernel
theorem s66_24 : slab false (cut 66 ds0) (share 1 0 deepFar) 66 [24] = true := by decide +kernel
theorem s66_25 : slab false (cut 66 ds0) (share 1 0 deepFar) 66 [25] = true := by decide +kernel
theorem s66_26 : slab false (cut 66 ds0) (share 1 0 deepFar) 66 [26] = true := by decide +kernel
theorem s66_27 : slab false (cut 66 ds0) (share 1 0 deepFar) 66 [27] = true := by decide +kernel
theorem s66_28 : slab false (cut 66 ds0) (share 1 0 deepFar) 66 [28] = true := by decide +kernel
theorem s66_29 : slab false (cut 66 ds0) (share 1 0 deepFar) 66 [29] = true := by decide +kernel
theorem s66_30 : slab false (cut 66 ds0) (share 1 0 deepFar) 66 [30] = true := by decide +kernel
theorem s66_31 : slab false (cut 66 ds0) (share 1 0 deepFar) 66 [31] = true := by decide +kernel
theorem sweep66 : ∀ p < 32, Swept false (cut 66 ds0) deepFar 66 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s66_0)) (.one s66_1)) (.one s66_2)) (.one s66_3)) (.one s66_4)) (.one s66_5)) (.one s66_6)) (.one s66_7)) (.one s66_8)) (.one s66_9)) (.one s66_10)) (.one s66_11)) (.one s66_12)) (.one s66_13)) (.one s66_14)) (.one s66_15)) (.one s66_16)) (.one s66_17)) (.one s66_18)) (.one s66_19)) (.one s66_20)) (.one s66_21)) (.one s66_22)) (.one s66_23)) (.one s66_24)) (.one s66_25)) (.one s66_26)) (.one s66_27)) (.one s66_28)) (.one s66_29)) (.one s66_30)) (.one s66_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 66 ds0) deepFar 66 p) p (Nat.zero_le p) hp

theorem sweeps25 : ∀ e, 64 ≤ e → e < 67 → ∀ p < 32, Swept false (cut e ds0) deepFar e p :=
  rows_add (rows_add (rows_add (rows_none 64) sweep64) sweep65) sweep66

end AsIf.Y0
