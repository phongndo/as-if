import AsIf.MathCore.Y0Far

/-! The sweep of `y0f` from 8 on: the inputs `M*2^(e-20)` for `16 ≤ e < 19`. -/

namespace AsIf.Y0
open MathCore BesselJ

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem s16_0 : slab false (cut 16 ds0) (share 1 0 deepFar) 16 [0] = true := by decide +kernel
theorem s16_1 : slab false (cut 16 ds0) (share 1 0 deepFar) 16 [1] = true := by decide +kernel
theorem s16_2 : slab false (cut 16 ds0) (share 1 0 deepFar) 16 [2] = true := by decide +kernel
theorem s16_3 : slab false (cut 16 ds0) (share 1 0 deepFar) 16 [3] = true := by decide +kernel
theorem s16_4 : slab false (cut 16 ds0) (share 1 0 deepFar) 16 [4] = true := by decide +kernel
theorem s16_5 : slab false (cut 16 ds0) (share 1 0 deepFar) 16 [5] = true := by decide +kernel
theorem s16_6 : slab false (cut 16 ds0) (share 1 0 deepFar) 16 [6] = true := by decide +kernel
theorem s16_7 : slab false (cut 16 ds0) (share 1 0 deepFar) 16 [7] = true := by decide +kernel
theorem s16_8 : slab false (cut 16 ds0) (share 1 0 deepFar) 16 [8] = true := by decide +kernel
theorem s16_9 : slab false (cut 16 ds0) (share 1 0 deepFar) 16 [9] = true := by decide +kernel
theorem s16_10 : slab false (cut 16 ds0) (share 1 0 deepFar) 16 [10] = true := by decide +kernel
theorem s16_11 : slab false (cut 16 ds0) (share 1 0 deepFar) 16 [11] = true := by decide +kernel
theorem s16_12 : slab false (cut 16 ds0) (share 1 0 deepFar) 16 [12] = true := by decide +kernel
theorem s16_13 : slab false (cut 16 ds0) (share 1 0 deepFar) 16 [13] = true := by decide +kernel
theorem s16_14 : slab false (cut 16 ds0) (share 1 0 deepFar) 16 [14] = true := by decide +kernel
theorem s16_15 : slab false (cut 16 ds0) (share 1 0 deepFar) 16 [15] = true := by decide +kernel
theorem s16_16 : slab false (cut 16 ds0) (share 1 0 deepFar) 16 [16] = true := by decide +kernel
theorem s16_17 : slab false (cut 16 ds0) (share 1 0 deepFar) 16 [17] = true := by decide +kernel
theorem s16_18 : slab false (cut 16 ds0) (share 1 0 deepFar) 16 [18] = true := by decide +kernel
theorem s16_19 : slab false (cut 16 ds0) (share 1 0 deepFar) 16 [19] = true := by decide +kernel
theorem s16_20 : slab false (cut 16 ds0) (share 1 0 deepFar) 16 [20] = true := by decide +kernel
theorem s16_21 : slab false (cut 16 ds0) (share 1 0 deepFar) 16 [21] = true := by decide +kernel
theorem s16_22 : slab false (cut 16 ds0) (share 1 0 deepFar) 16 [22] = true := by decide +kernel
theorem s16_23 : slab false (cut 16 ds0) (share 1 0 deepFar) 16 [23] = true := by decide +kernel
theorem s16_24 : slab false (cut 16 ds0) (share 1 0 deepFar) 16 [24] = true := by decide +kernel
theorem s16_25 : slab false (cut 16 ds0) (share 1 0 deepFar) 16 [25] = true := by decide +kernel
theorem s16_26 : slab false (cut 16 ds0) (share 1 0 deepFar) 16 [26] = true := by decide +kernel
theorem s16_27 : slab false (cut 16 ds0) (share 1 0 deepFar) 16 [27] = true := by decide +kernel
theorem s16_28 : slab false (cut 16 ds0) (share 1 0 deepFar) 16 [28] = true := by decide +kernel
theorem s16_29 : slab false (cut 16 ds0) (share 1 0 deepFar) 16 [29] = true := by decide +kernel
theorem s16_30 : slab false (cut 16 ds0) (share 1 0 deepFar) 16 [30] = true := by decide +kernel
theorem s16_31 : slab false (cut 16 ds0) (share 1 0 deepFar) 16 [31] = true := by decide +kernel
theorem sweep16 : ∀ p < 32, Swept false (cut 16 ds0) deepFar 16 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s16_0)) (.one s16_1)) (.one s16_2)) (.one s16_3)) (.one s16_4)) (.one s16_5)) (.one s16_6)) (.one s16_7)) (.one s16_8)) (.one s16_9)) (.one s16_10)) (.one s16_11)) (.one s16_12)) (.one s16_13)) (.one s16_14)) (.one s16_15)) (.one s16_16)) (.one s16_17)) (.one s16_18)) (.one s16_19)) (.one s16_20)) (.one s16_21)) (.one s16_22)) (.one s16_23)) (.one s16_24)) (.one s16_25)) (.one s16_26)) (.one s16_27)) (.one s16_28)) (.one s16_29)) (.one s16_30)) (.one s16_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 16 ds0) deepFar 16 p) p (Nat.zero_le p) hp
theorem s17_0 : slab false (cut 17 ds0) (share 1 0 deepFar) 17 [0] = true := by decide +kernel
theorem s17_1 : slab false (cut 17 ds0) (share 1 0 deepFar) 17 [1] = true := by decide +kernel
theorem s17_2 : slab false (cut 17 ds0) (share 1 0 deepFar) 17 [2] = true := by decide +kernel
theorem s17_3 : slab false (cut 17 ds0) (share 1 0 deepFar) 17 [3] = true := by decide +kernel
theorem s17_4 : slab false (cut 17 ds0) (share 1 0 deepFar) 17 [4] = true := by decide +kernel
theorem s17_5 : slab false (cut 17 ds0) (share 1 0 deepFar) 17 [5] = true := by decide +kernel
theorem s17_6 : slab false (cut 17 ds0) (share 1 0 deepFar) 17 [6] = true := by decide +kernel
theorem s17_7 : slab false (cut 17 ds0) (share 1 0 deepFar) 17 [7] = true := by decide +kernel
theorem s17_8 : slab false (cut 17 ds0) (share 1 0 deepFar) 17 [8] = true := by decide +kernel
theorem s17_9 : slab false (cut 17 ds0) (share 1 0 deepFar) 17 [9] = true := by decide +kernel
theorem s17_10 : slab false (cut 17 ds0) (share 1 0 deepFar) 17 [10] = true := by decide +kernel
theorem s17_11 : slab false (cut 17 ds0) (share 1 0 deepFar) 17 [11] = true := by decide +kernel
theorem s17_12 : slab false (cut 17 ds0) (share 1 0 deepFar) 17 [12] = true := by decide +kernel
theorem s17_13 : slab false (cut 17 ds0) (share 1 0 deepFar) 17 [13] = true := by decide +kernel
theorem s17_14 : slab false (cut 17 ds0) (share 1 0 deepFar) 17 [14] = true := by decide +kernel
theorem s17_15 : slab false (cut 17 ds0) (share 1 0 deepFar) 17 [15] = true := by decide +kernel
theorem s17_16 : slab false (cut 17 ds0) (share 1 0 deepFar) 17 [16] = true := by decide +kernel
theorem s17_17 : slab false (cut 17 ds0) (share 1 0 deepFar) 17 [17] = true := by decide +kernel
theorem s17_18 : slab false (cut 17 ds0) (share 1 0 deepFar) 17 [18] = true := by decide +kernel
theorem s17_19 : slab false (cut 17 ds0) (share 1 0 deepFar) 17 [19] = true := by decide +kernel
theorem s17_20 : slab false (cut 17 ds0) (share 1 0 deepFar) 17 [20] = true := by decide +kernel
theorem s17_21 : slab false (cut 17 ds0) (share 1 0 deepFar) 17 [21] = true := by decide +kernel
theorem s17_22 : slab false (cut 17 ds0) (share 1 0 deepFar) 17 [22] = true := by decide +kernel
theorem s17_23 : slab false (cut 17 ds0) (share 1 0 deepFar) 17 [23] = true := by decide +kernel
theorem s17_24 : slab false (cut 17 ds0) (share 1 0 deepFar) 17 [24] = true := by decide +kernel
theorem s17_25 : slab false (cut 17 ds0) (share 1 0 deepFar) 17 [25] = true := by decide +kernel
theorem s17_26 : slab false (cut 17 ds0) (share 1 0 deepFar) 17 [26] = true := by decide +kernel
theorem s17_27 : slab false (cut 17 ds0) (share 1 0 deepFar) 17 [27] = true := by decide +kernel
theorem s17_28 : slab false (cut 17 ds0) (share 1 0 deepFar) 17 [28] = true := by decide +kernel
theorem s17_29 : slab false (cut 17 ds0) (share 1 0 deepFar) 17 [29] = true := by decide +kernel
theorem s17_30 : slab false (cut 17 ds0) (share 1 0 deepFar) 17 [30] = true := by decide +kernel
theorem s17_31 : slab false (cut 17 ds0) (share 1 0 deepFar) 17 [31] = true := by decide +kernel
theorem sweep17 : ∀ p < 32, Swept false (cut 17 ds0) deepFar 17 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s17_0)) (.one s17_1)) (.one s17_2)) (.one s17_3)) (.one s17_4)) (.one s17_5)) (.one s17_6)) (.one s17_7)) (.one s17_8)) (.one s17_9)) (.one s17_10)) (.one s17_11)) (.one s17_12)) (.one s17_13)) (.one s17_14)) (.one s17_15)) (.one s17_16)) (.one s17_17)) (.one s17_18)) (.one s17_19)) (.one s17_20)) (.one s17_21)) (.one s17_22)) (.one s17_23)) (.one s17_24)) (.one s17_25)) (.one s17_26)) (.one s17_27)) (.one s17_28)) (.one s17_29)) (.one s17_30)) (.one s17_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 17 ds0) deepFar 17 p) p (Nat.zero_le p) hp
theorem s18_0 : slab false (cut 18 ds0) (share 1 0 deepFar) 18 [0] = true := by decide +kernel
theorem s18_1 : slab false (cut 18 ds0) (share 1 0 deepFar) 18 [1] = true := by decide +kernel
theorem s18_2 : slab false (cut 18 ds0) (share 1 0 deepFar) 18 [2] = true := by decide +kernel
theorem s18_3 : slab false (cut 18 ds0) (share 1 0 deepFar) 18 [3] = true := by decide +kernel
theorem s18_4 : slab false (cut 18 ds0) (share 1 0 deepFar) 18 [4] = true := by decide +kernel
theorem s18_5 : slab false (cut 18 ds0) (share 1 0 deepFar) 18 [5] = true := by decide +kernel
theorem s18_6 : slab false (cut 18 ds0) (share 1 0 deepFar) 18 [6] = true := by decide +kernel
theorem s18_7 : slab false (cut 18 ds0) (share 1 0 deepFar) 18 [7] = true := by decide +kernel
theorem s18_8 : slab false (cut 18 ds0) (share 1 0 deepFar) 18 [8] = true := by decide +kernel
theorem s18_9 : slab false (cut 18 ds0) (share 1 0 deepFar) 18 [9] = true := by decide +kernel
theorem s18_10 : slab false (cut 18 ds0) (share 1 0 deepFar) 18 [10] = true := by decide +kernel
theorem s18_11 : slab false (cut 18 ds0) (share 1 0 deepFar) 18 [11] = true := by decide +kernel
theorem s18_12 : slab false (cut 18 ds0) (share 1 0 deepFar) 18 [12] = true := by decide +kernel
theorem s18_13 : slab false (cut 18 ds0) (share 1 0 deepFar) 18 [13] = true := by decide +kernel
theorem s18_14 : slab false (cut 18 ds0) (share 1 0 deepFar) 18 [14] = true := by decide +kernel
theorem s18_15 : slab false (cut 18 ds0) (share 1 0 deepFar) 18 [15] = true := by decide +kernel
theorem s18_16 : slab false (cut 18 ds0) (share 1 0 deepFar) 18 [16] = true := by decide +kernel
theorem s18_17 : slab false (cut 18 ds0) (share 1 0 deepFar) 18 [17] = true := by decide +kernel
theorem s18_18 : slab false (cut 18 ds0) (share 1 0 deepFar) 18 [18] = true := by decide +kernel
theorem s18_19 : slab false (cut 18 ds0) (share 1 0 deepFar) 18 [19] = true := by decide +kernel
theorem s18_20 : slab false (cut 18 ds0) (share 1 0 deepFar) 18 [20] = true := by decide +kernel
theorem s18_21 : slab false (cut 18 ds0) (share 1 0 deepFar) 18 [21] = true := by decide +kernel
theorem s18_22 : slab false (cut 18 ds0) (share 1 0 deepFar) 18 [22] = true := by decide +kernel
theorem s18_23 : slab false (cut 18 ds0) (share 1 0 deepFar) 18 [23] = true := by decide +kernel
theorem s18_24 : slab false (cut 18 ds0) (share 1 0 deepFar) 18 [24] = true := by decide +kernel
theorem s18_25 : slab false (cut 18 ds0) (share 1 0 deepFar) 18 [25] = true := by decide +kernel
theorem s18_26 : slab false (cut 18 ds0) (share 1 0 deepFar) 18 [26] = true := by decide +kernel
theorem s18_27 : slab false (cut 18 ds0) (share 1 0 deepFar) 18 [27] = true := by decide +kernel
theorem s18_28 : slab false (cut 18 ds0) (share 1 0 deepFar) 18 [28] = true := by decide +kernel
theorem s18_29 : slab false (cut 18 ds0) (share 1 0 deepFar) 18 [29] = true := by decide +kernel
theorem s18_30 : slab false (cut 18 ds0) (share 1 0 deepFar) 18 [30] = true := by decide +kernel
theorem s18_31 : slab false (cut 18 ds0) (share 1 0 deepFar) 18 [31] = true := by decide +kernel
theorem sweep18 : ∀ p < 32, Swept false (cut 18 ds0) deepFar 18 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s18_0)) (.one s18_1)) (.one s18_2)) (.one s18_3)) (.one s18_4)) (.one s18_5)) (.one s18_6)) (.one s18_7)) (.one s18_8)) (.one s18_9)) (.one s18_10)) (.one s18_11)) (.one s18_12)) (.one s18_13)) (.one s18_14)) (.one s18_15)) (.one s18_16)) (.one s18_17)) (.one s18_18)) (.one s18_19)) (.one s18_20)) (.one s18_21)) (.one s18_22)) (.one s18_23)) (.one s18_24)) (.one s18_25)) (.one s18_26)) (.one s18_27)) (.one s18_28)) (.one s18_29)) (.one s18_30)) (.one s18_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 18 ds0) deepFar 18 p) p (Nat.zero_le p) hp

theorem sweeps9 : ∀ e, 16 ≤ e → e < 19 → ∀ p < 32, Swept false (cut e ds0) deepFar e p :=
  rows_add (rows_add (rows_add (rows_none 16) sweep16) sweep17) sweep18

end AsIf.Y0
