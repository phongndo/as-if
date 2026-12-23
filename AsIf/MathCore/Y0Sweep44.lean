import AsIf.MathCore.Y0Far

/-! The sweep of `y0f` from 8 on: the inputs `M*2^(e-20)` for `121 ≤ e < 124`. -/

namespace AsIf.Y0
open MathCore BesselJ

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem s121_0 : slab false (cut 121 ds0) (share 1 0 deepFar) 121 [0] = true := by decide +kernel
theorem s121_1 : slab false (cut 121 ds0) (share 1 0 deepFar) 121 [1] = true := by decide +kernel
theorem s121_2 : slab false (cut 121 ds0) (share 1 0 deepFar) 121 [2] = true := by decide +kernel
theorem s121_3 : slab false (cut 121 ds0) (share 1 0 deepFar) 121 [3] = true := by decide +kernel
theorem s121_4 : slab false (cut 121 ds0) (share 1 0 deepFar) 121 [4] = true := by decide +kernel
theorem s121_5 : slab false (cut 121 ds0) (share 1 0 deepFar) 121 [5] = true := by decide +kernel
theorem s121_6 : slab false (cut 121 ds0) (share 1 0 deepFar) 121 [6] = true := by decide +kernel
theorem s121_7 : slab false (cut 121 ds0) (share 1 0 deepFar) 121 [7] = true := by decide +kernel
theorem s121_8 : slab false (cut 121 ds0) (share 1 0 deepFar) 121 [8] = true := by decide +kernel
theorem s121_9 : slab false (cut 121 ds0) (share 1 0 deepFar) 121 [9] = true := by decide +kernel
theorem s121_10 : slab false (cut 121 ds0) (share 1 0 deepFar) 121 [10] = true := by decide +kernel
theorem s121_11 : slab false (cut 121 ds0) (share 1 0 deepFar) 121 [11] = true := by decide +kernel
theorem s121_12 : slab false (cut 121 ds0) (share 1 0 deepFar) 121 [12] = true := by decide +kernel
theorem s121_13 : slab false (cut 121 ds0) (share 1 0 deepFar) 121 [13] = true := by decide +kernel
theorem s121_14 : slab false (cut 121 ds0) (share 1 0 deepFar) 121 [14] = true := by decide +kernel
theorem s121_15 : slab false (cut 121 ds0) (share 1 0 deepFar) 121 [15] = true := by decide +kernel
theorem s121_16 : slab false (cut 121 ds0) (share 1 0 deepFar) 121 [16] = true := by decide +kernel
theorem s121_17 : slab false (cut 121 ds0) (share 1 0 deepFar) 121 [17] = true := by decide +kernel
theorem s121_18 : slab false (cut 121 ds0) (share 1 0 deepFar) 121 [18] = true := by decide +kernel
theorem s121_19 : slab false (cut 121 ds0) (share 1 0 deepFar) 121 [19] = true := by decide +kernel
theorem s121_20 : slab false (cut 121 ds0) (share 1 0 deepFar) 121 [20] = true := by decide +kernel
theorem s121_21 : slab false (cut 121 ds0) (share 1 0 deepFar) 121 [21] = true := by decide +kernel
theorem s121_22 : slab false (cut 121 ds0) (share 1 0 deepFar) 121 [22] = true := by decide +kernel
theorem s121_23 : slab false (cut 121 ds0) (share 1 0 deepFar) 121 [23] = true := by decide +kernel
theorem s121_24 : slab false (cut 121 ds0) (share 1 0 deepFar) 121 [24] = true := by decide +kernel
theorem s121_25 : slab false (cut 121 ds0) (share 1 0 deepFar) 121 [25] = true := by decide +kernel
theorem s121_26 : slab false (cut 121 ds0) (share 1 0 deepFar) 121 [26] = true := by decide +kernel
theorem s121_27 : slab false (cut 121 ds0) (share 1 0 deepFar) 121 [27] = true := by decide +kernel
theorem s121_28 : slab false (cut 121 ds0) (share 1 0 deepFar) 121 [28] = true := by decide +kernel
theorem s121_29 : slab false (cut 121 ds0) (share 1 0 deepFar) 121 [29] = true := by decide +kernel
theorem s121_30 : slab false (cut 121 ds0) (share 1 0 deepFar) 121 [30] = true := by decide +kernel
theorem s121_31 : slab false (cut 121 ds0) (share 1 0 deepFar) 121 [31] = true := by decide +kernel
theorem sweep121 : ∀ p < 32, Swept false (cut 121 ds0) deepFar 121 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s121_0)) (.one s121_1)) (.one s121_2)) (.one s121_3)) (.one s121_4)) (.one s121_5)) (.one s121_6)) (.one s121_7)) (.one s121_8)) (.one s121_9)) (.one s121_10)) (.one s121_11)) (.one s121_12)) (.one s121_13)) (.one s121_14)) (.one s121_15)) (.one s121_16)) (.one s121_17)) (.one s121_18)) (.one s121_19)) (.one s121_20)) (.one s121_21)) (.one s121_22)) (.one s121_23)) (.one s121_24)) (.one s121_25)) (.one s121_26)) (.one s121_27)) (.one s121_28)) (.one s121_29)) (.one s121_30)) (.one s121_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 121 ds0) deepFar 121 p) p (Nat.zero_le p) hp
theorem s122_0 : slab false (cut 122 ds0) (share 1 0 deepFar) 122 [0] = true := by decide +kernel
theorem s122_1 : slab false (cut 122 ds0) (share 1 0 deepFar) 122 [1] = true := by decide +kernel
theorem s122_2 : slab false (cut 122 ds0) (share 1 0 deepFar) 122 [2] = true := by decide +kernel
theorem s122_3 : slab false (cut 122 ds0) (share 1 0 deepFar) 122 [3] = true := by decide +kernel
theorem s122_4 : slab false (cut 122 ds0) (share 1 0 deepFar) 122 [4] = true := by decide +kernel
theorem s122_5 : slab false (cut 122 ds0) (share 1 0 deepFar) 122 [5] = true := by decide +kernel
theorem s122_6 : slab false (cut 122 ds0) (share 1 0 deepFar) 122 [6] = true := by decide +kernel
theorem s122_7 : slab false (cut 122 ds0) (share 1 0 deepFar) 122 [7] = true := by decide +kernel
theorem s122_8 : slab false (cut 122 ds0) (share 1 0 deepFar) 122 [8] = true := by decide +kernel
theorem s122_9 : slab false (cut 122 ds0) (share 1 0 deepFar) 122 [9] = true := by decide +kernel
theorem s122_10 : slab false (cut 122 ds0) (share 1 0 deepFar) 122 [10] = true := by decide +kernel
theorem s122_11 : slab false (cut 122 ds0) (share 1 0 deepFar) 122 [11] = true := by decide +kernel
theorem s122_12 : slab false (cut 122 ds0) (share 1 0 deepFar) 122 [12] = true := by decide +kernel
theorem s122_13 : slab false (cut 122 ds0) (share 1 0 deepFar) 122 [13] = true := by decide +kernel
theorem s122_14 : slab false (cut 122 ds0) (share 1 0 deepFar) 122 [14] = true := by decide +kernel
theorem s122_15 : slab false (cut 122 ds0) (share 1 0 deepFar) 122 [15] = true := by decide +kernel
theorem s122_16 : slab false (cut 122 ds0) (share 1 0 deepFar) 122 [16] = true := by decide +kernel
theorem s122_17 : slab false (cut 122 ds0) (share 1 0 deepFar) 122 [17] = true := by decide +kernel
theorem s122_18 : slab false (cut 122 ds0) (share 1 0 deepFar) 122 [18] = true := by decide +kernel
theorem s122_19 : slab false (cut 122 ds0) (share 1 0 deepFar) 122 [19] = true := by decide +kernel
theorem s122_20 : slab false (cut 122 ds0) (share 1 0 deepFar) 122 [20] = true := by decide +kernel
theorem s122_21 : slab false (cut 122 ds0) (share 1 0 deepFar) 122 [21] = true := by decide +kernel
theorem s122_22 : slab false (cut 122 ds0) (share 1 0 deepFar) 122 [22] = true := by decide +kernel
theorem s122_23 : slab false (cut 122 ds0) (share 1 0 deepFar) 122 [23] = true := by decide +kernel
theorem s122_24 : slab false (cut 122 ds0) (share 1 0 deepFar) 122 [24] = true := by decide +kernel
theorem s122_25 : slab false (cut 122 ds0) (share 1 0 deepFar) 122 [25] = true := by decide +kernel
theorem s122_26 : slab false (cut 122 ds0) (share 1 0 deepFar) 122 [26] = true := by decide +kernel
theorem s122_27 : slab false (cut 122 ds0) (share 1 0 deepFar) 122 [27] = true := by decide +kernel
theorem s122_28 : slab false (cut 122 ds0) (share 1 0 deepFar) 122 [28] = true := by decide +kernel
theorem s122_29 : slab false (cut 122 ds0) (share 1 0 deepFar) 122 [29] = true := by decide +kernel
theorem s122_30 : slab false (cut 122 ds0) (share 1 0 deepFar) 122 [30] = true := by decide +kernel
theorem s122_31 : slab false (cut 122 ds0) (share 1 0 deepFar) 122 [31] = true := by decide +kernel
theorem sweep122 : ∀ p < 32, Swept false (cut 122 ds0) deepFar 122 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s122_0)) (.one s122_1)) (.one s122_2)) (.one s122_3)) (.one s122_4)) (.one s122_5)) (.one s122_6)) (.one s122_7)) (.one s122_8)) (.one s122_9)) (.one s122_10)) (.one s122_11)) (.one s122_12)) (.one s122_13)) (.one s122_14)) (.one s122_15)) (.one s122_16)) (.one s122_17)) (.one s122_18)) (.one s122_19)) (.one s122_20)) (.one s122_21)) (.one s122_22)) (.one s122_23)) (.one s122_24)) (.one s122_25)) (.one s122_26)) (.one s122_27)) (.one s122_28)) (.one s122_29)) (.one s122_30)) (.one s122_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 122 ds0) deepFar 122 p) p (Nat.zero_le p) hp
theorem s123_0 : slab false (cut 123 ds0) (share 1 0 deepFar) 123 [0] = true := by decide +kernel
theorem s123_1 : slab false (cut 123 ds0) (share 1 0 deepFar) 123 [1] = true := by decide +kernel
theorem s123_2 : slab false (cut 123 ds0) (share 1 0 deepFar) 123 [2] = true := by decide +kernel
theorem s123_3 : slab false (cut 123 ds0) (share 1 0 deepFar) 123 [3] = true := by decide +kernel
theorem s123_4 : slab false (cut 123 ds0) (share 1 0 deepFar) 123 [4] = true := by decide +kernel
theorem s123_5 : slab false (cut 123 ds0) (share 1 0 deepFar) 123 [5] = true := by decide +kernel
theorem s123_6 : slab false (cut 123 ds0) (share 1 0 deepFar) 123 [6] = true := by decide +kernel
theorem s123_7 : slab false (cut 123 ds0) (share 1 0 deepFar) 123 [7] = true := by decide +kernel
theorem s123_8 : slab false (cut 123 ds0) (share 1 0 deepFar) 123 [8] = true := by decide +kernel
theorem s123_9 : slab false (cut 123 ds0) (share 1 0 deepFar) 123 [9] = true := by decide +kernel
theorem s123_10 : slab false (cut 123 ds0) (share 1 0 deepFar) 123 [10] = true := by decide +kernel
theorem s123_11 : slab false (cut 123 ds0) (share 1 0 deepFar) 123 [11] = true := by decide +kernel
theorem s123_12 : slab false (cut 123 ds0) (share 1 0 deepFar) 123 [12] = true := by decide +kernel
theorem s123_13 : slab false (cut 123 ds0) (share 1 0 deepFar) 123 [13] = true := by decide +kernel
theorem s123_14 : slab false (cut 123 ds0) (share 1 0 deepFar) 123 [14] = true := by decide +kernel
theorem s123_15 : slab false (cut 123 ds0) (share 1 0 deepFar) 123 [15] = true := by decide +kernel
theorem s123_16 : slab false (cut 123 ds0) (share 1 0 deepFar) 123 [16] = true := by decide +kernel
theorem s123_17 : slab false (cut 123 ds0) (share 1 0 deepFar) 123 [17] = true := by decide +kernel
theorem s123_18 : slab false (cut 123 ds0) (share 1 0 deepFar) 123 [18] = true := by decide +kernel
theorem s123_19 : slab false (cut 123 ds0) (share 1 0 deepFar) 123 [19] = true := by decide +kernel
theorem s123_20 : slab false (cut 123 ds0) (share 1 0 deepFar) 123 [20] = true := by decide +kernel
theorem s123_21 : slab false (cut 123 ds0) (share 1 0 deepFar) 123 [21] = true := by decide +kernel
theorem s123_22 : slab false (cut 123 ds0) (share 1 0 deepFar) 123 [22] = true := by decide +kernel
theorem s123_23 : slab false (cut 123 ds0) (share 1 0 deepFar) 123 [23] = true := by decide +kernel
theorem s123_24 : slab false (cut 123 ds0) (share 1 0 deepFar) 123 [24] = true := by decide +kernel
theorem s123_25 : slab false (cut 123 ds0) (share 1 0 deepFar) 123 [25] = true := by decide +kernel
theorem s123_26 : slab false (cut 123 ds0) (share 1 0 deepFar) 123 [26] = true := by decide +kernel
theorem s123_27 : slab false (cut 123 ds0) (share 1 0 deepFar) 123 [27] = true := by decide +kernel
theorem s123_28 : slab false (cut 123 ds0) (share 1 0 deepFar) 123 [28] = true := by decide +kernel
theorem s123_29 : slab false (cut 123 ds0) (share 1 0 deepFar) 123 [29] = true := by decide +kernel
theorem s123_30 : slab false (cut 123 ds0) (share 1 0 deepFar) 123 [30] = true := by decide +kernel
theorem s123_31 : slab false (cut 123 ds0) (share 1 0 deepFar) 123 [31] = true := by decide +kernel
theorem sweep123 : ∀ p < 32, Swept false (cut 123 ds0) deepFar 123 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s123_0)) (.one s123_1)) (.one s123_2)) (.one s123_3)) (.one s123_4)) (.one s123_5)) (.one s123_6)) (.one s123_7)) (.one s123_8)) (.one s123_9)) (.one s123_10)) (.one s123_11)) (.one s123_12)) (.one s123_13)) (.one s123_14)) (.one s123_15)) (.one s123_16)) (.one s123_17)) (.one s123_18)) (.one s123_19)) (.one s123_20)) (.one s123_21)) (.one s123_22)) (.one s123_23)) (.one s123_24)) (.one s123_25)) (.one s123_26)) (.one s123_27)) (.one s123_28)) (.one s123_29)) (.one s123_30)) (.one s123_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 123 ds0) deepFar 123 p) p (Nat.zero_le p) hp

theorem sweeps44 : ∀ e, 121 ≤ e → e < 124 → ∀ p < 32, Swept false (cut e ds0) deepFar e p :=
  rows_add (rows_add (rows_add (rows_none 121) sweep121) sweep122) sweep123

end AsIf.Y0
