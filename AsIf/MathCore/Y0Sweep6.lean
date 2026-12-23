import AsIf.MathCore.Y0Far

/-! The sweep of `y0f` from 8 on: the inputs `M*2^(e-20)` for `7 ≤ e < 10`. -/

namespace AsIf.Y0
open MathCore BesselJ

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem s7_0 : slab false (cut 7 ds0) (share 1 0 deepFar) 7 [0] = true := by decide +kernel
theorem s7_1 : slab false (cut 7 ds0) (share 1 0 deepFar) 7 [1] = true := by decide +kernel
theorem s7_2 : slab false (cut 7 ds0) (share 1 0 deepFar) 7 [2] = true := by decide +kernel
theorem s7_3 : slab false (cut 7 ds0) (share 1 0 deepFar) 7 [3] = true := by decide +kernel
theorem s7_4 : slab false (cut 7 ds0) (share 1 0 deepFar) 7 [4] = true := by decide +kernel
theorem s7_5 : slab false (cut 7 ds0) (share 1 0 deepFar) 7 [5] = true := by decide +kernel
theorem s7_6 : slab false (cut 7 ds0) (share 1 0 deepFar) 7 [6] = true := by decide +kernel
theorem s7_7 : slab false (cut 7 ds0) (share 1 0 deepFar) 7 [7] = true := by decide +kernel
theorem s7_8 : slab false (cut 7 ds0) (share 1 0 deepFar) 7 [8] = true := by decide +kernel
theorem s7_9 : slab false (cut 7 ds0) (share 1 0 deepFar) 7 [9] = true := by decide +kernel
theorem s7_10 : slab false (cut 7 ds0) (share 1 0 deepFar) 7 [10] = true := by decide +kernel
theorem s7_11 : slab false (cut 7 ds0) (share 1 0 deepFar) 7 [11] = true := by decide +kernel
theorem s7_12 : slab false (cut 7 ds0) (share 1 0 deepFar) 7 [12] = true := by decide +kernel
theorem s7_13 : slab false (cut 7 ds0) (share 1 0 deepFar) 7 [13] = true := by decide +kernel
theorem s7_14 : slab false (cut 7 ds0) (share 1 0 deepFar) 7 [14] = true := by decide +kernel
theorem s7_15 : slab false (cut 7 ds0) (share 1 0 deepFar) 7 [15] = true := by decide +kernel
theorem s7_16 : slab false (cut 7 ds0) (share 1 0 deepFar) 7 [16] = true := by decide +kernel
theorem s7_17 : slab false (cut 7 ds0) (share 1 0 deepFar) 7 [17] = true := by decide +kernel
theorem s7_18 : slab false (cut 7 ds0) (share 1 0 deepFar) 7 [18] = true := by decide +kernel
theorem s7_19 : slab false (cut 7 ds0) (share 1 0 deepFar) 7 [19] = true := by decide +kernel
theorem s7_20 : slab false (cut 7 ds0) (share 1 0 deepFar) 7 [20] = true := by decide +kernel
theorem s7_21 : slab false (cut 7 ds0) (share 1 0 deepFar) 7 [21] = true := by decide +kernel
theorem s7_22 : slab false (cut 7 ds0) (share 1 0 deepFar) 7 [22] = true := by decide +kernel
theorem s7_23 : slab false (cut 7 ds0) (share 1 0 deepFar) 7 [23] = true := by decide +kernel
theorem s7_24 : slab false (cut 7 ds0) (share 1 0 deepFar) 7 [24] = true := by decide +kernel
theorem s7_25 : slab false (cut 7 ds0) (share 1 0 deepFar) 7 [25] = true := by decide +kernel
theorem s7_26 : slab false (cut 7 ds0) (share 1 0 deepFar) 7 [26] = true := by decide +kernel
theorem s7_27 : slab false (cut 7 ds0) (share 1 0 deepFar) 7 [27] = true := by decide +kernel
theorem s7_28 : slab false (cut 7 ds0) (share 1 0 deepFar) 7 [28] = true := by decide +kernel
theorem s7_29 : slab false (cut 7 ds0) (share 1 0 deepFar) 7 [29] = true := by decide +kernel
theorem s7_30 : slab false (cut 7 ds0) (share 1 0 deepFar) 7 [30] = true := by decide +kernel
theorem s7_31 : slab false (cut 7 ds0) (share 1 0 deepFar) 7 [31] = true := by decide +kernel
theorem sweep7 : ∀ p < 32, Swept false (cut 7 ds0) deepFar 7 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s7_0)) (.one s7_1)) (.one s7_2)) (.one s7_3)) (.one s7_4)) (.one s7_5)) (.one s7_6)) (.one s7_7)) (.one s7_8)) (.one s7_9)) (.one s7_10)) (.one s7_11)) (.one s7_12)) (.one s7_13)) (.one s7_14)) (.one s7_15)) (.one s7_16)) (.one s7_17)) (.one s7_18)) (.one s7_19)) (.one s7_20)) (.one s7_21)) (.one s7_22)) (.one s7_23)) (.one s7_24)) (.one s7_25)) (.one s7_26)) (.one s7_27)) (.one s7_28)) (.one s7_29)) (.one s7_30)) (.one s7_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 7 ds0) deepFar 7 p) p (Nat.zero_le p) hp
theorem s8_0 : slab false (cut 8 ds0) (share 1 0 deepFar) 8 [0] = true := by decide +kernel
theorem s8_1 : slab false (cut 8 ds0) (share 1 0 deepFar) 8 [1] = true := by decide +kernel
theorem s8_2 : slab false (cut 8 ds0) (share 1 0 deepFar) 8 [2] = true := by decide +kernel
theorem s8_3 : slab false (cut 8 ds0) (share 1 0 deepFar) 8 [3] = true := by decide +kernel
theorem s8_4 : slab false (cut 8 ds0) (share 1 0 deepFar) 8 [4] = true := by decide +kernel
theorem s8_5 : slab false (cut 8 ds0) (share 1 0 deepFar) 8 [5] = true := by decide +kernel
theorem s8_6 : slab false (cut 8 ds0) (share 1 0 deepFar) 8 [6] = true := by decide +kernel
theorem s8_7 : slab false (cut 8 ds0) (share 1 0 deepFar) 8 [7] = true := by decide +kernel
theorem s8_8 : slab false (cut 8 ds0) (share 1 0 deepFar) 8 [8] = true := by decide +kernel
theorem s8_9 : slab false (cut 8 ds0) (share 1 0 deepFar) 8 [9] = true := by decide +kernel
theorem s8_10 : slab false (cut 8 ds0) (share 1 0 deepFar) 8 [10] = true := by decide +kernel
theorem s8_11 : slab false (cut 8 ds0) (share 1 0 deepFar) 8 [11] = true := by decide +kernel
theorem s8_12 : slab false (cut 8 ds0) (share 1 0 deepFar) 8 [12] = true := by decide +kernel
theorem s8_13 : slab false (cut 8 ds0) (share 1 0 deepFar) 8 [13] = true := by decide +kernel
theorem s8_14 : slab false (cut 8 ds0) (share 1 0 deepFar) 8 [14] = true := by decide +kernel
theorem s8_15 : slab false (cut 8 ds0) (share 1 0 deepFar) 8 [15] = true := by decide +kernel
theorem s8_16 : slab false (cut 8 ds0) (share 1 0 deepFar) 8 [16] = true := by decide +kernel
theorem s8_17 : slab false (cut 8 ds0) (share 1 0 deepFar) 8 [17] = true := by decide +kernel
theorem s8_18 : slab false (cut 8 ds0) (share 1 0 deepFar) 8 [18] = true := by decide +kernel
theorem s8_19 : slab false (cut 8 ds0) (share 1 0 deepFar) 8 [19] = true := by decide +kernel
theorem s8_20 : slab false (cut 8 ds0) (share 1 0 deepFar) 8 [20] = true := by decide +kernel
theorem s8_21 : slab false (cut 8 ds0) (share 1 0 deepFar) 8 [21] = true := by decide +kernel
theorem s8_22 : slab false (cut 8 ds0) (share 1 0 deepFar) 8 [22] = true := by decide +kernel
theorem s8_23 : slab false (cut 8 ds0) (share 1 0 deepFar) 8 [23] = true := by decide +kernel
theorem s8_24 : slab false (cut 8 ds0) (share 1 0 deepFar) 8 [24] = true := by decide +kernel
theorem s8_25 : slab false (cut 8 ds0) (share 1 0 deepFar) 8 [25] = true := by decide +kernel
theorem s8_26 : slab false (cut 8 ds0) (share 1 0 deepFar) 8 [26] = true := by decide +kernel
theorem s8_27 : slab false (cut 8 ds0) (share 1 0 deepFar) 8 [27] = true := by decide +kernel
theorem s8_28 : slab false (cut 8 ds0) (share 1 0 deepFar) 8 [28] = true := by decide +kernel
theorem s8_29 : slab false (cut 8 ds0) (share 1 0 deepFar) 8 [29] = true := by decide +kernel
theorem s8_30 : slab false (cut 8 ds0) (share 1 0 deepFar) 8 [30] = true := by decide +kernel
theorem s8_31 : slab false (cut 8 ds0) (share 1 0 deepFar) 8 [31] = true := by decide +kernel
theorem sweep8 : ∀ p < 32, Swept false (cut 8 ds0) deepFar 8 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s8_0)) (.one s8_1)) (.one s8_2)) (.one s8_3)) (.one s8_4)) (.one s8_5)) (.one s8_6)) (.one s8_7)) (.one s8_8)) (.one s8_9)) (.one s8_10)) (.one s8_11)) (.one s8_12)) (.one s8_13)) (.one s8_14)) (.one s8_15)) (.one s8_16)) (.one s8_17)) (.one s8_18)) (.one s8_19)) (.one s8_20)) (.one s8_21)) (.one s8_22)) (.one s8_23)) (.one s8_24)) (.one s8_25)) (.one s8_26)) (.one s8_27)) (.one s8_28)) (.one s8_29)) (.one s8_30)) (.one s8_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 8 ds0) deepFar 8 p) p (Nat.zero_le p) hp
theorem s9_0 : slab false (cut 9 ds0) (share 1 0 deepFar) 9 [0] = true := by decide +kernel
theorem s9_1 : slab false (cut 9 ds0) (share 1 0 deepFar) 9 [1] = true := by decide +kernel
theorem s9_2 : slab false (cut 9 ds0) (share 1 0 deepFar) 9 [2] = true := by decide +kernel
theorem s9_3 : slab false (cut 9 ds0) (share 1 0 deepFar) 9 [3] = true := by decide +kernel
theorem s9_4 : slab false (cut 9 ds0) (share 1 0 deepFar) 9 [4] = true := by decide +kernel
theorem s9_5 : slab false (cut 9 ds0) (share 1 0 deepFar) 9 [5] = true := by decide +kernel
theorem s9_6 : slab false (cut 9 ds0) (share 1 0 deepFar) 9 [6] = true := by decide +kernel
theorem s9_7 : slab false (cut 9 ds0) (share 1 0 deepFar) 9 [7] = true := by decide +kernel
theorem s9_8 : slab false (cut 9 ds0) (share 1 0 deepFar) 9 [8] = true := by decide +kernel
theorem s9_9 : slab false (cut 9 ds0) (share 1 0 deepFar) 9 [9] = true := by decide +kernel
theorem s9_10 : slab false (cut 9 ds0) (share 1 0 deepFar) 9 [10] = true := by decide +kernel
theorem s9_11 : slab false (cut 9 ds0) (share 1 0 deepFar) 9 [11] = true := by decide +kernel
theorem s9_12 : slab false (cut 9 ds0) (share 1 0 deepFar) 9 [12] = true := by decide +kernel
theorem s9_13 : slab false (cut 9 ds0) (share 1 0 deepFar) 9 [13] = true := by decide +kernel
theorem s9_14 : slab false (cut 9 ds0) (share 1 0 deepFar) 9 [14] = true := by decide +kernel
theorem s9_15 : slab false (cut 9 ds0) (share 1 0 deepFar) 9 [15] = true := by decide +kernel
theorem s9_16 : slab false (cut 9 ds0) (share 1 0 deepFar) 9 [16] = true := by decide +kernel
theorem s9_17 : slab false (cut 9 ds0) (share 1 0 deepFar) 9 [17] = true := by decide +kernel
theorem s9_18 : slab false (cut 9 ds0) (share 1 0 deepFar) 9 [18] = true := by decide +kernel
theorem s9_19 : slab false (cut 9 ds0) (share 1 0 deepFar) 9 [19] = true := by decide +kernel
theorem s9_20 : slab false (cut 9 ds0) (share 1 0 deepFar) 9 [20] = true := by decide +kernel
theorem s9_21 : slab false (cut 9 ds0) (share 1 0 deepFar) 9 [21] = true := by decide +kernel
theorem s9_22 : slab false (cut 9 ds0) (share 1 0 deepFar) 9 [22] = true := by decide +kernel
theorem s9_23 : slab false (cut 9 ds0) (share 1 0 deepFar) 9 [23] = true := by decide +kernel
theorem s9_24 : slab false (cut 9 ds0) (share 1 0 deepFar) 9 [24] = true := by decide +kernel
theorem s9_25 : slab false (cut 9 ds0) (share 1 0 deepFar) 9 [25] = true := by decide +kernel
theorem s9_26 : slab false (cut 9 ds0) (share 1 0 deepFar) 9 [26] = true := by decide +kernel
theorem s9_27 : slab false (cut 9 ds0) (share 1 0 deepFar) 9 [27] = true := by decide +kernel
theorem s9_28 : slab false (cut 9 ds0) (share 1 0 deepFar) 9 [28] = true := by decide +kernel
theorem s9_29 : slab false (cut 9 ds0) (share 1 0 deepFar) 9 [29] = true := by decide +kernel
theorem s9_30 : slab false (cut 9 ds0) (share 1 0 deepFar) 9 [30] = true := by decide +kernel
theorem s9_31 : slab false (cut 9 ds0) (share 1 0 deepFar) 9 [31] = true := by decide +kernel
theorem sweep9 : ∀ p < 32, Swept false (cut 9 ds0) deepFar 9 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s9_0)) (.one s9_1)) (.one s9_2)) (.one s9_3)) (.one s9_4)) (.one s9_5)) (.one s9_6)) (.one s9_7)) (.one s9_8)) (.one s9_9)) (.one s9_10)) (.one s9_11)) (.one s9_12)) (.one s9_13)) (.one s9_14)) (.one s9_15)) (.one s9_16)) (.one s9_17)) (.one s9_18)) (.one s9_19)) (.one s9_20)) (.one s9_21)) (.one s9_22)) (.one s9_23)) (.one s9_24)) (.one s9_25)) (.one s9_26)) (.one s9_27)) (.one s9_28)) (.one s9_29)) (.one s9_30)) (.one s9_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 9 ds0) deepFar 9 p) p (Nat.zero_le p) hp

theorem sweeps6 : ∀ e, 7 ≤ e → e < 10 → ∀ p < 32, Swept false (cut e ds0) deepFar e p :=
  rows_add (rows_add (rows_add (rows_none 7) sweep7) sweep8) sweep9

end AsIf.Y0
