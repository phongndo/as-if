import AsIf.MathCore.Y0Far

/-! The sweep of `y0f` from 8 on: the inputs `M*2^(e-20)` for `34 ≤ e < 37`. -/

namespace AsIf.Y0
open MathCore BesselJ

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem s34_0 : slab false (cut 34 ds0) (share 1 0 deepFar) 34 [0] = true := by decide +kernel
theorem s34_1 : slab false (cut 34 ds0) (share 1 0 deepFar) 34 [1] = true := by decide +kernel
theorem s34_2 : slab false (cut 34 ds0) (share 1 0 deepFar) 34 [2] = true := by decide +kernel
theorem s34_3 : slab false (cut 34 ds0) (share 1 0 deepFar) 34 [3] = true := by decide +kernel
theorem s34_4 : slab false (cut 34 ds0) (share 1 0 deepFar) 34 [4] = true := by decide +kernel
theorem s34_5 : slab false (cut 34 ds0) (share 1 0 deepFar) 34 [5] = true := by decide +kernel
theorem s34_6 : slab false (cut 34 ds0) (share 1 0 deepFar) 34 [6] = true := by decide +kernel
theorem s34_7 : slab false (cut 34 ds0) (share 1 0 deepFar) 34 [7] = true := by decide +kernel
theorem s34_8 : slab false (cut 34 ds0) (share 1 0 deepFar) 34 [8] = true := by decide +kernel
theorem s34_9 : slab false (cut 34 ds0) (share 1 0 deepFar) 34 [9] = true := by decide +kernel
theorem s34_10 : slab false (cut 34 ds0) (share 1 0 deepFar) 34 [10] = true := by decide +kernel
theorem s34_11 : slab false (cut 34 ds0) (share 1 0 deepFar) 34 [11] = true := by decide +kernel
theorem s34_12 : slab false (cut 34 ds0) (share 1 0 deepFar) 34 [12] = true := by decide +kernel
theorem s34_13 : slab false (cut 34 ds0) (share 1 0 deepFar) 34 [13] = true := by decide +kernel
theorem s34_14 : slab false (cut 34 ds0) (share 1 0 deepFar) 34 [14] = true := by decide +kernel
theorem s34_15 : slab false (cut 34 ds0) (share 1 0 deepFar) 34 [15] = true := by decide +kernel
theorem s34_16 : slab false (cut 34 ds0) (share 1 0 deepFar) 34 [16] = true := by decide +kernel
theorem s34_17 : slab false (cut 34 ds0) (share 1 0 deepFar) 34 [17] = true := by decide +kernel
theorem s34_18 : slab false (cut 34 ds0) (share 1 0 deepFar) 34 [18] = true := by decide +kernel
theorem s34_19 : slab false (cut 34 ds0) (share 1 0 deepFar) 34 [19] = true := by decide +kernel
theorem s34_20 : slab false (cut 34 ds0) (share 1 0 deepFar) 34 [20] = true := by decide +kernel
theorem s34_21 : slab false (cut 34 ds0) (share 1 0 deepFar) 34 [21] = true := by decide +kernel
theorem s34_22 : slab false (cut 34 ds0) (share 1 0 deepFar) 34 [22] = true := by decide +kernel
theorem s34_23 : slab false (cut 34 ds0) (share 1 0 deepFar) 34 [23] = true := by decide +kernel
theorem s34_24 : slab false (cut 34 ds0) (share 1 0 deepFar) 34 [24] = true := by decide +kernel
theorem s34_25 : slab false (cut 34 ds0) (share 1 0 deepFar) 34 [25] = true := by decide +kernel
theorem s34_26 : slab false (cut 34 ds0) (share 1 0 deepFar) 34 [26] = true := by decide +kernel
theorem s34_27 : slab false (cut 34 ds0) (share 1 0 deepFar) 34 [27] = true := by decide +kernel
theorem s34_28 : slab false (cut 34 ds0) (share 1 0 deepFar) 34 [28] = true := by decide +kernel
theorem s34_29 : slab false (cut 34 ds0) (share 1 0 deepFar) 34 [29] = true := by decide +kernel
theorem s34_30 : slab false (cut 34 ds0) (share 1 0 deepFar) 34 [30] = true := by decide +kernel
theorem s34_31 : slab false (cut 34 ds0) (share 1 0 deepFar) 34 [31] = true := by decide +kernel
theorem sweep34 : ∀ p < 32, Swept false (cut 34 ds0) deepFar 34 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s34_0)) (.one s34_1)) (.one s34_2)) (.one s34_3)) (.one s34_4)) (.one s34_5)) (.one s34_6)) (.one s34_7)) (.one s34_8)) (.one s34_9)) (.one s34_10)) (.one s34_11)) (.one s34_12)) (.one s34_13)) (.one s34_14)) (.one s34_15)) (.one s34_16)) (.one s34_17)) (.one s34_18)) (.one s34_19)) (.one s34_20)) (.one s34_21)) (.one s34_22)) (.one s34_23)) (.one s34_24)) (.one s34_25)) (.one s34_26)) (.one s34_27)) (.one s34_28)) (.one s34_29)) (.one s34_30)) (.one s34_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 34 ds0) deepFar 34 p) p (Nat.zero_le p) hp
theorem s35_0 : slab false (cut 35 ds0) (share 1 0 deepFar) 35 [0] = true := by decide +kernel
theorem s35_1 : slab false (cut 35 ds0) (share 1 0 deepFar) 35 [1] = true := by decide +kernel
theorem s35_2 : slab false (cut 35 ds0) (share 1 0 deepFar) 35 [2] = true := by decide +kernel
theorem s35_3 : slab false (cut 35 ds0) (share 1 0 deepFar) 35 [3] = true := by decide +kernel
theorem s35_4 : slab false (cut 35 ds0) (share 1 0 deepFar) 35 [4] = true := by decide +kernel
theorem s35_5 : slab false (cut 35 ds0) (share 1 0 deepFar) 35 [5] = true := by decide +kernel
theorem s35_6 : slab false (cut 35 ds0) (share 1 0 deepFar) 35 [6] = true := by decide +kernel
theorem s35_7 : slab false (cut 35 ds0) (share 1 0 deepFar) 35 [7] = true := by decide +kernel
theorem s35_8 : slab false (cut 35 ds0) (share 1 0 deepFar) 35 [8] = true := by decide +kernel
theorem s35_9 : slab false (cut 35 ds0) (share 1 0 deepFar) 35 [9] = true := by decide +kernel
theorem s35_10 : slab false (cut 35 ds0) (share 1 0 deepFar) 35 [10] = true := by decide +kernel
theorem s35_11 : slab false (cut 35 ds0) (share 1 0 deepFar) 35 [11] = true := by decide +kernel
theorem s35_12 : slab false (cut 35 ds0) (share 1 0 deepFar) 35 [12] = true := by decide +kernel
theorem s35_13 : slab false (cut 35 ds0) (share 1 0 deepFar) 35 [13] = true := by decide +kernel
theorem s35_14 : slab false (cut 35 ds0) (share 1 0 deepFar) 35 [14] = true := by decide +kernel
theorem s35_15 : slab false (cut 35 ds0) (share 1 0 deepFar) 35 [15] = true := by decide +kernel
theorem s35_16 : slab false (cut 35 ds0) (share 1 0 deepFar) 35 [16] = true := by decide +kernel
theorem s35_17 : slab false (cut 35 ds0) (share 1 0 deepFar) 35 [17] = true := by decide +kernel
theorem s35_18 : slab false (cut 35 ds0) (share 1 0 deepFar) 35 [18] = true := by decide +kernel
theorem s35_19 : slab false (cut 35 ds0) (share 1 0 deepFar) 35 [19] = true := by decide +kernel
theorem s35_20 : slab false (cut 35 ds0) (share 1 0 deepFar) 35 [20] = true := by decide +kernel
theorem s35_21 : slab false (cut 35 ds0) (share 1 0 deepFar) 35 [21] = true := by decide +kernel
theorem s35_22 : slab false (cut 35 ds0) (share 1 0 deepFar) 35 [22] = true := by decide +kernel
theorem s35_23 : slab false (cut 35 ds0) (share 1 0 deepFar) 35 [23] = true := by decide +kernel
theorem s35_24 : slab false (cut 35 ds0) (share 1 0 deepFar) 35 [24] = true := by decide +kernel
theorem s35_25 : slab false (cut 35 ds0) (share 1 0 deepFar) 35 [25] = true := by decide +kernel
theorem s35_26 : slab false (cut 35 ds0) (share 1 0 deepFar) 35 [26] = true := by decide +kernel
theorem s35_27 : slab false (cut 35 ds0) (share 1 0 deepFar) 35 [27] = true := by decide +kernel
theorem s35_28 : slab false (cut 35 ds0) (share 1 0 deepFar) 35 [28] = true := by decide +kernel
theorem s35_29 : slab false (cut 35 ds0) (share 1 0 deepFar) 35 [29] = true := by decide +kernel
theorem s35_30 : slab false (cut 35 ds0) (share 1 0 deepFar) 35 [30] = true := by decide +kernel
theorem s35_31 : slab false (cut 35 ds0) (share 1 0 deepFar) 35 [31] = true := by decide +kernel
theorem sweep35 : ∀ p < 32, Swept false (cut 35 ds0) deepFar 35 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s35_0)) (.one s35_1)) (.one s35_2)) (.one s35_3)) (.one s35_4)) (.one s35_5)) (.one s35_6)) (.one s35_7)) (.one s35_8)) (.one s35_9)) (.one s35_10)) (.one s35_11)) (.one s35_12)) (.one s35_13)) (.one s35_14)) (.one s35_15)) (.one s35_16)) (.one s35_17)) (.one s35_18)) (.one s35_19)) (.one s35_20)) (.one s35_21)) (.one s35_22)) (.one s35_23)) (.one s35_24)) (.one s35_25)) (.one s35_26)) (.one s35_27)) (.one s35_28)) (.one s35_29)) (.one s35_30)) (.one s35_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 35 ds0) deepFar 35 p) p (Nat.zero_le p) hp
theorem s36_0 : slab false (cut 36 ds0) (share 1 0 deepFar) 36 [0] = true := by decide +kernel
theorem s36_1 : slab false (cut 36 ds0) (share 1 0 deepFar) 36 [1] = true := by decide +kernel
theorem s36_2 : slab false (cut 36 ds0) (share 1 0 deepFar) 36 [2] = true := by decide +kernel
theorem s36_3 : slab false (cut 36 ds0) (share 1 0 deepFar) 36 [3] = true := by decide +kernel
theorem s36_4 : slab false (cut 36 ds0) (share 1 0 deepFar) 36 [4] = true := by decide +kernel
theorem s36_5 : slab false (cut 36 ds0) (share 1 0 deepFar) 36 [5] = true := by decide +kernel
theorem s36_6 : slab false (cut 36 ds0) (share 1 0 deepFar) 36 [6] = true := by decide +kernel
theorem s36_7 : slab false (cut 36 ds0) (share 1 0 deepFar) 36 [7] = true := by decide +kernel
theorem s36_8 : slab false (cut 36 ds0) (share 1 0 deepFar) 36 [8] = true := by decide +kernel
theorem s36_9 : slab false (cut 36 ds0) (share 1 0 deepFar) 36 [9] = true := by decide +kernel
theorem s36_10 : slab false (cut 36 ds0) (share 1 0 deepFar) 36 [10] = true := by decide +kernel
theorem s36_11 : slab false (cut 36 ds0) (share 1 0 deepFar) 36 [11] = true := by decide +kernel
theorem s36_12 : slab false (cut 36 ds0) (share 1 0 deepFar) 36 [12] = true := by decide +kernel
theorem s36_13 : slab false (cut 36 ds0) (share 1 0 deepFar) 36 [13] = true := by decide +kernel
theorem s36_14 : slab false (cut 36 ds0) (share 1 0 deepFar) 36 [14] = true := by decide +kernel
theorem s36_15 : slab false (cut 36 ds0) (share 1 0 deepFar) 36 [15] = true := by decide +kernel
theorem s36_16 : slab false (cut 36 ds0) (share 1 0 deepFar) 36 [16] = true := by decide +kernel
theorem s36_17 : slab false (cut 36 ds0) (share 1 0 deepFar) 36 [17] = true := by decide +kernel
theorem s36_18 : slab false (cut 36 ds0) (share 1 0 deepFar) 36 [18] = true := by decide +kernel
theorem s36_19 : slab false (cut 36 ds0) (share 1 0 deepFar) 36 [19] = true := by decide +kernel
theorem s36_20 : slab false (cut 36 ds0) (share 1 0 deepFar) 36 [20] = true := by decide +kernel
theorem s36_21 : slab false (cut 36 ds0) (share 1 0 deepFar) 36 [21] = true := by decide +kernel
theorem s36_22 : slab false (cut 36 ds0) (share 1 0 deepFar) 36 [22] = true := by decide +kernel
theorem s36_23 : slab false (cut 36 ds0) (share 1 0 deepFar) 36 [23] = true := by decide +kernel
theorem s36_24 : slab false (cut 36 ds0) (share 1 0 deepFar) 36 [24] = true := by decide +kernel
theorem s36_25 : slab false (cut 36 ds0) (share 1 0 deepFar) 36 [25] = true := by decide +kernel
theorem s36_26 : slab false (cut 36 ds0) (share 1 0 deepFar) 36 [26] = true := by decide +kernel
theorem s36_27 : slab false (cut 36 ds0) (share 1 0 deepFar) 36 [27] = true := by decide +kernel
theorem s36_28 : slab false (cut 36 ds0) (share 1 0 deepFar) 36 [28] = true := by decide +kernel
theorem s36_29 : slab false (cut 36 ds0) (share 1 0 deepFar) 36 [29] = true := by decide +kernel
theorem s36_30 : slab false (cut 36 ds0) (share 1 0 deepFar) 36 [30] = true := by decide +kernel
theorem s36_31 : slab false (cut 36 ds0) (share 1 0 deepFar) 36 [31] = true := by decide +kernel
theorem sweep36 : ∀ p < 32, Swept false (cut 36 ds0) deepFar 36 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s36_0)) (.one s36_1)) (.one s36_2)) (.one s36_3)) (.one s36_4)) (.one s36_5)) (.one s36_6)) (.one s36_7)) (.one s36_8)) (.one s36_9)) (.one s36_10)) (.one s36_11)) (.one s36_12)) (.one s36_13)) (.one s36_14)) (.one s36_15)) (.one s36_16)) (.one s36_17)) (.one s36_18)) (.one s36_19)) (.one s36_20)) (.one s36_21)) (.one s36_22)) (.one s36_23)) (.one s36_24)) (.one s36_25)) (.one s36_26)) (.one s36_27)) (.one s36_28)) (.one s36_29)) (.one s36_30)) (.one s36_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 36 ds0) deepFar 36 p) p (Nat.zero_le p) hp

theorem sweeps15 : ∀ e, 34 ≤ e → e < 37 → ∀ p < 32, Swept false (cut e ds0) deepFar e p :=
  rows_add (rows_add (rows_add (rows_none 34) sweep34) sweep35) sweep36

end AsIf.Y0
