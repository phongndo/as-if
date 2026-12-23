import AsIf.MathCore.Y0Far

/-! The sweep of `y0f` from 8 on: the inputs `M*2^(e-20)` for `19 ≤ e < 22`. -/

namespace AsIf.Y0
open MathCore BesselJ

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem s19_0 : slab false (cut 19 ds0) (share 1 0 deepFar) 19 [0] = true := by decide +kernel
theorem s19_1 : slab false (cut 19 ds0) (share 1 0 deepFar) 19 [1] = true := by decide +kernel
theorem s19_2 : slab false (cut 19 ds0) (share 1 0 deepFar) 19 [2] = true := by decide +kernel
theorem s19_3 : slab false (cut 19 ds0) (share 1 0 deepFar) 19 [3] = true := by decide +kernel
theorem s19_4 : slab false (cut 19 ds0) (share 1 0 deepFar) 19 [4] = true := by decide +kernel
theorem s19_5 : slab false (cut 19 ds0) (share 1 0 deepFar) 19 [5] = true := by decide +kernel
theorem s19_6 : slab false (cut 19 ds0) (share 1 0 deepFar) 19 [6] = true := by decide +kernel
theorem s19_7 : slab false (cut 19 ds0) (share 1 0 deepFar) 19 [7] = true := by decide +kernel
theorem s19_8 : slab false (cut 19 ds0) (share 1 0 deepFar) 19 [8] = true := by decide +kernel
theorem s19_9 : slab false (cut 19 ds0) (share 1 0 deepFar) 19 [9] = true := by decide +kernel
theorem s19_10 : slab false (cut 19 ds0) (share 1 0 deepFar) 19 [10] = true := by decide +kernel
theorem s19_11 : slab false (cut 19 ds0) (share 1 0 deepFar) 19 [11] = true := by decide +kernel
theorem s19_12 : slab false (cut 19 ds0) (share 1 0 deepFar) 19 [12] = true := by decide +kernel
theorem s19_13 : slab false (cut 19 ds0) (share 1 0 deepFar) 19 [13] = true := by decide +kernel
theorem s19_14 : slab false (cut 19 ds0) (share 1 0 deepFar) 19 [14] = true := by decide +kernel
theorem s19_15 : slab false (cut 19 ds0) (share 1 0 deepFar) 19 [15] = true := by decide +kernel
theorem s19_16 : slab false (cut 19 ds0) (share 1 0 deepFar) 19 [16] = true := by decide +kernel
theorem s19_17 : slab false (cut 19 ds0) (share 1 0 deepFar) 19 [17] = true := by decide +kernel
theorem s19_18 : slab false (cut 19 ds0) (share 1 0 deepFar) 19 [18] = true := by decide +kernel
theorem s19_19 : slab false (cut 19 ds0) (share 1 0 deepFar) 19 [19] = true := by decide +kernel
theorem s19_20 : slab false (cut 19 ds0) (share 1 0 deepFar) 19 [20] = true := by decide +kernel
theorem s19_21 : slab false (cut 19 ds0) (share 1 0 deepFar) 19 [21] = true := by decide +kernel
theorem s19_22 : slab false (cut 19 ds0) (share 1 0 deepFar) 19 [22] = true := by decide +kernel
theorem s19_23 : slab false (cut 19 ds0) (share 1 0 deepFar) 19 [23] = true := by decide +kernel
theorem s19_24 : slab false (cut 19 ds0) (share 1 0 deepFar) 19 [24] = true := by decide +kernel
theorem s19_25 : slab false (cut 19 ds0) (share 1 0 deepFar) 19 [25] = true := by decide +kernel
theorem s19_26 : slab false (cut 19 ds0) (share 1 0 deepFar) 19 [26] = true := by decide +kernel
theorem s19_27 : slab false (cut 19 ds0) (share 1 0 deepFar) 19 [27] = true := by decide +kernel
theorem s19_28 : slab false (cut 19 ds0) (share 1 0 deepFar) 19 [28] = true := by decide +kernel
theorem s19_29 : slab false (cut 19 ds0) (share 1 0 deepFar) 19 [29] = true := by decide +kernel
theorem s19_30 : slab false (cut 19 ds0) (share 1 0 deepFar) 19 [30] = true := by decide +kernel
theorem s19_31 : slab false (cut 19 ds0) (share 1 0 deepFar) 19 [31] = true := by decide +kernel
theorem sweep19 : ∀ p < 32, Swept false (cut 19 ds0) deepFar 19 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s19_0)) (.one s19_1)) (.one s19_2)) (.one s19_3)) (.one s19_4)) (.one s19_5)) (.one s19_6)) (.one s19_7)) (.one s19_8)) (.one s19_9)) (.one s19_10)) (.one s19_11)) (.one s19_12)) (.one s19_13)) (.one s19_14)) (.one s19_15)) (.one s19_16)) (.one s19_17)) (.one s19_18)) (.one s19_19)) (.one s19_20)) (.one s19_21)) (.one s19_22)) (.one s19_23)) (.one s19_24)) (.one s19_25)) (.one s19_26)) (.one s19_27)) (.one s19_28)) (.one s19_29)) (.one s19_30)) (.one s19_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 19 ds0) deepFar 19 p) p (Nat.zero_le p) hp
theorem s20_0 : slab false (cut 20 ds0) (share 1 0 deepFar) 20 [0] = true := by decide +kernel
theorem s20_1 : slab false (cut 20 ds0) (share 1 0 deepFar) 20 [1] = true := by decide +kernel
theorem s20_2 : slab false (cut 20 ds0) (share 1 0 deepFar) 20 [2] = true := by decide +kernel
theorem s20_3 : slab false (cut 20 ds0) (share 1 0 deepFar) 20 [3] = true := by decide +kernel
theorem s20_4 : slab false (cut 20 ds0) (share 1 0 deepFar) 20 [4] = true := by decide +kernel
theorem s20_5 : slab false (cut 20 ds0) (share 1 0 deepFar) 20 [5] = true := by decide +kernel
theorem s20_6 : slab false (cut 20 ds0) (share 1 0 deepFar) 20 [6] = true := by decide +kernel
theorem s20_7 : slab false (cut 20 ds0) (share 1 0 deepFar) 20 [7] = true := by decide +kernel
theorem s20_8 : slab false (cut 20 ds0) (share 1 0 deepFar) 20 [8] = true := by decide +kernel
theorem s20_9 : slab false (cut 20 ds0) (share 1 0 deepFar) 20 [9] = true := by decide +kernel
theorem s20_10 : slab false (cut 20 ds0) (share 1 0 deepFar) 20 [10] = true := by decide +kernel
theorem s20_11 : slab false (cut 20 ds0) (share 1 0 deepFar) 20 [11] = true := by decide +kernel
theorem s20_12 : slab false (cut 20 ds0) (share 1 0 deepFar) 20 [12] = true := by decide +kernel
theorem s20_13 : slab false (cut 20 ds0) (share 1 0 deepFar) 20 [13] = true := by decide +kernel
theorem s20_14 : slab false (cut 20 ds0) (share 1 0 deepFar) 20 [14] = true := by decide +kernel
theorem s20_15 : slab false (cut 20 ds0) (share 1 0 deepFar) 20 [15] = true := by decide +kernel
theorem s20_16 : slab false (cut 20 ds0) (share 1 0 deepFar) 20 [16] = true := by decide +kernel
theorem s20_17 : slab false (cut 20 ds0) (share 1 0 deepFar) 20 [17] = true := by decide +kernel
theorem s20_18 : slab false (cut 20 ds0) (share 1 0 deepFar) 20 [18] = true := by decide +kernel
theorem s20_19 : slab false (cut 20 ds0) (share 1 0 deepFar) 20 [19] = true := by decide +kernel
theorem s20_20 : slab false (cut 20 ds0) (share 1 0 deepFar) 20 [20] = true := by decide +kernel
theorem s20_21 : slab false (cut 20 ds0) (share 1 0 deepFar) 20 [21] = true := by decide +kernel
theorem s20_22 : slab false (cut 20 ds0) (share 1 0 deepFar) 20 [22] = true := by decide +kernel
theorem s20_23 : slab false (cut 20 ds0) (share 1 0 deepFar) 20 [23] = true := by decide +kernel
theorem s20_24 : slab false (cut 20 ds0) (share 1 0 deepFar) 20 [24] = true := by decide +kernel
theorem s20_25 : slab false (cut 20 ds0) (share 1 0 deepFar) 20 [25] = true := by decide +kernel
theorem s20_26 : slab false (cut 20 ds0) (share 1 0 deepFar) 20 [26] = true := by decide +kernel
theorem s20_27 : slab false (cut 20 ds0) (share 1 0 deepFar) 20 [27] = true := by decide +kernel
theorem s20_28 : slab false (cut 20 ds0) (share 1 0 deepFar) 20 [28] = true := by decide +kernel
theorem s20_29 : slab false (cut 20 ds0) (share 1 0 deepFar) 20 [29] = true := by decide +kernel
theorem s20_30 : slab false (cut 20 ds0) (share 1 0 deepFar) 20 [30] = true := by decide +kernel
theorem s20_31 : slab false (cut 20 ds0) (share 1 0 deepFar) 20 [31] = true := by decide +kernel
theorem sweep20 : ∀ p < 32, Swept false (cut 20 ds0) deepFar 20 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s20_0)) (.one s20_1)) (.one s20_2)) (.one s20_3)) (.one s20_4)) (.one s20_5)) (.one s20_6)) (.one s20_7)) (.one s20_8)) (.one s20_9)) (.one s20_10)) (.one s20_11)) (.one s20_12)) (.one s20_13)) (.one s20_14)) (.one s20_15)) (.one s20_16)) (.one s20_17)) (.one s20_18)) (.one s20_19)) (.one s20_20)) (.one s20_21)) (.one s20_22)) (.one s20_23)) (.one s20_24)) (.one s20_25)) (.one s20_26)) (.one s20_27)) (.one s20_28)) (.one s20_29)) (.one s20_30)) (.one s20_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 20 ds0) deepFar 20 p) p (Nat.zero_le p) hp
theorem s21_0 : slab false (cut 21 ds0) (share 1 0 deepFar) 21 [0] = true := by decide +kernel
theorem s21_1 : slab false (cut 21 ds0) (share 1 0 deepFar) 21 [1] = true := by decide +kernel
theorem s21_2 : slab false (cut 21 ds0) (share 1 0 deepFar) 21 [2] = true := by decide +kernel
theorem s21_3 : slab false (cut 21 ds0) (share 1 0 deepFar) 21 [3] = true := by decide +kernel
theorem s21_4 : slab false (cut 21 ds0) (share 1 0 deepFar) 21 [4] = true := by decide +kernel
theorem s21_5 : slab false (cut 21 ds0) (share 1 0 deepFar) 21 [5] = true := by decide +kernel
theorem s21_6 : slab false (cut 21 ds0) (share 1 0 deepFar) 21 [6] = true := by decide +kernel
theorem s21_7 : slab false (cut 21 ds0) (share 1 0 deepFar) 21 [7] = true := by decide +kernel
theorem s21_8 : slab false (cut 21 ds0) (share 1 0 deepFar) 21 [8] = true := by decide +kernel
theorem s21_9 : slab false (cut 21 ds0) (share 1 0 deepFar) 21 [9] = true := by decide +kernel
theorem s21_10 : slab false (cut 21 ds0) (share 1 0 deepFar) 21 [10] = true := by decide +kernel
theorem s21_11 : slab false (cut 21 ds0) (share 1 0 deepFar) 21 [11] = true := by decide +kernel
theorem s21_12 : slab false (cut 21 ds0) (share 1 0 deepFar) 21 [12] = true := by decide +kernel
theorem s21_13 : slab false (cut 21 ds0) (share 1 0 deepFar) 21 [13] = true := by decide +kernel
theorem s21_14 : slab false (cut 21 ds0) (share 1 0 deepFar) 21 [14] = true := by decide +kernel
theorem s21_15 : slab false (cut 21 ds0) (share 1 0 deepFar) 21 [15] = true := by decide +kernel
theorem s21_16 : slab false (cut 21 ds0) (share 1 0 deepFar) 21 [16] = true := by decide +kernel
theorem s21_17 : slab false (cut 21 ds0) (share 1 0 deepFar) 21 [17] = true := by decide +kernel
theorem s21_18 : slab false (cut 21 ds0) (share 1 0 deepFar) 21 [18] = true := by decide +kernel
theorem s21_19 : slab false (cut 21 ds0) (share 1 0 deepFar) 21 [19] = true := by decide +kernel
theorem s21_20 : slab false (cut 21 ds0) (share 1 0 deepFar) 21 [20] = true := by decide +kernel
theorem s21_21 : slab false (cut 21 ds0) (share 1 0 deepFar) 21 [21] = true := by decide +kernel
theorem s21_22 : slab false (cut 21 ds0) (share 1 0 deepFar) 21 [22] = true := by decide +kernel
theorem s21_23 : slab false (cut 21 ds0) (share 1 0 deepFar) 21 [23] = true := by decide +kernel
theorem s21_24 : slab false (cut 21 ds0) (share 1 0 deepFar) 21 [24] = true := by decide +kernel
theorem s21_25 : slab false (cut 21 ds0) (share 1 0 deepFar) 21 [25] = true := by decide +kernel
theorem s21_26 : slab false (cut 21 ds0) (share 1 0 deepFar) 21 [26] = true := by decide +kernel
theorem s21_27 : slab false (cut 21 ds0) (share 1 0 deepFar) 21 [27] = true := by decide +kernel
theorem s21_28 : slab false (cut 21 ds0) (share 1 0 deepFar) 21 [28] = true := by decide +kernel
theorem s21_29 : slab false (cut 21 ds0) (share 1 0 deepFar) 21 [29] = true := by decide +kernel
theorem s21_30 : slab false (cut 21 ds0) (share 1 0 deepFar) 21 [30] = true := by decide +kernel
theorem s21_31 : slab false (cut 21 ds0) (share 1 0 deepFar) 21 [31] = true := by decide +kernel
theorem sweep21 : ∀ p < 32, Swept false (cut 21 ds0) deepFar 21 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s21_0)) (.one s21_1)) (.one s21_2)) (.one s21_3)) (.one s21_4)) (.one s21_5)) (.one s21_6)) (.one s21_7)) (.one s21_8)) (.one s21_9)) (.one s21_10)) (.one s21_11)) (.one s21_12)) (.one s21_13)) (.one s21_14)) (.one s21_15)) (.one s21_16)) (.one s21_17)) (.one s21_18)) (.one s21_19)) (.one s21_20)) (.one s21_21)) (.one s21_22)) (.one s21_23)) (.one s21_24)) (.one s21_25)) (.one s21_26)) (.one s21_27)) (.one s21_28)) (.one s21_29)) (.one s21_30)) (.one s21_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 21 ds0) deepFar 21 p) p (Nat.zero_le p) hp

theorem sweeps10 : ∀ e, 19 ≤ e → e < 22 → ∀ p < 32, Swept false (cut e ds0) deepFar e p :=
  rows_add (rows_add (rows_add (rows_none 19) sweep19) sweep20) sweep21

end AsIf.Y0
