import AsIf.MathCore.Y0Far

/-! The sweep of `y0f` from 8 on: the inputs `M*2^(e-20)` for `88 ≤ e < 91`. -/

namespace AsIf.Y0
open MathCore BesselJ

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem s88_0 : slab false (cut 88 ds0) (share 1 0 deepFar) 88 [0] = true := by decide +kernel
theorem s88_1 : slab false (cut 88 ds0) (share 1 0 deepFar) 88 [1] = true := by decide +kernel
theorem s88_2 : slab false (cut 88 ds0) (share 1 0 deepFar) 88 [2] = true := by decide +kernel
theorem s88_3 : slab false (cut 88 ds0) (share 1 0 deepFar) 88 [3] = true := by decide +kernel
theorem s88_4 : slab false (cut 88 ds0) (share 1 0 deepFar) 88 [4] = true := by decide +kernel
theorem s88_5 : slab false (cut 88 ds0) (share 1 0 deepFar) 88 [5] = true := by decide +kernel
theorem s88_6 : slab false (cut 88 ds0) (share 1 0 deepFar) 88 [6] = true := by decide +kernel
theorem s88_7 : slab false (cut 88 ds0) (share 1 0 deepFar) 88 [7] = true := by decide +kernel
theorem s88_8 : slab false (cut 88 ds0) (share 1 0 deepFar) 88 [8] = true := by decide +kernel
theorem s88_9 : slab false (cut 88 ds0) (share 1 0 deepFar) 88 [9] = true := by decide +kernel
theorem s88_10 : slab false (cut 88 ds0) (share 1 0 deepFar) 88 [10] = true := by decide +kernel
theorem s88_11 : slab false (cut 88 ds0) (share 1 0 deepFar) 88 [11] = true := by decide +kernel
theorem s88_12 : slab false (cut 88 ds0) (share 1 0 deepFar) 88 [12] = true := by decide +kernel
theorem s88_13 : slab false (cut 88 ds0) (share 1 0 deepFar) 88 [13] = true := by decide +kernel
theorem s88_14 : slab false (cut 88 ds0) (share 1 0 deepFar) 88 [14] = true := by decide +kernel
theorem s88_15 : slab false (cut 88 ds0) (share 1 0 deepFar) 88 [15] = true := by decide +kernel
theorem s88_16 : slab false (cut 88 ds0) (share 1 0 deepFar) 88 [16] = true := by decide +kernel
theorem s88_17 : slab false (cut 88 ds0) (share 1 0 deepFar) 88 [17] = true := by decide +kernel
theorem s88_18 : slab false (cut 88 ds0) (share 1 0 deepFar) 88 [18] = true := by decide +kernel
theorem s88_19 : slab false (cut 88 ds0) (share 1 0 deepFar) 88 [19] = true := by decide +kernel
theorem s88_20 : slab false (cut 88 ds0) (share 1 0 deepFar) 88 [20] = true := by decide +kernel
theorem s88_21 : slab false (cut 88 ds0) (share 1 0 deepFar) 88 [21] = true := by decide +kernel
theorem s88_22 : slab false (cut 88 ds0) (share 1 0 deepFar) 88 [22] = true := by decide +kernel
theorem s88_23 : slab false (cut 88 ds0) (share 1 0 deepFar) 88 [23] = true := by decide +kernel
theorem s88_24 : slab false (cut 88 ds0) (share 1 0 deepFar) 88 [24] = true := by decide +kernel
theorem s88_25 : slab false (cut 88 ds0) (share 1 0 deepFar) 88 [25] = true := by decide +kernel
theorem s88_26 : slab false (cut 88 ds0) (share 1 0 deepFar) 88 [26] = true := by decide +kernel
theorem s88_27 : slab false (cut 88 ds0) (share 1 0 deepFar) 88 [27] = true := by decide +kernel
theorem s88_28 : slab false (cut 88 ds0) (share 1 0 deepFar) 88 [28] = true := by decide +kernel
theorem s88_29 : slab false (cut 88 ds0) (share 1 0 deepFar) 88 [29] = true := by decide +kernel
theorem s88_30 : slab false (cut 88 ds0) (share 1 0 deepFar) 88 [30] = true := by decide +kernel
theorem s88_31 : slab false (cut 88 ds0) (share 1 0 deepFar) 88 [31] = true := by decide +kernel
theorem sweep88 : ∀ p < 32, Swept false (cut 88 ds0) deepFar 88 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s88_0)) (.one s88_1)) (.one s88_2)) (.one s88_3)) (.one s88_4)) (.one s88_5)) (.one s88_6)) (.one s88_7)) (.one s88_8)) (.one s88_9)) (.one s88_10)) (.one s88_11)) (.one s88_12)) (.one s88_13)) (.one s88_14)) (.one s88_15)) (.one s88_16)) (.one s88_17)) (.one s88_18)) (.one s88_19)) (.one s88_20)) (.one s88_21)) (.one s88_22)) (.one s88_23)) (.one s88_24)) (.one s88_25)) (.one s88_26)) (.one s88_27)) (.one s88_28)) (.one s88_29)) (.one s88_30)) (.one s88_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 88 ds0) deepFar 88 p) p (Nat.zero_le p) hp
theorem s89_0 : slab false (cut 89 ds0) (share 1 0 deepFar) 89 [0] = true := by decide +kernel
theorem s89_1 : slab false (cut 89 ds0) (share 1 0 deepFar) 89 [1] = true := by decide +kernel
theorem s89_2 : slab false (cut 89 ds0) (share 1 0 deepFar) 89 [2] = true := by decide +kernel
theorem s89_3 : slab false (cut 89 ds0) (share 1 0 deepFar) 89 [3] = true := by decide +kernel
theorem s89_4 : slab false (cut 89 ds0) (share 1 0 deepFar) 89 [4] = true := by decide +kernel
theorem s89_5 : slab false (cut 89 ds0) (share 1 0 deepFar) 89 [5] = true := by decide +kernel
theorem s89_6 : slab false (cut 89 ds0) (share 1 0 deepFar) 89 [6] = true := by decide +kernel
theorem s89_7 : slab false (cut 89 ds0) (share 1 0 deepFar) 89 [7] = true := by decide +kernel
theorem s89_8 : slab false (cut 89 ds0) (share 1 0 deepFar) 89 [8] = true := by decide +kernel
theorem s89_9 : slab false (cut 89 ds0) (share 1 0 deepFar) 89 [9] = true := by decide +kernel
theorem s89_10 : slab false (cut 89 ds0) (share 1 0 deepFar) 89 [10] = true := by decide +kernel
theorem s89_11 : slab false (cut 89 ds0) (share 1 0 deepFar) 89 [11] = true := by decide +kernel
theorem s89_12 : slab false (cut 89 ds0) (share 1 0 deepFar) 89 [12] = true := by decide +kernel
theorem s89_13 : slab false (cut 89 ds0) (share 1 0 deepFar) 89 [13] = true := by decide +kernel
theorem s89_14 : slab false (cut 89 ds0) (share 1 0 deepFar) 89 [14] = true := by decide +kernel
theorem s89_15 : slab false (cut 89 ds0) (share 1 0 deepFar) 89 [15] = true := by decide +kernel
theorem s89_16 : slab false (cut 89 ds0) (share 1 0 deepFar) 89 [16] = true := by decide +kernel
theorem s89_17 : slab false (cut 89 ds0) (share 1 0 deepFar) 89 [17] = true := by decide +kernel
theorem s89_18 : slab false (cut 89 ds0) (share 1 0 deepFar) 89 [18] = true := by decide +kernel
theorem s89_19 : slab false (cut 89 ds0) (share 1 0 deepFar) 89 [19] = true := by decide +kernel
theorem s89_20 : slab false (cut 89 ds0) (share 1 0 deepFar) 89 [20] = true := by decide +kernel
theorem s89_21 : slab false (cut 89 ds0) (share 1 0 deepFar) 89 [21] = true := by decide +kernel
theorem s89_22 : slab false (cut 89 ds0) (share 1 0 deepFar) 89 [22] = true := by decide +kernel
theorem s89_23 : slab false (cut 89 ds0) (share 1 0 deepFar) 89 [23] = true := by decide +kernel
theorem s89_24 : slab false (cut 89 ds0) (share 1 0 deepFar) 89 [24] = true := by decide +kernel
theorem s89_25 : slab false (cut 89 ds0) (share 1 0 deepFar) 89 [25] = true := by decide +kernel
theorem s89_26 : slab false (cut 89 ds0) (share 1 0 deepFar) 89 [26] = true := by decide +kernel
theorem s89_27 : slab false (cut 89 ds0) (share 1 0 deepFar) 89 [27] = true := by decide +kernel
theorem s89_28 : slab false (cut 89 ds0) (share 1 0 deepFar) 89 [28] = true := by decide +kernel
theorem s89_29 : slab false (cut 89 ds0) (share 1 0 deepFar) 89 [29] = true := by decide +kernel
theorem s89_30 : slab false (cut 89 ds0) (share 1 0 deepFar) 89 [30] = true := by decide +kernel
theorem s89_31 : slab false (cut 89 ds0) (share 1 0 deepFar) 89 [31] = true := by decide +kernel
theorem sweep89 : ∀ p < 32, Swept false (cut 89 ds0) deepFar 89 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s89_0)) (.one s89_1)) (.one s89_2)) (.one s89_3)) (.one s89_4)) (.one s89_5)) (.one s89_6)) (.one s89_7)) (.one s89_8)) (.one s89_9)) (.one s89_10)) (.one s89_11)) (.one s89_12)) (.one s89_13)) (.one s89_14)) (.one s89_15)) (.one s89_16)) (.one s89_17)) (.one s89_18)) (.one s89_19)) (.one s89_20)) (.one s89_21)) (.one s89_22)) (.one s89_23)) (.one s89_24)) (.one s89_25)) (.one s89_26)) (.one s89_27)) (.one s89_28)) (.one s89_29)) (.one s89_30)) (.one s89_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 89 ds0) deepFar 89 p) p (Nat.zero_le p) hp
theorem s90_0 : slab false (cut 90 ds0) (share 1 0 deepFar) 90 [0] = true := by decide +kernel
theorem s90_1 : slab false (cut 90 ds0) (share 1 0 deepFar) 90 [1] = true := by decide +kernel
theorem s90_2 : slab false (cut 90 ds0) (share 1 0 deepFar) 90 [2] = true := by decide +kernel
theorem s90_3 : slab false (cut 90 ds0) (share 1 0 deepFar) 90 [3] = true := by decide +kernel
theorem s90_4 : slab false (cut 90 ds0) (share 1 0 deepFar) 90 [4] = true := by decide +kernel
theorem s90_5 : slab false (cut 90 ds0) (share 1 0 deepFar) 90 [5] = true := by decide +kernel
theorem s90_6 : slab false (cut 90 ds0) (share 1 0 deepFar) 90 [6] = true := by decide +kernel
theorem s90_7 : slab false (cut 90 ds0) (share 1 0 deepFar) 90 [7] = true := by decide +kernel
theorem s90_8 : slab false (cut 90 ds0) (share 1 0 deepFar) 90 [8] = true := by decide +kernel
theorem s90_9 : slab false (cut 90 ds0) (share 1 0 deepFar) 90 [9] = true := by decide +kernel
theorem s90_10 : slab false (cut 90 ds0) (share 1 0 deepFar) 90 [10] = true := by decide +kernel
theorem s90_11 : slab false (cut 90 ds0) (share 1 0 deepFar) 90 [11] = true := by decide +kernel
theorem s90_12 : slab false (cut 90 ds0) (share 1 0 deepFar) 90 [12] = true := by decide +kernel
theorem s90_13 : slab false (cut 90 ds0) (share 1 0 deepFar) 90 [13] = true := by decide +kernel
theorem s90_14 : slab false (cut 90 ds0) (share 1 0 deepFar) 90 [14] = true := by decide +kernel
theorem s90_15 : slab false (cut 90 ds0) (share 1 0 deepFar) 90 [15] = true := by decide +kernel
theorem s90_16 : slab false (cut 90 ds0) (share 1 0 deepFar) 90 [16] = true := by decide +kernel
theorem s90_17 : slab false (cut 90 ds0) (share 1 0 deepFar) 90 [17] = true := by decide +kernel
theorem s90_18 : slab false (cut 90 ds0) (share 1 0 deepFar) 90 [18] = true := by decide +kernel
theorem s90_19 : slab false (cut 90 ds0) (share 1 0 deepFar) 90 [19] = true := by decide +kernel
theorem s90_20 : slab false (cut 90 ds0) (share 1 0 deepFar) 90 [20] = true := by decide +kernel
theorem s90_21 : slab false (cut 90 ds0) (share 1 0 deepFar) 90 [21] = true := by decide +kernel
theorem s90_22 : slab false (cut 90 ds0) (share 1 0 deepFar) 90 [22] = true := by decide +kernel
theorem s90_23 : slab false (cut 90 ds0) (share 1 0 deepFar) 90 [23] = true := by decide +kernel
theorem s90_24 : slab false (cut 90 ds0) (share 1 0 deepFar) 90 [24] = true := by decide +kernel
theorem s90_25 : slab false (cut 90 ds0) (share 1 0 deepFar) 90 [25] = true := by decide +kernel
theorem s90_26 : slab false (cut 90 ds0) (share 1 0 deepFar) 90 [26] = true := by decide +kernel
theorem s90_27 : slab false (cut 90 ds0) (share 1 0 deepFar) 90 [27] = true := by decide +kernel
theorem s90_28 : slab false (cut 90 ds0) (share 1 0 deepFar) 90 [28] = true := by decide +kernel
theorem s90_29 : slab false (cut 90 ds0) (share 1 0 deepFar) 90 [29] = true := by decide +kernel
theorem s90_30 : slab false (cut 90 ds0) (share 1 0 deepFar) 90 [30] = true := by decide +kernel
theorem s90_31 : slab false (cut 90 ds0) (share 1 0 deepFar) 90 [31] = true := by decide +kernel
theorem sweep90 : ∀ p < 32, Swept false (cut 90 ds0) deepFar 90 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s90_0)) (.one s90_1)) (.one s90_2)) (.one s90_3)) (.one s90_4)) (.one s90_5)) (.one s90_6)) (.one s90_7)) (.one s90_8)) (.one s90_9)) (.one s90_10)) (.one s90_11)) (.one s90_12)) (.one s90_13)) (.one s90_14)) (.one s90_15)) (.one s90_16)) (.one s90_17)) (.one s90_18)) (.one s90_19)) (.one s90_20)) (.one s90_21)) (.one s90_22)) (.one s90_23)) (.one s90_24)) (.one s90_25)) (.one s90_26)) (.one s90_27)) (.one s90_28)) (.one s90_29)) (.one s90_30)) (.one s90_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 90 ds0) deepFar 90 p) p (Nat.zero_le p) hp

theorem sweeps33 : ∀ e, 88 ≤ e → e < 91 → ∀ p < 32, Swept false (cut e ds0) deepFar e p :=
  rows_add (rows_add (rows_add (rows_none 88) sweep88) sweep89) sweep90

end AsIf.Y0
