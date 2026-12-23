import AsIf.MathCore.Y0Far

/-! The sweep of `y0f` from 8 on: the inputs `M*2^(e-20)` for `73 ≤ e < 76`. -/

namespace AsIf.Y0
open MathCore BesselJ

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem s73_0 : slab false (cut 73 ds0) (share 1 0 deepFar) 73 [0] = true := by decide +kernel
theorem s73_1 : slab false (cut 73 ds0) (share 1 0 deepFar) 73 [1] = true := by decide +kernel
theorem s73_2 : slab false (cut 73 ds0) (share 1 0 deepFar) 73 [2] = true := by decide +kernel
theorem s73_3 : slab false (cut 73 ds0) (share 1 0 deepFar) 73 [3] = true := by decide +kernel
theorem s73_4 : slab false (cut 73 ds0) (share 1 0 deepFar) 73 [4] = true := by decide +kernel
theorem s73_5 : slab false (cut 73 ds0) (share 1 0 deepFar) 73 [5] = true := by decide +kernel
theorem s73_6 : slab false (cut 73 ds0) (share 1 0 deepFar) 73 [6] = true := by decide +kernel
theorem s73_7 : slab false (cut 73 ds0) (share 1 0 deepFar) 73 [7] = true := by decide +kernel
theorem s73_8 : slab false (cut 73 ds0) (share 1 0 deepFar) 73 [8] = true := by decide +kernel
theorem s73_9 : slab false (cut 73 ds0) (share 1 0 deepFar) 73 [9] = true := by decide +kernel
theorem s73_10 : slab false (cut 73 ds0) (share 1 0 deepFar) 73 [10] = true := by decide +kernel
theorem s73_11 : slab false (cut 73 ds0) (share 1 0 deepFar) 73 [11] = true := by decide +kernel
theorem s73_12 : slab false (cut 73 ds0) (share 1 0 deepFar) 73 [12] = true := by decide +kernel
theorem s73_13 : slab false (cut 73 ds0) (share 1 0 deepFar) 73 [13] = true := by decide +kernel
theorem s73_14 : slab false (cut 73 ds0) (share 1 0 deepFar) 73 [14] = true := by decide +kernel
theorem s73_15 : slab false (cut 73 ds0) (share 1 0 deepFar) 73 [15] = true := by decide +kernel
theorem s73_16 : slab false (cut 73 ds0) (share 1 0 deepFar) 73 [16] = true := by decide +kernel
theorem s73_17 : slab false (cut 73 ds0) (share 1 0 deepFar) 73 [17] = true := by decide +kernel
theorem s73_18 : slab false (cut 73 ds0) (share 1 0 deepFar) 73 [18] = true := by decide +kernel
theorem s73_19 : slab false (cut 73 ds0) (share 1 0 deepFar) 73 [19] = true := by decide +kernel
theorem s73_20 : slab false (cut 73 ds0) (share 1 0 deepFar) 73 [20] = true := by decide +kernel
theorem s73_21 : slab false (cut 73 ds0) (share 1 0 deepFar) 73 [21] = true := by decide +kernel
theorem s73_22 : slab false (cut 73 ds0) (share 1 0 deepFar) 73 [22] = true := by decide +kernel
theorem s73_23 : slab false (cut 73 ds0) (share 1 0 deepFar) 73 [23] = true := by decide +kernel
theorem s73_24 : slab false (cut 73 ds0) (share 1 0 deepFar) 73 [24] = true := by decide +kernel
theorem s73_25 : slab false (cut 73 ds0) (share 1 0 deepFar) 73 [25] = true := by decide +kernel
theorem s73_26 : slab false (cut 73 ds0) (share 1 0 deepFar) 73 [26] = true := by decide +kernel
theorem s73_27 : slab false (cut 73 ds0) (share 1 0 deepFar) 73 [27] = true := by decide +kernel
theorem s73_28 : slab false (cut 73 ds0) (share 1 0 deepFar) 73 [28] = true := by decide +kernel
theorem s73_29 : slab false (cut 73 ds0) (share 1 0 deepFar) 73 [29] = true := by decide +kernel
theorem s73_30 : slab false (cut 73 ds0) (share 1 0 deepFar) 73 [30] = true := by decide +kernel
theorem s73_31 : slab false (cut 73 ds0) (share 1 0 deepFar) 73 [31] = true := by decide +kernel
theorem sweep73 : ∀ p < 32, Swept false (cut 73 ds0) deepFar 73 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s73_0)) (.one s73_1)) (.one s73_2)) (.one s73_3)) (.one s73_4)) (.one s73_5)) (.one s73_6)) (.one s73_7)) (.one s73_8)) (.one s73_9)) (.one s73_10)) (.one s73_11)) (.one s73_12)) (.one s73_13)) (.one s73_14)) (.one s73_15)) (.one s73_16)) (.one s73_17)) (.one s73_18)) (.one s73_19)) (.one s73_20)) (.one s73_21)) (.one s73_22)) (.one s73_23)) (.one s73_24)) (.one s73_25)) (.one s73_26)) (.one s73_27)) (.one s73_28)) (.one s73_29)) (.one s73_30)) (.one s73_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 73 ds0) deepFar 73 p) p (Nat.zero_le p) hp
theorem s74_0 : slab false (cut 74 ds0) (share 1 0 deepFar) 74 [0] = true := by decide +kernel
theorem s74_1 : slab false (cut 74 ds0) (share 1 0 deepFar) 74 [1] = true := by decide +kernel
theorem s74_2 : slab false (cut 74 ds0) (share 1 0 deepFar) 74 [2] = true := by decide +kernel
theorem s74_3 : slab false (cut 74 ds0) (share 1 0 deepFar) 74 [3] = true := by decide +kernel
theorem s74_4 : slab false (cut 74 ds0) (share 1 0 deepFar) 74 [4] = true := by decide +kernel
theorem s74_5 : slab false (cut 74 ds0) (share 1 0 deepFar) 74 [5] = true := by decide +kernel
theorem s74_6 : slab false (cut 74 ds0) (share 1 0 deepFar) 74 [6] = true := by decide +kernel
theorem s74_7 : slab false (cut 74 ds0) (share 1 0 deepFar) 74 [7] = true := by decide +kernel
theorem s74_8 : slab false (cut 74 ds0) (share 1 0 deepFar) 74 [8] = true := by decide +kernel
theorem s74_9 : slab false (cut 74 ds0) (share 1 0 deepFar) 74 [9] = true := by decide +kernel
theorem s74_10 : slab false (cut 74 ds0) (share 1 0 deepFar) 74 [10] = true := by decide +kernel
theorem s74_11 : slab false (cut 74 ds0) (share 1 0 deepFar) 74 [11] = true := by decide +kernel
theorem s74_12 : slab false (cut 74 ds0) (share 1 0 deepFar) 74 [12] = true := by decide +kernel
theorem s74_13 : slab false (cut 74 ds0) (share 1 0 deepFar) 74 [13] = true := by decide +kernel
theorem s74_14 : slab false (cut 74 ds0) (share 1 0 deepFar) 74 [14] = true := by decide +kernel
theorem s74_15 : slab false (cut 74 ds0) (share 1 0 deepFar) 74 [15] = true := by decide +kernel
theorem s74_16 : slab false (cut 74 ds0) (share 1 0 deepFar) 74 [16] = true := by decide +kernel
theorem s74_17 : slab false (cut 74 ds0) (share 1 0 deepFar) 74 [17] = true := by decide +kernel
theorem s74_18 : slab false (cut 74 ds0) (share 1 0 deepFar) 74 [18] = true := by decide +kernel
theorem s74_19 : slab false (cut 74 ds0) (share 1 0 deepFar) 74 [19] = true := by decide +kernel
theorem s74_20 : slab false (cut 74 ds0) (share 1 0 deepFar) 74 [20] = true := by decide +kernel
theorem s74_21 : slab false (cut 74 ds0) (share 1 0 deepFar) 74 [21] = true := by decide +kernel
theorem s74_22 : slab false (cut 74 ds0) (share 1 0 deepFar) 74 [22] = true := by decide +kernel
theorem s74_23 : slab false (cut 74 ds0) (share 1 0 deepFar) 74 [23] = true := by decide +kernel
theorem s74_24 : slab false (cut 74 ds0) (share 1 0 deepFar) 74 [24] = true := by decide +kernel
theorem s74_25 : slab false (cut 74 ds0) (share 1 0 deepFar) 74 [25] = true := by decide +kernel
theorem s74_26 : slab false (cut 74 ds0) (share 1 0 deepFar) 74 [26] = true := by decide +kernel
theorem s74_27 : slab false (cut 74 ds0) (share 1 0 deepFar) 74 [27] = true := by decide +kernel
theorem s74_28 : slab false (cut 74 ds0) (share 1 0 deepFar) 74 [28] = true := by decide +kernel
theorem s74_29 : slab false (cut 74 ds0) (share 1 0 deepFar) 74 [29] = true := by decide +kernel
theorem s74_30 : slab false (cut 74 ds0) (share 1 0 deepFar) 74 [30] = true := by decide +kernel
theorem s74_31 : slab false (cut 74 ds0) (share 1 0 deepFar) 74 [31] = true := by decide +kernel
theorem sweep74 : ∀ p < 32, Swept false (cut 74 ds0) deepFar 74 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s74_0)) (.one s74_1)) (.one s74_2)) (.one s74_3)) (.one s74_4)) (.one s74_5)) (.one s74_6)) (.one s74_7)) (.one s74_8)) (.one s74_9)) (.one s74_10)) (.one s74_11)) (.one s74_12)) (.one s74_13)) (.one s74_14)) (.one s74_15)) (.one s74_16)) (.one s74_17)) (.one s74_18)) (.one s74_19)) (.one s74_20)) (.one s74_21)) (.one s74_22)) (.one s74_23)) (.one s74_24)) (.one s74_25)) (.one s74_26)) (.one s74_27)) (.one s74_28)) (.one s74_29)) (.one s74_30)) (.one s74_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 74 ds0) deepFar 74 p) p (Nat.zero_le p) hp
theorem s75_0 : slab false (cut 75 ds0) (share 1 0 deepFar) 75 [0] = true := by decide +kernel
theorem s75_1 : slab false (cut 75 ds0) (share 1 0 deepFar) 75 [1] = true := by decide +kernel
theorem s75_2 : slab false (cut 75 ds0) (share 1 0 deepFar) 75 [2] = true := by decide +kernel
theorem s75_3 : slab false (cut 75 ds0) (share 1 0 deepFar) 75 [3] = true := by decide +kernel
theorem s75_4 : slab false (cut 75 ds0) (share 1 0 deepFar) 75 [4] = true := by decide +kernel
theorem s75_5 : slab false (cut 75 ds0) (share 1 0 deepFar) 75 [5] = true := by decide +kernel
theorem s75_6 : slab false (cut 75 ds0) (share 1 0 deepFar) 75 [6] = true := by decide +kernel
theorem s75_7 : slab false (cut 75 ds0) (share 1 0 deepFar) 75 [7] = true := by decide +kernel
theorem s75_8 : slab false (cut 75 ds0) (share 1 0 deepFar) 75 [8] = true := by decide +kernel
theorem s75_9 : slab false (cut 75 ds0) (share 1 0 deepFar) 75 [9] = true := by decide +kernel
theorem s75_10 : slab false (cut 75 ds0) (share 1 0 deepFar) 75 [10] = true := by decide +kernel
theorem s75_11 : slab false (cut 75 ds0) (share 1 0 deepFar) 75 [11] = true := by decide +kernel
theorem s75_12 : slab false (cut 75 ds0) (share 1 0 deepFar) 75 [12] = true := by decide +kernel
theorem s75_13 : slab false (cut 75 ds0) (share 1 0 deepFar) 75 [13] = true := by decide +kernel
theorem s75_14 : slab false (cut 75 ds0) (share 1 0 deepFar) 75 [14] = true := by decide +kernel
theorem s75_15 : slab false (cut 75 ds0) (share 1 0 deepFar) 75 [15] = true := by decide +kernel
theorem s75_16 : slab false (cut 75 ds0) (share 1 0 deepFar) 75 [16] = true := by decide +kernel
theorem s75_17 : slab false (cut 75 ds0) (share 1 0 deepFar) 75 [17] = true := by decide +kernel
theorem s75_18 : slab false (cut 75 ds0) (share 1 0 deepFar) 75 [18] = true := by decide +kernel
theorem s75_19 : slab false (cut 75 ds0) (share 1 0 deepFar) 75 [19] = true := by decide +kernel
theorem s75_20 : slab false (cut 75 ds0) (share 1 0 deepFar) 75 [20] = true := by decide +kernel
theorem s75_21 : slab false (cut 75 ds0) (share 1 0 deepFar) 75 [21] = true := by decide +kernel
theorem s75_22 : slab false (cut 75 ds0) (share 1 0 deepFar) 75 [22] = true := by decide +kernel
theorem s75_23 : slab false (cut 75 ds0) (share 1 0 deepFar) 75 [23] = true := by decide +kernel
theorem s75_24 : slab false (cut 75 ds0) (share 1 0 deepFar) 75 [24] = true := by decide +kernel
theorem s75_25 : slab false (cut 75 ds0) (share 1 0 deepFar) 75 [25] = true := by decide +kernel
theorem s75_26 : slab false (cut 75 ds0) (share 1 0 deepFar) 75 [26] = true := by decide +kernel
theorem s75_27 : slab false (cut 75 ds0) (share 1 0 deepFar) 75 [27] = true := by decide +kernel
theorem s75_28 : slab false (cut 75 ds0) (share 1 0 deepFar) 75 [28] = true := by decide +kernel
theorem s75_29 : slab false (cut 75 ds0) (share 1 0 deepFar) 75 [29] = true := by decide +kernel
theorem s75_30 : slab false (cut 75 ds0) (share 1 0 deepFar) 75 [30] = true := by decide +kernel
theorem s75_31 : slab false (cut 75 ds0) (share 1 0 deepFar) 75 [31] = true := by decide +kernel
theorem sweep75 : ∀ p < 32, Swept false (cut 75 ds0) deepFar 75 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s75_0)) (.one s75_1)) (.one s75_2)) (.one s75_3)) (.one s75_4)) (.one s75_5)) (.one s75_6)) (.one s75_7)) (.one s75_8)) (.one s75_9)) (.one s75_10)) (.one s75_11)) (.one s75_12)) (.one s75_13)) (.one s75_14)) (.one s75_15)) (.one s75_16)) (.one s75_17)) (.one s75_18)) (.one s75_19)) (.one s75_20)) (.one s75_21)) (.one s75_22)) (.one s75_23)) (.one s75_24)) (.one s75_25)) (.one s75_26)) (.one s75_27)) (.one s75_28)) (.one s75_29)) (.one s75_30)) (.one s75_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 75 ds0) deepFar 75 p) p (Nat.zero_le p) hp

theorem sweeps28 : ∀ e, 73 ≤ e → e < 76 → ∀ p < 32, Swept false (cut e ds0) deepFar e p :=
  rows_add (rows_add (rows_add (rows_none 73) sweep73) sweep74) sweep75

end AsIf.Y0
