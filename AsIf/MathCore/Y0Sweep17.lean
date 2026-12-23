import AsIf.MathCore.Y0Far

/-! The sweep of `y0f` from 8 on: the inputs `M*2^(e-20)` for `40 ≤ e < 43`. -/

namespace AsIf.Y0
open MathCore BesselJ

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem s40_0 : slab false (cut 40 ds0) (share 1 0 deepFar) 40 [0] = true := by decide +kernel
theorem s40_1 : slab false (cut 40 ds0) (share 1 0 deepFar) 40 [1] = true := by decide +kernel
theorem s40_2 : slab false (cut 40 ds0) (share 1 0 deepFar) 40 [2] = true := by decide +kernel
theorem s40_3 : slab false (cut 40 ds0) (share 1 0 deepFar) 40 [3] = true := by decide +kernel
theorem s40_4 : slab false (cut 40 ds0) (share 1 0 deepFar) 40 [4] = true := by decide +kernel
theorem s40_5 : slab false (cut 40 ds0) (share 1 0 deepFar) 40 [5] = true := by decide +kernel
theorem s40_6 : slab false (cut 40 ds0) (share 1 0 deepFar) 40 [6] = true := by decide +kernel
theorem s40_7 : slab false (cut 40 ds0) (share 1 0 deepFar) 40 [7] = true := by decide +kernel
theorem s40_8 : slab false (cut 40 ds0) (share 1 0 deepFar) 40 [8] = true := by decide +kernel
theorem s40_9 : slab false (cut 40 ds0) (share 1 0 deepFar) 40 [9] = true := by decide +kernel
theorem s40_10 : slab false (cut 40 ds0) (share 1 0 deepFar) 40 [10] = true := by decide +kernel
theorem s40_11 : slab false (cut 40 ds0) (share 1 0 deepFar) 40 [11] = true := by decide +kernel
theorem s40_12 : slab false (cut 40 ds0) (share 1 0 deepFar) 40 [12] = true := by decide +kernel
theorem s40_13 : slab false (cut 40 ds0) (share 1 0 deepFar) 40 [13] = true := by decide +kernel
theorem s40_14 : slab false (cut 40 ds0) (share 1 0 deepFar) 40 [14] = true := by decide +kernel
theorem s40_15 : slab false (cut 40 ds0) (share 1 0 deepFar) 40 [15] = true := by decide +kernel
theorem s40_16 : slab false (cut 40 ds0) (share 1 0 deepFar) 40 [16] = true := by decide +kernel
theorem s40_17 : slab false (cut 40 ds0) (share 1 0 deepFar) 40 [17] = true := by decide +kernel
theorem s40_18 : slab false (cut 40 ds0) (share 1 0 deepFar) 40 [18] = true := by decide +kernel
theorem s40_19 : slab false (cut 40 ds0) (share 1 0 deepFar) 40 [19] = true := by decide +kernel
theorem s40_20 : slab false (cut 40 ds0) (share 1 0 deepFar) 40 [20] = true := by decide +kernel
theorem s40_21 : slab false (cut 40 ds0) (share 1 0 deepFar) 40 [21] = true := by decide +kernel
theorem s40_22 : slab false (cut 40 ds0) (share 1 0 deepFar) 40 [22] = true := by decide +kernel
theorem s40_23 : slab false (cut 40 ds0) (share 1 0 deepFar) 40 [23] = true := by decide +kernel
theorem s40_24 : slab false (cut 40 ds0) (share 1 0 deepFar) 40 [24] = true := by decide +kernel
theorem s40_25 : slab false (cut 40 ds0) (share 1 0 deepFar) 40 [25] = true := by decide +kernel
theorem s40_26 : slab false (cut 40 ds0) (share 1 0 deepFar) 40 [26] = true := by decide +kernel
theorem s40_27 : slab false (cut 40 ds0) (share 1 0 deepFar) 40 [27] = true := by decide +kernel
theorem s40_28 : slab false (cut 40 ds0) (share 1 0 deepFar) 40 [28] = true := by decide +kernel
theorem s40_29 : slab false (cut 40 ds0) (share 1 0 deepFar) 40 [29] = true := by decide +kernel
theorem s40_30 : slab false (cut 40 ds0) (share 1 0 deepFar) 40 [30] = true := by decide +kernel
theorem s40_31 : slab false (cut 40 ds0) (share 1 0 deepFar) 40 [31] = true := by decide +kernel
theorem sweep40 : ∀ p < 32, Swept false (cut 40 ds0) deepFar 40 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s40_0)) (.one s40_1)) (.one s40_2)) (.one s40_3)) (.one s40_4)) (.one s40_5)) (.one s40_6)) (.one s40_7)) (.one s40_8)) (.one s40_9)) (.one s40_10)) (.one s40_11)) (.one s40_12)) (.one s40_13)) (.one s40_14)) (.one s40_15)) (.one s40_16)) (.one s40_17)) (.one s40_18)) (.one s40_19)) (.one s40_20)) (.one s40_21)) (.one s40_22)) (.one s40_23)) (.one s40_24)) (.one s40_25)) (.one s40_26)) (.one s40_27)) (.one s40_28)) (.one s40_29)) (.one s40_30)) (.one s40_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 40 ds0) deepFar 40 p) p (Nat.zero_le p) hp
theorem s41_0 : slab false (cut 41 ds0) (share 1 0 deepFar) 41 [0] = true := by decide +kernel
theorem s41_1 : slab false (cut 41 ds0) (share 1 0 deepFar) 41 [1] = true := by decide +kernel
theorem s41_2 : slab false (cut 41 ds0) (share 1 0 deepFar) 41 [2] = true := by decide +kernel
theorem s41_3 : slab false (cut 41 ds0) (share 1 0 deepFar) 41 [3] = true := by decide +kernel
theorem s41_4 : slab false (cut 41 ds0) (share 1 0 deepFar) 41 [4] = true := by decide +kernel
theorem s41_5 : slab false (cut 41 ds0) (share 1 0 deepFar) 41 [5] = true := by decide +kernel
theorem s41_6 : slab false (cut 41 ds0) (share 1 0 deepFar) 41 [6] = true := by decide +kernel
theorem s41_7 : slab false (cut 41 ds0) (share 1 0 deepFar) 41 [7] = true := by decide +kernel
theorem s41_8 : slab false (cut 41 ds0) (share 1 0 deepFar) 41 [8] = true := by decide +kernel
theorem s41_9 : slab false (cut 41 ds0) (share 1 0 deepFar) 41 [9] = true := by decide +kernel
theorem s41_10 : slab false (cut 41 ds0) (share 1 0 deepFar) 41 [10] = true := by decide +kernel
theorem s41_11 : slab false (cut 41 ds0) (share 1 0 deepFar) 41 [11] = true := by decide +kernel
theorem s41_12 : slab false (cut 41 ds0) (share 1 0 deepFar) 41 [12] = true := by decide +kernel
theorem s41_13 : slab false (cut 41 ds0) (share 1 0 deepFar) 41 [13] = true := by decide +kernel
theorem s41_14 : slab false (cut 41 ds0) (share 1 0 deepFar) 41 [14] = true := by decide +kernel
theorem s41_15 : slab false (cut 41 ds0) (share 1 0 deepFar) 41 [15] = true := by decide +kernel
theorem s41_16 : slab false (cut 41 ds0) (share 1 0 deepFar) 41 [16] = true := by decide +kernel
theorem s41_17 : slab false (cut 41 ds0) (share 1 0 deepFar) 41 [17] = true := by decide +kernel
theorem s41_18 : slab false (cut 41 ds0) (share 1 0 deepFar) 41 [18] = true := by decide +kernel
theorem s41_19 : slab false (cut 41 ds0) (share 1 0 deepFar) 41 [19] = true := by decide +kernel
theorem s41_20 : slab false (cut 41 ds0) (share 1 0 deepFar) 41 [20] = true := by decide +kernel
theorem s41_21 : slab false (cut 41 ds0) (share 1 0 deepFar) 41 [21] = true := by decide +kernel
theorem s41_22 : slab false (cut 41 ds0) (share 1 0 deepFar) 41 [22] = true := by decide +kernel
theorem s41_23 : slab false (cut 41 ds0) (share 1 0 deepFar) 41 [23] = true := by decide +kernel
theorem s41_24 : slab false (cut 41 ds0) (share 1 0 deepFar) 41 [24] = true := by decide +kernel
theorem s41_25 : slab false (cut 41 ds0) (share 1 0 deepFar) 41 [25] = true := by decide +kernel
theorem s41_26 : slab false (cut 41 ds0) (share 1 0 deepFar) 41 [26] = true := by decide +kernel
theorem s41_27 : slab false (cut 41 ds0) (share 1 0 deepFar) 41 [27] = true := by decide +kernel
theorem s41_28 : slab false (cut 41 ds0) (share 1 0 deepFar) 41 [28] = true := by decide +kernel
theorem s41_29 : slab false (cut 41 ds0) (share 1 0 deepFar) 41 [29] = true := by decide +kernel
theorem s41_30 : slab false (cut 41 ds0) (share 1 0 deepFar) 41 [30] = true := by decide +kernel
theorem s41_31 : slab false (cut 41 ds0) (share 1 0 deepFar) 41 [31] = true := by decide +kernel
theorem sweep41 : ∀ p < 32, Swept false (cut 41 ds0) deepFar 41 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s41_0)) (.one s41_1)) (.one s41_2)) (.one s41_3)) (.one s41_4)) (.one s41_5)) (.one s41_6)) (.one s41_7)) (.one s41_8)) (.one s41_9)) (.one s41_10)) (.one s41_11)) (.one s41_12)) (.one s41_13)) (.one s41_14)) (.one s41_15)) (.one s41_16)) (.one s41_17)) (.one s41_18)) (.one s41_19)) (.one s41_20)) (.one s41_21)) (.one s41_22)) (.one s41_23)) (.one s41_24)) (.one s41_25)) (.one s41_26)) (.one s41_27)) (.one s41_28)) (.one s41_29)) (.one s41_30)) (.one s41_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 41 ds0) deepFar 41 p) p (Nat.zero_le p) hp
theorem s42_0 : slab false (cut 42 ds0) (share 1 0 deepFar) 42 [0] = true := by decide +kernel
theorem s42_1 : slab false (cut 42 ds0) (share 1 0 deepFar) 42 [1] = true := by decide +kernel
theorem s42_2 : slab false (cut 42 ds0) (share 1 0 deepFar) 42 [2] = true := by decide +kernel
theorem s42_3 : slab false (cut 42 ds0) (share 1 0 deepFar) 42 [3] = true := by decide +kernel
theorem s42_4 : slab false (cut 42 ds0) (share 1 0 deepFar) 42 [4] = true := by decide +kernel
theorem s42_5 : slab false (cut 42 ds0) (share 1 0 deepFar) 42 [5] = true := by decide +kernel
theorem s42_6 : slab false (cut 42 ds0) (share 1 0 deepFar) 42 [6] = true := by decide +kernel
theorem s42_7 : slab false (cut 42 ds0) (share 1 0 deepFar) 42 [7] = true := by decide +kernel
theorem s42_8 : slab false (cut 42 ds0) (share 1 0 deepFar) 42 [8] = true := by decide +kernel
theorem s42_9 : slab false (cut 42 ds0) (share 1 0 deepFar) 42 [9] = true := by decide +kernel
theorem s42_10 : slab false (cut 42 ds0) (share 1 0 deepFar) 42 [10] = true := by decide +kernel
theorem s42_11 : slab false (cut 42 ds0) (share 1 0 deepFar) 42 [11] = true := by decide +kernel
theorem s42_12 : slab false (cut 42 ds0) (share 1 0 deepFar) 42 [12] = true := by decide +kernel
theorem s42_13 : slab false (cut 42 ds0) (share 1 0 deepFar) 42 [13] = true := by decide +kernel
theorem s42_14 : slab false (cut 42 ds0) (share 1 0 deepFar) 42 [14] = true := by decide +kernel
theorem s42_15 : slab false (cut 42 ds0) (share 1 0 deepFar) 42 [15] = true := by decide +kernel
theorem s42_16 : slab false (cut 42 ds0) (share 1 0 deepFar) 42 [16] = true := by decide +kernel
theorem s42_17 : slab false (cut 42 ds0) (share 1 0 deepFar) 42 [17] = true := by decide +kernel
theorem s42_18 : slab false (cut 42 ds0) (share 1 0 deepFar) 42 [18] = true := by decide +kernel
theorem s42_19 : slab false (cut 42 ds0) (share 1 0 deepFar) 42 [19] = true := by decide +kernel
theorem s42_20 : slab false (cut 42 ds0) (share 1 0 deepFar) 42 [20] = true := by decide +kernel
theorem s42_21 : slab false (cut 42 ds0) (share 1 0 deepFar) 42 [21] = true := by decide +kernel
theorem s42_22 : slab false (cut 42 ds0) (share 1 0 deepFar) 42 [22] = true := by decide +kernel
theorem s42_23 : slab false (cut 42 ds0) (share 1 0 deepFar) 42 [23] = true := by decide +kernel
theorem s42_24 : slab false (cut 42 ds0) (share 1 0 deepFar) 42 [24] = true := by decide +kernel
theorem s42_25 : slab false (cut 42 ds0) (share 1 0 deepFar) 42 [25] = true := by decide +kernel
theorem s42_26 : slab false (cut 42 ds0) (share 1 0 deepFar) 42 [26] = true := by decide +kernel
theorem s42_27 : slab false (cut 42 ds0) (share 1 0 deepFar) 42 [27] = true := by decide +kernel
theorem s42_28 : slab false (cut 42 ds0) (share 1 0 deepFar) 42 [28] = true := by decide +kernel
theorem s42_29 : slab false (cut 42 ds0) (share 1 0 deepFar) 42 [29] = true := by decide +kernel
theorem s42_30 : slab false (cut 42 ds0) (share 1 0 deepFar) 42 [30] = true := by decide +kernel
theorem s42_31 : slab false (cut 42 ds0) (share 1 0 deepFar) 42 [31] = true := by decide +kernel
theorem sweep42 : ∀ p < 32, Swept false (cut 42 ds0) deepFar 42 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s42_0)) (.one s42_1)) (.one s42_2)) (.one s42_3)) (.one s42_4)) (.one s42_5)) (.one s42_6)) (.one s42_7)) (.one s42_8)) (.one s42_9)) (.one s42_10)) (.one s42_11)) (.one s42_12)) (.one s42_13)) (.one s42_14)) (.one s42_15)) (.one s42_16)) (.one s42_17)) (.one s42_18)) (.one s42_19)) (.one s42_20)) (.one s42_21)) (.one s42_22)) (.one s42_23)) (.one s42_24)) (.one s42_25)) (.one s42_26)) (.one s42_27)) (.one s42_28)) (.one s42_29)) (.one s42_30)) (.one s42_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 42 ds0) deepFar 42 p) p (Nat.zero_le p) hp

theorem sweeps17 : ∀ e, 40 ≤ e → e < 43 → ∀ p < 32, Swept false (cut e ds0) deepFar e p :=
  rows_add (rows_add (rows_add (rows_none 40) sweep40) sweep41) sweep42

end AsIf.Y0
