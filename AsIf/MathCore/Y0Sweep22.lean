import AsIf.MathCore.Y0Far

/-! The sweep of `y0f` from 8 on: the inputs `M*2^(e-20)` for `55 ≤ e < 58`. -/

namespace AsIf.Y0
open MathCore BesselJ

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem s55_0 : slab false (cut 55 ds0) (share 1 0 deepFar) 55 [0] = true := by decide +kernel
theorem s55_1 : slab false (cut 55 ds0) (share 1 0 deepFar) 55 [1] = true := by decide +kernel
theorem s55_2 : slab false (cut 55 ds0) (share 1 0 deepFar) 55 [2] = true := by decide +kernel
theorem s55_3 : slab false (cut 55 ds0) (share 1 0 deepFar) 55 [3] = true := by decide +kernel
theorem s55_4 : slab false (cut 55 ds0) (share 1 0 deepFar) 55 [4] = true := by decide +kernel
theorem s55_5 : slab false (cut 55 ds0) (share 1 0 deepFar) 55 [5] = true := by decide +kernel
theorem s55_6 : slab false (cut 55 ds0) (share 1 0 deepFar) 55 [6] = true := by decide +kernel
theorem s55_7 : slab false (cut 55 ds0) (share 1 0 deepFar) 55 [7] = true := by decide +kernel
theorem s55_8 : slab false (cut 55 ds0) (share 1 0 deepFar) 55 [8] = true := by decide +kernel
theorem s55_9 : slab false (cut 55 ds0) (share 1 0 deepFar) 55 [9] = true := by decide +kernel
theorem s55_10 : slab false (cut 55 ds0) (share 1 0 deepFar) 55 [10] = true := by decide +kernel
theorem s55_11 : slab false (cut 55 ds0) (share 1 0 deepFar) 55 [11] = true := by decide +kernel
theorem s55_12 : slab false (cut 55 ds0) (share 1 0 deepFar) 55 [12] = true := by decide +kernel
theorem s55_13 : slab false (cut 55 ds0) (share 1 0 deepFar) 55 [13] = true := by decide +kernel
theorem s55_14 : slab false (cut 55 ds0) (share 1 0 deepFar) 55 [14] = true := by decide +kernel
theorem s55_15 : slab false (cut 55 ds0) (share 1 0 deepFar) 55 [15] = true := by decide +kernel
theorem s55_16 : slab false (cut 55 ds0) (share 1 0 deepFar) 55 [16] = true := by decide +kernel
theorem s55_17 : slab false (cut 55 ds0) (share 1 0 deepFar) 55 [17] = true := by decide +kernel
theorem s55_18 : slab false (cut 55 ds0) (share 1 0 deepFar) 55 [18] = true := by decide +kernel
theorem s55_19 : slab false (cut 55 ds0) (share 1 0 deepFar) 55 [19] = true := by decide +kernel
theorem s55_20 : slab false (cut 55 ds0) (share 1 0 deepFar) 55 [20] = true := by decide +kernel
theorem s55_21 : slab false (cut 55 ds0) (share 1 0 deepFar) 55 [21] = true := by decide +kernel
theorem s55_22 : slab false (cut 55 ds0) (share 1 0 deepFar) 55 [22] = true := by decide +kernel
theorem s55_23 : slab false (cut 55 ds0) (share 1 0 deepFar) 55 [23] = true := by decide +kernel
theorem s55_24 : slab false (cut 55 ds0) (share 1 0 deepFar) 55 [24] = true := by decide +kernel
theorem s55_25 : slab false (cut 55 ds0) (share 1 0 deepFar) 55 [25] = true := by decide +kernel
theorem s55_26 : slab false (cut 55 ds0) (share 1 0 deepFar) 55 [26] = true := by decide +kernel
theorem s55_27 : slab false (cut 55 ds0) (share 1 0 deepFar) 55 [27] = true := by decide +kernel
theorem s55_28 : slab false (cut 55 ds0) (share 1 0 deepFar) 55 [28] = true := by decide +kernel
theorem s55_29 : slab false (cut 55 ds0) (share 1 0 deepFar) 55 [29] = true := by decide +kernel
theorem s55_30 : slab false (cut 55 ds0) (share 1 0 deepFar) 55 [30] = true := by decide +kernel
theorem s55_31 : slab false (cut 55 ds0) (share 1 0 deepFar) 55 [31] = true := by decide +kernel
theorem sweep55 : ∀ p < 32, Swept false (cut 55 ds0) deepFar 55 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s55_0)) (.one s55_1)) (.one s55_2)) (.one s55_3)) (.one s55_4)) (.one s55_5)) (.one s55_6)) (.one s55_7)) (.one s55_8)) (.one s55_9)) (.one s55_10)) (.one s55_11)) (.one s55_12)) (.one s55_13)) (.one s55_14)) (.one s55_15)) (.one s55_16)) (.one s55_17)) (.one s55_18)) (.one s55_19)) (.one s55_20)) (.one s55_21)) (.one s55_22)) (.one s55_23)) (.one s55_24)) (.one s55_25)) (.one s55_26)) (.one s55_27)) (.one s55_28)) (.one s55_29)) (.one s55_30)) (.one s55_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 55 ds0) deepFar 55 p) p (Nat.zero_le p) hp
theorem s56_0 : slab false (cut 56 ds0) (share 1 0 deepFar) 56 [0] = true := by decide +kernel
theorem s56_1 : slab false (cut 56 ds0) (share 1 0 deepFar) 56 [1] = true := by decide +kernel
theorem s56_2 : slab false (cut 56 ds0) (share 1 0 deepFar) 56 [2] = true := by decide +kernel
theorem s56_3 : slab false (cut 56 ds0) (share 1 0 deepFar) 56 [3] = true := by decide +kernel
theorem s56_4 : slab false (cut 56 ds0) (share 1 0 deepFar) 56 [4] = true := by decide +kernel
theorem s56_5 : slab false (cut 56 ds0) (share 1 0 deepFar) 56 [5] = true := by decide +kernel
theorem s56_6 : slab false (cut 56 ds0) (share 1 0 deepFar) 56 [6] = true := by decide +kernel
theorem s56_7 : slab false (cut 56 ds0) (share 1 0 deepFar) 56 [7] = true := by decide +kernel
theorem s56_8 : slab false (cut 56 ds0) (share 1 0 deepFar) 56 [8] = true := by decide +kernel
theorem s56_9 : slab false (cut 56 ds0) (share 1 0 deepFar) 56 [9] = true := by decide +kernel
theorem s56_10 : slab false (cut 56 ds0) (share 1 0 deepFar) 56 [10] = true := by decide +kernel
theorem s56_11 : slab false (cut 56 ds0) (share 1 0 deepFar) 56 [11] = true := by decide +kernel
theorem s56_12 : slab false (cut 56 ds0) (share 1 0 deepFar) 56 [12] = true := by decide +kernel
theorem s56_13 : slab false (cut 56 ds0) (share 1 0 deepFar) 56 [13] = true := by decide +kernel
theorem s56_14 : slab false (cut 56 ds0) (share 1 0 deepFar) 56 [14] = true := by decide +kernel
theorem s56_15 : slab false (cut 56 ds0) (share 1 0 deepFar) 56 [15] = true := by decide +kernel
theorem s56_16 : slab false (cut 56 ds0) (share 1 0 deepFar) 56 [16] = true := by decide +kernel
theorem s56_17 : slab false (cut 56 ds0) (share 1 0 deepFar) 56 [17] = true := by decide +kernel
theorem s56_18 : slab false (cut 56 ds0) (share 1 0 deepFar) 56 [18] = true := by decide +kernel
theorem s56_19 : slab false (cut 56 ds0) (share 1 0 deepFar) 56 [19] = true := by decide +kernel
theorem s56_20 : slab false (cut 56 ds0) (share 1 0 deepFar) 56 [20] = true := by decide +kernel
theorem s56_21 : slab false (cut 56 ds0) (share 1 0 deepFar) 56 [21] = true := by decide +kernel
theorem s56_22 : slab false (cut 56 ds0) (share 1 0 deepFar) 56 [22] = true := by decide +kernel
theorem s56_23 : slab false (cut 56 ds0) (share 1 0 deepFar) 56 [23] = true := by decide +kernel
theorem s56_24 : slab false (cut 56 ds0) (share 1 0 deepFar) 56 [24] = true := by decide +kernel
theorem s56_25 : slab false (cut 56 ds0) (share 1 0 deepFar) 56 [25] = true := by decide +kernel
theorem s56_26 : slab false (cut 56 ds0) (share 1 0 deepFar) 56 [26] = true := by decide +kernel
theorem s56_27 : slab false (cut 56 ds0) (share 1 0 deepFar) 56 [27] = true := by decide +kernel
theorem s56_28 : slab false (cut 56 ds0) (share 1 0 deepFar) 56 [28] = true := by decide +kernel
theorem s56_29 : slab false (cut 56 ds0) (share 1 0 deepFar) 56 [29] = true := by decide +kernel
theorem s56_30 : slab false (cut 56 ds0) (share 1 0 deepFar) 56 [30] = true := by decide +kernel
theorem s56_31 : slab false (cut 56 ds0) (share 1 0 deepFar) 56 [31] = true := by decide +kernel
theorem sweep56 : ∀ p < 32, Swept false (cut 56 ds0) deepFar 56 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s56_0)) (.one s56_1)) (.one s56_2)) (.one s56_3)) (.one s56_4)) (.one s56_5)) (.one s56_6)) (.one s56_7)) (.one s56_8)) (.one s56_9)) (.one s56_10)) (.one s56_11)) (.one s56_12)) (.one s56_13)) (.one s56_14)) (.one s56_15)) (.one s56_16)) (.one s56_17)) (.one s56_18)) (.one s56_19)) (.one s56_20)) (.one s56_21)) (.one s56_22)) (.one s56_23)) (.one s56_24)) (.one s56_25)) (.one s56_26)) (.one s56_27)) (.one s56_28)) (.one s56_29)) (.one s56_30)) (.one s56_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 56 ds0) deepFar 56 p) p (Nat.zero_le p) hp
theorem s57_0 : slab false (cut 57 ds0) (share 1 0 deepFar) 57 [0] = true := by decide +kernel
theorem s57_1 : slab false (cut 57 ds0) (share 1 0 deepFar) 57 [1] = true := by decide +kernel
theorem s57_2 : slab false (cut 57 ds0) (share 1 0 deepFar) 57 [2] = true := by decide +kernel
theorem s57_3 : slab false (cut 57 ds0) (share 1 0 deepFar) 57 [3] = true := by decide +kernel
theorem s57_4 : slab false (cut 57 ds0) (share 1 0 deepFar) 57 [4] = true := by decide +kernel
theorem s57_5 : slab false (cut 57 ds0) (share 1 0 deepFar) 57 [5] = true := by decide +kernel
theorem s57_6 : slab false (cut 57 ds0) (share 1 0 deepFar) 57 [6] = true := by decide +kernel
theorem s57_7 : slab false (cut 57 ds0) (share 1 0 deepFar) 57 [7] = true := by decide +kernel
theorem s57_8 : slab false (cut 57 ds0) (share 1 0 deepFar) 57 [8] = true := by decide +kernel
theorem s57_9 : slab false (cut 57 ds0) (share 1 0 deepFar) 57 [9] = true := by decide +kernel
theorem s57_10 : slab false (cut 57 ds0) (share 1 0 deepFar) 57 [10] = true := by decide +kernel
theorem s57_11 : slab false (cut 57 ds0) (share 1 0 deepFar) 57 [11] = true := by decide +kernel
theorem s57_12 : slab false (cut 57 ds0) (share 1 0 deepFar) 57 [12] = true := by decide +kernel
theorem s57_13 : slab false (cut 57 ds0) (share 1 0 deepFar) 57 [13] = true := by decide +kernel
theorem s57_14 : slab false (cut 57 ds0) (share 1 0 deepFar) 57 [14] = true := by decide +kernel
theorem s57_15 : slab false (cut 57 ds0) (share 1 0 deepFar) 57 [15] = true := by decide +kernel
theorem s57_16 : slab false (cut 57 ds0) (share 1 0 deepFar) 57 [16] = true := by decide +kernel
theorem s57_17 : slab false (cut 57 ds0) (share 1 0 deepFar) 57 [17] = true := by decide +kernel
theorem s57_18 : slab false (cut 57 ds0) (share 1 0 deepFar) 57 [18] = true := by decide +kernel
theorem s57_19 : slab false (cut 57 ds0) (share 1 0 deepFar) 57 [19] = true := by decide +kernel
theorem s57_20 : slab false (cut 57 ds0) (share 1 0 deepFar) 57 [20] = true := by decide +kernel
theorem s57_21 : slab false (cut 57 ds0) (share 1 0 deepFar) 57 [21] = true := by decide +kernel
theorem s57_22 : slab false (cut 57 ds0) (share 1 0 deepFar) 57 [22] = true := by decide +kernel
theorem s57_23 : slab false (cut 57 ds0) (share 1 0 deepFar) 57 [23] = true := by decide +kernel
theorem s57_24 : slab false (cut 57 ds0) (share 1 0 deepFar) 57 [24] = true := by decide +kernel
theorem s57_25 : slab false (cut 57 ds0) (share 1 0 deepFar) 57 [25] = true := by decide +kernel
theorem s57_26 : slab false (cut 57 ds0) (share 1 0 deepFar) 57 [26] = true := by decide +kernel
theorem s57_27 : slab false (cut 57 ds0) (share 1 0 deepFar) 57 [27] = true := by decide +kernel
theorem s57_28 : slab false (cut 57 ds0) (share 1 0 deepFar) 57 [28] = true := by decide +kernel
theorem s57_29 : slab false (cut 57 ds0) (share 1 0 deepFar) 57 [29] = true := by decide +kernel
theorem s57_30 : slab false (cut 57 ds0) (share 1 0 deepFar) 57 [30] = true := by decide +kernel
theorem s57_31 : slab false (cut 57 ds0) (share 1 0 deepFar) 57 [31] = true := by decide +kernel
theorem sweep57 : ∀ p < 32, Swept false (cut 57 ds0) deepFar 57 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s57_0)) (.one s57_1)) (.one s57_2)) (.one s57_3)) (.one s57_4)) (.one s57_5)) (.one s57_6)) (.one s57_7)) (.one s57_8)) (.one s57_9)) (.one s57_10)) (.one s57_11)) (.one s57_12)) (.one s57_13)) (.one s57_14)) (.one s57_15)) (.one s57_16)) (.one s57_17)) (.one s57_18)) (.one s57_19)) (.one s57_20)) (.one s57_21)) (.one s57_22)) (.one s57_23)) (.one s57_24)) (.one s57_25)) (.one s57_26)) (.one s57_27)) (.one s57_28)) (.one s57_29)) (.one s57_30)) (.one s57_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 57 ds0) deepFar 57 p) p (Nat.zero_le p) hp

theorem sweeps22 : ∀ e, 55 ≤ e → e < 58 → ∀ p < 32, Swept false (cut e ds0) deepFar e p :=
  rows_add (rows_add (rows_add (rows_none 55) sweep55) sweep56) sweep57

end AsIf.Y0
