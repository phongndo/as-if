import AsIf.MathCore.Y0Far

/-! The sweep of `y0f` from 8 on: the inputs `M*2^(e-20)` for `49 ≤ e < 52`. -/

namespace AsIf.Y0
open MathCore BesselJ

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem s49_0 : slab false (cut 49 ds0) (share 1 0 deepFar) 49 [0] = true := by decide +kernel
theorem s49_1 : slab false (cut 49 ds0) (share 1 0 deepFar) 49 [1] = true := by decide +kernel
theorem s49_2 : slab false (cut 49 ds0) (share 1 0 deepFar) 49 [2] = true := by decide +kernel
theorem s49_3 : slab false (cut 49 ds0) (share 1 0 deepFar) 49 [3] = true := by decide +kernel
theorem s49_4 : slab false (cut 49 ds0) (share 1 0 deepFar) 49 [4] = true := by decide +kernel
theorem s49_5 : slab false (cut 49 ds0) (share 1 0 deepFar) 49 [5] = true := by decide +kernel
theorem s49_6 : slab false (cut 49 ds0) (share 1 0 deepFar) 49 [6] = true := by decide +kernel
theorem s49_7 : slab false (cut 49 ds0) (share 1 0 deepFar) 49 [7] = true := by decide +kernel
theorem s49_8 : slab false (cut 49 ds0) (share 1 0 deepFar) 49 [8] = true := by decide +kernel
theorem s49_9 : slab false (cut 49 ds0) (share 1 0 deepFar) 49 [9] = true := by decide +kernel
theorem s49_10 : slab false (cut 49 ds0) (share 1 0 deepFar) 49 [10] = true := by decide +kernel
theorem s49_11 : slab false (cut 49 ds0) (share 1 0 deepFar) 49 [11] = true := by decide +kernel
theorem s49_12 : slab false (cut 49 ds0) (share 1 0 deepFar) 49 [12] = true := by decide +kernel
theorem s49_13 : slab false (cut 49 ds0) (share 1 0 deepFar) 49 [13] = true := by decide +kernel
theorem s49_14 : slab false (cut 49 ds0) (share 1 0 deepFar) 49 [14] = true := by decide +kernel
theorem s49_15 : slab false (cut 49 ds0) (share 1 0 deepFar) 49 [15] = true := by decide +kernel
theorem s49_16 : slab false (cut 49 ds0) (share 1 0 deepFar) 49 [16] = true := by decide +kernel
theorem s49_17 : slab false (cut 49 ds0) (share 1 0 deepFar) 49 [17] = true := by decide +kernel
theorem s49_18 : slab false (cut 49 ds0) (share 1 0 deepFar) 49 [18] = true := by decide +kernel
theorem s49_19 : slab false (cut 49 ds0) (share 1 0 deepFar) 49 [19] = true := by decide +kernel
theorem s49_20 : slab false (cut 49 ds0) (share 1 0 deepFar) 49 [20] = true := by decide +kernel
theorem s49_21 : slab false (cut 49 ds0) (share 1 0 deepFar) 49 [21] = true := by decide +kernel
theorem s49_22 : slab false (cut 49 ds0) (share 1 0 deepFar) 49 [22] = true := by decide +kernel
theorem s49_23 : slab false (cut 49 ds0) (share 1 0 deepFar) 49 [23] = true := by decide +kernel
theorem s49_24 : slab false (cut 49 ds0) (share 1 0 deepFar) 49 [24] = true := by decide +kernel
theorem s49_25 : slab false (cut 49 ds0) (share 1 0 deepFar) 49 [25] = true := by decide +kernel
theorem s49_26 : slab false (cut 49 ds0) (share 1 0 deepFar) 49 [26] = true := by decide +kernel
theorem s49_27 : slab false (cut 49 ds0) (share 1 0 deepFar) 49 [27] = true := by decide +kernel
theorem s49_28 : slab false (cut 49 ds0) (share 1 0 deepFar) 49 [28] = true := by decide +kernel
theorem s49_29 : slab false (cut 49 ds0) (share 1 0 deepFar) 49 [29] = true := by decide +kernel
theorem s49_30 : slab false (cut 49 ds0) (share 1 0 deepFar) 49 [30] = true := by decide +kernel
theorem s49_31 : slab false (cut 49 ds0) (share 1 0 deepFar) 49 [31] = true := by decide +kernel
theorem sweep49 : ∀ p < 32, Swept false (cut 49 ds0) deepFar 49 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s49_0)) (.one s49_1)) (.one s49_2)) (.one s49_3)) (.one s49_4)) (.one s49_5)) (.one s49_6)) (.one s49_7)) (.one s49_8)) (.one s49_9)) (.one s49_10)) (.one s49_11)) (.one s49_12)) (.one s49_13)) (.one s49_14)) (.one s49_15)) (.one s49_16)) (.one s49_17)) (.one s49_18)) (.one s49_19)) (.one s49_20)) (.one s49_21)) (.one s49_22)) (.one s49_23)) (.one s49_24)) (.one s49_25)) (.one s49_26)) (.one s49_27)) (.one s49_28)) (.one s49_29)) (.one s49_30)) (.one s49_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 49 ds0) deepFar 49 p) p (Nat.zero_le p) hp
theorem s50_0 : slab false (cut 50 ds0) (share 1 0 deepFar) 50 [0] = true := by decide +kernel
theorem s50_1 : slab false (cut 50 ds0) (share 1 0 deepFar) 50 [1] = true := by decide +kernel
theorem s50_2 : slab false (cut 50 ds0) (share 1 0 deepFar) 50 [2] = true := by decide +kernel
theorem s50_3 : slab false (cut 50 ds0) (share 1 0 deepFar) 50 [3] = true := by decide +kernel
theorem s50_4 : slab false (cut 50 ds0) (share 1 0 deepFar) 50 [4] = true := by decide +kernel
theorem s50_5 : slab false (cut 50 ds0) (share 1 0 deepFar) 50 [5] = true := by decide +kernel
theorem s50_6 : slab false (cut 50 ds0) (share 1 0 deepFar) 50 [6] = true := by decide +kernel
theorem s50_7 : slab false (cut 50 ds0) (share 1 0 deepFar) 50 [7] = true := by decide +kernel
theorem s50_8 : slab false (cut 50 ds0) (share 1 0 deepFar) 50 [8] = true := by decide +kernel
theorem s50_9 : slab false (cut 50 ds0) (share 1 0 deepFar) 50 [9] = true := by decide +kernel
theorem s50_10 : slab false (cut 50 ds0) (share 1 0 deepFar) 50 [10] = true := by decide +kernel
theorem s50_11 : slab false (cut 50 ds0) (share 1 0 deepFar) 50 [11] = true := by decide +kernel
theorem s50_12 : slab false (cut 50 ds0) (share 1 0 deepFar) 50 [12] = true := by decide +kernel
theorem s50_13 : slab false (cut 50 ds0) (share 1 0 deepFar) 50 [13] = true := by decide +kernel
theorem s50_14 : slab false (cut 50 ds0) (share 1 0 deepFar) 50 [14] = true := by decide +kernel
theorem s50_15 : slab false (cut 50 ds0) (share 1 0 deepFar) 50 [15] = true := by decide +kernel
theorem s50_16 : slab false (cut 50 ds0) (share 1 0 deepFar) 50 [16] = true := by decide +kernel
theorem s50_17 : slab false (cut 50 ds0) (share 1 0 deepFar) 50 [17] = true := by decide +kernel
theorem s50_18 : slab false (cut 50 ds0) (share 1 0 deepFar) 50 [18] = true := by decide +kernel
theorem s50_19 : slab false (cut 50 ds0) (share 1 0 deepFar) 50 [19] = true := by decide +kernel
theorem s50_20 : slab false (cut 50 ds0) (share 1 0 deepFar) 50 [20] = true := by decide +kernel
theorem s50_21 : slab false (cut 50 ds0) (share 1 0 deepFar) 50 [21] = true := by decide +kernel
theorem s50_22 : slab false (cut 50 ds0) (share 1 0 deepFar) 50 [22] = true := by decide +kernel
theorem s50_23 : slab false (cut 50 ds0) (share 1 0 deepFar) 50 [23] = true := by decide +kernel
theorem s50_24 : slab false (cut 50 ds0) (share 1 0 deepFar) 50 [24] = true := by decide +kernel
theorem s50_25 : slab false (cut 50 ds0) (share 1 0 deepFar) 50 [25] = true := by decide +kernel
theorem s50_26 : slab false (cut 50 ds0) (share 1 0 deepFar) 50 [26] = true := by decide +kernel
theorem s50_27 : slab false (cut 50 ds0) (share 1 0 deepFar) 50 [27] = true := by decide +kernel
theorem s50_28 : slab false (cut 50 ds0) (share 1 0 deepFar) 50 [28] = true := by decide +kernel
theorem s50_29 : slab false (cut 50 ds0) (share 1 0 deepFar) 50 [29] = true := by decide +kernel
theorem s50_30 : slab false (cut 50 ds0) (share 1 0 deepFar) 50 [30] = true := by decide +kernel
theorem s50_31 : slab false (cut 50 ds0) (share 1 0 deepFar) 50 [31] = true := by decide +kernel
theorem sweep50 : ∀ p < 32, Swept false (cut 50 ds0) deepFar 50 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s50_0)) (.one s50_1)) (.one s50_2)) (.one s50_3)) (.one s50_4)) (.one s50_5)) (.one s50_6)) (.one s50_7)) (.one s50_8)) (.one s50_9)) (.one s50_10)) (.one s50_11)) (.one s50_12)) (.one s50_13)) (.one s50_14)) (.one s50_15)) (.one s50_16)) (.one s50_17)) (.one s50_18)) (.one s50_19)) (.one s50_20)) (.one s50_21)) (.one s50_22)) (.one s50_23)) (.one s50_24)) (.one s50_25)) (.one s50_26)) (.one s50_27)) (.one s50_28)) (.one s50_29)) (.one s50_30)) (.one s50_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 50 ds0) deepFar 50 p) p (Nat.zero_le p) hp
theorem s51_0 : slab false (cut 51 ds0) (share 1 0 deepFar) 51 [0] = true := by decide +kernel
theorem s51_1 : slab false (cut 51 ds0) (share 1 0 deepFar) 51 [1] = true := by decide +kernel
theorem s51_2 : slab false (cut 51 ds0) (share 1 0 deepFar) 51 [2] = true := by decide +kernel
theorem s51_3 : slab false (cut 51 ds0) (share 1 0 deepFar) 51 [3] = true := by decide +kernel
theorem s51_4 : slab false (cut 51 ds0) (share 1 0 deepFar) 51 [4] = true := by decide +kernel
theorem s51_5 : slab false (cut 51 ds0) (share 1 0 deepFar) 51 [5] = true := by decide +kernel
theorem s51_6 : slab false (cut 51 ds0) (share 1 0 deepFar) 51 [6] = true := by decide +kernel
theorem s51_7 : slab false (cut 51 ds0) (share 1 0 deepFar) 51 [7] = true := by decide +kernel
theorem s51_8 : slab false (cut 51 ds0) (share 1 0 deepFar) 51 [8] = true := by decide +kernel
theorem s51_9 : slab false (cut 51 ds0) (share 1 0 deepFar) 51 [9] = true := by decide +kernel
theorem s51_10 : slab false (cut 51 ds0) (share 1 0 deepFar) 51 [10] = true := by decide +kernel
theorem s51_11 : slab false (cut 51 ds0) (share 1 0 deepFar) 51 [11] = true := by decide +kernel
theorem s51_12 : slab false (cut 51 ds0) (share 1 0 deepFar) 51 [12] = true := by decide +kernel
theorem s51_13 : slab false (cut 51 ds0) (share 1 0 deepFar) 51 [13] = true := by decide +kernel
theorem s51_14 : slab false (cut 51 ds0) (share 1 0 deepFar) 51 [14] = true := by decide +kernel
theorem s51_15 : slab false (cut 51 ds0) (share 1 0 deepFar) 51 [15] = true := by decide +kernel
theorem s51_16 : slab false (cut 51 ds0) (share 1 0 deepFar) 51 [16] = true := by decide +kernel
theorem s51_17 : slab false (cut 51 ds0) (share 1 0 deepFar) 51 [17] = true := by decide +kernel
theorem s51_18 : slab false (cut 51 ds0) (share 1 0 deepFar) 51 [18] = true := by decide +kernel
theorem s51_19 : slab false (cut 51 ds0) (share 1 0 deepFar) 51 [19] = true := by decide +kernel
theorem s51_20 : slab false (cut 51 ds0) (share 1 0 deepFar) 51 [20] = true := by decide +kernel
theorem s51_21 : slab false (cut 51 ds0) (share 1 0 deepFar) 51 [21] = true := by decide +kernel
theorem s51_22 : slab false (cut 51 ds0) (share 1 0 deepFar) 51 [22] = true := by decide +kernel
theorem s51_23 : slab false (cut 51 ds0) (share 1 0 deepFar) 51 [23] = true := by decide +kernel
theorem s51_24 : slab false (cut 51 ds0) (share 1 0 deepFar) 51 [24] = true := by decide +kernel
theorem s51_25 : slab false (cut 51 ds0) (share 1 0 deepFar) 51 [25] = true := by decide +kernel
theorem s51_26 : slab false (cut 51 ds0) (share 1 0 deepFar) 51 [26] = true := by decide +kernel
theorem s51_27 : slab false (cut 51 ds0) (share 1 0 deepFar) 51 [27] = true := by decide +kernel
theorem s51_28 : slab false (cut 51 ds0) (share 1 0 deepFar) 51 [28] = true := by decide +kernel
theorem s51_29 : slab false (cut 51 ds0) (share 1 0 deepFar) 51 [29] = true := by decide +kernel
theorem s51_30 : slab false (cut 51 ds0) (share 1 0 deepFar) 51 [30] = true := by decide +kernel
theorem s51_31 : slab false (cut 51 ds0) (share 1 0 deepFar) 51 [31] = true := by decide +kernel
theorem sweep51 : ∀ p < 32, Swept false (cut 51 ds0) deepFar 51 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s51_0)) (.one s51_1)) (.one s51_2)) (.one s51_3)) (.one s51_4)) (.one s51_5)) (.one s51_6)) (.one s51_7)) (.one s51_8)) (.one s51_9)) (.one s51_10)) (.one s51_11)) (.one s51_12)) (.one s51_13)) (.one s51_14)) (.one s51_15)) (.one s51_16)) (.one s51_17)) (.one s51_18)) (.one s51_19)) (.one s51_20)) (.one s51_21)) (.one s51_22)) (.one s51_23)) (.one s51_24)) (.one s51_25)) (.one s51_26)) (.one s51_27)) (.one s51_28)) (.one s51_29)) (.one s51_30)) (.one s51_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 51 ds0) deepFar 51 p) p (Nat.zero_le p) hp

theorem sweeps20 : ∀ e, 49 ≤ e → e < 52 → ∀ p < 32, Swept false (cut e ds0) deepFar e p :=
  rows_add (rows_add (rows_add (rows_none 49) sweep49) sweep50) sweep51

end AsIf.Y0
