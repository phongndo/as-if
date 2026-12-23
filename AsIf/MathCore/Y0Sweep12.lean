import AsIf.MathCore.Y0Far

/-! The sweep of `y0f` from 8 on: the inputs `M*2^(e-20)` for `25 ≤ e < 28`. -/

namespace AsIf.Y0
open MathCore BesselJ

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem s25_0 : slab false (cut 25 ds0) (share 1 0 deepFar) 25 [0] = true := by decide +kernel
theorem s25_1 : slab false (cut 25 ds0) (share 1 0 deepFar) 25 [1] = true := by decide +kernel
theorem s25_2 : slab false (cut 25 ds0) (share 1 0 deepFar) 25 [2] = true := by decide +kernel
theorem s25_3 : slab false (cut 25 ds0) (share 1 0 deepFar) 25 [3] = true := by decide +kernel
theorem s25_4 : slab false (cut 25 ds0) (share 1 0 deepFar) 25 [4] = true := by decide +kernel
theorem s25_5 : slab false (cut 25 ds0) (share 1 0 deepFar) 25 [5] = true := by decide +kernel
theorem s25_6 : slab false (cut 25 ds0) (share 1 0 deepFar) 25 [6] = true := by decide +kernel
theorem s25_7 : slab false (cut 25 ds0) (share 1 0 deepFar) 25 [7] = true := by decide +kernel
theorem s25_8 : slab false (cut 25 ds0) (share 1 0 deepFar) 25 [8] = true := by decide +kernel
theorem s25_9 : slab false (cut 25 ds0) (share 1 0 deepFar) 25 [9] = true := by decide +kernel
theorem s25_10 : slab false (cut 25 ds0) (share 1 0 deepFar) 25 [10] = true := by decide +kernel
theorem s25_11 : slab false (cut 25 ds0) (share 1 0 deepFar) 25 [11] = true := by decide +kernel
theorem s25_12 : slab false (cut 25 ds0) (share 1 0 deepFar) 25 [12] = true := by decide +kernel
theorem s25_13 : slab false (cut 25 ds0) (share 1 0 deepFar) 25 [13] = true := by decide +kernel
theorem s25_14 : slab false (cut 25 ds0) (share 1 0 deepFar) 25 [14] = true := by decide +kernel
theorem s25_15 : slab false (cut 25 ds0) (share 1 0 deepFar) 25 [15] = true := by decide +kernel
theorem s25_16 : slab false (cut 25 ds0) (share 1 0 deepFar) 25 [16] = true := by decide +kernel
theorem s25_17 : slab false (cut 25 ds0) (share 1 0 deepFar) 25 [17] = true := by decide +kernel
theorem s25_18 : slab false (cut 25 ds0) (share 1 0 deepFar) 25 [18] = true := by decide +kernel
theorem s25_19 : slab false (cut 25 ds0) (share 1 0 deepFar) 25 [19] = true := by decide +kernel
theorem s25_20 : slab false (cut 25 ds0) (share 1 0 deepFar) 25 [20] = true := by decide +kernel
theorem s25_21 : slab false (cut 25 ds0) (share 1 0 deepFar) 25 [21] = true := by decide +kernel
theorem s25_22 : slab false (cut 25 ds0) (share 1 0 deepFar) 25 [22] = true := by decide +kernel
theorem s25_23 : slab false (cut 25 ds0) (share 1 0 deepFar) 25 [23] = true := by decide +kernel
theorem s25_24 : slab false (cut 25 ds0) (share 1 0 deepFar) 25 [24] = true := by decide +kernel
theorem s25_25 : slab false (cut 25 ds0) (share 1 0 deepFar) 25 [25] = true := by decide +kernel
theorem s25_26 : slab false (cut 25 ds0) (share 1 0 deepFar) 25 [26] = true := by decide +kernel
theorem s25_27 : slab false (cut 25 ds0) (share 1 0 deepFar) 25 [27] = true := by decide +kernel
theorem s25_28 : slab false (cut 25 ds0) (share 1 0 deepFar) 25 [28] = true := by decide +kernel
theorem s25_29 : slab false (cut 25 ds0) (share 1 0 deepFar) 25 [29] = true := by decide +kernel
theorem s25_30 : slab false (cut 25 ds0) (share 1 0 deepFar) 25 [30] = true := by decide +kernel
theorem s25_31 : slab false (cut 25 ds0) (share 1 0 deepFar) 25 [31] = true := by decide +kernel
theorem sweep25 : ∀ p < 32, Swept false (cut 25 ds0) deepFar 25 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s25_0)) (.one s25_1)) (.one s25_2)) (.one s25_3)) (.one s25_4)) (.one s25_5)) (.one s25_6)) (.one s25_7)) (.one s25_8)) (.one s25_9)) (.one s25_10)) (.one s25_11)) (.one s25_12)) (.one s25_13)) (.one s25_14)) (.one s25_15)) (.one s25_16)) (.one s25_17)) (.one s25_18)) (.one s25_19)) (.one s25_20)) (.one s25_21)) (.one s25_22)) (.one s25_23)) (.one s25_24)) (.one s25_25)) (.one s25_26)) (.one s25_27)) (.one s25_28)) (.one s25_29)) (.one s25_30)) (.one s25_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 25 ds0) deepFar 25 p) p (Nat.zero_le p) hp
theorem s26_0 : slab false (cut 26 ds0) (share 1 0 deepFar) 26 [0] = true := by decide +kernel
theorem s26_1 : slab false (cut 26 ds0) (share 1 0 deepFar) 26 [1] = true := by decide +kernel
theorem s26_2 : slab false (cut 26 ds0) (share 1 0 deepFar) 26 [2] = true := by decide +kernel
theorem s26_3 : slab false (cut 26 ds0) (share 1 0 deepFar) 26 [3] = true := by decide +kernel
theorem s26_4 : slab false (cut 26 ds0) (share 1 0 deepFar) 26 [4] = true := by decide +kernel
theorem s26_5 : slab false (cut 26 ds0) (share 1 0 deepFar) 26 [5] = true := by decide +kernel
theorem s26_6 : slab false (cut 26 ds0) (share 1 0 deepFar) 26 [6] = true := by decide +kernel
theorem s26_7 : slab false (cut 26 ds0) (share 1 0 deepFar) 26 [7] = true := by decide +kernel
theorem s26_8 : slab false (cut 26 ds0) (share 1 0 deepFar) 26 [8] = true := by decide +kernel
theorem s26_9 : slab false (cut 26 ds0) (share 1 0 deepFar) 26 [9] = true := by decide +kernel
theorem s26_10 : slab false (cut 26 ds0) (share 1 0 deepFar) 26 [10] = true := by decide +kernel
theorem s26_11 : slab false (cut 26 ds0) (share 1 0 deepFar) 26 [11] = true := by decide +kernel
theorem s26_12 : slab false (cut 26 ds0) (share 1 0 deepFar) 26 [12] = true := by decide +kernel
theorem s26_13 : slab false (cut 26 ds0) (share 1 0 deepFar) 26 [13] = true := by decide +kernel
theorem s26_14 : slab false (cut 26 ds0) (share 1 0 deepFar) 26 [14] = true := by decide +kernel
theorem s26_15 : slab false (cut 26 ds0) (share 1 0 deepFar) 26 [15] = true := by decide +kernel
theorem s26_16 : slab false (cut 26 ds0) (share 1 0 deepFar) 26 [16] = true := by decide +kernel
theorem s26_17 : slab false (cut 26 ds0) (share 1 0 deepFar) 26 [17] = true := by decide +kernel
theorem s26_18 : slab false (cut 26 ds0) (share 1 0 deepFar) 26 [18] = true := by decide +kernel
theorem s26_19 : slab false (cut 26 ds0) (share 1 0 deepFar) 26 [19] = true := by decide +kernel
theorem s26_20 : slab false (cut 26 ds0) (share 1 0 deepFar) 26 [20] = true := by decide +kernel
theorem s26_21 : slab false (cut 26 ds0) (share 1 0 deepFar) 26 [21] = true := by decide +kernel
theorem s26_22 : slab false (cut 26 ds0) (share 1 0 deepFar) 26 [22] = true := by decide +kernel
theorem s26_23 : slab false (cut 26 ds0) (share 1 0 deepFar) 26 [23] = true := by decide +kernel
theorem s26_24 : slab false (cut 26 ds0) (share 1 0 deepFar) 26 [24] = true := by decide +kernel
theorem s26_25 : slab false (cut 26 ds0) (share 1 0 deepFar) 26 [25] = true := by decide +kernel
theorem s26_26 : slab false (cut 26 ds0) (share 1 0 deepFar) 26 [26] = true := by decide +kernel
theorem s26_27 : slab false (cut 26 ds0) (share 1 0 deepFar) 26 [27] = true := by decide +kernel
theorem s26_28 : slab false (cut 26 ds0) (share 1 0 deepFar) 26 [28] = true := by decide +kernel
theorem s26_29 : slab false (cut 26 ds0) (share 1 0 deepFar) 26 [29] = true := by decide +kernel
theorem s26_30 : slab false (cut 26 ds0) (share 1 0 deepFar) 26 [30] = true := by decide +kernel
theorem s26_31 : slab false (cut 26 ds0) (share 1 0 deepFar) 26 [31] = true := by decide +kernel
theorem sweep26 : ∀ p < 32, Swept false (cut 26 ds0) deepFar 26 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s26_0)) (.one s26_1)) (.one s26_2)) (.one s26_3)) (.one s26_4)) (.one s26_5)) (.one s26_6)) (.one s26_7)) (.one s26_8)) (.one s26_9)) (.one s26_10)) (.one s26_11)) (.one s26_12)) (.one s26_13)) (.one s26_14)) (.one s26_15)) (.one s26_16)) (.one s26_17)) (.one s26_18)) (.one s26_19)) (.one s26_20)) (.one s26_21)) (.one s26_22)) (.one s26_23)) (.one s26_24)) (.one s26_25)) (.one s26_26)) (.one s26_27)) (.one s26_28)) (.one s26_29)) (.one s26_30)) (.one s26_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 26 ds0) deepFar 26 p) p (Nat.zero_le p) hp
theorem s27_0 : slab false (cut 27 ds0) (share 1 0 deepFar) 27 [0] = true := by decide +kernel
theorem s27_1 : slab false (cut 27 ds0) (share 1 0 deepFar) 27 [1] = true := by decide +kernel
theorem s27_2 : slab false (cut 27 ds0) (share 1 0 deepFar) 27 [2] = true := by decide +kernel
theorem s27_3 : slab false (cut 27 ds0) (share 1 0 deepFar) 27 [3] = true := by decide +kernel
theorem s27_4 : slab false (cut 27 ds0) (share 1 0 deepFar) 27 [4] = true := by decide +kernel
theorem s27_5 : slab false (cut 27 ds0) (share 1 0 deepFar) 27 [5] = true := by decide +kernel
theorem s27_6 : slab false (cut 27 ds0) (share 1 0 deepFar) 27 [6] = true := by decide +kernel
theorem s27_7 : slab false (cut 27 ds0) (share 1 0 deepFar) 27 [7] = true := by decide +kernel
theorem s27_8 : slab false (cut 27 ds0) (share 1 0 deepFar) 27 [8] = true := by decide +kernel
theorem s27_9 : slab false (cut 27 ds0) (share 1 0 deepFar) 27 [9] = true := by decide +kernel
theorem s27_10 : slab false (cut 27 ds0) (share 1 0 deepFar) 27 [10] = true := by decide +kernel
theorem s27_11 : slab false (cut 27 ds0) (share 1 0 deepFar) 27 [11] = true := by decide +kernel
theorem s27_12 : slab false (cut 27 ds0) (share 1 0 deepFar) 27 [12] = true := by decide +kernel
theorem s27_13 : slab false (cut 27 ds0) (share 1 0 deepFar) 27 [13] = true := by decide +kernel
theorem s27_14 : slab false (cut 27 ds0) (share 1 0 deepFar) 27 [14] = true := by decide +kernel
theorem s27_15 : slab false (cut 27 ds0) (share 1 0 deepFar) 27 [15] = true := by decide +kernel
theorem s27_16 : slab false (cut 27 ds0) (share 1 0 deepFar) 27 [16] = true := by decide +kernel
theorem s27_17 : slab false (cut 27 ds0) (share 1 0 deepFar) 27 [17] = true := by decide +kernel
theorem s27_18 : slab false (cut 27 ds0) (share 1 0 deepFar) 27 [18] = true := by decide +kernel
theorem s27_19 : slab false (cut 27 ds0) (share 1 0 deepFar) 27 [19] = true := by decide +kernel
theorem s27_20 : slab false (cut 27 ds0) (share 1 0 deepFar) 27 [20] = true := by decide +kernel
theorem s27_21 : slab false (cut 27 ds0) (share 1 0 deepFar) 27 [21] = true := by decide +kernel
theorem s27_22 : slab false (cut 27 ds0) (share 1 0 deepFar) 27 [22] = true := by decide +kernel
theorem s27_23 : slab false (cut 27 ds0) (share 1 0 deepFar) 27 [23] = true := by decide +kernel
theorem s27_24 : slab false (cut 27 ds0) (share 1 0 deepFar) 27 [24] = true := by decide +kernel
theorem s27_25 : slab false (cut 27 ds0) (share 1 0 deepFar) 27 [25] = true := by decide +kernel
theorem s27_26 : slab false (cut 27 ds0) (share 1 0 deepFar) 27 [26] = true := by decide +kernel
theorem s27_27 : slab false (cut 27 ds0) (share 1 0 deepFar) 27 [27] = true := by decide +kernel
theorem s27_28 : slab false (cut 27 ds0) (share 1 0 deepFar) 27 [28] = true := by decide +kernel
theorem s27_29 : slab false (cut 27 ds0) (share 1 0 deepFar) 27 [29] = true := by decide +kernel
theorem s27_30 : slab false (cut 27 ds0) (share 1 0 deepFar) 27 [30] = true := by decide +kernel
theorem s27_31 : slab false (cut 27 ds0) (share 1 0 deepFar) 27 [31] = true := by decide +kernel
theorem sweep27 : ∀ p < 32, Swept false (cut 27 ds0) deepFar 27 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s27_0)) (.one s27_1)) (.one s27_2)) (.one s27_3)) (.one s27_4)) (.one s27_5)) (.one s27_6)) (.one s27_7)) (.one s27_8)) (.one s27_9)) (.one s27_10)) (.one s27_11)) (.one s27_12)) (.one s27_13)) (.one s27_14)) (.one s27_15)) (.one s27_16)) (.one s27_17)) (.one s27_18)) (.one s27_19)) (.one s27_20)) (.one s27_21)) (.one s27_22)) (.one s27_23)) (.one s27_24)) (.one s27_25)) (.one s27_26)) (.one s27_27)) (.one s27_28)) (.one s27_29)) (.one s27_30)) (.one s27_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 27 ds0) deepFar 27 p) p (Nat.zero_le p) hp

theorem sweeps12 : ∀ e, 25 ≤ e → e < 28 → ∀ p < 32, Swept false (cut e ds0) deepFar e p :=
  rows_add (rows_add (rows_add (rows_none 25) sweep25) sweep26) sweep27

end AsIf.Y0
