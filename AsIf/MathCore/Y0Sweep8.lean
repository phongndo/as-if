import AsIf.MathCore.Y0Far

/-! The sweep of `y0f` from 8 on: the inputs `M*2^(e-20)` for `13 ≤ e < 16`. -/

namespace AsIf.Y0
open MathCore BesselJ

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem s13_0 : slab false (cut 13 ds0) (share 1 0 deepFar) 13 [0] = true := by decide +kernel
theorem s13_1 : slab false (cut 13 ds0) (share 1 0 deepFar) 13 [1] = true := by decide +kernel
theorem s13_2 : slab false (cut 13 ds0) (share 1 0 deepFar) 13 [2] = true := by decide +kernel
theorem s13_3 : slab false (cut 13 ds0) (share 1 0 deepFar) 13 [3] = true := by decide +kernel
theorem s13_4 : slab false (cut 13 ds0) (share 1 0 deepFar) 13 [4] = true := by decide +kernel
theorem s13_5 : slab false (cut 13 ds0) (share 1 0 deepFar) 13 [5] = true := by decide +kernel
theorem s13_6 : slab false (cut 13 ds0) (share 1 0 deepFar) 13 [6] = true := by decide +kernel
theorem s13_7 : slab false (cut 13 ds0) (share 1 0 deepFar) 13 [7] = true := by decide +kernel
theorem s13_8 : slab false (cut 13 ds0) (share 1 0 deepFar) 13 [8] = true := by decide +kernel
theorem s13_9 : slab false (cut 13 ds0) (share 1 0 deepFar) 13 [9] = true := by decide +kernel
theorem s13_10 : slab false (cut 13 ds0) (share 1 0 deepFar) 13 [10] = true := by decide +kernel
theorem s13_11 : slab false (cut 13 ds0) (share 1 0 deepFar) 13 [11] = true := by decide +kernel
theorem s13_12 : slab false (cut 13 ds0) (share 1 0 deepFar) 13 [12] = true := by decide +kernel
theorem s13_13 : slab false (cut 13 ds0) (share 1 0 deepFar) 13 [13] = true := by decide +kernel
theorem s13_14 : slab false (cut 13 ds0) (share 1 0 deepFar) 13 [14] = true := by decide +kernel
theorem s13_15 : slab false (cut 13 ds0) (share 1 0 deepFar) 13 [15] = true := by decide +kernel
theorem s13_16 : slab false (cut 13 ds0) (share 1 0 deepFar) 13 [16] = true := by decide +kernel
theorem s13_17 : slab false (cut 13 ds0) (share 1 0 deepFar) 13 [17] = true := by decide +kernel
theorem s13_18 : slab false (cut 13 ds0) (share 1 0 deepFar) 13 [18] = true := by decide +kernel
theorem s13_19 : slab false (cut 13 ds0) (share 1 0 deepFar) 13 [19] = true := by decide +kernel
theorem s13_20 : slab false (cut 13 ds0) (share 1 0 deepFar) 13 [20] = true := by decide +kernel
theorem s13_21 : slab false (cut 13 ds0) (share 1 0 deepFar) 13 [21] = true := by decide +kernel
theorem s13_22 : slab false (cut 13 ds0) (share 1 0 deepFar) 13 [22] = true := by decide +kernel
theorem s13_23 : slab false (cut 13 ds0) (share 1 0 deepFar) 13 [23] = true := by decide +kernel
theorem s13_24 : slab false (cut 13 ds0) (share 1 0 deepFar) 13 [24] = true := by decide +kernel
theorem s13_25 : slab false (cut 13 ds0) (share 1 0 deepFar) 13 [25] = true := by decide +kernel
theorem s13_26 : slab false (cut 13 ds0) (share 1 0 deepFar) 13 [26] = true := by decide +kernel
theorem s13_27 : slab false (cut 13 ds0) (share 1 0 deepFar) 13 [27] = true := by decide +kernel
theorem s13_28 : slab false (cut 13 ds0) (share 1 0 deepFar) 13 [28] = true := by decide +kernel
theorem s13_29 : slab false (cut 13 ds0) (share 1 0 deepFar) 13 [29] = true := by decide +kernel
theorem s13_30 : slab false (cut 13 ds0) (share 1 0 deepFar) 13 [30] = true := by decide +kernel
theorem s13_31 : slab false (cut 13 ds0) (share 1 0 deepFar) 13 [31] = true := by decide +kernel
theorem sweep13 : ∀ p < 32, Swept false (cut 13 ds0) deepFar 13 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s13_0)) (.one s13_1)) (.one s13_2)) (.one s13_3)) (.one s13_4)) (.one s13_5)) (.one s13_6)) (.one s13_7)) (.one s13_8)) (.one s13_9)) (.one s13_10)) (.one s13_11)) (.one s13_12)) (.one s13_13)) (.one s13_14)) (.one s13_15)) (.one s13_16)) (.one s13_17)) (.one s13_18)) (.one s13_19)) (.one s13_20)) (.one s13_21)) (.one s13_22)) (.one s13_23)) (.one s13_24)) (.one s13_25)) (.one s13_26)) (.one s13_27)) (.one s13_28)) (.one s13_29)) (.one s13_30)) (.one s13_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 13 ds0) deepFar 13 p) p (Nat.zero_le p) hp
theorem s14_0 : slab false (cut 14 ds0) (share 1 0 deepFar) 14 [0] = true := by decide +kernel
theorem s14_1 : slab false (cut 14 ds0) (share 1 0 deepFar) 14 [1] = true := by decide +kernel
theorem s14_2 : slab false (cut 14 ds0) (share 1 0 deepFar) 14 [2] = true := by decide +kernel
theorem s14_3 : slab false (cut 14 ds0) (share 1 0 deepFar) 14 [3] = true := by decide +kernel
theorem s14_4 : slab false (cut 14 ds0) (share 1 0 deepFar) 14 [4] = true := by decide +kernel
theorem s14_5 : slab false (cut 14 ds0) (share 1 0 deepFar) 14 [5] = true := by decide +kernel
theorem s14_6 : slab false (cut 14 ds0) (share 1 0 deepFar) 14 [6] = true := by decide +kernel
theorem s14_7 : slab false (cut 14 ds0) (share 1 0 deepFar) 14 [7] = true := by decide +kernel
theorem s14_8 : slab false (cut 14 ds0) (share 1 0 deepFar) 14 [8] = true := by decide +kernel
theorem s14_9 : slab false (cut 14 ds0) (share 1 0 deepFar) 14 [9] = true := by decide +kernel
theorem s14_10 : slab false (cut 14 ds0) (share 1 0 deepFar) 14 [10] = true := by decide +kernel
theorem s14_11 : slab false (cut 14 ds0) (share 1 0 deepFar) 14 [11] = true := by decide +kernel
theorem s14_12 : slab false (cut 14 ds0) (share 1 0 deepFar) 14 [12] = true := by decide +kernel
theorem s14_13 : slab false (cut 14 ds0) (share 1 0 deepFar) 14 [13] = true := by decide +kernel
theorem s14_14 : slab false (cut 14 ds0) (share 1 0 deepFar) 14 [14] = true := by decide +kernel
theorem s14_15 : slab false (cut 14 ds0) (share 1 0 deepFar) 14 [15] = true := by decide +kernel
theorem s14_16 : slab false (cut 14 ds0) (share 1 0 deepFar) 14 [16] = true := by decide +kernel
theorem s14_17 : slab false (cut 14 ds0) (share 1 0 deepFar) 14 [17] = true := by decide +kernel
theorem s14_18 : slab false (cut 14 ds0) (share 1 0 deepFar) 14 [18] = true := by decide +kernel
theorem s14_19 : slab false (cut 14 ds0) (share 1 0 deepFar) 14 [19] = true := by decide +kernel
theorem s14_20 : slab false (cut 14 ds0) (share 1 0 deepFar) 14 [20] = true := by decide +kernel
theorem s14_21 : slab false (cut 14 ds0) (share 1 0 deepFar) 14 [21] = true := by decide +kernel
theorem s14_22 : slab false (cut 14 ds0) (share 1 0 deepFar) 14 [22] = true := by decide +kernel
theorem s14_23 : slab false (cut 14 ds0) (share 1 0 deepFar) 14 [23] = true := by decide +kernel
theorem s14_24 : slab false (cut 14 ds0) (share 1 0 deepFar) 14 [24] = true := by decide +kernel
theorem s14_25 : slab false (cut 14 ds0) (share 1 0 deepFar) 14 [25] = true := by decide +kernel
theorem s14_26 : slab false (cut 14 ds0) (share 1 0 deepFar) 14 [26] = true := by decide +kernel
theorem s14_27 : slab false (cut 14 ds0) (share 1 0 deepFar) 14 [27] = true := by decide +kernel
theorem s14_28 : slab false (cut 14 ds0) (share 1 0 deepFar) 14 [28] = true := by decide +kernel
theorem s14_29 : slab false (cut 14 ds0) (share 1 0 deepFar) 14 [29] = true := by decide +kernel
theorem s14_30 : slab false (cut 14 ds0) (share 1 0 deepFar) 14 [30] = true := by decide +kernel
theorem s14_31 : slab false (cut 14 ds0) (share 1 0 deepFar) 14 [31] = true := by decide +kernel
theorem sweep14 : ∀ p < 32, Swept false (cut 14 ds0) deepFar 14 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s14_0)) (.one s14_1)) (.one s14_2)) (.one s14_3)) (.one s14_4)) (.one s14_5)) (.one s14_6)) (.one s14_7)) (.one s14_8)) (.one s14_9)) (.one s14_10)) (.one s14_11)) (.one s14_12)) (.one s14_13)) (.one s14_14)) (.one s14_15)) (.one s14_16)) (.one s14_17)) (.one s14_18)) (.one s14_19)) (.one s14_20)) (.one s14_21)) (.one s14_22)) (.one s14_23)) (.one s14_24)) (.one s14_25)) (.one s14_26)) (.one s14_27)) (.one s14_28)) (.one s14_29)) (.one s14_30)) (.one s14_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 14 ds0) deepFar 14 p) p (Nat.zero_le p) hp
theorem s15_0 : slab false (cut 15 ds0) (share 1 0 deepFar) 15 [0] = true := by decide +kernel
theorem s15_1 : slab false (cut 15 ds0) (share 1 0 deepFar) 15 [1] = true := by decide +kernel
theorem s15_2 : slab false (cut 15 ds0) (share 1 0 deepFar) 15 [2] = true := by decide +kernel
theorem s15_3 : slab false (cut 15 ds0) (share 1 0 deepFar) 15 [3] = true := by decide +kernel
theorem s15_4 : slab false (cut 15 ds0) (share 1 0 deepFar) 15 [4] = true := by decide +kernel
theorem s15_5 : slab false (cut 15 ds0) (share 1 0 deepFar) 15 [5] = true := by decide +kernel
theorem s15_6 : slab false (cut 15 ds0) (share 1 0 deepFar) 15 [6] = true := by decide +kernel
theorem s15_7 : slab false (cut 15 ds0) (share 1 0 deepFar) 15 [7] = true := by decide +kernel
theorem s15_8 : slab false (cut 15 ds0) (share 1 0 deepFar) 15 [8] = true := by decide +kernel
theorem s15_9 : slab false (cut 15 ds0) (share 1 0 deepFar) 15 [9] = true := by decide +kernel
theorem s15_10 : slab false (cut 15 ds0) (share 1 0 deepFar) 15 [10] = true := by decide +kernel
theorem s15_11 : slab false (cut 15 ds0) (share 1 0 deepFar) 15 [11] = true := by decide +kernel
theorem s15_12 : slab false (cut 15 ds0) (share 1 0 deepFar) 15 [12] = true := by decide +kernel
theorem s15_13 : slab false (cut 15 ds0) (share 1 0 deepFar) 15 [13] = true := by decide +kernel
theorem s15_14 : slab false (cut 15 ds0) (share 1 0 deepFar) 15 [14] = true := by decide +kernel
theorem s15_15 : slab false (cut 15 ds0) (share 1 0 deepFar) 15 [15] = true := by decide +kernel
theorem s15_16 : slab false (cut 15 ds0) (share 1 0 deepFar) 15 [16] = true := by decide +kernel
theorem s15_17 : slab false (cut 15 ds0) (share 1 0 deepFar) 15 [17] = true := by decide +kernel
theorem s15_18 : slab false (cut 15 ds0) (share 1 0 deepFar) 15 [18] = true := by decide +kernel
theorem s15_19 : slab false (cut 15 ds0) (share 1 0 deepFar) 15 [19] = true := by decide +kernel
theorem s15_20 : slab false (cut 15 ds0) (share 1 0 deepFar) 15 [20] = true := by decide +kernel
theorem s15_21 : slab false (cut 15 ds0) (share 1 0 deepFar) 15 [21] = true := by decide +kernel
theorem s15_22 : slab false (cut 15 ds0) (share 1 0 deepFar) 15 [22] = true := by decide +kernel
theorem s15_23 : slab false (cut 15 ds0) (share 1 0 deepFar) 15 [23] = true := by decide +kernel
theorem s15_24 : slab false (cut 15 ds0) (share 1 0 deepFar) 15 [24] = true := by decide +kernel
theorem s15_25 : slab false (cut 15 ds0) (share 1 0 deepFar) 15 [25] = true := by decide +kernel
theorem s15_26 : slab false (cut 15 ds0) (share 1 0 deepFar) 15 [26] = true := by decide +kernel
theorem s15_27 : slab false (cut 15 ds0) (share 1 0 deepFar) 15 [27] = true := by decide +kernel
theorem s15_28 : slab false (cut 15 ds0) (share 1 0 deepFar) 15 [28] = true := by decide +kernel
theorem s15_29 : slab false (cut 15 ds0) (share 1 0 deepFar) 15 [29] = true := by decide +kernel
theorem s15_30 : slab false (cut 15 ds0) (share 1 0 deepFar) 15 [30] = true := by decide +kernel
theorem s15_31 : slab false (cut 15 ds0) (share 1 0 deepFar) 15 [31] = true := by decide +kernel
theorem sweep15 : ∀ p < 32, Swept false (cut 15 ds0) deepFar 15 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s15_0)) (.one s15_1)) (.one s15_2)) (.one s15_3)) (.one s15_4)) (.one s15_5)) (.one s15_6)) (.one s15_7)) (.one s15_8)) (.one s15_9)) (.one s15_10)) (.one s15_11)) (.one s15_12)) (.one s15_13)) (.one s15_14)) (.one s15_15)) (.one s15_16)) (.one s15_17)) (.one s15_18)) (.one s15_19)) (.one s15_20)) (.one s15_21)) (.one s15_22)) (.one s15_23)) (.one s15_24)) (.one s15_25)) (.one s15_26)) (.one s15_27)) (.one s15_28)) (.one s15_29)) (.one s15_30)) (.one s15_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 15 ds0) deepFar 15 p) p (Nat.zero_le p) hp

theorem sweeps8 : ∀ e, 13 ≤ e → e < 16 → ∀ p < 32, Swept false (cut e ds0) deepFar e p :=
  rows_add (rows_add (rows_add (rows_none 13) sweep13) sweep14) sweep15

end AsIf.Y0
