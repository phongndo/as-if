import AsIf.MathCore.Y0Far

/-! The sweep of `y0f` from 8 on: the inputs `M*2^(e-20)` for `43 ≤ e < 46`. -/

namespace AsIf.Y0
open MathCore BesselJ

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem s43_0 : slab false (cut 43 ds0) (share 1 0 deepFar) 43 [0] = true := by decide +kernel
theorem s43_1 : slab false (cut 43 ds0) (share 1 0 deepFar) 43 [1] = true := by decide +kernel
theorem s43_2 : slab false (cut 43 ds0) (share 1 0 deepFar) 43 [2] = true := by decide +kernel
theorem s43_3 : slab false (cut 43 ds0) (share 1 0 deepFar) 43 [3] = true := by decide +kernel
theorem s43_4 : slab false (cut 43 ds0) (share 1 0 deepFar) 43 [4] = true := by decide +kernel
theorem s43_5 : slab false (cut 43 ds0) (share 1 0 deepFar) 43 [5] = true := by decide +kernel
theorem s43_6 : slab false (cut 43 ds0) (share 1 0 deepFar) 43 [6] = true := by decide +kernel
theorem s43_7 : slab false (cut 43 ds0) (share 1 0 deepFar) 43 [7] = true := by decide +kernel
theorem s43_8 : slab false (cut 43 ds0) (share 1 0 deepFar) 43 [8] = true := by decide +kernel
theorem s43_9 : slab false (cut 43 ds0) (share 1 0 deepFar) 43 [9] = true := by decide +kernel
theorem s43_10 : slab false (cut 43 ds0) (share 1 0 deepFar) 43 [10] = true := by decide +kernel
theorem s43_11 : slab false (cut 43 ds0) (share 1 0 deepFar) 43 [11] = true := by decide +kernel
theorem s43_12 : slab false (cut 43 ds0) (share 1 0 deepFar) 43 [12] = true := by decide +kernel
theorem s43_13 : slab false (cut 43 ds0) (share 1 0 deepFar) 43 [13] = true := by decide +kernel
theorem s43_14 : slab false (cut 43 ds0) (share 1 0 deepFar) 43 [14] = true := by decide +kernel
theorem s43_15 : slab false (cut 43 ds0) (share 1 0 deepFar) 43 [15] = true := by decide +kernel
theorem s43_16 : slab false (cut 43 ds0) (share 1 0 deepFar) 43 [16] = true := by decide +kernel
theorem s43_17 : slab false (cut 43 ds0) (share 1 0 deepFar) 43 [17] = true := by decide +kernel
theorem s43_18 : slab false (cut 43 ds0) (share 1 0 deepFar) 43 [18] = true := by decide +kernel
theorem s43_19 : slab false (cut 43 ds0) (share 1 0 deepFar) 43 [19] = true := by decide +kernel
theorem s43_20 : slab false (cut 43 ds0) (share 1 0 deepFar) 43 [20] = true := by decide +kernel
theorem s43_21 : slab false (cut 43 ds0) (share 1 0 deepFar) 43 [21] = true := by decide +kernel
theorem s43_22 : slab false (cut 43 ds0) (share 1 0 deepFar) 43 [22] = true := by decide +kernel
theorem s43_23 : slab false (cut 43 ds0) (share 1 0 deepFar) 43 [23] = true := by decide +kernel
theorem s43_24 : slab false (cut 43 ds0) (share 1 0 deepFar) 43 [24] = true := by decide +kernel
theorem s43_25 : slab false (cut 43 ds0) (share 1 0 deepFar) 43 [25] = true := by decide +kernel
theorem s43_26 : slab false (cut 43 ds0) (share 1 0 deepFar) 43 [26] = true := by decide +kernel
theorem s43_27 : slab false (cut 43 ds0) (share 1 0 deepFar) 43 [27] = true := by decide +kernel
theorem s43_28 : slab false (cut 43 ds0) (share 1 0 deepFar) 43 [28] = true := by decide +kernel
theorem s43_29 : slab false (cut 43 ds0) (share 1 0 deepFar) 43 [29] = true := by decide +kernel
theorem s43_30 : slab false (cut 43 ds0) (share 1 0 deepFar) 43 [30] = true := by decide +kernel
theorem s43_31 : slab false (cut 43 ds0) (share 1 0 deepFar) 43 [31] = true := by decide +kernel
theorem sweep43 : ∀ p < 32, Swept false (cut 43 ds0) deepFar 43 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s43_0)) (.one s43_1)) (.one s43_2)) (.one s43_3)) (.one s43_4)) (.one s43_5)) (.one s43_6)) (.one s43_7)) (.one s43_8)) (.one s43_9)) (.one s43_10)) (.one s43_11)) (.one s43_12)) (.one s43_13)) (.one s43_14)) (.one s43_15)) (.one s43_16)) (.one s43_17)) (.one s43_18)) (.one s43_19)) (.one s43_20)) (.one s43_21)) (.one s43_22)) (.one s43_23)) (.one s43_24)) (.one s43_25)) (.one s43_26)) (.one s43_27)) (.one s43_28)) (.one s43_29)) (.one s43_30)) (.one s43_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 43 ds0) deepFar 43 p) p (Nat.zero_le p) hp
theorem s44_0 : slab false (cut 44 ds0) (share 1 0 deepFar) 44 [0] = true := by decide +kernel
theorem s44_1 : slab false (cut 44 ds0) (share 1 0 deepFar) 44 [1] = true := by decide +kernel
theorem s44_2 : slab false (cut 44 ds0) (share 1 0 deepFar) 44 [2] = true := by decide +kernel
theorem s44_3 : slab false (cut 44 ds0) (share 1 0 deepFar) 44 [3] = true := by decide +kernel
theorem s44_4 : slab false (cut 44 ds0) (share 1 0 deepFar) 44 [4] = true := by decide +kernel
theorem s44_5 : slab false (cut 44 ds0) (share 1 0 deepFar) 44 [5] = true := by decide +kernel
theorem s44_6 : slab false (cut 44 ds0) (share 1 0 deepFar) 44 [6] = true := by decide +kernel
theorem s44_7 : slab false (cut 44 ds0) (share 1 0 deepFar) 44 [7] = true := by decide +kernel
theorem s44_8 : slab false (cut 44 ds0) (share 1 0 deepFar) 44 [8] = true := by decide +kernel
theorem s44_9 : slab false (cut 44 ds0) (share 1 0 deepFar) 44 [9] = true := by decide +kernel
theorem s44_10 : slab false (cut 44 ds0) (share 1 0 deepFar) 44 [10] = true := by decide +kernel
theorem s44_11 : slab false (cut 44 ds0) (share 1 0 deepFar) 44 [11] = true := by decide +kernel
theorem s44_12 : slab false (cut 44 ds0) (share 1 0 deepFar) 44 [12] = true := by decide +kernel
theorem s44_13 : slab false (cut 44 ds0) (share 1 0 deepFar) 44 [13] = true := by decide +kernel
theorem s44_14 : slab false (cut 44 ds0) (share 1 0 deepFar) 44 [14] = true := by decide +kernel
theorem s44_15 : slab false (cut 44 ds0) (share 1 0 deepFar) 44 [15] = true := by decide +kernel
theorem s44_16 : slab false (cut 44 ds0) (share 1 0 deepFar) 44 [16] = true := by decide +kernel
theorem s44_17 : slab false (cut 44 ds0) (share 1 0 deepFar) 44 [17] = true := by decide +kernel
theorem s44_18 : slab false (cut 44 ds0) (share 1 0 deepFar) 44 [18] = true := by decide +kernel
theorem s44_19 : slab false (cut 44 ds0) (share 1 0 deepFar) 44 [19] = true := by decide +kernel
theorem s44_20 : slab false (cut 44 ds0) (share 1 0 deepFar) 44 [20] = true := by decide +kernel
theorem s44_21 : slab false (cut 44 ds0) (share 1 0 deepFar) 44 [21] = true := by decide +kernel
theorem s44_22 : slab false (cut 44 ds0) (share 1 0 deepFar) 44 [22] = true := by decide +kernel
theorem s44_23 : slab false (cut 44 ds0) (share 1 0 deepFar) 44 [23] = true := by decide +kernel
theorem s44_24 : slab false (cut 44 ds0) (share 1 0 deepFar) 44 [24] = true := by decide +kernel
theorem s44_25 : slab false (cut 44 ds0) (share 1 0 deepFar) 44 [25] = true := by decide +kernel
theorem s44_26 : slab false (cut 44 ds0) (share 1 0 deepFar) 44 [26] = true := by decide +kernel
theorem s44_27 : slab false (cut 44 ds0) (share 1 0 deepFar) 44 [27] = true := by decide +kernel
theorem s44_28 : slab false (cut 44 ds0) (share 1 0 deepFar) 44 [28] = true := by decide +kernel
theorem s44_29 : slab false (cut 44 ds0) (share 1 0 deepFar) 44 [29] = true := by decide +kernel
theorem s44_30 : slab false (cut 44 ds0) (share 1 0 deepFar) 44 [30] = true := by decide +kernel
theorem s44_31 : slab false (cut 44 ds0) (share 1 0 deepFar) 44 [31] = true := by decide +kernel
theorem sweep44 : ∀ p < 32, Swept false (cut 44 ds0) deepFar 44 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s44_0)) (.one s44_1)) (.one s44_2)) (.one s44_3)) (.one s44_4)) (.one s44_5)) (.one s44_6)) (.one s44_7)) (.one s44_8)) (.one s44_9)) (.one s44_10)) (.one s44_11)) (.one s44_12)) (.one s44_13)) (.one s44_14)) (.one s44_15)) (.one s44_16)) (.one s44_17)) (.one s44_18)) (.one s44_19)) (.one s44_20)) (.one s44_21)) (.one s44_22)) (.one s44_23)) (.one s44_24)) (.one s44_25)) (.one s44_26)) (.one s44_27)) (.one s44_28)) (.one s44_29)) (.one s44_30)) (.one s44_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 44 ds0) deepFar 44 p) p (Nat.zero_le p) hp
theorem s45_0 : slab false (cut 45 ds0) (share 1 0 deepFar) 45 [0] = true := by decide +kernel
theorem s45_1 : slab false (cut 45 ds0) (share 1 0 deepFar) 45 [1] = true := by decide +kernel
theorem s45_2 : slab false (cut 45 ds0) (share 1 0 deepFar) 45 [2] = true := by decide +kernel
theorem s45_3 : slab false (cut 45 ds0) (share 1 0 deepFar) 45 [3] = true := by decide +kernel
theorem s45_4 : slab false (cut 45 ds0) (share 1 0 deepFar) 45 [4] = true := by decide +kernel
theorem s45_5 : slab false (cut 45 ds0) (share 1 0 deepFar) 45 [5] = true := by decide +kernel
theorem s45_6 : slab false (cut 45 ds0) (share 1 0 deepFar) 45 [6] = true := by decide +kernel
theorem s45_7 : slab false (cut 45 ds0) (share 1 0 deepFar) 45 [7] = true := by decide +kernel
theorem s45_8 : slab false (cut 45 ds0) (share 1 0 deepFar) 45 [8] = true := by decide +kernel
theorem s45_9 : slab false (cut 45 ds0) (share 1 0 deepFar) 45 [9] = true := by decide +kernel
theorem s45_10 : slab false (cut 45 ds0) (share 1 0 deepFar) 45 [10] = true := by decide +kernel
theorem s45_11 : slab false (cut 45 ds0) (share 1 0 deepFar) 45 [11] = true := by decide +kernel
theorem s45_12 : slab false (cut 45 ds0) (share 1 0 deepFar) 45 [12] = true := by decide +kernel
theorem s45_13 : slab false (cut 45 ds0) (share 1 0 deepFar) 45 [13] = true := by decide +kernel
theorem s45_14 : slab false (cut 45 ds0) (share 1 0 deepFar) 45 [14] = true := by decide +kernel
theorem s45_15 : slab false (cut 45 ds0) (share 1 0 deepFar) 45 [15] = true := by decide +kernel
theorem s45_16 : slab false (cut 45 ds0) (share 1 0 deepFar) 45 [16] = true := by decide +kernel
theorem s45_17 : slab false (cut 45 ds0) (share 1 0 deepFar) 45 [17] = true := by decide +kernel
theorem s45_18 : slab false (cut 45 ds0) (share 1 0 deepFar) 45 [18] = true := by decide +kernel
theorem s45_19 : slab false (cut 45 ds0) (share 1 0 deepFar) 45 [19] = true := by decide +kernel
theorem s45_20 : slab false (cut 45 ds0) (share 1 0 deepFar) 45 [20] = true := by decide +kernel
theorem s45_21 : slab false (cut 45 ds0) (share 1 0 deepFar) 45 [21] = true := by decide +kernel
theorem s45_22 : slab false (cut 45 ds0) (share 1 0 deepFar) 45 [22] = true := by decide +kernel
theorem s45_23 : slab false (cut 45 ds0) (share 1 0 deepFar) 45 [23] = true := by decide +kernel
theorem s45_24 : slab false (cut 45 ds0) (share 1 0 deepFar) 45 [24] = true := by decide +kernel
theorem s45_25 : slab false (cut 45 ds0) (share 1 0 deepFar) 45 [25] = true := by decide +kernel
theorem s45_26 : slab false (cut 45 ds0) (share 1 0 deepFar) 45 [26] = true := by decide +kernel
theorem s45_27 : slab false (cut 45 ds0) (share 1 0 deepFar) 45 [27] = true := by decide +kernel
theorem s45_28 : slab false (cut 45 ds0) (share 1 0 deepFar) 45 [28] = true := by decide +kernel
theorem s45_29 : slab false (cut 45 ds0) (share 1 0 deepFar) 45 [29] = true := by decide +kernel
theorem s45_30 : slab false (cut 45 ds0) (share 1 0 deepFar) 45 [30] = true := by decide +kernel
theorem s45_31 : slab false (cut 45 ds0) (share 1 0 deepFar) 45 [31] = true := by decide +kernel
theorem sweep45 : ∀ p < 32, Swept false (cut 45 ds0) deepFar 45 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s45_0)) (.one s45_1)) (.one s45_2)) (.one s45_3)) (.one s45_4)) (.one s45_5)) (.one s45_6)) (.one s45_7)) (.one s45_8)) (.one s45_9)) (.one s45_10)) (.one s45_11)) (.one s45_12)) (.one s45_13)) (.one s45_14)) (.one s45_15)) (.one s45_16)) (.one s45_17)) (.one s45_18)) (.one s45_19)) (.one s45_20)) (.one s45_21)) (.one s45_22)) (.one s45_23)) (.one s45_24)) (.one s45_25)) (.one s45_26)) (.one s45_27)) (.one s45_28)) (.one s45_29)) (.one s45_30)) (.one s45_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 45 ds0) deepFar 45 p) p (Nat.zero_le p) hp

theorem sweeps18 : ∀ e, 43 ≤ e → e < 46 → ∀ p < 32, Swept false (cut e ds0) deepFar e p :=
  rows_add (rows_add (rows_add (rows_none 43) sweep43) sweep44) sweep45

end AsIf.Y0
