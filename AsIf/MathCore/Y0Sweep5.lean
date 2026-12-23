import AsIf.MathCore.Y0Far

/-! The sweep of `y0f` from 8 on: the inputs `M*2^(e-20)` for `5 ≤ e < 7`. -/

namespace AsIf.Y0
open MathCore BesselJ

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem s5_0 : slab false (cut 5 ds0) (share 1 0 deepFar) 5 [0] = true := by decide +kernel
theorem s5_1 : slab false (cut 5 ds0) (share 1 0 deepFar) 5 [1] = true := by decide +kernel
theorem s5_2 : slab false (cut 5 ds0) (share 1 0 deepFar) 5 [2] = true := by decide +kernel
theorem s5_3 : slab false (cut 5 ds0) (share 1 0 deepFar) 5 [3] = true := by decide +kernel
theorem s5_4 : slab false (cut 5 ds0) (share 1 0 deepFar) 5 [4] = true := by decide +kernel
theorem s5_5 : slab false (cut 5 ds0) (share 1 0 deepFar) 5 [5] = true := by decide +kernel
theorem s5_6 : slab false (cut 5 ds0) (share 1 0 deepFar) 5 [6] = true := by decide +kernel
theorem s5_7 : slab false (cut 5 ds0) (share 1 0 deepFar) 5 [7] = true := by decide +kernel
theorem s5_8 : slab false (cut 5 ds0) (share 1 0 deepFar) 5 [8] = true := by decide +kernel
theorem s5_9 : slab false (cut 5 ds0) (share 1 0 deepFar) 5 [9] = true := by decide +kernel
theorem s5_10 : slab false (cut 5 ds0) (share 1 0 deepFar) 5 [10] = true := by decide +kernel
theorem s5_11 : slab false (cut 5 ds0) (share 1 0 deepFar) 5 [11] = true := by decide +kernel
theorem s5_12 : slab false (cut 5 ds0) (share 1 0 deepFar) 5 [12] = true := by decide +kernel
theorem s5_13 : slab false (cut 5 ds0) (share 1 0 deepFar) 5 [13] = true := by decide +kernel
theorem s5_14 : slab false (cut 5 ds0) (share 1 0 deepFar) 5 [14] = true := by decide +kernel
theorem s5_15 : slab false (cut 5 ds0) (share 1 0 deepFar) 5 [15] = true := by decide +kernel
theorem s5_16 : slab false (cut 5 ds0) (share 1 0 deepFar) 5 [16] = true := by decide +kernel
theorem s5_17 : slab false (cut 5 ds0) (share 1 0 deepFar) 5 [17] = true := by decide +kernel
theorem s5_18 : slab false (cut 5 ds0) (share 1 0 deepFar) 5 [18] = true := by decide +kernel
theorem s5_19 : slab false (cut 5 ds0) (share 1 0 deepFar) 5 [19] = true := by decide +kernel
theorem s5_20 : slab false (cut 5 ds0) (share 1 0 deepFar) 5 [20] = true := by decide +kernel
theorem s5_21 : slab false (cut 5 ds0) (share 1 0 deepFar) 5 [21] = true := by decide +kernel
theorem s5_22 : slab false (cut 5 ds0) (share 1 0 deepFar) 5 [22] = true := by decide +kernel
theorem s5_23 : slab false (cut 5 ds0) (share 1 0 deepFar) 5 [23] = true := by decide +kernel
theorem s5_24 : slab false (cut 5 ds0) (share 1 0 deepFar) 5 [24] = true := by decide +kernel
theorem s5_25 : slab false (cut 5 ds0) (share 1 0 deepFar) 5 [25] = true := by decide +kernel
theorem s5_26 : slab false (cut 5 ds0) (share 1 0 deepFar) 5 [26] = true := by decide +kernel
theorem s5_27 : slab false (cut 5 ds0) (share 1 0 deepFar) 5 [27] = true := by decide +kernel
theorem s5_28 : slab false (cut 5 ds0) (share 1 0 deepFar) 5 [28] = true := by decide +kernel
theorem s5_29 : slab false (cut 5 ds0) (share 1 0 deepFar) 5 [29] = true := by decide +kernel
theorem s5_30 : slab false (cut 5 ds0) (share 1 0 deepFar) 5 [30] = true := by decide +kernel
theorem s5_31 : slab false (cut 5 ds0) (share 1 0 deepFar) 5 [31] = true := by decide +kernel
theorem sweep5 : ∀ p < 32, Swept false (cut 5 ds0) deepFar 5 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s5_0)) (.one s5_1)) (.one s5_2)) (.one s5_3)) (.one s5_4)) (.one s5_5)) (.one s5_6)) (.one s5_7)) (.one s5_8)) (.one s5_9)) (.one s5_10)) (.one s5_11)) (.one s5_12)) (.one s5_13)) (.one s5_14)) (.one s5_15)) (.one s5_16)) (.one s5_17)) (.one s5_18)) (.one s5_19)) (.one s5_20)) (.one s5_21)) (.one s5_22)) (.one s5_23)) (.one s5_24)) (.one s5_25)) (.one s5_26)) (.one s5_27)) (.one s5_28)) (.one s5_29)) (.one s5_30)) (.one s5_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 5 ds0) deepFar 5 p) p (Nat.zero_le p) hp
theorem s6_0 : slab false (cut 6 ds0) (share 1 0 deepFar) 6 [0] = true := by decide +kernel
theorem s6_1 : slab false (cut 6 ds0) (share 1 0 deepFar) 6 [1] = true := by decide +kernel
theorem s6_2 : slab false (cut 6 ds0) (share 1 0 deepFar) 6 [2] = true := by decide +kernel
theorem s6_3 : slab false (cut 6 ds0) (share 1 0 deepFar) 6 [3] = true := by decide +kernel
theorem s6_4 : slab false (cut 6 ds0) (share 1 0 deepFar) 6 [4] = true := by decide +kernel
theorem s6_5 : slab false (cut 6 ds0) (share 1 0 deepFar) 6 [5] = true := by decide +kernel
theorem s6_6 : slab false (cut 6 ds0) (share 1 0 deepFar) 6 [6] = true := by decide +kernel
theorem s6_7 : slab false (cut 6 ds0) (share 1 0 deepFar) 6 [7] = true := by decide +kernel
theorem s6_8 : slab false (cut 6 ds0) (share 1 0 deepFar) 6 [8] = true := by decide +kernel
theorem s6_9 : slab false (cut 6 ds0) (share 1 0 deepFar) 6 [9] = true := by decide +kernel
theorem s6_10 : slab false (cut 6 ds0) (share 1 0 deepFar) 6 [10] = true := by decide +kernel
theorem s6_11 : slab false (cut 6 ds0) (share 1 0 deepFar) 6 [11] = true := by decide +kernel
theorem s6_12 : slab false (cut 6 ds0) (share 1 0 deepFar) 6 [12] = true := by decide +kernel
theorem s6_13 : slab false (cut 6 ds0) (share 1 0 deepFar) 6 [13] = true := by decide +kernel
theorem s6_14 : slab false (cut 6 ds0) (share 1 0 deepFar) 6 [14] = true := by decide +kernel
theorem s6_15 : slab false (cut 6 ds0) (share 1 0 deepFar) 6 [15] = true := by decide +kernel
theorem s6_16 : slab false (cut 6 ds0) (share 1 0 deepFar) 6 [16] = true := by decide +kernel
theorem s6_17 : slab false (cut 6 ds0) (share 1 0 deepFar) 6 [17] = true := by decide +kernel
theorem s6_18 : slab false (cut 6 ds0) (share 1 0 deepFar) 6 [18] = true := by decide +kernel
theorem s6_19 : slab false (cut 6 ds0) (share 1 0 deepFar) 6 [19] = true := by decide +kernel
theorem s6_20 : slab false (cut 6 ds0) (share 1 0 deepFar) 6 [20] = true := by decide +kernel
theorem s6_21 : slab false (cut 6 ds0) (share 1 0 deepFar) 6 [21] = true := by decide +kernel
theorem s6_22 : slab false (cut 6 ds0) (share 1 0 deepFar) 6 [22] = true := by decide +kernel
theorem s6_23 : slab false (cut 6 ds0) (share 1 0 deepFar) 6 [23] = true := by decide +kernel
theorem s6_24 : slab false (cut 6 ds0) (share 1 0 deepFar) 6 [24] = true := by decide +kernel
theorem s6_25 : slab false (cut 6 ds0) (share 1 0 deepFar) 6 [25] = true := by decide +kernel
theorem s6_26 : slab false (cut 6 ds0) (share 1 0 deepFar) 6 [26] = true := by decide +kernel
theorem s6_27 : slab false (cut 6 ds0) (share 1 0 deepFar) 6 [27] = true := by decide +kernel
theorem s6_28 : slab false (cut 6 ds0) (share 1 0 deepFar) 6 [28] = true := by decide +kernel
theorem s6_29 : slab false (cut 6 ds0) (share 1 0 deepFar) 6 [29] = true := by decide +kernel
theorem s6_30 : slab false (cut 6 ds0) (share 1 0 deepFar) 6 [30] = true := by decide +kernel
theorem s6_31 : slab false (cut 6 ds0) (share 1 0 deepFar) 6 [31] = true := by decide +kernel
theorem sweep6 : ∀ p < 32, Swept false (cut 6 ds0) deepFar 6 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s6_0)) (.one s6_1)) (.one s6_2)) (.one s6_3)) (.one s6_4)) (.one s6_5)) (.one s6_6)) (.one s6_7)) (.one s6_8)) (.one s6_9)) (.one s6_10)) (.one s6_11)) (.one s6_12)) (.one s6_13)) (.one s6_14)) (.one s6_15)) (.one s6_16)) (.one s6_17)) (.one s6_18)) (.one s6_19)) (.one s6_20)) (.one s6_21)) (.one s6_22)) (.one s6_23)) (.one s6_24)) (.one s6_25)) (.one s6_26)) (.one s6_27)) (.one s6_28)) (.one s6_29)) (.one s6_30)) (.one s6_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 6 ds0) deepFar 6 p) p (Nat.zero_le p) hp

theorem sweeps5 : ∀ e, 5 ≤ e → e < 7 → ∀ p < 32, Swept false (cut e ds0) deepFar e p :=
  rows_add (rows_add (rows_none 5) sweep5) sweep6

end AsIf.Y0
