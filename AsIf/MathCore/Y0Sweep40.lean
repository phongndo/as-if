import AsIf.MathCore.Y0Far

/-! The sweep of `y0f` from 8 on: the inputs `M*2^(e-20)` for `109 ≤ e < 112`. -/

namespace AsIf.Y0
open MathCore BesselJ

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem s109_0 : slab false (cut 109 ds0) (share 1 0 deepFar) 109 [0] = true := by decide +kernel
theorem s109_1 : slab false (cut 109 ds0) (share 1 0 deepFar) 109 [1] = true := by decide +kernel
theorem s109_2 : slab false (cut 109 ds0) (share 1 0 deepFar) 109 [2] = true := by decide +kernel
theorem s109_3 : slab false (cut 109 ds0) (share 1 0 deepFar) 109 [3] = true := by decide +kernel
theorem s109_4 : slab false (cut 109 ds0) (share 1 0 deepFar) 109 [4] = true := by decide +kernel
theorem s109_5 : slab false (cut 109 ds0) (share 1 0 deepFar) 109 [5] = true := by decide +kernel
theorem s109_6 : slab false (cut 109 ds0) (share 1 0 deepFar) 109 [6] = true := by decide +kernel
theorem s109_7 : slab false (cut 109 ds0) (share 1 0 deepFar) 109 [7] = true := by decide +kernel
theorem s109_8 : slab false (cut 109 ds0) (share 1 0 deepFar) 109 [8] = true := by decide +kernel
theorem s109_9 : slab false (cut 109 ds0) (share 1 0 deepFar) 109 [9] = true := by decide +kernel
theorem s109_10 : slab false (cut 109 ds0) (share 1 0 deepFar) 109 [10] = true := by decide +kernel
theorem s109_11 : slab false (cut 109 ds0) (share 1 0 deepFar) 109 [11] = true := by decide +kernel
theorem s109_12 : slab false (cut 109 ds0) (share 1 0 deepFar) 109 [12] = true := by decide +kernel
theorem s109_13 : slab false (cut 109 ds0) (share 1 0 deepFar) 109 [13] = true := by decide +kernel
theorem s109_14 : slab false (cut 109 ds0) (share 1 0 deepFar) 109 [14] = true := by decide +kernel
theorem s109_15 : slab false (cut 109 ds0) (share 1 0 deepFar) 109 [15] = true := by decide +kernel
theorem s109_16 : slab false (cut 109 ds0) (share 1 0 deepFar) 109 [16] = true := by decide +kernel
theorem s109_17 : slab false (cut 109 ds0) (share 1 0 deepFar) 109 [17] = true := by decide +kernel
theorem s109_18 : slab false (cut 109 ds0) (share 1 0 deepFar) 109 [18] = true := by decide +kernel
theorem s109_19 : slab false (cut 109 ds0) (share 1 0 deepFar) 109 [19] = true := by decide +kernel
theorem s109_20 : slab false (cut 109 ds0) (share 1 0 deepFar) 109 [20] = true := by decide +kernel
theorem s109_21 : slab false (cut 109 ds0) (share 1 0 deepFar) 109 [21] = true := by decide +kernel
theorem s109_22 : slab false (cut 109 ds0) (share 1 0 deepFar) 109 [22] = true := by decide +kernel
theorem s109_23 : slab false (cut 109 ds0) (share 1 0 deepFar) 109 [23] = true := by decide +kernel
theorem s109_24 : slab false (cut 109 ds0) (share 1 0 deepFar) 109 [24] = true := by decide +kernel
theorem s109_25 : slab false (cut 109 ds0) (share 1 0 deepFar) 109 [25] = true := by decide +kernel
theorem s109_26 : slab false (cut 109 ds0) (share 1 0 deepFar) 109 [26] = true := by decide +kernel
theorem s109_27 : slab false (cut 109 ds0) (share 1 0 deepFar) 109 [27] = true := by decide +kernel
theorem s109_28 : slab false (cut 109 ds0) (share 1 0 deepFar) 109 [28] = true := by decide +kernel
theorem s109_29 : slab false (cut 109 ds0) (share 1 0 deepFar) 109 [29] = true := by decide +kernel
theorem s109_30 : slab false (cut 109 ds0) (share 1 0 deepFar) 109 [30] = true := by decide +kernel
theorem s109_31 : slab false (cut 109 ds0) (share 1 0 deepFar) 109 [31] = true := by decide +kernel
theorem sweep109 : ∀ p < 32, Swept false (cut 109 ds0) deepFar 109 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s109_0)) (.one s109_1)) (.one s109_2)) (.one s109_3)) (.one s109_4)) (.one s109_5)) (.one s109_6)) (.one s109_7)) (.one s109_8)) (.one s109_9)) (.one s109_10)) (.one s109_11)) (.one s109_12)) (.one s109_13)) (.one s109_14)) (.one s109_15)) (.one s109_16)) (.one s109_17)) (.one s109_18)) (.one s109_19)) (.one s109_20)) (.one s109_21)) (.one s109_22)) (.one s109_23)) (.one s109_24)) (.one s109_25)) (.one s109_26)) (.one s109_27)) (.one s109_28)) (.one s109_29)) (.one s109_30)) (.one s109_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 109 ds0) deepFar 109 p) p (Nat.zero_le p) hp
theorem s110_0 : slab false (cut 110 ds0) (share 1 0 deepFar) 110 [0] = true := by decide +kernel
theorem s110_1 : slab false (cut 110 ds0) (share 1 0 deepFar) 110 [1] = true := by decide +kernel
theorem s110_2 : slab false (cut 110 ds0) (share 1 0 deepFar) 110 [2] = true := by decide +kernel
theorem s110_3 : slab false (cut 110 ds0) (share 1 0 deepFar) 110 [3] = true := by decide +kernel
theorem s110_4 : slab false (cut 110 ds0) (share 1 0 deepFar) 110 [4] = true := by decide +kernel
theorem s110_5 : slab false (cut 110 ds0) (share 1 0 deepFar) 110 [5] = true := by decide +kernel
theorem s110_6 : slab false (cut 110 ds0) (share 1 0 deepFar) 110 [6] = true := by decide +kernel
theorem s110_7 : slab false (cut 110 ds0) (share 1 0 deepFar) 110 [7] = true := by decide +kernel
theorem s110_8 : slab false (cut 110 ds0) (share 1 0 deepFar) 110 [8] = true := by decide +kernel
theorem s110_9 : slab false (cut 110 ds0) (share 1 0 deepFar) 110 [9] = true := by decide +kernel
theorem s110_10 : slab false (cut 110 ds0) (share 1 0 deepFar) 110 [10] = true := by decide +kernel
theorem s110_11 : slab false (cut 110 ds0) (share 1 0 deepFar) 110 [11] = true := by decide +kernel
theorem s110_12 : slab false (cut 110 ds0) (share 1 0 deepFar) 110 [12] = true := by decide +kernel
theorem s110_13 : slab false (cut 110 ds0) (share 1 0 deepFar) 110 [13] = true := by decide +kernel
theorem s110_14 : slab false (cut 110 ds0) (share 1 0 deepFar) 110 [14] = true := by decide +kernel
theorem s110_15 : slab false (cut 110 ds0) (share 1 0 deepFar) 110 [15] = true := by decide +kernel
theorem s110_16 : slab false (cut 110 ds0) (share 1 0 deepFar) 110 [16] = true := by decide +kernel
theorem s110_17 : slab false (cut 110 ds0) (share 1 0 deepFar) 110 [17] = true := by decide +kernel
theorem s110_18 : slab false (cut 110 ds0) (share 1 0 deepFar) 110 [18] = true := by decide +kernel
theorem s110_19 : slab false (cut 110 ds0) (share 1 0 deepFar) 110 [19] = true := by decide +kernel
theorem s110_20 : slab false (cut 110 ds0) (share 1 0 deepFar) 110 [20] = true := by decide +kernel
theorem s110_21 : slab false (cut 110 ds0) (share 1 0 deepFar) 110 [21] = true := by decide +kernel
theorem s110_22 : slab false (cut 110 ds0) (share 1 0 deepFar) 110 [22] = true := by decide +kernel
theorem s110_23 : slab false (cut 110 ds0) (share 1 0 deepFar) 110 [23] = true := by decide +kernel
theorem s110_24 : slab false (cut 110 ds0) (share 1 0 deepFar) 110 [24] = true := by decide +kernel
theorem s110_25 : slab false (cut 110 ds0) (share 1 0 deepFar) 110 [25] = true := by decide +kernel
theorem s110_26 : slab false (cut 110 ds0) (share 1 0 deepFar) 110 [26] = true := by decide +kernel
theorem s110_27 : slab false (cut 110 ds0) (share 1 0 deepFar) 110 [27] = true := by decide +kernel
theorem s110_28 : slab false (cut 110 ds0) (share 1 0 deepFar) 110 [28] = true := by decide +kernel
theorem s110_29 : slab false (cut 110 ds0) (share 1 0 deepFar) 110 [29] = true := by decide +kernel
theorem s110_30 : slab false (cut 110 ds0) (share 1 0 deepFar) 110 [30] = true := by decide +kernel
theorem s110_31 : slab false (cut 110 ds0) (share 1 0 deepFar) 110 [31] = true := by decide +kernel
theorem sweep110 : ∀ p < 32, Swept false (cut 110 ds0) deepFar 110 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s110_0)) (.one s110_1)) (.one s110_2)) (.one s110_3)) (.one s110_4)) (.one s110_5)) (.one s110_6)) (.one s110_7)) (.one s110_8)) (.one s110_9)) (.one s110_10)) (.one s110_11)) (.one s110_12)) (.one s110_13)) (.one s110_14)) (.one s110_15)) (.one s110_16)) (.one s110_17)) (.one s110_18)) (.one s110_19)) (.one s110_20)) (.one s110_21)) (.one s110_22)) (.one s110_23)) (.one s110_24)) (.one s110_25)) (.one s110_26)) (.one s110_27)) (.one s110_28)) (.one s110_29)) (.one s110_30)) (.one s110_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 110 ds0) deepFar 110 p) p (Nat.zero_le p) hp
theorem s111_0 : slab false (cut 111 ds0) (share 1 0 deepFar) 111 [0] = true := by decide +kernel
theorem s111_1 : slab false (cut 111 ds0) (share 1 0 deepFar) 111 [1] = true := by decide +kernel
theorem s111_2 : slab false (cut 111 ds0) (share 1 0 deepFar) 111 [2] = true := by decide +kernel
theorem s111_3 : slab false (cut 111 ds0) (share 1 0 deepFar) 111 [3] = true := by decide +kernel
theorem s111_4 : slab false (cut 111 ds0) (share 1 0 deepFar) 111 [4] = true := by decide +kernel
theorem s111_5 : slab false (cut 111 ds0) (share 1 0 deepFar) 111 [5] = true := by decide +kernel
theorem s111_6 : slab false (cut 111 ds0) (share 1 0 deepFar) 111 [6] = true := by decide +kernel
theorem s111_7 : slab false (cut 111 ds0) (share 1 0 deepFar) 111 [7] = true := by decide +kernel
theorem s111_8 : slab false (cut 111 ds0) (share 1 0 deepFar) 111 [8] = true := by decide +kernel
theorem s111_9 : slab false (cut 111 ds0) (share 1 0 deepFar) 111 [9] = true := by decide +kernel
theorem s111_10 : slab false (cut 111 ds0) (share 1 0 deepFar) 111 [10] = true := by decide +kernel
theorem s111_11 : slab false (cut 111 ds0) (share 1 0 deepFar) 111 [11] = true := by decide +kernel
theorem s111_12 : slab false (cut 111 ds0) (share 1 0 deepFar) 111 [12] = true := by decide +kernel
theorem s111_13 : slab false (cut 111 ds0) (share 1 0 deepFar) 111 [13] = true := by decide +kernel
theorem s111_14 : slab false (cut 111 ds0) (share 1 0 deepFar) 111 [14] = true := by decide +kernel
theorem s111_15 : slab false (cut 111 ds0) (share 1 0 deepFar) 111 [15] = true := by decide +kernel
theorem s111_16 : slab false (cut 111 ds0) (share 1 0 deepFar) 111 [16] = true := by decide +kernel
theorem s111_17 : slab false (cut 111 ds0) (share 1 0 deepFar) 111 [17] = true := by decide +kernel
theorem s111_18 : slab false (cut 111 ds0) (share 1 0 deepFar) 111 [18] = true := by decide +kernel
theorem s111_19 : slab false (cut 111 ds0) (share 1 0 deepFar) 111 [19] = true := by decide +kernel
theorem s111_20 : slab false (cut 111 ds0) (share 1 0 deepFar) 111 [20] = true := by decide +kernel
theorem s111_21 : slab false (cut 111 ds0) (share 1 0 deepFar) 111 [21] = true := by decide +kernel
theorem s111_22 : slab false (cut 111 ds0) (share 1 0 deepFar) 111 [22] = true := by decide +kernel
theorem s111_23 : slab false (cut 111 ds0) (share 1 0 deepFar) 111 [23] = true := by decide +kernel
theorem s111_24 : slab false (cut 111 ds0) (share 1 0 deepFar) 111 [24] = true := by decide +kernel
theorem s111_25 : slab false (cut 111 ds0) (share 1 0 deepFar) 111 [25] = true := by decide +kernel
theorem s111_26 : slab false (cut 111 ds0) (share 1 0 deepFar) 111 [26] = true := by decide +kernel
theorem s111_27 : slab false (cut 111 ds0) (share 1 0 deepFar) 111 [27] = true := by decide +kernel
theorem s111_28 : slab false (cut 111 ds0) (share 1 0 deepFar) 111 [28] = true := by decide +kernel
theorem s111_29 : slab false (cut 111 ds0) (share 1 0 deepFar) 111 [29] = true := by decide +kernel
theorem s111_30 : slab false (cut 111 ds0) (share 1 0 deepFar) 111 [30] = true := by decide +kernel
theorem s111_31 : slab false (cut 111 ds0) (share 1 0 deepFar) 111 [31] = true := by decide +kernel
theorem sweep111 : ∀ p < 32, Swept false (cut 111 ds0) deepFar 111 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s111_0)) (.one s111_1)) (.one s111_2)) (.one s111_3)) (.one s111_4)) (.one s111_5)) (.one s111_6)) (.one s111_7)) (.one s111_8)) (.one s111_9)) (.one s111_10)) (.one s111_11)) (.one s111_12)) (.one s111_13)) (.one s111_14)) (.one s111_15)) (.one s111_16)) (.one s111_17)) (.one s111_18)) (.one s111_19)) (.one s111_20)) (.one s111_21)) (.one s111_22)) (.one s111_23)) (.one s111_24)) (.one s111_25)) (.one s111_26)) (.one s111_27)) (.one s111_28)) (.one s111_29)) (.one s111_30)) (.one s111_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 111 ds0) deepFar 111 p) p (Nat.zero_le p) hp

theorem sweeps40 : ∀ e, 109 ≤ e → e < 112 → ∀ p < 32, Swept false (cut e ds0) deepFar e p :=
  rows_add (rows_add (rows_add (rows_none 109) sweep109) sweep110) sweep111

end AsIf.Y0
