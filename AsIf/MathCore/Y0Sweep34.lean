import AsIf.MathCore.Y0Far

/-! The sweep of `y0f` from 8 on: the inputs `M*2^(e-20)` for `91 ≤ e < 94`. -/

namespace AsIf.Y0
open MathCore BesselJ

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem s91_0 : slab false (cut 91 ds0) (share 1 0 deepFar) 91 [0] = true := by decide +kernel
theorem s91_1 : slab false (cut 91 ds0) (share 1 0 deepFar) 91 [1] = true := by decide +kernel
theorem s91_2 : slab false (cut 91 ds0) (share 1 0 deepFar) 91 [2] = true := by decide +kernel
theorem s91_3 : slab false (cut 91 ds0) (share 1 0 deepFar) 91 [3] = true := by decide +kernel
theorem s91_4 : slab false (cut 91 ds0) (share 1 0 deepFar) 91 [4] = true := by decide +kernel
theorem s91_5 : slab false (cut 91 ds0) (share 1 0 deepFar) 91 [5] = true := by decide +kernel
theorem s91_6 : slab false (cut 91 ds0) (share 1 0 deepFar) 91 [6] = true := by decide +kernel
theorem s91_7 : slab false (cut 91 ds0) (share 1 0 deepFar) 91 [7] = true := by decide +kernel
theorem s91_8 : slab false (cut 91 ds0) (share 1 0 deepFar) 91 [8] = true := by decide +kernel
theorem s91_9 : slab false (cut 91 ds0) (share 1 0 deepFar) 91 [9] = true := by decide +kernel
theorem s91_10 : slab false (cut 91 ds0) (share 1 0 deepFar) 91 [10] = true := by decide +kernel
theorem s91_11 : slab false (cut 91 ds0) (share 1 0 deepFar) 91 [11] = true := by decide +kernel
theorem s91_12 : slab false (cut 91 ds0) (share 1 0 deepFar) 91 [12] = true := by decide +kernel
theorem s91_13 : slab false (cut 91 ds0) (share 1 0 deepFar) 91 [13] = true := by decide +kernel
theorem s91_14 : slab false (cut 91 ds0) (share 1 0 deepFar) 91 [14] = true := by decide +kernel
theorem s91_15 : slab false (cut 91 ds0) (share 1 0 deepFar) 91 [15] = true := by decide +kernel
theorem s91_16 : slab false (cut 91 ds0) (share 1 0 deepFar) 91 [16] = true := by decide +kernel
theorem s91_17 : slab false (cut 91 ds0) (share 1 0 deepFar) 91 [17] = true := by decide +kernel
theorem s91_18 : slab false (cut 91 ds0) (share 1 0 deepFar) 91 [18] = true := by decide +kernel
theorem s91_19 : slab false (cut 91 ds0) (share 1 0 deepFar) 91 [19] = true := by decide +kernel
theorem s91_20 : slab false (cut 91 ds0) (share 1 0 deepFar) 91 [20] = true := by decide +kernel
theorem s91_21 : slab false (cut 91 ds0) (share 1 0 deepFar) 91 [21] = true := by decide +kernel
theorem s91_22 : slab false (cut 91 ds0) (share 1 0 deepFar) 91 [22] = true := by decide +kernel
theorem s91_23 : slab false (cut 91 ds0) (share 1 0 deepFar) 91 [23] = true := by decide +kernel
theorem s91_24 : slab false (cut 91 ds0) (share 1 0 deepFar) 91 [24] = true := by decide +kernel
theorem s91_25 : slab false (cut 91 ds0) (share 1 0 deepFar) 91 [25] = true := by decide +kernel
theorem s91_26 : slab false (cut 91 ds0) (share 1 0 deepFar) 91 [26] = true := by decide +kernel
theorem s91_27 : slab false (cut 91 ds0) (share 1 0 deepFar) 91 [27] = true := by decide +kernel
theorem s91_28 : slab false (cut 91 ds0) (share 1 0 deepFar) 91 [28] = true := by decide +kernel
theorem s91_29 : slab false (cut 91 ds0) (share 1 0 deepFar) 91 [29] = true := by decide +kernel
theorem s91_30 : slab false (cut 91 ds0) (share 1 0 deepFar) 91 [30] = true := by decide +kernel
theorem s91_31 : slab false (cut 91 ds0) (share 1 0 deepFar) 91 [31] = true := by decide +kernel
theorem sweep91 : ∀ p < 32, Swept false (cut 91 ds0) deepFar 91 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s91_0)) (.one s91_1)) (.one s91_2)) (.one s91_3)) (.one s91_4)) (.one s91_5)) (.one s91_6)) (.one s91_7)) (.one s91_8)) (.one s91_9)) (.one s91_10)) (.one s91_11)) (.one s91_12)) (.one s91_13)) (.one s91_14)) (.one s91_15)) (.one s91_16)) (.one s91_17)) (.one s91_18)) (.one s91_19)) (.one s91_20)) (.one s91_21)) (.one s91_22)) (.one s91_23)) (.one s91_24)) (.one s91_25)) (.one s91_26)) (.one s91_27)) (.one s91_28)) (.one s91_29)) (.one s91_30)) (.one s91_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 91 ds0) deepFar 91 p) p (Nat.zero_le p) hp
theorem s92_0 : slab false (cut 92 ds0) (share 1 0 deepFar) 92 [0] = true := by decide +kernel
theorem s92_1 : slab false (cut 92 ds0) (share 1 0 deepFar) 92 [1] = true := by decide +kernel
theorem s92_2 : slab false (cut 92 ds0) (share 1 0 deepFar) 92 [2] = true := by decide +kernel
theorem s92_3 : slab false (cut 92 ds0) (share 1 0 deepFar) 92 [3] = true := by decide +kernel
theorem s92_4 : slab false (cut 92 ds0) (share 1 0 deepFar) 92 [4] = true := by decide +kernel
theorem s92_5 : slab false (cut 92 ds0) (share 1 0 deepFar) 92 [5] = true := by decide +kernel
theorem s92_6 : slab false (cut 92 ds0) (share 1 0 deepFar) 92 [6] = true := by decide +kernel
theorem s92_7 : slab false (cut 92 ds0) (share 1 0 deepFar) 92 [7] = true := by decide +kernel
theorem s92_8 : slab false (cut 92 ds0) (share 1 0 deepFar) 92 [8] = true := by decide +kernel
theorem s92_9 : slab false (cut 92 ds0) (share 1 0 deepFar) 92 [9] = true := by decide +kernel
theorem s92_10 : slab false (cut 92 ds0) (share 1 0 deepFar) 92 [10] = true := by decide +kernel
theorem s92_11 : slab false (cut 92 ds0) (share 1 0 deepFar) 92 [11] = true := by decide +kernel
theorem s92_12 : slab false (cut 92 ds0) (share 1 0 deepFar) 92 [12] = true := by decide +kernel
theorem s92_13 : slab false (cut 92 ds0) (share 1 0 deepFar) 92 [13] = true := by decide +kernel
theorem s92_14 : slab false (cut 92 ds0) (share 1 0 deepFar) 92 [14] = true := by decide +kernel
theorem s92_15 : slab false (cut 92 ds0) (share 1 0 deepFar) 92 [15] = true := by decide +kernel
theorem s92_16 : slab false (cut 92 ds0) (share 1 0 deepFar) 92 [16] = true := by decide +kernel
theorem s92_17 : slab false (cut 92 ds0) (share 1 0 deepFar) 92 [17] = true := by decide +kernel
theorem s92_18 : slab false (cut 92 ds0) (share 1 0 deepFar) 92 [18] = true := by decide +kernel
theorem s92_19 : slab false (cut 92 ds0) (share 1 0 deepFar) 92 [19] = true := by decide +kernel
theorem s92_20 : slab false (cut 92 ds0) (share 1 0 deepFar) 92 [20] = true := by decide +kernel
theorem s92_21 : slab false (cut 92 ds0) (share 1 0 deepFar) 92 [21] = true := by decide +kernel
theorem s92_22 : slab false (cut 92 ds0) (share 1 0 deepFar) 92 [22] = true := by decide +kernel
theorem s92_23 : slab false (cut 92 ds0) (share 1 0 deepFar) 92 [23] = true := by decide +kernel
theorem s92_24 : slab false (cut 92 ds0) (share 1 0 deepFar) 92 [24] = true := by decide +kernel
theorem s92_25 : slab false (cut 92 ds0) (share 1 0 deepFar) 92 [25] = true := by decide +kernel
theorem s92_26 : slab false (cut 92 ds0) (share 1 0 deepFar) 92 [26] = true := by decide +kernel
theorem s92_27 : slab false (cut 92 ds0) (share 1 0 deepFar) 92 [27] = true := by decide +kernel
theorem s92_28 : slab false (cut 92 ds0) (share 1 0 deepFar) 92 [28] = true := by decide +kernel
theorem s92_29 : slab false (cut 92 ds0) (share 1 0 deepFar) 92 [29] = true := by decide +kernel
theorem s92_30 : slab false (cut 92 ds0) (share 1 0 deepFar) 92 [30] = true := by decide +kernel
theorem s92_31 : slab false (cut 92 ds0) (share 1 0 deepFar) 92 [31] = true := by decide +kernel
theorem sweep92 : ∀ p < 32, Swept false (cut 92 ds0) deepFar 92 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s92_0)) (.one s92_1)) (.one s92_2)) (.one s92_3)) (.one s92_4)) (.one s92_5)) (.one s92_6)) (.one s92_7)) (.one s92_8)) (.one s92_9)) (.one s92_10)) (.one s92_11)) (.one s92_12)) (.one s92_13)) (.one s92_14)) (.one s92_15)) (.one s92_16)) (.one s92_17)) (.one s92_18)) (.one s92_19)) (.one s92_20)) (.one s92_21)) (.one s92_22)) (.one s92_23)) (.one s92_24)) (.one s92_25)) (.one s92_26)) (.one s92_27)) (.one s92_28)) (.one s92_29)) (.one s92_30)) (.one s92_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 92 ds0) deepFar 92 p) p (Nat.zero_le p) hp
theorem s93_0 : slab false (cut 93 ds0) (share 1 0 deepFar) 93 [0] = true := by decide +kernel
theorem s93_1 : slab false (cut 93 ds0) (share 1 0 deepFar) 93 [1] = true := by decide +kernel
theorem s93_2 : slab false (cut 93 ds0) (share 1 0 deepFar) 93 [2] = true := by decide +kernel
theorem s93_3 : slab false (cut 93 ds0) (share 1 0 deepFar) 93 [3] = true := by decide +kernel
theorem s93_4 : slab false (cut 93 ds0) (share 1 0 deepFar) 93 [4] = true := by decide +kernel
theorem s93_5 : slab false (cut 93 ds0) (share 1 0 deepFar) 93 [5] = true := by decide +kernel
theorem s93_6 : slab false (cut 93 ds0) (share 1 0 deepFar) 93 [6] = true := by decide +kernel
theorem s93_7 : slab false (cut 93 ds0) (share 1 0 deepFar) 93 [7] = true := by decide +kernel
theorem s93_8 : slab false (cut 93 ds0) (share 1 0 deepFar) 93 [8] = true := by decide +kernel
theorem s93_9 : slab false (cut 93 ds0) (share 1 0 deepFar) 93 [9] = true := by decide +kernel
theorem s93_10 : slab false (cut 93 ds0) (share 1 0 deepFar) 93 [10] = true := by decide +kernel
theorem s93_11 : slab false (cut 93 ds0) (share 1 0 deepFar) 93 [11] = true := by decide +kernel
theorem s93_12 : slab false (cut 93 ds0) (share 1 0 deepFar) 93 [12] = true := by decide +kernel
theorem s93_13 : slab false (cut 93 ds0) (share 1 0 deepFar) 93 [13] = true := by decide +kernel
theorem s93_14 : slab false (cut 93 ds0) (share 1 0 deepFar) 93 [14] = true := by decide +kernel
theorem s93_15 : slab false (cut 93 ds0) (share 1 0 deepFar) 93 [15] = true := by decide +kernel
theorem s93_16 : slab false (cut 93 ds0) (share 1 0 deepFar) 93 [16] = true := by decide +kernel
theorem s93_17 : slab false (cut 93 ds0) (share 1 0 deepFar) 93 [17] = true := by decide +kernel
theorem s93_18 : slab false (cut 93 ds0) (share 1 0 deepFar) 93 [18] = true := by decide +kernel
theorem s93_19 : slab false (cut 93 ds0) (share 1 0 deepFar) 93 [19] = true := by decide +kernel
theorem s93_20 : slab false (cut 93 ds0) (share 1 0 deepFar) 93 [20] = true := by decide +kernel
theorem s93_21 : slab false (cut 93 ds0) (share 1 0 deepFar) 93 [21] = true := by decide +kernel
theorem s93_22 : slab false (cut 93 ds0) (share 1 0 deepFar) 93 [22] = true := by decide +kernel
theorem s93_23 : slab false (cut 93 ds0) (share 1 0 deepFar) 93 [23] = true := by decide +kernel
theorem s93_24 : slab false (cut 93 ds0) (share 1 0 deepFar) 93 [24] = true := by decide +kernel
theorem s93_25 : slab false (cut 93 ds0) (share 1 0 deepFar) 93 [25] = true := by decide +kernel
theorem s93_26 : slab false (cut 93 ds0) (share 1 0 deepFar) 93 [26] = true := by decide +kernel
theorem s93_27 : slab false (cut 93 ds0) (share 1 0 deepFar) 93 [27] = true := by decide +kernel
theorem s93_28 : slab false (cut 93 ds0) (share 1 0 deepFar) 93 [28] = true := by decide +kernel
theorem s93_29 : slab false (cut 93 ds0) (share 1 0 deepFar) 93 [29] = true := by decide +kernel
theorem s93_30 : slab false (cut 93 ds0) (share 1 0 deepFar) 93 [30] = true := by decide +kernel
theorem s93_31 : slab false (cut 93 ds0) (share 1 0 deepFar) 93 [31] = true := by decide +kernel
theorem sweep93 : ∀ p < 32, Swept false (cut 93 ds0) deepFar 93 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s93_0)) (.one s93_1)) (.one s93_2)) (.one s93_3)) (.one s93_4)) (.one s93_5)) (.one s93_6)) (.one s93_7)) (.one s93_8)) (.one s93_9)) (.one s93_10)) (.one s93_11)) (.one s93_12)) (.one s93_13)) (.one s93_14)) (.one s93_15)) (.one s93_16)) (.one s93_17)) (.one s93_18)) (.one s93_19)) (.one s93_20)) (.one s93_21)) (.one s93_22)) (.one s93_23)) (.one s93_24)) (.one s93_25)) (.one s93_26)) (.one s93_27)) (.one s93_28)) (.one s93_29)) (.one s93_30)) (.one s93_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 93 ds0) deepFar 93 p) p (Nat.zero_le p) hp

theorem sweeps34 : ∀ e, 91 ≤ e → e < 94 → ∀ p < 32, Swept false (cut e ds0) deepFar e p :=
  rows_add (rows_add (rows_add (rows_none 91) sweep91) sweep92) sweep93

end AsIf.Y0
