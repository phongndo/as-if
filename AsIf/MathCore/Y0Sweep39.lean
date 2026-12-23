import AsIf.MathCore.Y0Far

/-! The sweep of `y0f` from 8 on: the inputs `M*2^(e-20)` for `106 ≤ e < 109`. -/

namespace AsIf.Y0
open MathCore BesselJ

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem s106_0 : slab false (cut 106 ds0) (share 1 0 deepFar) 106 [0] = true := by decide +kernel
theorem s106_1 : slab false (cut 106 ds0) (share 1 0 deepFar) 106 [1] = true := by decide +kernel
theorem s106_2 : slab false (cut 106 ds0) (share 1 0 deepFar) 106 [2] = true := by decide +kernel
theorem s106_3 : slab false (cut 106 ds0) (share 1 0 deepFar) 106 [3] = true := by decide +kernel
theorem s106_4 : slab false (cut 106 ds0) (share 1 0 deepFar) 106 [4] = true := by decide +kernel
theorem s106_5 : slab false (cut 106 ds0) (share 1 0 deepFar) 106 [5] = true := by decide +kernel
theorem s106_6 : slab false (cut 106 ds0) (share 1 0 deepFar) 106 [6] = true := by decide +kernel
theorem s106_7 : slab false (cut 106 ds0) (share 1 0 deepFar) 106 [7] = true := by decide +kernel
theorem s106_8 : slab false (cut 106 ds0) (share 1 0 deepFar) 106 [8] = true := by decide +kernel
theorem s106_9 : slab false (cut 106 ds0) (share 1 0 deepFar) 106 [9] = true := by decide +kernel
theorem s106_10 : slab false (cut 106 ds0) (share 1 0 deepFar) 106 [10] = true := by decide +kernel
theorem s106_11 : slab false (cut 106 ds0) (share 1 0 deepFar) 106 [11] = true := by decide +kernel
theorem s106_12 : slab false (cut 106 ds0) (share 1 0 deepFar) 106 [12] = true := by decide +kernel
theorem s106_13 : slab false (cut 106 ds0) (share 1 0 deepFar) 106 [13] = true := by decide +kernel
theorem s106_14 : slab false (cut 106 ds0) (share 1 0 deepFar) 106 [14] = true := by decide +kernel
theorem s106_15 : slab false (cut 106 ds0) (share 1 0 deepFar) 106 [15] = true := by decide +kernel
theorem s106_16 : slab false (cut 106 ds0) (share 1 0 deepFar) 106 [16] = true := by decide +kernel
theorem s106_17 : slab false (cut 106 ds0) (share 1 0 deepFar) 106 [17] = true := by decide +kernel
theorem s106_18 : slab false (cut 106 ds0) (share 1 0 deepFar) 106 [18] = true := by decide +kernel
theorem s106_19 : slab false (cut 106 ds0) (share 1 0 deepFar) 106 [19] = true := by decide +kernel
theorem s106_20 : slab false (cut 106 ds0) (share 1 0 deepFar) 106 [20] = true := by decide +kernel
theorem s106_21 : slab false (cut 106 ds0) (share 1 0 deepFar) 106 [21] = true := by decide +kernel
theorem s106_22 : slab false (cut 106 ds0) (share 1 0 deepFar) 106 [22] = true := by decide +kernel
theorem s106_23 : slab false (cut 106 ds0) (share 1 0 deepFar) 106 [23] = true := by decide +kernel
theorem s106_24 : slab false (cut 106 ds0) (share 1 0 deepFar) 106 [24] = true := by decide +kernel
theorem s106_25 : slab false (cut 106 ds0) (share 1 0 deepFar) 106 [25] = true := by decide +kernel
theorem s106_26 : slab false (cut 106 ds0) (share 1 0 deepFar) 106 [26] = true := by decide +kernel
theorem s106_27 : slab false (cut 106 ds0) (share 1 0 deepFar) 106 [27] = true := by decide +kernel
theorem s106_28 : slab false (cut 106 ds0) (share 1 0 deepFar) 106 [28] = true := by decide +kernel
theorem s106_29 : slab false (cut 106 ds0) (share 1 0 deepFar) 106 [29] = true := by decide +kernel
theorem s106_30 : slab false (cut 106 ds0) (share 1 0 deepFar) 106 [30] = true := by decide +kernel
theorem s106_31 : slab false (cut 106 ds0) (share 1 0 deepFar) 106 [31] = true := by decide +kernel
theorem sweep106 : ∀ p < 32, Swept false (cut 106 ds0) deepFar 106 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s106_0)) (.one s106_1)) (.one s106_2)) (.one s106_3)) (.one s106_4)) (.one s106_5)) (.one s106_6)) (.one s106_7)) (.one s106_8)) (.one s106_9)) (.one s106_10)) (.one s106_11)) (.one s106_12)) (.one s106_13)) (.one s106_14)) (.one s106_15)) (.one s106_16)) (.one s106_17)) (.one s106_18)) (.one s106_19)) (.one s106_20)) (.one s106_21)) (.one s106_22)) (.one s106_23)) (.one s106_24)) (.one s106_25)) (.one s106_26)) (.one s106_27)) (.one s106_28)) (.one s106_29)) (.one s106_30)) (.one s106_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 106 ds0) deepFar 106 p) p (Nat.zero_le p) hp
theorem s107_0 : slab false (cut 107 ds0) (share 1 0 deepFar) 107 [0] = true := by decide +kernel
theorem s107_1 : slab false (cut 107 ds0) (share 1 0 deepFar) 107 [1] = true := by decide +kernel
theorem s107_2 : slab false (cut 107 ds0) (share 1 0 deepFar) 107 [2] = true := by decide +kernel
theorem s107_3 : slab false (cut 107 ds0) (share 1 0 deepFar) 107 [3] = true := by decide +kernel
theorem s107_4 : slab false (cut 107 ds0) (share 1 0 deepFar) 107 [4] = true := by decide +kernel
theorem s107_5 : slab false (cut 107 ds0) (share 1 0 deepFar) 107 [5] = true := by decide +kernel
theorem s107_6 : slab false (cut 107 ds0) (share 1 0 deepFar) 107 [6] = true := by decide +kernel
theorem s107_7 : slab false (cut 107 ds0) (share 1 0 deepFar) 107 [7] = true := by decide +kernel
theorem s107_8 : slab false (cut 107 ds0) (share 1 0 deepFar) 107 [8] = true := by decide +kernel
theorem s107_9 : slab false (cut 107 ds0) (share 1 0 deepFar) 107 [9] = true := by decide +kernel
theorem s107_10 : slab false (cut 107 ds0) (share 1 0 deepFar) 107 [10] = true := by decide +kernel
theorem s107_11 : slab false (cut 107 ds0) (share 1 0 deepFar) 107 [11] = true := by decide +kernel
theorem s107_12 : slab false (cut 107 ds0) (share 1 0 deepFar) 107 [12] = true := by decide +kernel
theorem s107_13 : slab false (cut 107 ds0) (share 1 0 deepFar) 107 [13] = true := by decide +kernel
theorem s107_14 : slab false (cut 107 ds0) (share 1 0 deepFar) 107 [14] = true := by decide +kernel
theorem s107_15 : slab false (cut 107 ds0) (share 1 0 deepFar) 107 [15] = true := by decide +kernel
theorem s107_16 : slab false (cut 107 ds0) (share 1 0 deepFar) 107 [16] = true := by decide +kernel
theorem s107_17 : slab false (cut 107 ds0) (share 1 0 deepFar) 107 [17] = true := by decide +kernel
theorem s107_18 : slab false (cut 107 ds0) (share 1 0 deepFar) 107 [18] = true := by decide +kernel
theorem s107_19 : slab false (cut 107 ds0) (share 1 0 deepFar) 107 [19] = true := by decide +kernel
theorem s107_20 : slab false (cut 107 ds0) (share 1 0 deepFar) 107 [20] = true := by decide +kernel
theorem s107_21 : slab false (cut 107 ds0) (share 1 0 deepFar) 107 [21] = true := by decide +kernel
theorem s107_22 : slab false (cut 107 ds0) (share 1 0 deepFar) 107 [22] = true := by decide +kernel
theorem s107_23 : slab false (cut 107 ds0) (share 1 0 deepFar) 107 [23] = true := by decide +kernel
theorem s107_24 : slab false (cut 107 ds0) (share 1 0 deepFar) 107 [24] = true := by decide +kernel
theorem s107_25 : slab false (cut 107 ds0) (share 1 0 deepFar) 107 [25] = true := by decide +kernel
theorem s107_26 : slab false (cut 107 ds0) (share 1 0 deepFar) 107 [26] = true := by decide +kernel
theorem s107_27 : slab false (cut 107 ds0) (share 1 0 deepFar) 107 [27] = true := by decide +kernel
theorem s107_28 : slab false (cut 107 ds0) (share 1 0 deepFar) 107 [28] = true := by decide +kernel
theorem s107_29 : slab false (cut 107 ds0) (share 1 0 deepFar) 107 [29] = true := by decide +kernel
theorem s107_30 : slab false (cut 107 ds0) (share 1 0 deepFar) 107 [30] = true := by decide +kernel
theorem s107_31 : slab false (cut 107 ds0) (share 1 0 deepFar) 107 [31] = true := by decide +kernel
theorem sweep107 : ∀ p < 32, Swept false (cut 107 ds0) deepFar 107 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s107_0)) (.one s107_1)) (.one s107_2)) (.one s107_3)) (.one s107_4)) (.one s107_5)) (.one s107_6)) (.one s107_7)) (.one s107_8)) (.one s107_9)) (.one s107_10)) (.one s107_11)) (.one s107_12)) (.one s107_13)) (.one s107_14)) (.one s107_15)) (.one s107_16)) (.one s107_17)) (.one s107_18)) (.one s107_19)) (.one s107_20)) (.one s107_21)) (.one s107_22)) (.one s107_23)) (.one s107_24)) (.one s107_25)) (.one s107_26)) (.one s107_27)) (.one s107_28)) (.one s107_29)) (.one s107_30)) (.one s107_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 107 ds0) deepFar 107 p) p (Nat.zero_le p) hp
theorem s108_0 : slab false (cut 108 ds0) (share 1 0 deepFar) 108 [0] = true := by decide +kernel
theorem s108_1 : slab false (cut 108 ds0) (share 1 0 deepFar) 108 [1] = true := by decide +kernel
theorem s108_2 : slab false (cut 108 ds0) (share 1 0 deepFar) 108 [2] = true := by decide +kernel
theorem s108_3 : slab false (cut 108 ds0) (share 1 0 deepFar) 108 [3] = true := by decide +kernel
theorem s108_4 : slab false (cut 108 ds0) (share 1 0 deepFar) 108 [4] = true := by decide +kernel
theorem s108_5 : slab false (cut 108 ds0) (share 1 0 deepFar) 108 [5] = true := by decide +kernel
theorem s108_6 : slab false (cut 108 ds0) (share 1 0 deepFar) 108 [6] = true := by decide +kernel
theorem s108_7 : slab false (cut 108 ds0) (share 1 0 deepFar) 108 [7] = true := by decide +kernel
theorem s108_8 : slab false (cut 108 ds0) (share 1 0 deepFar) 108 [8] = true := by decide +kernel
theorem s108_9 : slab false (cut 108 ds0) (share 1 0 deepFar) 108 [9] = true := by decide +kernel
theorem s108_10 : slab false (cut 108 ds0) (share 1 0 deepFar) 108 [10] = true := by decide +kernel
theorem s108_11 : slab false (cut 108 ds0) (share 1 0 deepFar) 108 [11] = true := by decide +kernel
theorem s108_12 : slab false (cut 108 ds0) (share 1 0 deepFar) 108 [12] = true := by decide +kernel
theorem s108_13 : slab false (cut 108 ds0) (share 1 0 deepFar) 108 [13] = true := by decide +kernel
theorem s108_14 : slab false (cut 108 ds0) (share 1 0 deepFar) 108 [14] = true := by decide +kernel
theorem s108_15 : slab false (cut 108 ds0) (share 1 0 deepFar) 108 [15] = true := by decide +kernel
theorem s108_16 : slab false (cut 108 ds0) (share 1 0 deepFar) 108 [16] = true := by decide +kernel
theorem s108_17 : slab false (cut 108 ds0) (share 1 0 deepFar) 108 [17] = true := by decide +kernel
theorem s108_18 : slab false (cut 108 ds0) (share 1 0 deepFar) 108 [18] = true := by decide +kernel
theorem s108_19 : slab false (cut 108 ds0) (share 1 0 deepFar) 108 [19] = true := by decide +kernel
theorem s108_20 : slab false (cut 108 ds0) (share 1 0 deepFar) 108 [20] = true := by decide +kernel
theorem s108_21 : slab false (cut 108 ds0) (share 1 0 deepFar) 108 [21] = true := by decide +kernel
theorem s108_22 : slab false (cut 108 ds0) (share 1 0 deepFar) 108 [22] = true := by decide +kernel
theorem s108_23 : slab false (cut 108 ds0) (share 1 0 deepFar) 108 [23] = true := by decide +kernel
theorem s108_24 : slab false (cut 108 ds0) (share 1 0 deepFar) 108 [24] = true := by decide +kernel
theorem s108_25 : slab false (cut 108 ds0) (share 1 0 deepFar) 108 [25] = true := by decide +kernel
theorem s108_26 : slab false (cut 108 ds0) (share 1 0 deepFar) 108 [26] = true := by decide +kernel
theorem s108_27 : slab false (cut 108 ds0) (share 1 0 deepFar) 108 [27] = true := by decide +kernel
theorem s108_28 : slab false (cut 108 ds0) (share 1 0 deepFar) 108 [28] = true := by decide +kernel
theorem s108_29 : slab false (cut 108 ds0) (share 1 0 deepFar) 108 [29] = true := by decide +kernel
theorem s108_30 : slab false (cut 108 ds0) (share 1 0 deepFar) 108 [30] = true := by decide +kernel
theorem s108_31 : slab false (cut 108 ds0) (share 1 0 deepFar) 108 [31] = true := by decide +kernel
theorem sweep108 : ∀ p < 32, Swept false (cut 108 ds0) deepFar 108 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s108_0)) (.one s108_1)) (.one s108_2)) (.one s108_3)) (.one s108_4)) (.one s108_5)) (.one s108_6)) (.one s108_7)) (.one s108_8)) (.one s108_9)) (.one s108_10)) (.one s108_11)) (.one s108_12)) (.one s108_13)) (.one s108_14)) (.one s108_15)) (.one s108_16)) (.one s108_17)) (.one s108_18)) (.one s108_19)) (.one s108_20)) (.one s108_21)) (.one s108_22)) (.one s108_23)) (.one s108_24)) (.one s108_25)) (.one s108_26)) (.one s108_27)) (.one s108_28)) (.one s108_29)) (.one s108_30)) (.one s108_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 108 ds0) deepFar 108 p) p (Nat.zero_le p) hp

theorem sweeps39 : ∀ e, 106 ≤ e → e < 109 → ∀ p < 32, Swept false (cut e ds0) deepFar e p :=
  rows_add (rows_add (rows_add (rows_none 106) sweep106) sweep107) sweep108

end AsIf.Y0
