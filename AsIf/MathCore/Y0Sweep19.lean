import AsIf.MathCore.Y0Far

/-! The sweep of `y0f` from 8 on: the inputs `M*2^(e-20)` for `46 ≤ e < 49`. -/

namespace AsIf.Y0
open MathCore BesselJ

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem s46_0 : slab false (cut 46 ds0) (share 1 0 deepFar) 46 [0] = true := by decide +kernel
theorem s46_1 : slab false (cut 46 ds0) (share 1 0 deepFar) 46 [1] = true := by decide +kernel
theorem s46_2 : slab false (cut 46 ds0) (share 1 0 deepFar) 46 [2] = true := by decide +kernel
theorem s46_3 : slab false (cut 46 ds0) (share 1 0 deepFar) 46 [3] = true := by decide +kernel
theorem s46_4 : slab false (cut 46 ds0) (share 1 0 deepFar) 46 [4] = true := by decide +kernel
theorem s46_5 : slab false (cut 46 ds0) (share 1 0 deepFar) 46 [5] = true := by decide +kernel
theorem s46_6 : slab false (cut 46 ds0) (share 1 0 deepFar) 46 [6] = true := by decide +kernel
theorem s46_7 : slab false (cut 46 ds0) (share 1 0 deepFar) 46 [7] = true := by decide +kernel
theorem s46_8 : slab false (cut 46 ds0) (share 1 0 deepFar) 46 [8] = true := by decide +kernel
theorem s46_9 : slab false (cut 46 ds0) (share 1 0 deepFar) 46 [9] = true := by decide +kernel
theorem s46_10 : slab false (cut 46 ds0) (share 1 0 deepFar) 46 [10] = true := by decide +kernel
theorem s46_11 : slab false (cut 46 ds0) (share 1 0 deepFar) 46 [11] = true := by decide +kernel
theorem s46_12 : slab false (cut 46 ds0) (share 1 0 deepFar) 46 [12] = true := by decide +kernel
theorem s46_13 : slab false (cut 46 ds0) (share 1 0 deepFar) 46 [13] = true := by decide +kernel
theorem s46_14 : slab false (cut 46 ds0) (share 1 0 deepFar) 46 [14] = true := by decide +kernel
theorem s46_15 : slab false (cut 46 ds0) (share 1 0 deepFar) 46 [15] = true := by decide +kernel
theorem s46_16 : slab false (cut 46 ds0) (share 1 0 deepFar) 46 [16] = true := by decide +kernel
theorem s46_17 : slab false (cut 46 ds0) (share 1 0 deepFar) 46 [17] = true := by decide +kernel
theorem s46_18 : slab false (cut 46 ds0) (share 1 0 deepFar) 46 [18] = true := by decide +kernel
theorem s46_19 : slab false (cut 46 ds0) (share 1 0 deepFar) 46 [19] = true := by decide +kernel
theorem s46_20 : slab false (cut 46 ds0) (share 1 0 deepFar) 46 [20] = true := by decide +kernel
theorem s46_21 : slab false (cut 46 ds0) (share 1 0 deepFar) 46 [21] = true := by decide +kernel
theorem s46_22 : slab false (cut 46 ds0) (share 1 0 deepFar) 46 [22] = true := by decide +kernel
theorem s46_23 : slab false (cut 46 ds0) (share 1 0 deepFar) 46 [23] = true := by decide +kernel
theorem s46_24 : slab false (cut 46 ds0) (share 1 0 deepFar) 46 [24] = true := by decide +kernel
theorem s46_25 : slab false (cut 46 ds0) (share 1 0 deepFar) 46 [25] = true := by decide +kernel
theorem s46_26 : slab false (cut 46 ds0) (share 1 0 deepFar) 46 [26] = true := by decide +kernel
theorem s46_27 : slab false (cut 46 ds0) (share 1 0 deepFar) 46 [27] = true := by decide +kernel
theorem s46_28 : slab false (cut 46 ds0) (share 1 0 deepFar) 46 [28] = true := by decide +kernel
theorem s46_29 : slab false (cut 46 ds0) (share 1 0 deepFar) 46 [29] = true := by decide +kernel
theorem s46_30 : slab false (cut 46 ds0) (share 1 0 deepFar) 46 [30] = true := by decide +kernel
theorem s46_31 : slab false (cut 46 ds0) (share 1 0 deepFar) 46 [31] = true := by decide +kernel
theorem sweep46 : ∀ p < 32, Swept false (cut 46 ds0) deepFar 46 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s46_0)) (.one s46_1)) (.one s46_2)) (.one s46_3)) (.one s46_4)) (.one s46_5)) (.one s46_6)) (.one s46_7)) (.one s46_8)) (.one s46_9)) (.one s46_10)) (.one s46_11)) (.one s46_12)) (.one s46_13)) (.one s46_14)) (.one s46_15)) (.one s46_16)) (.one s46_17)) (.one s46_18)) (.one s46_19)) (.one s46_20)) (.one s46_21)) (.one s46_22)) (.one s46_23)) (.one s46_24)) (.one s46_25)) (.one s46_26)) (.one s46_27)) (.one s46_28)) (.one s46_29)) (.one s46_30)) (.one s46_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 46 ds0) deepFar 46 p) p (Nat.zero_le p) hp
theorem s47_0 : slab false (cut 47 ds0) (share 1 0 deepFar) 47 [0] = true := by decide +kernel
theorem s47_1 : slab false (cut 47 ds0) (share 1 0 deepFar) 47 [1] = true := by decide +kernel
theorem s47_2 : slab false (cut 47 ds0) (share 1 0 deepFar) 47 [2] = true := by decide +kernel
theorem s47_3 : slab false (cut 47 ds0) (share 1 0 deepFar) 47 [3] = true := by decide +kernel
theorem s47_4 : slab false (cut 47 ds0) (share 1 0 deepFar) 47 [4] = true := by decide +kernel
theorem s47_5 : slab false (cut 47 ds0) (share 1 0 deepFar) 47 [5] = true := by decide +kernel
theorem s47_6 : slab false (cut 47 ds0) (share 1 0 deepFar) 47 [6] = true := by decide +kernel
theorem s47_7 : slab false (cut 47 ds0) (share 1 0 deepFar) 47 [7] = true := by decide +kernel
theorem s47_8 : slab false (cut 47 ds0) (share 1 0 deepFar) 47 [8] = true := by decide +kernel
theorem s47_9 : slab false (cut 47 ds0) (share 1 0 deepFar) 47 [9] = true := by decide +kernel
theorem s47_10 : slab false (cut 47 ds0) (share 1 0 deepFar) 47 [10] = true := by decide +kernel
theorem s47_11 : slab false (cut 47 ds0) (share 1 0 deepFar) 47 [11] = true := by decide +kernel
theorem s47_12 : slab false (cut 47 ds0) (share 1 0 deepFar) 47 [12] = true := by decide +kernel
theorem s47_13 : slab false (cut 47 ds0) (share 1 0 deepFar) 47 [13] = true := by decide +kernel
theorem s47_14 : slab false (cut 47 ds0) (share 1 0 deepFar) 47 [14] = true := by decide +kernel
theorem s47_15 : slab false (cut 47 ds0) (share 1 0 deepFar) 47 [15] = true := by decide +kernel
theorem s47_16 : slab false (cut 47 ds0) (share 1 0 deepFar) 47 [16] = true := by decide +kernel
theorem s47_17 : slab false (cut 47 ds0) (share 1 0 deepFar) 47 [17] = true := by decide +kernel
theorem s47_18 : slab false (cut 47 ds0) (share 1 0 deepFar) 47 [18] = true := by decide +kernel
theorem s47_19 : slab false (cut 47 ds0) (share 1 0 deepFar) 47 [19] = true := by decide +kernel
theorem s47_20 : slab false (cut 47 ds0) (share 1 0 deepFar) 47 [20] = true := by decide +kernel
theorem s47_21 : slab false (cut 47 ds0) (share 1 0 deepFar) 47 [21] = true := by decide +kernel
theorem s47_22 : slab false (cut 47 ds0) (share 1 0 deepFar) 47 [22] = true := by decide +kernel
theorem s47_23 : slab false (cut 47 ds0) (share 1 0 deepFar) 47 [23] = true := by decide +kernel
theorem s47_24 : slab false (cut 47 ds0) (share 1 0 deepFar) 47 [24] = true := by decide +kernel
theorem s47_25 : slab false (cut 47 ds0) (share 1 0 deepFar) 47 [25] = true := by decide +kernel
theorem s47_26 : slab false (cut 47 ds0) (share 1 0 deepFar) 47 [26] = true := by decide +kernel
theorem s47_27 : slab false (cut 47 ds0) (share 1 0 deepFar) 47 [27] = true := by decide +kernel
theorem s47_28 : slab false (cut 47 ds0) (share 1 0 deepFar) 47 [28] = true := by decide +kernel
theorem s47_29 : slab false (cut 47 ds0) (share 1 0 deepFar) 47 [29] = true := by decide +kernel
theorem s47_30 : slab false (cut 47 ds0) (share 1 0 deepFar) 47 [30] = true := by decide +kernel
theorem s47_31 : slab false (cut 47 ds0) (share 1 0 deepFar) 47 [31] = true := by decide +kernel
theorem sweep47 : ∀ p < 32, Swept false (cut 47 ds0) deepFar 47 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s47_0)) (.one s47_1)) (.one s47_2)) (.one s47_3)) (.one s47_4)) (.one s47_5)) (.one s47_6)) (.one s47_7)) (.one s47_8)) (.one s47_9)) (.one s47_10)) (.one s47_11)) (.one s47_12)) (.one s47_13)) (.one s47_14)) (.one s47_15)) (.one s47_16)) (.one s47_17)) (.one s47_18)) (.one s47_19)) (.one s47_20)) (.one s47_21)) (.one s47_22)) (.one s47_23)) (.one s47_24)) (.one s47_25)) (.one s47_26)) (.one s47_27)) (.one s47_28)) (.one s47_29)) (.one s47_30)) (.one s47_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 47 ds0) deepFar 47 p) p (Nat.zero_le p) hp
theorem s48_0 : slab false (cut 48 ds0) (share 1 0 deepFar) 48 [0] = true := by decide +kernel
theorem s48_1 : slab false (cut 48 ds0) (share 1 0 deepFar) 48 [1] = true := by decide +kernel
theorem s48_2 : slab false (cut 48 ds0) (share 1 0 deepFar) 48 [2] = true := by decide +kernel
theorem s48_3 : slab false (cut 48 ds0) (share 1 0 deepFar) 48 [3] = true := by decide +kernel
theorem s48_4 : slab false (cut 48 ds0) (share 1 0 deepFar) 48 [4] = true := by decide +kernel
theorem s48_5 : slab false (cut 48 ds0) (share 1 0 deepFar) 48 [5] = true := by decide +kernel
theorem s48_6 : slab false (cut 48 ds0) (share 1 0 deepFar) 48 [6] = true := by decide +kernel
theorem s48_7 : slab false (cut 48 ds0) (share 1 0 deepFar) 48 [7] = true := by decide +kernel
theorem s48_8 : slab false (cut 48 ds0) (share 1 0 deepFar) 48 [8] = true := by decide +kernel
theorem s48_9 : slab false (cut 48 ds0) (share 1 0 deepFar) 48 [9] = true := by decide +kernel
theorem s48_10 : slab false (cut 48 ds0) (share 1 0 deepFar) 48 [10] = true := by decide +kernel
theorem s48_11 : slab false (cut 48 ds0) (share 1 0 deepFar) 48 [11] = true := by decide +kernel
theorem s48_12 : slab false (cut 48 ds0) (share 1 0 deepFar) 48 [12] = true := by decide +kernel
theorem s48_13 : slab false (cut 48 ds0) (share 1 0 deepFar) 48 [13] = true := by decide +kernel
theorem s48_14 : slab false (cut 48 ds0) (share 1 0 deepFar) 48 [14] = true := by decide +kernel
theorem s48_15 : slab false (cut 48 ds0) (share 1 0 deepFar) 48 [15] = true := by decide +kernel
theorem s48_16 : slab false (cut 48 ds0) (share 1 0 deepFar) 48 [16] = true := by decide +kernel
theorem s48_17 : slab false (cut 48 ds0) (share 1 0 deepFar) 48 [17] = true := by decide +kernel
theorem s48_18 : slab false (cut 48 ds0) (share 1 0 deepFar) 48 [18] = true := by decide +kernel
theorem s48_19 : slab false (cut 48 ds0) (share 1 0 deepFar) 48 [19] = true := by decide +kernel
theorem s48_20 : slab false (cut 48 ds0) (share 1 0 deepFar) 48 [20] = true := by decide +kernel
theorem s48_21 : slab false (cut 48 ds0) (share 1 0 deepFar) 48 [21] = true := by decide +kernel
theorem s48_22 : slab false (cut 48 ds0) (share 1 0 deepFar) 48 [22] = true := by decide +kernel
theorem s48_23 : slab false (cut 48 ds0) (share 1 0 deepFar) 48 [23] = true := by decide +kernel
theorem s48_24 : slab false (cut 48 ds0) (share 1 0 deepFar) 48 [24] = true := by decide +kernel
theorem s48_25 : slab false (cut 48 ds0) (share 1 0 deepFar) 48 [25] = true := by decide +kernel
theorem s48_26 : slab false (cut 48 ds0) (share 1 0 deepFar) 48 [26] = true := by decide +kernel
theorem s48_27 : slab false (cut 48 ds0) (share 1 0 deepFar) 48 [27] = true := by decide +kernel
theorem s48_28 : slab false (cut 48 ds0) (share 1 0 deepFar) 48 [28] = true := by decide +kernel
theorem s48_29 : slab false (cut 48 ds0) (share 1 0 deepFar) 48 [29] = true := by decide +kernel
theorem s48_30 : slab false (cut 48 ds0) (share 1 0 deepFar) 48 [30] = true := by decide +kernel
theorem s48_31 : slab false (cut 48 ds0) (share 1 0 deepFar) 48 [31] = true := by decide +kernel
theorem sweep48 : ∀ p < 32, Swept false (cut 48 ds0) deepFar 48 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s48_0)) (.one s48_1)) (.one s48_2)) (.one s48_3)) (.one s48_4)) (.one s48_5)) (.one s48_6)) (.one s48_7)) (.one s48_8)) (.one s48_9)) (.one s48_10)) (.one s48_11)) (.one s48_12)) (.one s48_13)) (.one s48_14)) (.one s48_15)) (.one s48_16)) (.one s48_17)) (.one s48_18)) (.one s48_19)) (.one s48_20)) (.one s48_21)) (.one s48_22)) (.one s48_23)) (.one s48_24)) (.one s48_25)) (.one s48_26)) (.one s48_27)) (.one s48_28)) (.one s48_29)) (.one s48_30)) (.one s48_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 48 ds0) deepFar 48 p) p (Nat.zero_le p) hp

theorem sweeps19 : ∀ e, 46 ≤ e → e < 49 → ∀ p < 32, Swept false (cut e ds0) deepFar e p :=
  rows_add (rows_add (rows_add (rows_none 46) sweep46) sweep47) sweep48

end AsIf.Y0
