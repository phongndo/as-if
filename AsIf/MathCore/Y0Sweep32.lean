import AsIf.MathCore.Y0Far

/-! The sweep of `y0f` from 8 on: the inputs `M*2^(e-20)` for `85 ≤ e < 88`. -/

namespace AsIf.Y0
open MathCore BesselJ

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem s85_0 : slab false (cut 85 ds0) (share 1 0 deepFar) 85 [0] = true := by decide +kernel
theorem s85_1 : slab false (cut 85 ds0) (share 1 0 deepFar) 85 [1] = true := by decide +kernel
theorem s85_2 : slab false (cut 85 ds0) (share 1 0 deepFar) 85 [2] = true := by decide +kernel
theorem s85_3 : slab false (cut 85 ds0) (share 1 0 deepFar) 85 [3] = true := by decide +kernel
theorem s85_4 : slab false (cut 85 ds0) (share 1 0 deepFar) 85 [4] = true := by decide +kernel
theorem s85_5 : slab false (cut 85 ds0) (share 1 0 deepFar) 85 [5] = true := by decide +kernel
theorem s85_6 : slab false (cut 85 ds0) (share 1 0 deepFar) 85 [6] = true := by decide +kernel
theorem s85_7 : slab false (cut 85 ds0) (share 1 0 deepFar) 85 [7] = true := by decide +kernel
theorem s85_8 : slab false (cut 85 ds0) (share 1 0 deepFar) 85 [8] = true := by decide +kernel
theorem s85_9 : slab false (cut 85 ds0) (share 1 0 deepFar) 85 [9] = true := by decide +kernel
theorem s85_10 : slab false (cut 85 ds0) (share 1 0 deepFar) 85 [10] = true := by decide +kernel
theorem s85_11 : slab false (cut 85 ds0) (share 1 0 deepFar) 85 [11] = true := by decide +kernel
theorem s85_12 : slab false (cut 85 ds0) (share 1 0 deepFar) 85 [12] = true := by decide +kernel
theorem s85_13 : slab false (cut 85 ds0) (share 1 0 deepFar) 85 [13] = true := by decide +kernel
theorem s85_14 : slab false (cut 85 ds0) (share 1 0 deepFar) 85 [14] = true := by decide +kernel
theorem s85_15 : slab false (cut 85 ds0) (share 1 0 deepFar) 85 [15] = true := by decide +kernel
theorem s85_16 : slab false (cut 85 ds0) (share 1 0 deepFar) 85 [16] = true := by decide +kernel
theorem s85_17 : slab false (cut 85 ds0) (share 1 0 deepFar) 85 [17] = true := by decide +kernel
theorem s85_18 : slab false (cut 85 ds0) (share 1 0 deepFar) 85 [18] = true := by decide +kernel
theorem s85_19 : slab false (cut 85 ds0) (share 1 0 deepFar) 85 [19] = true := by decide +kernel
theorem s85_20 : slab false (cut 85 ds0) (share 1 0 deepFar) 85 [20] = true := by decide +kernel
theorem s85_21 : slab false (cut 85 ds0) (share 1 0 deepFar) 85 [21] = true := by decide +kernel
theorem s85_22 : slab false (cut 85 ds0) (share 1 0 deepFar) 85 [22] = true := by decide +kernel
theorem s85_23 : slab false (cut 85 ds0) (share 1 0 deepFar) 85 [23] = true := by decide +kernel
theorem s85_24 : slab false (cut 85 ds0) (share 1 0 deepFar) 85 [24] = true := by decide +kernel
theorem s85_25 : slab false (cut 85 ds0) (share 1 0 deepFar) 85 [25] = true := by decide +kernel
theorem s85_26 : slab false (cut 85 ds0) (share 1 0 deepFar) 85 [26] = true := by decide +kernel
theorem s85_27 : slab false (cut 85 ds0) (share 1 0 deepFar) 85 [27] = true := by decide +kernel
theorem s85_28 : slab false (cut 85 ds0) (share 1 0 deepFar) 85 [28] = true := by decide +kernel
theorem s85_29 : slab false (cut 85 ds0) (share 1 0 deepFar) 85 [29] = true := by decide +kernel
theorem s85_30 : slab false (cut 85 ds0) (share 1 0 deepFar) 85 [30] = true := by decide +kernel
theorem s85_31 : slab false (cut 85 ds0) (share 1 0 deepFar) 85 [31] = true := by decide +kernel
theorem sweep85 : ∀ p < 32, Swept false (cut 85 ds0) deepFar 85 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s85_0)) (.one s85_1)) (.one s85_2)) (.one s85_3)) (.one s85_4)) (.one s85_5)) (.one s85_6)) (.one s85_7)) (.one s85_8)) (.one s85_9)) (.one s85_10)) (.one s85_11)) (.one s85_12)) (.one s85_13)) (.one s85_14)) (.one s85_15)) (.one s85_16)) (.one s85_17)) (.one s85_18)) (.one s85_19)) (.one s85_20)) (.one s85_21)) (.one s85_22)) (.one s85_23)) (.one s85_24)) (.one s85_25)) (.one s85_26)) (.one s85_27)) (.one s85_28)) (.one s85_29)) (.one s85_30)) (.one s85_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 85 ds0) deepFar 85 p) p (Nat.zero_le p) hp
theorem s86_0 : slab false (cut 86 ds0) (share 1 0 deepFar) 86 [0] = true := by decide +kernel
theorem s86_1 : slab false (cut 86 ds0) (share 1 0 deepFar) 86 [1] = true := by decide +kernel
theorem s86_2 : slab false (cut 86 ds0) (share 1 0 deepFar) 86 [2] = true := by decide +kernel
theorem s86_3 : slab false (cut 86 ds0) (share 1 0 deepFar) 86 [3] = true := by decide +kernel
theorem s86_4 : slab false (cut 86 ds0) (share 1 0 deepFar) 86 [4] = true := by decide +kernel
theorem s86_5 : slab false (cut 86 ds0) (share 1 0 deepFar) 86 [5] = true := by decide +kernel
theorem s86_6 : slab false (cut 86 ds0) (share 1 0 deepFar) 86 [6] = true := by decide +kernel
theorem s86_7 : slab false (cut 86 ds0) (share 1 0 deepFar) 86 [7] = true := by decide +kernel
theorem s86_8 : slab false (cut 86 ds0) (share 1 0 deepFar) 86 [8] = true := by decide +kernel
theorem s86_9 : slab false (cut 86 ds0) (share 1 0 deepFar) 86 [9] = true := by decide +kernel
theorem s86_10 : slab false (cut 86 ds0) (share 1 0 deepFar) 86 [10] = true := by decide +kernel
theorem s86_11 : slab false (cut 86 ds0) (share 1 0 deepFar) 86 [11] = true := by decide +kernel
theorem s86_12 : slab false (cut 86 ds0) (share 1 0 deepFar) 86 [12] = true := by decide +kernel
theorem s86_13 : slab false (cut 86 ds0) (share 1 0 deepFar) 86 [13] = true := by decide +kernel
theorem s86_14 : slab false (cut 86 ds0) (share 1 0 deepFar) 86 [14] = true := by decide +kernel
theorem s86_15 : slab false (cut 86 ds0) (share 1 0 deepFar) 86 [15] = true := by decide +kernel
theorem s86_16 : slab false (cut 86 ds0) (share 1 0 deepFar) 86 [16] = true := by decide +kernel
theorem s86_17 : slab false (cut 86 ds0) (share 1 0 deepFar) 86 [17] = true := by decide +kernel
theorem s86_18 : slab false (cut 86 ds0) (share 1 0 deepFar) 86 [18] = true := by decide +kernel
theorem s86_19 : slab false (cut 86 ds0) (share 1 0 deepFar) 86 [19] = true := by decide +kernel
theorem s86_20 : slab false (cut 86 ds0) (share 1 0 deepFar) 86 [20] = true := by decide +kernel
theorem s86_21 : slab false (cut 86 ds0) (share 1 0 deepFar) 86 [21] = true := by decide +kernel
theorem s86_22 : slab false (cut 86 ds0) (share 1 0 deepFar) 86 [22] = true := by decide +kernel
theorem s86_23 : slab false (cut 86 ds0) (share 1 0 deepFar) 86 [23] = true := by decide +kernel
theorem s86_24 : slab false (cut 86 ds0) (share 1 0 deepFar) 86 [24] = true := by decide +kernel
theorem s86_25 : slab false (cut 86 ds0) (share 1 0 deepFar) 86 [25] = true := by decide +kernel
theorem s86_26 : slab false (cut 86 ds0) (share 1 0 deepFar) 86 [26] = true := by decide +kernel
theorem s86_27 : slab false (cut 86 ds0) (share 1 0 deepFar) 86 [27] = true := by decide +kernel
theorem s86_28 : slab false (cut 86 ds0) (share 1 0 deepFar) 86 [28] = true := by decide +kernel
theorem s86_29 : slab false (cut 86 ds0) (share 1 0 deepFar) 86 [29] = true := by decide +kernel
theorem s86_30 : slab false (cut 86 ds0) (share 1 0 deepFar) 86 [30] = true := by decide +kernel
theorem s86_31 : slab false (cut 86 ds0) (share 1 0 deepFar) 86 [31] = true := by decide +kernel
theorem sweep86 : ∀ p < 32, Swept false (cut 86 ds0) deepFar 86 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s86_0)) (.one s86_1)) (.one s86_2)) (.one s86_3)) (.one s86_4)) (.one s86_5)) (.one s86_6)) (.one s86_7)) (.one s86_8)) (.one s86_9)) (.one s86_10)) (.one s86_11)) (.one s86_12)) (.one s86_13)) (.one s86_14)) (.one s86_15)) (.one s86_16)) (.one s86_17)) (.one s86_18)) (.one s86_19)) (.one s86_20)) (.one s86_21)) (.one s86_22)) (.one s86_23)) (.one s86_24)) (.one s86_25)) (.one s86_26)) (.one s86_27)) (.one s86_28)) (.one s86_29)) (.one s86_30)) (.one s86_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 86 ds0) deepFar 86 p) p (Nat.zero_le p) hp
theorem s87_0 : slab false (cut 87 ds0) (share 1 0 deepFar) 87 [0] = true := by decide +kernel
theorem s87_1 : slab false (cut 87 ds0) (share 1 0 deepFar) 87 [1] = true := by decide +kernel
theorem s87_2 : slab false (cut 87 ds0) (share 1 0 deepFar) 87 [2] = true := by decide +kernel
theorem s87_3 : slab false (cut 87 ds0) (share 1 0 deepFar) 87 [3] = true := by decide +kernel
theorem s87_4 : slab false (cut 87 ds0) (share 1 0 deepFar) 87 [4] = true := by decide +kernel
theorem s87_5 : slab false (cut 87 ds0) (share 1 0 deepFar) 87 [5] = true := by decide +kernel
theorem s87_6 : slab false (cut 87 ds0) (share 1 0 deepFar) 87 [6] = true := by decide +kernel
theorem s87_7 : slab false (cut 87 ds0) (share 1 0 deepFar) 87 [7] = true := by decide +kernel
theorem s87_8 : slab false (cut 87 ds0) (share 1 0 deepFar) 87 [8] = true := by decide +kernel
theorem s87_9 : slab false (cut 87 ds0) (share 1 0 deepFar) 87 [9] = true := by decide +kernel
theorem s87_10 : slab false (cut 87 ds0) (share 1 0 deepFar) 87 [10] = true := by decide +kernel
theorem s87_11 : slab false (cut 87 ds0) (share 1 0 deepFar) 87 [11] = true := by decide +kernel
theorem s87_12 : slab false (cut 87 ds0) (share 1 0 deepFar) 87 [12] = true := by decide +kernel
theorem s87_13 : slab false (cut 87 ds0) (share 1 0 deepFar) 87 [13] = true := by decide +kernel
theorem s87_14 : slab false (cut 87 ds0) (share 1 0 deepFar) 87 [14] = true := by decide +kernel
theorem s87_15 : slab false (cut 87 ds0) (share 1 0 deepFar) 87 [15] = true := by decide +kernel
theorem s87_16 : slab false (cut 87 ds0) (share 1 0 deepFar) 87 [16] = true := by decide +kernel
theorem s87_17 : slab false (cut 87 ds0) (share 1 0 deepFar) 87 [17] = true := by decide +kernel
theorem s87_18 : slab false (cut 87 ds0) (share 1 0 deepFar) 87 [18] = true := by decide +kernel
theorem s87_19 : slab false (cut 87 ds0) (share 1 0 deepFar) 87 [19] = true := by decide +kernel
theorem s87_20 : slab false (cut 87 ds0) (share 1 0 deepFar) 87 [20] = true := by decide +kernel
theorem s87_21 : slab false (cut 87 ds0) (share 1 0 deepFar) 87 [21] = true := by decide +kernel
theorem s87_22 : slab false (cut 87 ds0) (share 1 0 deepFar) 87 [22] = true := by decide +kernel
theorem s87_23 : slab false (cut 87 ds0) (share 1 0 deepFar) 87 [23] = true := by decide +kernel
theorem s87_24 : slab false (cut 87 ds0) (share 1 0 deepFar) 87 [24] = true := by decide +kernel
theorem s87_25 : slab false (cut 87 ds0) (share 1 0 deepFar) 87 [25] = true := by decide +kernel
theorem s87_26 : slab false (cut 87 ds0) (share 1 0 deepFar) 87 [26] = true := by decide +kernel
theorem s87_27 : slab false (cut 87 ds0) (share 1 0 deepFar) 87 [27] = true := by decide +kernel
theorem s87_28 : slab false (cut 87 ds0) (share 1 0 deepFar) 87 [28] = true := by decide +kernel
theorem s87_29 : slab false (cut 87 ds0) (share 1 0 deepFar) 87 [29] = true := by decide +kernel
theorem s87_30 : slab false (cut 87 ds0) (share 1 0 deepFar) 87 [30] = true := by decide +kernel
theorem s87_31 : slab false (cut 87 ds0) (share 1 0 deepFar) 87 [31] = true := by decide +kernel
theorem sweep87 : ∀ p < 32, Swept false (cut 87 ds0) deepFar 87 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s87_0)) (.one s87_1)) (.one s87_2)) (.one s87_3)) (.one s87_4)) (.one s87_5)) (.one s87_6)) (.one s87_7)) (.one s87_8)) (.one s87_9)) (.one s87_10)) (.one s87_11)) (.one s87_12)) (.one s87_13)) (.one s87_14)) (.one s87_15)) (.one s87_16)) (.one s87_17)) (.one s87_18)) (.one s87_19)) (.one s87_20)) (.one s87_21)) (.one s87_22)) (.one s87_23)) (.one s87_24)) (.one s87_25)) (.one s87_26)) (.one s87_27)) (.one s87_28)) (.one s87_29)) (.one s87_30)) (.one s87_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 87 ds0) deepFar 87 p) p (Nat.zero_le p) hp

theorem sweeps32 : ∀ e, 85 ≤ e → e < 88 → ∀ p < 32, Swept false (cut e ds0) deepFar e p :=
  rows_add (rows_add (rows_add (rows_none 85) sweep85) sweep86) sweep87

end AsIf.Y0
