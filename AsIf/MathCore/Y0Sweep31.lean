import AsIf.MathCore.Y0Far

/-! The sweep of `y0f` from 8 on: the inputs `M*2^(e-20)` for `82 ≤ e < 85`. -/

namespace AsIf.Y0
open MathCore BesselJ

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem s82_0 : slab false (cut 82 ds0) (share 1 0 deepFar) 82 [0] = true := by decide +kernel
theorem s82_1 : slab false (cut 82 ds0) (share 1 0 deepFar) 82 [1] = true := by decide +kernel
theorem s82_2 : slab false (cut 82 ds0) (share 1 0 deepFar) 82 [2] = true := by decide +kernel
theorem s82_3 : slab false (cut 82 ds0) (share 1 0 deepFar) 82 [3] = true := by decide +kernel
theorem s82_4 : slab false (cut 82 ds0) (share 1 0 deepFar) 82 [4] = true := by decide +kernel
theorem s82_5 : slab false (cut 82 ds0) (share 1 0 deepFar) 82 [5] = true := by decide +kernel
theorem s82_6 : slab false (cut 82 ds0) (share 1 0 deepFar) 82 [6] = true := by decide +kernel
theorem s82_7 : slab false (cut 82 ds0) (share 1 0 deepFar) 82 [7] = true := by decide +kernel
theorem s82_8 : slab false (cut 82 ds0) (share 1 0 deepFar) 82 [8] = true := by decide +kernel
theorem s82_9 : slab false (cut 82 ds0) (share 1 0 deepFar) 82 [9] = true := by decide +kernel
theorem s82_10 : slab false (cut 82 ds0) (share 1 0 deepFar) 82 [10] = true := by decide +kernel
theorem s82_11 : slab false (cut 82 ds0) (share 1 0 deepFar) 82 [11] = true := by decide +kernel
theorem s82_12 : slab false (cut 82 ds0) (share 1 0 deepFar) 82 [12] = true := by decide +kernel
theorem s82_13 : slab false (cut 82 ds0) (share 1 0 deepFar) 82 [13] = true := by decide +kernel
theorem s82_14 : slab false (cut 82 ds0) (share 1 0 deepFar) 82 [14] = true := by decide +kernel
theorem s82_15 : slab false (cut 82 ds0) (share 1 0 deepFar) 82 [15] = true := by decide +kernel
theorem s82_16 : slab false (cut 82 ds0) (share 1 0 deepFar) 82 [16] = true := by decide +kernel
theorem s82_17 : slab false (cut 82 ds0) (share 1 0 deepFar) 82 [17] = true := by decide +kernel
theorem s82_18 : slab false (cut 82 ds0) (share 1 0 deepFar) 82 [18] = true := by decide +kernel
theorem s82_19 : slab false (cut 82 ds0) (share 1 0 deepFar) 82 [19] = true := by decide +kernel
theorem s82_20 : slab false (cut 82 ds0) (share 1 0 deepFar) 82 [20] = true := by decide +kernel
theorem s82_21 : slab false (cut 82 ds0) (share 1 0 deepFar) 82 [21] = true := by decide +kernel
theorem s82_22 : slab false (cut 82 ds0) (share 1 0 deepFar) 82 [22] = true := by decide +kernel
theorem s82_23 : slab false (cut 82 ds0) (share 1 0 deepFar) 82 [23] = true := by decide +kernel
theorem s82_24 : slab false (cut 82 ds0) (share 1 0 deepFar) 82 [24] = true := by decide +kernel
theorem s82_25 : slab false (cut 82 ds0) (share 1 0 deepFar) 82 [25] = true := by decide +kernel
theorem s82_26 : slab false (cut 82 ds0) (share 1 0 deepFar) 82 [26] = true := by decide +kernel
theorem s82_27 : slab false (cut 82 ds0) (share 1 0 deepFar) 82 [27] = true := by decide +kernel
theorem s82_28 : slab false (cut 82 ds0) (share 1 0 deepFar) 82 [28] = true := by decide +kernel
theorem s82_29 : slab false (cut 82 ds0) (share 1 0 deepFar) 82 [29] = true := by decide +kernel
theorem s82_30 : slab false (cut 82 ds0) (share 1 0 deepFar) 82 [30] = true := by decide +kernel
theorem s82_31 : slab false (cut 82 ds0) (share 1 0 deepFar) 82 [31] = true := by decide +kernel
theorem sweep82 : ∀ p < 32, Swept false (cut 82 ds0) deepFar 82 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s82_0)) (.one s82_1)) (.one s82_2)) (.one s82_3)) (.one s82_4)) (.one s82_5)) (.one s82_6)) (.one s82_7)) (.one s82_8)) (.one s82_9)) (.one s82_10)) (.one s82_11)) (.one s82_12)) (.one s82_13)) (.one s82_14)) (.one s82_15)) (.one s82_16)) (.one s82_17)) (.one s82_18)) (.one s82_19)) (.one s82_20)) (.one s82_21)) (.one s82_22)) (.one s82_23)) (.one s82_24)) (.one s82_25)) (.one s82_26)) (.one s82_27)) (.one s82_28)) (.one s82_29)) (.one s82_30)) (.one s82_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 82 ds0) deepFar 82 p) p (Nat.zero_le p) hp
theorem s83_0 : slab false (cut 83 ds0) (share 1 0 deepFar) 83 [0] = true := by decide +kernel
theorem s83_1 : slab false (cut 83 ds0) (share 1 0 deepFar) 83 [1] = true := by decide +kernel
theorem s83_2 : slab false (cut 83 ds0) (share 1 0 deepFar) 83 [2] = true := by decide +kernel
theorem s83_3 : slab false (cut 83 ds0) (share 1 0 deepFar) 83 [3] = true := by decide +kernel
theorem s83_4 : slab false (cut 83 ds0) (share 1 0 deepFar) 83 [4] = true := by decide +kernel
theorem s83_5 : slab false (cut 83 ds0) (share 1 0 deepFar) 83 [5] = true := by decide +kernel
theorem s83_6 : slab false (cut 83 ds0) (share 1 0 deepFar) 83 [6] = true := by decide +kernel
theorem s83_7 : slab false (cut 83 ds0) (share 1 0 deepFar) 83 [7] = true := by decide +kernel
theorem s83_8 : slab false (cut 83 ds0) (share 1 0 deepFar) 83 [8] = true := by decide +kernel
theorem s83_9 : slab false (cut 83 ds0) (share 1 0 deepFar) 83 [9] = true := by decide +kernel
theorem s83_10 : slab false (cut 83 ds0) (share 1 0 deepFar) 83 [10] = true := by decide +kernel
theorem s83_11 : slab false (cut 83 ds0) (share 1 0 deepFar) 83 [11] = true := by decide +kernel
theorem s83_12 : slab false (cut 83 ds0) (share 1 0 deepFar) 83 [12] = true := by decide +kernel
theorem s83_13 : slab false (cut 83 ds0) (share 1 0 deepFar) 83 [13] = true := by decide +kernel
theorem s83_14 : slab false (cut 83 ds0) (share 1 0 deepFar) 83 [14] = true := by decide +kernel
theorem s83_15 : slab false (cut 83 ds0) (share 1 0 deepFar) 83 [15] = true := by decide +kernel
theorem s83_16 : slab false (cut 83 ds0) (share 1 0 deepFar) 83 [16] = true := by decide +kernel
theorem s83_17 : slab false (cut 83 ds0) (share 1 0 deepFar) 83 [17] = true := by decide +kernel
theorem s83_18 : slab false (cut 83 ds0) (share 1 0 deepFar) 83 [18] = true := by decide +kernel
theorem s83_19 : slab false (cut 83 ds0) (share 1 0 deepFar) 83 [19] = true := by decide +kernel
theorem s83_20 : slab false (cut 83 ds0) (share 1 0 deepFar) 83 [20] = true := by decide +kernel
theorem s83_21 : slab false (cut 83 ds0) (share 1 0 deepFar) 83 [21] = true := by decide +kernel
theorem s83_22 : slab false (cut 83 ds0) (share 1 0 deepFar) 83 [22] = true := by decide +kernel
theorem s83_23 : slab false (cut 83 ds0) (share 1 0 deepFar) 83 [23] = true := by decide +kernel
theorem s83_24 : slab false (cut 83 ds0) (share 1 0 deepFar) 83 [24] = true := by decide +kernel
theorem s83_25 : slab false (cut 83 ds0) (share 1 0 deepFar) 83 [25] = true := by decide +kernel
theorem s83_26 : slab false (cut 83 ds0) (share 1 0 deepFar) 83 [26] = true := by decide +kernel
theorem s83_27 : slab false (cut 83 ds0) (share 1 0 deepFar) 83 [27] = true := by decide +kernel
theorem s83_28 : slab false (cut 83 ds0) (share 1 0 deepFar) 83 [28] = true := by decide +kernel
theorem s83_29 : slab false (cut 83 ds0) (share 1 0 deepFar) 83 [29] = true := by decide +kernel
theorem s83_30 : slab false (cut 83 ds0) (share 1 0 deepFar) 83 [30] = true := by decide +kernel
theorem s83_31 : slab false (cut 83 ds0) (share 1 0 deepFar) 83 [31] = true := by decide +kernel
theorem sweep83 : ∀ p < 32, Swept false (cut 83 ds0) deepFar 83 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s83_0)) (.one s83_1)) (.one s83_2)) (.one s83_3)) (.one s83_4)) (.one s83_5)) (.one s83_6)) (.one s83_7)) (.one s83_8)) (.one s83_9)) (.one s83_10)) (.one s83_11)) (.one s83_12)) (.one s83_13)) (.one s83_14)) (.one s83_15)) (.one s83_16)) (.one s83_17)) (.one s83_18)) (.one s83_19)) (.one s83_20)) (.one s83_21)) (.one s83_22)) (.one s83_23)) (.one s83_24)) (.one s83_25)) (.one s83_26)) (.one s83_27)) (.one s83_28)) (.one s83_29)) (.one s83_30)) (.one s83_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 83 ds0) deepFar 83 p) p (Nat.zero_le p) hp
theorem s84_0 : slab false (cut 84 ds0) (share 1 0 deepFar) 84 [0] = true := by decide +kernel
theorem s84_1 : slab false (cut 84 ds0) (share 1 0 deepFar) 84 [1] = true := by decide +kernel
theorem s84_2 : slab false (cut 84 ds0) (share 1 0 deepFar) 84 [2] = true := by decide +kernel
theorem s84_3 : slab false (cut 84 ds0) (share 1 0 deepFar) 84 [3] = true := by decide +kernel
theorem s84_4 : slab false (cut 84 ds0) (share 1 0 deepFar) 84 [4] = true := by decide +kernel
theorem s84_5 : slab false (cut 84 ds0) (share 1 0 deepFar) 84 [5] = true := by decide +kernel
theorem s84_6 : slab false (cut 84 ds0) (share 1 0 deepFar) 84 [6] = true := by decide +kernel
theorem s84_7 : slab false (cut 84 ds0) (share 1 0 deepFar) 84 [7] = true := by decide +kernel
theorem s84_8 : slab false (cut 84 ds0) (share 1 0 deepFar) 84 [8] = true := by decide +kernel
theorem s84_9 : slab false (cut 84 ds0) (share 1 0 deepFar) 84 [9] = true := by decide +kernel
theorem s84_10 : slab false (cut 84 ds0) (share 1 0 deepFar) 84 [10] = true := by decide +kernel
theorem s84_11 : slab false (cut 84 ds0) (share 1 0 deepFar) 84 [11] = true := by decide +kernel
theorem s84_12 : slab false (cut 84 ds0) (share 1 0 deepFar) 84 [12] = true := by decide +kernel
theorem s84_13 : slab false (cut 84 ds0) (share 1 0 deepFar) 84 [13] = true := by decide +kernel
theorem s84_14 : slab false (cut 84 ds0) (share 1 0 deepFar) 84 [14] = true := by decide +kernel
theorem s84_15 : slab false (cut 84 ds0) (share 1 0 deepFar) 84 [15] = true := by decide +kernel
theorem s84_16 : slab false (cut 84 ds0) (share 1 0 deepFar) 84 [16] = true := by decide +kernel
theorem s84_17 : slab false (cut 84 ds0) (share 1 0 deepFar) 84 [17] = true := by decide +kernel
theorem s84_18 : slab false (cut 84 ds0) (share 1 0 deepFar) 84 [18] = true := by decide +kernel
theorem s84_19 : slab false (cut 84 ds0) (share 1 0 deepFar) 84 [19] = true := by decide +kernel
theorem s84_20 : slab false (cut 84 ds0) (share 1 0 deepFar) 84 [20] = true := by decide +kernel
theorem s84_21 : slab false (cut 84 ds0) (share 1 0 deepFar) 84 [21] = true := by decide +kernel
theorem s84_22 : slab false (cut 84 ds0) (share 1 0 deepFar) 84 [22] = true := by decide +kernel
theorem s84_23 : slab false (cut 84 ds0) (share 1 0 deepFar) 84 [23] = true := by decide +kernel
theorem s84_24 : slab false (cut 84 ds0) (share 1 0 deepFar) 84 [24] = true := by decide +kernel
theorem s84_25 : slab false (cut 84 ds0) (share 1 0 deepFar) 84 [25] = true := by decide +kernel
theorem s84_26 : slab false (cut 84 ds0) (share 1 0 deepFar) 84 [26] = true := by decide +kernel
theorem s84_27 : slab false (cut 84 ds0) (share 1 0 deepFar) 84 [27] = true := by decide +kernel
theorem s84_28 : slab false (cut 84 ds0) (share 1 0 deepFar) 84 [28] = true := by decide +kernel
theorem s84_29 : slab false (cut 84 ds0) (share 1 0 deepFar) 84 [29] = true := by decide +kernel
theorem s84_30 : slab false (cut 84 ds0) (share 1 0 deepFar) 84 [30] = true := by decide +kernel
theorem s84_31 : slab false (cut 84 ds0) (share 1 0 deepFar) 84 [31] = true := by decide +kernel
theorem sweep84 : ∀ p < 32, Swept false (cut 84 ds0) deepFar 84 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s84_0)) (.one s84_1)) (.one s84_2)) (.one s84_3)) (.one s84_4)) (.one s84_5)) (.one s84_6)) (.one s84_7)) (.one s84_8)) (.one s84_9)) (.one s84_10)) (.one s84_11)) (.one s84_12)) (.one s84_13)) (.one s84_14)) (.one s84_15)) (.one s84_16)) (.one s84_17)) (.one s84_18)) (.one s84_19)) (.one s84_20)) (.one s84_21)) (.one s84_22)) (.one s84_23)) (.one s84_24)) (.one s84_25)) (.one s84_26)) (.one s84_27)) (.one s84_28)) (.one s84_29)) (.one s84_30)) (.one s84_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 84 ds0) deepFar 84 p) p (Nat.zero_le p) hp

theorem sweeps31 : ∀ e, 82 ≤ e → e < 85 → ∀ p < 32, Swept false (cut e ds0) deepFar e p :=
  rows_add (rows_add (rows_add (rows_none 82) sweep82) sweep83) sweep84

end AsIf.Y0
