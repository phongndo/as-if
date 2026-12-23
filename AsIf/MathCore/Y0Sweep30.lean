import AsIf.MathCore.Y0Far

/-! The sweep of `y0f` from 8 on: the inputs `M*2^(e-20)` for `79 ≤ e < 82`. -/

namespace AsIf.Y0
open MathCore BesselJ

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem s79_0 : slab false (cut 79 ds0) (share 1 0 deepFar) 79 [0] = true := by decide +kernel
theorem s79_1 : slab false (cut 79 ds0) (share 1 0 deepFar) 79 [1] = true := by decide +kernel
theorem s79_2 : slab false (cut 79 ds0) (share 1 0 deepFar) 79 [2] = true := by decide +kernel
theorem s79_3 : slab false (cut 79 ds0) (share 1 0 deepFar) 79 [3] = true := by decide +kernel
theorem s79_4 : slab false (cut 79 ds0) (share 1 0 deepFar) 79 [4] = true := by decide +kernel
theorem s79_5 : slab false (cut 79 ds0) (share 1 0 deepFar) 79 [5] = true := by decide +kernel
theorem s79_6 : slab false (cut 79 ds0) (share 1 0 deepFar) 79 [6] = true := by decide +kernel
theorem s79_7 : slab false (cut 79 ds0) (share 1 0 deepFar) 79 [7] = true := by decide +kernel
theorem s79_8 : slab false (cut 79 ds0) (share 1 0 deepFar) 79 [8] = true := by decide +kernel
theorem s79_9 : slab false (cut 79 ds0) (share 1 0 deepFar) 79 [9] = true := by decide +kernel
theorem s79_10 : slab false (cut 79 ds0) (share 1 0 deepFar) 79 [10] = true := by decide +kernel
theorem s79_11 : slab false (cut 79 ds0) (share 1 0 deepFar) 79 [11] = true := by decide +kernel
theorem s79_12 : slab false (cut 79 ds0) (share 1 0 deepFar) 79 [12] = true := by decide +kernel
theorem s79_13 : slab false (cut 79 ds0) (share 1 0 deepFar) 79 [13] = true := by decide +kernel
theorem s79_14 : slab false (cut 79 ds0) (share 1 0 deepFar) 79 [14] = true := by decide +kernel
theorem s79_15 : slab false (cut 79 ds0) (share 1 0 deepFar) 79 [15] = true := by decide +kernel
theorem s79_16 : slab false (cut 79 ds0) (share 1 0 deepFar) 79 [16] = true := by decide +kernel
theorem s79_17 : slab false (cut 79 ds0) (share 1 0 deepFar) 79 [17] = true := by decide +kernel
theorem s79_18 : slab false (cut 79 ds0) (share 1 0 deepFar) 79 [18] = true := by decide +kernel
theorem s79_19 : slab false (cut 79 ds0) (share 1 0 deepFar) 79 [19] = true := by decide +kernel
theorem s79_20 : slab false (cut 79 ds0) (share 1 0 deepFar) 79 [20] = true := by decide +kernel
theorem s79_21 : slab false (cut 79 ds0) (share 1 0 deepFar) 79 [21] = true := by decide +kernel
theorem s79_22 : slab false (cut 79 ds0) (share 1 0 deepFar) 79 [22] = true := by decide +kernel
theorem s79_23 : slab false (cut 79 ds0) (share 1 0 deepFar) 79 [23] = true := by decide +kernel
theorem s79_24 : slab false (cut 79 ds0) (share 1 0 deepFar) 79 [24] = true := by decide +kernel
theorem s79_25 : slab false (cut 79 ds0) (share 1 0 deepFar) 79 [25] = true := by decide +kernel
theorem s79_26 : slab false (cut 79 ds0) (share 1 0 deepFar) 79 [26] = true := by decide +kernel
theorem s79_27 : slab false (cut 79 ds0) (share 1 0 deepFar) 79 [27] = true := by decide +kernel
theorem s79_28 : slab false (cut 79 ds0) (share 1 0 deepFar) 79 [28] = true := by decide +kernel
theorem s79_29 : slab false (cut 79 ds0) (share 1 0 deepFar) 79 [29] = true := by decide +kernel
theorem s79_30 : slab false (cut 79 ds0) (share 1 0 deepFar) 79 [30] = true := by decide +kernel
theorem s79_31 : slab false (cut 79 ds0) (share 1 0 deepFar) 79 [31] = true := by decide +kernel
theorem sweep79 : ∀ p < 32, Swept false (cut 79 ds0) deepFar 79 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s79_0)) (.one s79_1)) (.one s79_2)) (.one s79_3)) (.one s79_4)) (.one s79_5)) (.one s79_6)) (.one s79_7)) (.one s79_8)) (.one s79_9)) (.one s79_10)) (.one s79_11)) (.one s79_12)) (.one s79_13)) (.one s79_14)) (.one s79_15)) (.one s79_16)) (.one s79_17)) (.one s79_18)) (.one s79_19)) (.one s79_20)) (.one s79_21)) (.one s79_22)) (.one s79_23)) (.one s79_24)) (.one s79_25)) (.one s79_26)) (.one s79_27)) (.one s79_28)) (.one s79_29)) (.one s79_30)) (.one s79_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 79 ds0) deepFar 79 p) p (Nat.zero_le p) hp
theorem s80_0 : slab false (cut 80 ds0) (share 1 0 deepFar) 80 [0] = true := by decide +kernel
theorem s80_1 : slab false (cut 80 ds0) (share 1 0 deepFar) 80 [1] = true := by decide +kernel
theorem s80_2 : slab false (cut 80 ds0) (share 1 0 deepFar) 80 [2] = true := by decide +kernel
theorem s80_3 : slab false (cut 80 ds0) (share 1 0 deepFar) 80 [3] = true := by decide +kernel
theorem s80_4 : slab false (cut 80 ds0) (share 1 0 deepFar) 80 [4] = true := by decide +kernel
theorem s80_5 : slab false (cut 80 ds0) (share 1 0 deepFar) 80 [5] = true := by decide +kernel
theorem s80_6 : slab false (cut 80 ds0) (share 1 0 deepFar) 80 [6] = true := by decide +kernel
theorem s80_7 : slab false (cut 80 ds0) (share 1 0 deepFar) 80 [7] = true := by decide +kernel
theorem s80_8 : slab false (cut 80 ds0) (share 1 0 deepFar) 80 [8] = true := by decide +kernel
theorem s80_9 : slab false (cut 80 ds0) (share 1 0 deepFar) 80 [9] = true := by decide +kernel
theorem s80_10 : slab false (cut 80 ds0) (share 1 0 deepFar) 80 [10] = true := by decide +kernel
theorem s80_11 : slab false (cut 80 ds0) (share 1 0 deepFar) 80 [11] = true := by decide +kernel
theorem s80_12 : slab false (cut 80 ds0) (share 1 0 deepFar) 80 [12] = true := by decide +kernel
theorem s80_13 : slab false (cut 80 ds0) (share 1 0 deepFar) 80 [13] = true := by decide +kernel
theorem s80_14 : slab false (cut 80 ds0) (share 1 0 deepFar) 80 [14] = true := by decide +kernel
theorem s80_15 : slab false (cut 80 ds0) (share 1 0 deepFar) 80 [15] = true := by decide +kernel
theorem s80_16 : slab false (cut 80 ds0) (share 1 0 deepFar) 80 [16] = true := by decide +kernel
theorem s80_17 : slab false (cut 80 ds0) (share 1 0 deepFar) 80 [17] = true := by decide +kernel
theorem s80_18 : slab false (cut 80 ds0) (share 1 0 deepFar) 80 [18] = true := by decide +kernel
theorem s80_19 : slab false (cut 80 ds0) (share 1 0 deepFar) 80 [19] = true := by decide +kernel
theorem s80_20 : slab false (cut 80 ds0) (share 1 0 deepFar) 80 [20] = true := by decide +kernel
theorem s80_21 : slab false (cut 80 ds0) (share 1 0 deepFar) 80 [21] = true := by decide +kernel
theorem s80_22 : slab false (cut 80 ds0) (share 1 0 deepFar) 80 [22] = true := by decide +kernel
theorem s80_23 : slab false (cut 80 ds0) (share 1 0 deepFar) 80 [23] = true := by decide +kernel
theorem s80_24 : slab false (cut 80 ds0) (share 1 0 deepFar) 80 [24] = true := by decide +kernel
theorem s80_25 : slab false (cut 80 ds0) (share 1 0 deepFar) 80 [25] = true := by decide +kernel
theorem s80_26 : slab false (cut 80 ds0) (share 1 0 deepFar) 80 [26] = true := by decide +kernel
theorem s80_27 : slab false (cut 80 ds0) (share 1 0 deepFar) 80 [27] = true := by decide +kernel
theorem s80_28 : slab false (cut 80 ds0) (share 1 0 deepFar) 80 [28] = true := by decide +kernel
theorem s80_29 : slab false (cut 80 ds0) (share 1 0 deepFar) 80 [29] = true := by decide +kernel
theorem s80_30 : slab false (cut 80 ds0) (share 1 0 deepFar) 80 [30] = true := by decide +kernel
theorem s80_31 : slab false (cut 80 ds0) (share 1 0 deepFar) 80 [31] = true := by decide +kernel
theorem sweep80 : ∀ p < 32, Swept false (cut 80 ds0) deepFar 80 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s80_0)) (.one s80_1)) (.one s80_2)) (.one s80_3)) (.one s80_4)) (.one s80_5)) (.one s80_6)) (.one s80_7)) (.one s80_8)) (.one s80_9)) (.one s80_10)) (.one s80_11)) (.one s80_12)) (.one s80_13)) (.one s80_14)) (.one s80_15)) (.one s80_16)) (.one s80_17)) (.one s80_18)) (.one s80_19)) (.one s80_20)) (.one s80_21)) (.one s80_22)) (.one s80_23)) (.one s80_24)) (.one s80_25)) (.one s80_26)) (.one s80_27)) (.one s80_28)) (.one s80_29)) (.one s80_30)) (.one s80_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 80 ds0) deepFar 80 p) p (Nat.zero_le p) hp
theorem s81_0 : slab false (cut 81 ds0) (share 1 0 deepFar) 81 [0] = true := by decide +kernel
theorem s81_1 : slab false (cut 81 ds0) (share 1 0 deepFar) 81 [1] = true := by decide +kernel
theorem s81_2 : slab false (cut 81 ds0) (share 1 0 deepFar) 81 [2] = true := by decide +kernel
theorem s81_3 : slab false (cut 81 ds0) (share 1 0 deepFar) 81 [3] = true := by decide +kernel
theorem s81_4 : slab false (cut 81 ds0) (share 1 0 deepFar) 81 [4] = true := by decide +kernel
theorem s81_5 : slab false (cut 81 ds0) (share 1 0 deepFar) 81 [5] = true := by decide +kernel
theorem s81_6 : slab false (cut 81 ds0) (share 1 0 deepFar) 81 [6] = true := by decide +kernel
theorem s81_7 : slab false (cut 81 ds0) (share 1 0 deepFar) 81 [7] = true := by decide +kernel
theorem s81_8 : slab false (cut 81 ds0) (share 1 0 deepFar) 81 [8] = true := by decide +kernel
theorem s81_9 : slab false (cut 81 ds0) (share 1 0 deepFar) 81 [9] = true := by decide +kernel
theorem s81_10 : slab false (cut 81 ds0) (share 1 0 deepFar) 81 [10] = true := by decide +kernel
theorem s81_11 : slab false (cut 81 ds0) (share 1 0 deepFar) 81 [11] = true := by decide +kernel
theorem s81_12 : slab false (cut 81 ds0) (share 1 0 deepFar) 81 [12] = true := by decide +kernel
theorem s81_13 : slab false (cut 81 ds0) (share 1 0 deepFar) 81 [13] = true := by decide +kernel
theorem s81_14 : slab false (cut 81 ds0) (share 1 0 deepFar) 81 [14] = true := by decide +kernel
theorem s81_15 : slab false (cut 81 ds0) (share 1 0 deepFar) 81 [15] = true := by decide +kernel
theorem s81_16 : slab false (cut 81 ds0) (share 1 0 deepFar) 81 [16] = true := by decide +kernel
theorem s81_17 : slab false (cut 81 ds0) (share 1 0 deepFar) 81 [17] = true := by decide +kernel
theorem s81_18 : slab false (cut 81 ds0) (share 1 0 deepFar) 81 [18] = true := by decide +kernel
theorem s81_19 : slab false (cut 81 ds0) (share 1 0 deepFar) 81 [19] = true := by decide +kernel
theorem s81_20 : slab false (cut 81 ds0) (share 1 0 deepFar) 81 [20] = true := by decide +kernel
theorem s81_21 : slab false (cut 81 ds0) (share 1 0 deepFar) 81 [21] = true := by decide +kernel
theorem s81_22 : slab false (cut 81 ds0) (share 1 0 deepFar) 81 [22] = true := by decide +kernel
theorem s81_23 : slab false (cut 81 ds0) (share 1 0 deepFar) 81 [23] = true := by decide +kernel
theorem s81_24 : slab false (cut 81 ds0) (share 1 0 deepFar) 81 [24] = true := by decide +kernel
theorem s81_25 : slab false (cut 81 ds0) (share 1 0 deepFar) 81 [25] = true := by decide +kernel
theorem s81_26 : slab false (cut 81 ds0) (share 1 0 deepFar) 81 [26] = true := by decide +kernel
theorem s81_27 : slab false (cut 81 ds0) (share 1 0 deepFar) 81 [27] = true := by decide +kernel
theorem s81_28 : slab false (cut 81 ds0) (share 1 0 deepFar) 81 [28] = true := by decide +kernel
theorem s81_29 : slab false (cut 81 ds0) (share 1 0 deepFar) 81 [29] = true := by decide +kernel
theorem s81_30 : slab false (cut 81 ds0) (share 1 0 deepFar) 81 [30] = true := by decide +kernel
theorem s81_31 : slab false (cut 81 ds0) (share 1 0 deepFar) 81 [31] = true := by decide +kernel
theorem sweep81 : ∀ p < 32, Swept false (cut 81 ds0) deepFar 81 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s81_0)) (.one s81_1)) (.one s81_2)) (.one s81_3)) (.one s81_4)) (.one s81_5)) (.one s81_6)) (.one s81_7)) (.one s81_8)) (.one s81_9)) (.one s81_10)) (.one s81_11)) (.one s81_12)) (.one s81_13)) (.one s81_14)) (.one s81_15)) (.one s81_16)) (.one s81_17)) (.one s81_18)) (.one s81_19)) (.one s81_20)) (.one s81_21)) (.one s81_22)) (.one s81_23)) (.one s81_24)) (.one s81_25)) (.one s81_26)) (.one s81_27)) (.one s81_28)) (.one s81_29)) (.one s81_30)) (.one s81_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 81 ds0) deepFar 81 p) p (Nat.zero_le p) hp

theorem sweeps30 : ∀ e, 79 ≤ e → e < 82 → ∀ p < 32, Swept false (cut e ds0) deepFar e p :=
  rows_add (rows_add (rows_add (rows_none 79) sweep79) sweep80) sweep81

end AsIf.Y0
