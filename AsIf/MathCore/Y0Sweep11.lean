import AsIf.MathCore.Y0Far

/-! The sweep of `y0f` from 8 on: the inputs `M*2^(e-20)` for `22 ≤ e < 25`. -/

namespace AsIf.Y0
open MathCore BesselJ

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem s22_0 : slab false (cut 22 ds0) (share 1 0 deepFar) 22 [0] = true := by decide +kernel
theorem s22_1 : slab false (cut 22 ds0) (share 1 0 deepFar) 22 [1] = true := by decide +kernel
theorem s22_2 : slab false (cut 22 ds0) (share 1 0 deepFar) 22 [2] = true := by decide +kernel
theorem s22_3 : slab false (cut 22 ds0) (share 1 0 deepFar) 22 [3] = true := by decide +kernel
theorem s22_4 : slab false (cut 22 ds0) (share 1 0 deepFar) 22 [4] = true := by decide +kernel
theorem s22_5 : slab false (cut 22 ds0) (share 1 0 deepFar) 22 [5] = true := by decide +kernel
theorem s22_6 : slab false (cut 22 ds0) (share 1 0 deepFar) 22 [6] = true := by decide +kernel
theorem s22_7 : slab false (cut 22 ds0) (share 1 0 deepFar) 22 [7] = true := by decide +kernel
theorem s22_8 : slab false (cut 22 ds0) (share 1 0 deepFar) 22 [8] = true := by decide +kernel
theorem s22_9 : slab false (cut 22 ds0) (share 1 0 deepFar) 22 [9] = true := by decide +kernel
theorem s22_10 : slab false (cut 22 ds0) (share 1 0 deepFar) 22 [10] = true := by decide +kernel
theorem s22_11 : slab false (cut 22 ds0) (share 1 0 deepFar) 22 [11] = true := by decide +kernel
theorem s22_12 : slab false (cut 22 ds0) (share 1 0 deepFar) 22 [12] = true := by decide +kernel
theorem s22_13 : slab false (cut 22 ds0) (share 1 0 deepFar) 22 [13] = true := by decide +kernel
theorem s22_14 : slab false (cut 22 ds0) (share 1 0 deepFar) 22 [14] = true := by decide +kernel
theorem s22_15 : slab false (cut 22 ds0) (share 1 0 deepFar) 22 [15] = true := by decide +kernel
theorem s22_16 : slab false (cut 22 ds0) (share 1 0 deepFar) 22 [16] = true := by decide +kernel
theorem s22_17 : slab false (cut 22 ds0) (share 1 0 deepFar) 22 [17] = true := by decide +kernel
theorem s22_18 : slab false (cut 22 ds0) (share 1 0 deepFar) 22 [18] = true := by decide +kernel
theorem s22_19 : slab false (cut 22 ds0) (share 1 0 deepFar) 22 [19] = true := by decide +kernel
theorem s22_20 : slab false (cut 22 ds0) (share 1 0 deepFar) 22 [20] = true := by decide +kernel
theorem s22_21 : slab false (cut 22 ds0) (share 1 0 deepFar) 22 [21] = true := by decide +kernel
theorem s22_22 : slab false (cut 22 ds0) (share 1 0 deepFar) 22 [22] = true := by decide +kernel
theorem s22_23 : slab false (cut 22 ds0) (share 1 0 deepFar) 22 [23] = true := by decide +kernel
theorem s22_24 : slab false (cut 22 ds0) (share 1 0 deepFar) 22 [24] = true := by decide +kernel
theorem s22_25 : slab false (cut 22 ds0) (share 1 0 deepFar) 22 [25] = true := by decide +kernel
theorem s22_26 : slab false (cut 22 ds0) (share 1 0 deepFar) 22 [26] = true := by decide +kernel
theorem s22_27 : slab false (cut 22 ds0) (share 1 0 deepFar) 22 [27] = true := by decide +kernel
theorem s22_28 : slab false (cut 22 ds0) (share 1 0 deepFar) 22 [28] = true := by decide +kernel
theorem s22_29 : slab false (cut 22 ds0) (share 1 0 deepFar) 22 [29] = true := by decide +kernel
theorem s22_30 : slab false (cut 22 ds0) (share 1 0 deepFar) 22 [30] = true := by decide +kernel
theorem s22_31 : slab false (cut 22 ds0) (share 1 0 deepFar) 22 [31] = true := by decide +kernel
theorem sweep22 : ∀ p < 32, Swept false (cut 22 ds0) deepFar 22 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s22_0)) (.one s22_1)) (.one s22_2)) (.one s22_3)) (.one s22_4)) (.one s22_5)) (.one s22_6)) (.one s22_7)) (.one s22_8)) (.one s22_9)) (.one s22_10)) (.one s22_11)) (.one s22_12)) (.one s22_13)) (.one s22_14)) (.one s22_15)) (.one s22_16)) (.one s22_17)) (.one s22_18)) (.one s22_19)) (.one s22_20)) (.one s22_21)) (.one s22_22)) (.one s22_23)) (.one s22_24)) (.one s22_25)) (.one s22_26)) (.one s22_27)) (.one s22_28)) (.one s22_29)) (.one s22_30)) (.one s22_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 22 ds0) deepFar 22 p) p (Nat.zero_le p) hp
theorem s23_0 : slab false (cut 23 ds0) (share 1 0 deepFar) 23 [0] = true := by decide +kernel
theorem s23_1 : slab false (cut 23 ds0) (share 1 0 deepFar) 23 [1] = true := by decide +kernel
theorem s23_2 : slab false (cut 23 ds0) (share 1 0 deepFar) 23 [2] = true := by decide +kernel
theorem s23_3 : slab false (cut 23 ds0) (share 1 0 deepFar) 23 [3] = true := by decide +kernel
theorem s23_4 : slab false (cut 23 ds0) (share 1 0 deepFar) 23 [4] = true := by decide +kernel
theorem s23_5 : slab false (cut 23 ds0) (share 1 0 deepFar) 23 [5] = true := by decide +kernel
theorem s23_6 : slab false (cut 23 ds0) (share 1 0 deepFar) 23 [6] = true := by decide +kernel
theorem s23_7 : slab false (cut 23 ds0) (share 1 0 deepFar) 23 [7] = true := by decide +kernel
theorem s23_8 : slab false (cut 23 ds0) (share 1 0 deepFar) 23 [8] = true := by decide +kernel
theorem s23_9 : slab false (cut 23 ds0) (share 1 0 deepFar) 23 [9] = true := by decide +kernel
theorem s23_10 : slab false (cut 23 ds0) (share 1 0 deepFar) 23 [10] = true := by decide +kernel
theorem s23_11 : slab false (cut 23 ds0) (share 1 0 deepFar) 23 [11] = true := by decide +kernel
theorem s23_12 : slab false (cut 23 ds0) (share 1 0 deepFar) 23 [12] = true := by decide +kernel
theorem s23_13 : slab false (cut 23 ds0) (share 1 0 deepFar) 23 [13] = true := by decide +kernel
theorem s23_14 : slab false (cut 23 ds0) (share 1 0 deepFar) 23 [14] = true := by decide +kernel
theorem s23_15 : slab false (cut 23 ds0) (share 1 0 deepFar) 23 [15] = true := by decide +kernel
theorem s23_16 : slab false (cut 23 ds0) (share 1 0 deepFar) 23 [16] = true := by decide +kernel
theorem s23_17 : slab false (cut 23 ds0) (share 1 0 deepFar) 23 [17] = true := by decide +kernel
theorem s23_18 : slab false (cut 23 ds0) (share 1 0 deepFar) 23 [18] = true := by decide +kernel
theorem s23_19 : slab false (cut 23 ds0) (share 1 0 deepFar) 23 [19] = true := by decide +kernel
theorem s23_20 : slab false (cut 23 ds0) (share 1 0 deepFar) 23 [20] = true := by decide +kernel
theorem s23_21 : slab false (cut 23 ds0) (share 1 0 deepFar) 23 [21] = true := by decide +kernel
theorem s23_22 : slab false (cut 23 ds0) (share 1 0 deepFar) 23 [22] = true := by decide +kernel
theorem s23_23 : slab false (cut 23 ds0) (share 1 0 deepFar) 23 [23] = true := by decide +kernel
theorem s23_24 : slab false (cut 23 ds0) (share 1 0 deepFar) 23 [24] = true := by decide +kernel
theorem s23_25 : slab false (cut 23 ds0) (share 1 0 deepFar) 23 [25] = true := by decide +kernel
theorem s23_26 : slab false (cut 23 ds0) (share 1 0 deepFar) 23 [26] = true := by decide +kernel
theorem s23_27 : slab false (cut 23 ds0) (share 1 0 deepFar) 23 [27] = true := by decide +kernel
theorem s23_28 : slab false (cut 23 ds0) (share 1 0 deepFar) 23 [28] = true := by decide +kernel
theorem s23_29 : slab false (cut 23 ds0) (share 1 0 deepFar) 23 [29] = true := by decide +kernel
theorem s23_30 : slab false (cut 23 ds0) (share 1 0 deepFar) 23 [30] = true := by decide +kernel
theorem s23_31 : slab false (cut 23 ds0) (share 1 0 deepFar) 23 [31] = true := by decide +kernel
theorem sweep23 : ∀ p < 32, Swept false (cut 23 ds0) deepFar 23 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s23_0)) (.one s23_1)) (.one s23_2)) (.one s23_3)) (.one s23_4)) (.one s23_5)) (.one s23_6)) (.one s23_7)) (.one s23_8)) (.one s23_9)) (.one s23_10)) (.one s23_11)) (.one s23_12)) (.one s23_13)) (.one s23_14)) (.one s23_15)) (.one s23_16)) (.one s23_17)) (.one s23_18)) (.one s23_19)) (.one s23_20)) (.one s23_21)) (.one s23_22)) (.one s23_23)) (.one s23_24)) (.one s23_25)) (.one s23_26)) (.one s23_27)) (.one s23_28)) (.one s23_29)) (.one s23_30)) (.one s23_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 23 ds0) deepFar 23 p) p (Nat.zero_le p) hp
theorem s24_0 : slab false (cut 24 ds0) (share 1 0 deepFar) 24 [0] = true := by decide +kernel
theorem s24_1 : slab false (cut 24 ds0) (share 1 0 deepFar) 24 [1] = true := by decide +kernel
theorem s24_2 : slab false (cut 24 ds0) (share 1 0 deepFar) 24 [2] = true := by decide +kernel
theorem s24_3 : slab false (cut 24 ds0) (share 1 0 deepFar) 24 [3] = true := by decide +kernel
theorem s24_4 : slab false (cut 24 ds0) (share 1 0 deepFar) 24 [4] = true := by decide +kernel
theorem s24_5 : slab false (cut 24 ds0) (share 1 0 deepFar) 24 [5] = true := by decide +kernel
theorem s24_6 : slab false (cut 24 ds0) (share 1 0 deepFar) 24 [6] = true := by decide +kernel
theorem s24_7 : slab false (cut 24 ds0) (share 1 0 deepFar) 24 [7] = true := by decide +kernel
theorem s24_8 : slab false (cut 24 ds0) (share 1 0 deepFar) 24 [8] = true := by decide +kernel
theorem s24_9 : slab false (cut 24 ds0) (share 1 0 deepFar) 24 [9] = true := by decide +kernel
theorem s24_10 : slab false (cut 24 ds0) (share 1 0 deepFar) 24 [10] = true := by decide +kernel
theorem s24_11 : slab false (cut 24 ds0) (share 1 0 deepFar) 24 [11] = true := by decide +kernel
theorem s24_12 : slab false (cut 24 ds0) (share 1 0 deepFar) 24 [12] = true := by decide +kernel
theorem s24_13 : slab false (cut 24 ds0) (share 1 0 deepFar) 24 [13] = true := by decide +kernel
theorem s24_14 : slab false (cut 24 ds0) (share 1 0 deepFar) 24 [14] = true := by decide +kernel
theorem s24_15 : slab false (cut 24 ds0) (share 1 0 deepFar) 24 [15] = true := by decide +kernel
theorem s24_16 : slab false (cut 24 ds0) (share 1 0 deepFar) 24 [16] = true := by decide +kernel
theorem s24_17 : slab false (cut 24 ds0) (share 1 0 deepFar) 24 [17] = true := by decide +kernel
theorem s24_18 : slab false (cut 24 ds0) (share 1 0 deepFar) 24 [18] = true := by decide +kernel
theorem s24_19 : slab false (cut 24 ds0) (share 1 0 deepFar) 24 [19] = true := by decide +kernel
theorem s24_20 : slab false (cut 24 ds0) (share 1 0 deepFar) 24 [20] = true := by decide +kernel
theorem s24_21 : slab false (cut 24 ds0) (share 1 0 deepFar) 24 [21] = true := by decide +kernel
theorem s24_22 : slab false (cut 24 ds0) (share 1 0 deepFar) 24 [22] = true := by decide +kernel
theorem s24_23 : slab false (cut 24 ds0) (share 1 0 deepFar) 24 [23] = true := by decide +kernel
theorem s24_24 : slab false (cut 24 ds0) (share 1 0 deepFar) 24 [24] = true := by decide +kernel
theorem s24_25 : slab false (cut 24 ds0) (share 1 0 deepFar) 24 [25] = true := by decide +kernel
theorem s24_26 : slab false (cut 24 ds0) (share 1 0 deepFar) 24 [26] = true := by decide +kernel
theorem s24_27 : slab false (cut 24 ds0) (share 1 0 deepFar) 24 [27] = true := by decide +kernel
theorem s24_28 : slab false (cut 24 ds0) (share 1 0 deepFar) 24 [28] = true := by decide +kernel
theorem s24_29 : slab false (cut 24 ds0) (share 1 0 deepFar) 24 [29] = true := by decide +kernel
theorem s24_30 : slab false (cut 24 ds0) (share 1 0 deepFar) 24 [30] = true := by decide +kernel
theorem s24_31 : slab false (cut 24 ds0) (share 1 0 deepFar) 24 [31] = true := by decide +kernel
theorem sweep24 : ∀ p < 32, Swept false (cut 24 ds0) deepFar 24 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s24_0)) (.one s24_1)) (.one s24_2)) (.one s24_3)) (.one s24_4)) (.one s24_5)) (.one s24_6)) (.one s24_7)) (.one s24_8)) (.one s24_9)) (.one s24_10)) (.one s24_11)) (.one s24_12)) (.one s24_13)) (.one s24_14)) (.one s24_15)) (.one s24_16)) (.one s24_17)) (.one s24_18)) (.one s24_19)) (.one s24_20)) (.one s24_21)) (.one s24_22)) (.one s24_23)) (.one s24_24)) (.one s24_25)) (.one s24_26)) (.one s24_27)) (.one s24_28)) (.one s24_29)) (.one s24_30)) (.one s24_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 24 ds0) deepFar 24 p) p (Nat.zero_le p) hp

theorem sweeps11 : ∀ e, 22 ≤ e → e < 25 → ∀ p < 32, Swept false (cut e ds0) deepFar e p :=
  rows_add (rows_add (rows_add (rows_none 22) sweep22) sweep23) sweep24

end AsIf.Y0
