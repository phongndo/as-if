import AsIf.MathCore.Y0Far

/-! The sweep of `y0f` from 8 on: the inputs `M*2^(e-20)` for `100 ≤ e < 103`. -/

namespace AsIf.Y0
open MathCore BesselJ

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem s100_0 : slab false (cut 100 ds0) (share 1 0 deepFar) 100 [0] = true := by decide +kernel
theorem s100_1 : slab false (cut 100 ds0) (share 1 0 deepFar) 100 [1] = true := by decide +kernel
theorem s100_2 : slab false (cut 100 ds0) (share 1 0 deepFar) 100 [2] = true := by decide +kernel
theorem s100_3 : slab false (cut 100 ds0) (share 1 0 deepFar) 100 [3] = true := by decide +kernel
theorem s100_4 : slab false (cut 100 ds0) (share 1 0 deepFar) 100 [4] = true := by decide +kernel
theorem s100_5 : slab false (cut 100 ds0) (share 1 0 deepFar) 100 [5] = true := by decide +kernel
theorem s100_6 : slab false (cut 100 ds0) (share 1 0 deepFar) 100 [6] = true := by decide +kernel
theorem s100_7 : slab false (cut 100 ds0) (share 1 0 deepFar) 100 [7] = true := by decide +kernel
theorem s100_8 : slab false (cut 100 ds0) (share 1 0 deepFar) 100 [8] = true := by decide +kernel
theorem s100_9 : slab false (cut 100 ds0) (share 1 0 deepFar) 100 [9] = true := by decide +kernel
theorem s100_10 : slab false (cut 100 ds0) (share 1 0 deepFar) 100 [10] = true := by decide +kernel
theorem s100_11 : slab false (cut 100 ds0) (share 1 0 deepFar) 100 [11] = true := by decide +kernel
theorem s100_12 : slab false (cut 100 ds0) (share 1 0 deepFar) 100 [12] = true := by decide +kernel
theorem s100_13 : slab false (cut 100 ds0) (share 1 0 deepFar) 100 [13] = true := by decide +kernel
theorem s100_14 : slab false (cut 100 ds0) (share 1 0 deepFar) 100 [14] = true := by decide +kernel
theorem s100_15 : slab false (cut 100 ds0) (share 1 0 deepFar) 100 [15] = true := by decide +kernel
theorem s100_16 : slab false (cut 100 ds0) (share 1 0 deepFar) 100 [16] = true := by decide +kernel
theorem s100_17 : slab false (cut 100 ds0) (share 1 0 deepFar) 100 [17] = true := by decide +kernel
theorem s100_18 : slab false (cut 100 ds0) (share 1 0 deepFar) 100 [18] = true := by decide +kernel
theorem s100_19 : slab false (cut 100 ds0) (share 1 0 deepFar) 100 [19] = true := by decide +kernel
theorem s100_20 : slab false (cut 100 ds0) (share 1 0 deepFar) 100 [20] = true := by decide +kernel
theorem s100_21 : slab false (cut 100 ds0) (share 1 0 deepFar) 100 [21] = true := by decide +kernel
theorem s100_22 : slab false (cut 100 ds0) (share 1 0 deepFar) 100 [22] = true := by decide +kernel
theorem s100_23 : slab false (cut 100 ds0) (share 1 0 deepFar) 100 [23] = true := by decide +kernel
theorem s100_24 : slab false (cut 100 ds0) (share 1 0 deepFar) 100 [24] = true := by decide +kernel
theorem s100_25 : slab false (cut 100 ds0) (share 1 0 deepFar) 100 [25] = true := by decide +kernel
theorem s100_26 : slab false (cut 100 ds0) (share 1 0 deepFar) 100 [26] = true := by decide +kernel
theorem s100_27 : slab false (cut 100 ds0) (share 1 0 deepFar) 100 [27] = true := by decide +kernel
theorem s100_28 : slab false (cut 100 ds0) (share 1 0 deepFar) 100 [28] = true := by decide +kernel
theorem s100_29 : slab false (cut 100 ds0) (share 1 0 deepFar) 100 [29] = true := by decide +kernel
theorem s100_30 : slab false (cut 100 ds0) (share 1 0 deepFar) 100 [30] = true := by decide +kernel
theorem s100_31 : slab false (cut 100 ds0) (share 1 0 deepFar) 100 [31] = true := by decide +kernel
theorem sweep100 : ∀ p < 32, Swept false (cut 100 ds0) deepFar 100 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s100_0)) (.one s100_1)) (.one s100_2)) (.one s100_3)) (.one s100_4)) (.one s100_5)) (.one s100_6)) (.one s100_7)) (.one s100_8)) (.one s100_9)) (.one s100_10)) (.one s100_11)) (.one s100_12)) (.one s100_13)) (.one s100_14)) (.one s100_15)) (.one s100_16)) (.one s100_17)) (.one s100_18)) (.one s100_19)) (.one s100_20)) (.one s100_21)) (.one s100_22)) (.one s100_23)) (.one s100_24)) (.one s100_25)) (.one s100_26)) (.one s100_27)) (.one s100_28)) (.one s100_29)) (.one s100_30)) (.one s100_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 100 ds0) deepFar 100 p) p (Nat.zero_le p) hp
theorem s101_0 : slab false (cut 101 ds0) (share 1 0 deepFar) 101 [0] = true := by decide +kernel
theorem s101_1 : slab false (cut 101 ds0) (share 1 0 deepFar) 101 [1] = true := by decide +kernel
theorem s101_2 : slab false (cut 101 ds0) (share 1 0 deepFar) 101 [2] = true := by decide +kernel
theorem s101_3 : slab false (cut 101 ds0) (share 1 0 deepFar) 101 [3] = true := by decide +kernel
theorem s101_4 : slab false (cut 101 ds0) (share 1 0 deepFar) 101 [4] = true := by decide +kernel
theorem s101_5 : slab false (cut 101 ds0) (share 1 0 deepFar) 101 [5] = true := by decide +kernel
theorem s101_6 : slab false (cut 101 ds0) (share 1 0 deepFar) 101 [6] = true := by decide +kernel
theorem s101_7 : slab false (cut 101 ds0) (share 1 0 deepFar) 101 [7] = true := by decide +kernel
theorem s101_8 : slab false (cut 101 ds0) (share 1 0 deepFar) 101 [8] = true := by decide +kernel
theorem s101_9 : slab false (cut 101 ds0) (share 1 0 deepFar) 101 [9] = true := by decide +kernel
theorem s101_10 : slab false (cut 101 ds0) (share 1 0 deepFar) 101 [10] = true := by decide +kernel
theorem s101_11 : slab false (cut 101 ds0) (share 1 0 deepFar) 101 [11] = true := by decide +kernel
theorem s101_12 : slab false (cut 101 ds0) (share 1 0 deepFar) 101 [12] = true := by decide +kernel
theorem s101_13 : slab false (cut 101 ds0) (share 1 0 deepFar) 101 [13] = true := by decide +kernel
theorem s101_14 : slab false (cut 101 ds0) (share 1 0 deepFar) 101 [14] = true := by decide +kernel
theorem s101_15 : slab false (cut 101 ds0) (share 1 0 deepFar) 101 [15] = true := by decide +kernel
theorem s101_16 : slab false (cut 101 ds0) (share 1 0 deepFar) 101 [16] = true := by decide +kernel
theorem s101_17 : slab false (cut 101 ds0) (share 1 0 deepFar) 101 [17] = true := by decide +kernel
theorem s101_18 : slab false (cut 101 ds0) (share 1 0 deepFar) 101 [18] = true := by decide +kernel
theorem s101_19 : slab false (cut 101 ds0) (share 1 0 deepFar) 101 [19] = true := by decide +kernel
theorem s101_20 : slab false (cut 101 ds0) (share 1 0 deepFar) 101 [20] = true := by decide +kernel
theorem s101_21 : slab false (cut 101 ds0) (share 1 0 deepFar) 101 [21] = true := by decide +kernel
theorem s101_22 : slab false (cut 101 ds0) (share 1 0 deepFar) 101 [22] = true := by decide +kernel
theorem s101_23 : slab false (cut 101 ds0) (share 1 0 deepFar) 101 [23] = true := by decide +kernel
theorem s101_24 : slab false (cut 101 ds0) (share 1 0 deepFar) 101 [24] = true := by decide +kernel
theorem s101_25 : slab false (cut 101 ds0) (share 1 0 deepFar) 101 [25] = true := by decide +kernel
theorem s101_26 : slab false (cut 101 ds0) (share 1 0 deepFar) 101 [26] = true := by decide +kernel
theorem s101_27 : slab false (cut 101 ds0) (share 1 0 deepFar) 101 [27] = true := by decide +kernel
theorem s101_28 : slab false (cut 101 ds0) (share 1 0 deepFar) 101 [28] = true := by decide +kernel
theorem s101_29 : slab false (cut 101 ds0) (share 1 0 deepFar) 101 [29] = true := by decide +kernel
theorem s101_30 : slab false (cut 101 ds0) (share 1 0 deepFar) 101 [30] = true := by decide +kernel
theorem s101_31 : slab false (cut 101 ds0) (share 1 0 deepFar) 101 [31] = true := by decide +kernel
theorem sweep101 : ∀ p < 32, Swept false (cut 101 ds0) deepFar 101 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s101_0)) (.one s101_1)) (.one s101_2)) (.one s101_3)) (.one s101_4)) (.one s101_5)) (.one s101_6)) (.one s101_7)) (.one s101_8)) (.one s101_9)) (.one s101_10)) (.one s101_11)) (.one s101_12)) (.one s101_13)) (.one s101_14)) (.one s101_15)) (.one s101_16)) (.one s101_17)) (.one s101_18)) (.one s101_19)) (.one s101_20)) (.one s101_21)) (.one s101_22)) (.one s101_23)) (.one s101_24)) (.one s101_25)) (.one s101_26)) (.one s101_27)) (.one s101_28)) (.one s101_29)) (.one s101_30)) (.one s101_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 101 ds0) deepFar 101 p) p (Nat.zero_le p) hp
theorem s102_0 : slab false (cut 102 ds0) (share 1 0 deepFar) 102 [0] = true := by decide +kernel
theorem s102_1 : slab false (cut 102 ds0) (share 1 0 deepFar) 102 [1] = true := by decide +kernel
theorem s102_2 : slab false (cut 102 ds0) (share 1 0 deepFar) 102 [2] = true := by decide +kernel
theorem s102_3 : slab false (cut 102 ds0) (share 1 0 deepFar) 102 [3] = true := by decide +kernel
theorem s102_4 : slab false (cut 102 ds0) (share 1 0 deepFar) 102 [4] = true := by decide +kernel
theorem s102_5 : slab false (cut 102 ds0) (share 1 0 deepFar) 102 [5] = true := by decide +kernel
theorem s102_6 : slab false (cut 102 ds0) (share 1 0 deepFar) 102 [6] = true := by decide +kernel
theorem s102_7 : slab false (cut 102 ds0) (share 1 0 deepFar) 102 [7] = true := by decide +kernel
theorem s102_8 : slab false (cut 102 ds0) (share 1 0 deepFar) 102 [8] = true := by decide +kernel
theorem s102_9 : slab false (cut 102 ds0) (share 1 0 deepFar) 102 [9] = true := by decide +kernel
theorem s102_10 : slab false (cut 102 ds0) (share 1 0 deepFar) 102 [10] = true := by decide +kernel
theorem s102_11 : slab false (cut 102 ds0) (share 1 0 deepFar) 102 [11] = true := by decide +kernel
theorem s102_12 : slab false (cut 102 ds0) (share 1 0 deepFar) 102 [12] = true := by decide +kernel
theorem s102_13 : slab false (cut 102 ds0) (share 1 0 deepFar) 102 [13] = true := by decide +kernel
theorem s102_14 : slab false (cut 102 ds0) (share 1 0 deepFar) 102 [14] = true := by decide +kernel
theorem s102_15 : slab false (cut 102 ds0) (share 1 0 deepFar) 102 [15] = true := by decide +kernel
theorem s102_16 : slab false (cut 102 ds0) (share 1 0 deepFar) 102 [16] = true := by decide +kernel
theorem s102_17 : slab false (cut 102 ds0) (share 1 0 deepFar) 102 [17] = true := by decide +kernel
theorem s102_18 : slab false (cut 102 ds0) (share 1 0 deepFar) 102 [18] = true := by decide +kernel
theorem s102_19 : slab false (cut 102 ds0) (share 1 0 deepFar) 102 [19] = true := by decide +kernel
theorem s102_20 : slab false (cut 102 ds0) (share 1 0 deepFar) 102 [20] = true := by decide +kernel
theorem s102_21 : slab false (cut 102 ds0) (share 1 0 deepFar) 102 [21] = true := by decide +kernel
theorem s102_22 : slab false (cut 102 ds0) (share 1 0 deepFar) 102 [22] = true := by decide +kernel
theorem s102_23 : slab false (cut 102 ds0) (share 1 0 deepFar) 102 [23] = true := by decide +kernel
theorem s102_24 : slab false (cut 102 ds0) (share 1 0 deepFar) 102 [24] = true := by decide +kernel
theorem s102_25 : slab false (cut 102 ds0) (share 1 0 deepFar) 102 [25] = true := by decide +kernel
theorem s102_26 : slab false (cut 102 ds0) (share 1 0 deepFar) 102 [26] = true := by decide +kernel
theorem s102_27 : slab false (cut 102 ds0) (share 1 0 deepFar) 102 [27] = true := by decide +kernel
theorem s102_28 : slab false (cut 102 ds0) (share 1 0 deepFar) 102 [28] = true := by decide +kernel
theorem s102_29 : slab false (cut 102 ds0) (share 1 0 deepFar) 102 [29] = true := by decide +kernel
theorem s102_30 : slab false (cut 102 ds0) (share 1 0 deepFar) 102 [30] = true := by decide +kernel
theorem s102_31 : slab false (cut 102 ds0) (share 1 0 deepFar) 102 [31] = true := by decide +kernel
theorem sweep102 : ∀ p < 32, Swept false (cut 102 ds0) deepFar 102 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s102_0)) (.one s102_1)) (.one s102_2)) (.one s102_3)) (.one s102_4)) (.one s102_5)) (.one s102_6)) (.one s102_7)) (.one s102_8)) (.one s102_9)) (.one s102_10)) (.one s102_11)) (.one s102_12)) (.one s102_13)) (.one s102_14)) (.one s102_15)) (.one s102_16)) (.one s102_17)) (.one s102_18)) (.one s102_19)) (.one s102_20)) (.one s102_21)) (.one s102_22)) (.one s102_23)) (.one s102_24)) (.one s102_25)) (.one s102_26)) (.one s102_27)) (.one s102_28)) (.one s102_29)) (.one s102_30)) (.one s102_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 102 ds0) deepFar 102 p) p (Nat.zero_le p) hp

theorem sweeps37 : ∀ e, 100 ≤ e → e < 103 → ∀ p < 32, Swept false (cut e ds0) deepFar e p :=
  rows_add (rows_add (rows_add (rows_none 100) sweep100) sweep101) sweep102

end AsIf.Y0
