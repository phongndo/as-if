import AsIf.MathCore.Y0Far

/-! The sweep of `y0f` from 8 on: the inputs `M*2^(e-20)` for `67 ≤ e < 70`. -/

namespace AsIf.Y0
open MathCore BesselJ

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem s67_0 : slab false (cut 67 ds0) (share 1 0 deepFar) 67 [0] = true := by decide +kernel
theorem s67_1 : slab false (cut 67 ds0) (share 1 0 deepFar) 67 [1] = true := by decide +kernel
theorem s67_2 : slab false (cut 67 ds0) (share 1 0 deepFar) 67 [2] = true := by decide +kernel
theorem s67_3 : slab false (cut 67 ds0) (share 1 0 deepFar) 67 [3] = true := by decide +kernel
theorem s67_4 : slab false (cut 67 ds0) (share 1 0 deepFar) 67 [4] = true := by decide +kernel
theorem s67_5 : slab false (cut 67 ds0) (share 1 0 deepFar) 67 [5] = true := by decide +kernel
theorem s67_6 : slab false (cut 67 ds0) (share 1 0 deepFar) 67 [6] = true := by decide +kernel
theorem s67_7 : slab false (cut 67 ds0) (share 1 0 deepFar) 67 [7] = true := by decide +kernel
theorem s67_8 : slab false (cut 67 ds0) (share 1 0 deepFar) 67 [8] = true := by decide +kernel
theorem s67_9 : slab false (cut 67 ds0) (share 1 0 deepFar) 67 [9] = true := by decide +kernel
theorem s67_10 : slab false (cut 67 ds0) (share 1 0 deepFar) 67 [10] = true := by decide +kernel
theorem s67_11 : slab false (cut 67 ds0) (share 1 0 deepFar) 67 [11] = true := by decide +kernel
theorem s67_12 : slab false (cut 67 ds0) (share 1 0 deepFar) 67 [12] = true := by decide +kernel
theorem s67_13 : slab false (cut 67 ds0) (share 1 0 deepFar) 67 [13] = true := by decide +kernel
theorem s67_14 : slab false (cut 67 ds0) (share 1 0 deepFar) 67 [14] = true := by decide +kernel
theorem s67_15 : slab false (cut 67 ds0) (share 1 0 deepFar) 67 [15] = true := by decide +kernel
theorem s67_16 : slab false (cut 67 ds0) (share 1 0 deepFar) 67 [16] = true := by decide +kernel
theorem s67_17 : slab false (cut 67 ds0) (share 1 0 deepFar) 67 [17] = true := by decide +kernel
theorem s67_18 : slab false (cut 67 ds0) (share 1 0 deepFar) 67 [18] = true := by decide +kernel
theorem s67_19 : slab false (cut 67 ds0) (share 1 0 deepFar) 67 [19] = true := by decide +kernel
theorem s67_20 : slab false (cut 67 ds0) (share 1 0 deepFar) 67 [20] = true := by decide +kernel
theorem s67_21 : slab false (cut 67 ds0) (share 1 0 deepFar) 67 [21] = true := by decide +kernel
theorem s67_22 : slab false (cut 67 ds0) (share 1 0 deepFar) 67 [22] = true := by decide +kernel
theorem s67_23 : slab false (cut 67 ds0) (share 1 0 deepFar) 67 [23] = true := by decide +kernel
theorem s67_24 : slab false (cut 67 ds0) (share 1 0 deepFar) 67 [24] = true := by decide +kernel
theorem s67_25 : slab false (cut 67 ds0) (share 1 0 deepFar) 67 [25] = true := by decide +kernel
theorem s67_26 : slab false (cut 67 ds0) (share 1 0 deepFar) 67 [26] = true := by decide +kernel
theorem s67_27 : slab false (cut 67 ds0) (share 1 0 deepFar) 67 [27] = true := by decide +kernel
theorem s67_28 : slab false (cut 67 ds0) (share 1 0 deepFar) 67 [28] = true := by decide +kernel
theorem s67_29 : slab false (cut 67 ds0) (share 1 0 deepFar) 67 [29] = true := by decide +kernel
theorem s67_30 : slab false (cut 67 ds0) (share 1 0 deepFar) 67 [30] = true := by decide +kernel
theorem s67_31 : slab false (cut 67 ds0) (share 1 0 deepFar) 67 [31] = true := by decide +kernel
theorem sweep67 : ∀ p < 32, Swept false (cut 67 ds0) deepFar 67 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s67_0)) (.one s67_1)) (.one s67_2)) (.one s67_3)) (.one s67_4)) (.one s67_5)) (.one s67_6)) (.one s67_7)) (.one s67_8)) (.one s67_9)) (.one s67_10)) (.one s67_11)) (.one s67_12)) (.one s67_13)) (.one s67_14)) (.one s67_15)) (.one s67_16)) (.one s67_17)) (.one s67_18)) (.one s67_19)) (.one s67_20)) (.one s67_21)) (.one s67_22)) (.one s67_23)) (.one s67_24)) (.one s67_25)) (.one s67_26)) (.one s67_27)) (.one s67_28)) (.one s67_29)) (.one s67_30)) (.one s67_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 67 ds0) deepFar 67 p) p (Nat.zero_le p) hp
theorem s68_0 : slab false (cut 68 ds0) (share 1 0 deepFar) 68 [0] = true := by decide +kernel
theorem s68_1 : slab false (cut 68 ds0) (share 1 0 deepFar) 68 [1] = true := by decide +kernel
theorem s68_2 : slab false (cut 68 ds0) (share 1 0 deepFar) 68 [2] = true := by decide +kernel
theorem s68_3 : slab false (cut 68 ds0) (share 1 0 deepFar) 68 [3] = true := by decide +kernel
theorem s68_4 : slab false (cut 68 ds0) (share 1 0 deepFar) 68 [4] = true := by decide +kernel
theorem s68_5 : slab false (cut 68 ds0) (share 1 0 deepFar) 68 [5] = true := by decide +kernel
theorem s68_6 : slab false (cut 68 ds0) (share 1 0 deepFar) 68 [6] = true := by decide +kernel
theorem s68_7 : slab false (cut 68 ds0) (share 1 0 deepFar) 68 [7] = true := by decide +kernel
theorem s68_8 : slab false (cut 68 ds0) (share 1 0 deepFar) 68 [8] = true := by decide +kernel
theorem s68_9 : slab false (cut 68 ds0) (share 1 0 deepFar) 68 [9] = true := by decide +kernel
theorem s68_10 : slab false (cut 68 ds0) (share 1 0 deepFar) 68 [10] = true := by decide +kernel
theorem s68_11 : slab false (cut 68 ds0) (share 1 0 deepFar) 68 [11] = true := by decide +kernel
theorem s68_12 : slab false (cut 68 ds0) (share 1 0 deepFar) 68 [12] = true := by decide +kernel
theorem s68_13 : slab false (cut 68 ds0) (share 1 0 deepFar) 68 [13] = true := by decide +kernel
theorem s68_14 : slab false (cut 68 ds0) (share 1 0 deepFar) 68 [14] = true := by decide +kernel
theorem s68_15 : slab false (cut 68 ds0) (share 1 0 deepFar) 68 [15] = true := by decide +kernel
theorem s68_16 : slab false (cut 68 ds0) (share 1 0 deepFar) 68 [16] = true := by decide +kernel
theorem s68_17 : slab false (cut 68 ds0) (share 1 0 deepFar) 68 [17] = true := by decide +kernel
theorem s68_18 : slab false (cut 68 ds0) (share 1 0 deepFar) 68 [18] = true := by decide +kernel
theorem s68_19 : slab false (cut 68 ds0) (share 1 0 deepFar) 68 [19] = true := by decide +kernel
theorem s68_20 : slab false (cut 68 ds0) (share 1 0 deepFar) 68 [20] = true := by decide +kernel
theorem s68_21 : slab false (cut 68 ds0) (share 1 0 deepFar) 68 [21] = true := by decide +kernel
theorem s68_22 : slab false (cut 68 ds0) (share 1 0 deepFar) 68 [22] = true := by decide +kernel
theorem s68_23 : slab false (cut 68 ds0) (share 1 0 deepFar) 68 [23] = true := by decide +kernel
theorem s68_24 : slab false (cut 68 ds0) (share 1 0 deepFar) 68 [24] = true := by decide +kernel
theorem s68_25 : slab false (cut 68 ds0) (share 1 0 deepFar) 68 [25] = true := by decide +kernel
theorem s68_26 : slab false (cut 68 ds0) (share 1 0 deepFar) 68 [26] = true := by decide +kernel
theorem s68_27 : slab false (cut 68 ds0) (share 1 0 deepFar) 68 [27] = true := by decide +kernel
theorem s68_28 : slab false (cut 68 ds0) (share 1 0 deepFar) 68 [28] = true := by decide +kernel
theorem s68_29 : slab false (cut 68 ds0) (share 1 0 deepFar) 68 [29] = true := by decide +kernel
theorem s68_30 : slab false (cut 68 ds0) (share 1 0 deepFar) 68 [30] = true := by decide +kernel
theorem s68_31 : slab false (cut 68 ds0) (share 1 0 deepFar) 68 [31] = true := by decide +kernel
theorem sweep68 : ∀ p < 32, Swept false (cut 68 ds0) deepFar 68 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s68_0)) (.one s68_1)) (.one s68_2)) (.one s68_3)) (.one s68_4)) (.one s68_5)) (.one s68_6)) (.one s68_7)) (.one s68_8)) (.one s68_9)) (.one s68_10)) (.one s68_11)) (.one s68_12)) (.one s68_13)) (.one s68_14)) (.one s68_15)) (.one s68_16)) (.one s68_17)) (.one s68_18)) (.one s68_19)) (.one s68_20)) (.one s68_21)) (.one s68_22)) (.one s68_23)) (.one s68_24)) (.one s68_25)) (.one s68_26)) (.one s68_27)) (.one s68_28)) (.one s68_29)) (.one s68_30)) (.one s68_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 68 ds0) deepFar 68 p) p (Nat.zero_le p) hp
theorem s69_0 : slab false (cut 69 ds0) (share 1 0 deepFar) 69 [0] = true := by decide +kernel
theorem s69_1 : slab false (cut 69 ds0) (share 1 0 deepFar) 69 [1] = true := by decide +kernel
theorem s69_2 : slab false (cut 69 ds0) (share 1 0 deepFar) 69 [2] = true := by decide +kernel
theorem s69_3 : slab false (cut 69 ds0) (share 1 0 deepFar) 69 [3] = true := by decide +kernel
theorem s69_4 : slab false (cut 69 ds0) (share 1 0 deepFar) 69 [4] = true := by decide +kernel
theorem s69_5 : slab false (cut 69 ds0) (share 1 0 deepFar) 69 [5] = true := by decide +kernel
theorem s69_6 : slab false (cut 69 ds0) (share 1 0 deepFar) 69 [6] = true := by decide +kernel
theorem s69_7 : slab false (cut 69 ds0) (share 1 0 deepFar) 69 [7] = true := by decide +kernel
theorem s69_8 : slab false (cut 69 ds0) (share 1 0 deepFar) 69 [8] = true := by decide +kernel
theorem s69_9 : slab false (cut 69 ds0) (share 1 0 deepFar) 69 [9] = true := by decide +kernel
theorem s69_10 : slab false (cut 69 ds0) (share 1 0 deepFar) 69 [10] = true := by decide +kernel
theorem s69_11 : slab false (cut 69 ds0) (share 1 0 deepFar) 69 [11] = true := by decide +kernel
theorem s69_12 : slab false (cut 69 ds0) (share 1 0 deepFar) 69 [12] = true := by decide +kernel
theorem s69_13 : slab false (cut 69 ds0) (share 1 0 deepFar) 69 [13] = true := by decide +kernel
theorem s69_14 : slab false (cut 69 ds0) (share 1 0 deepFar) 69 [14] = true := by decide +kernel
theorem s69_15 : slab false (cut 69 ds0) (share 1 0 deepFar) 69 [15] = true := by decide +kernel
theorem s69_16 : slab false (cut 69 ds0) (share 1 0 deepFar) 69 [16] = true := by decide +kernel
theorem s69_17 : slab false (cut 69 ds0) (share 1 0 deepFar) 69 [17] = true := by decide +kernel
theorem s69_18 : slab false (cut 69 ds0) (share 1 0 deepFar) 69 [18] = true := by decide +kernel
theorem s69_19 : slab false (cut 69 ds0) (share 1 0 deepFar) 69 [19] = true := by decide +kernel
theorem s69_20 : slab false (cut 69 ds0) (share 1 0 deepFar) 69 [20] = true := by decide +kernel
theorem s69_21 : slab false (cut 69 ds0) (share 1 0 deepFar) 69 [21] = true := by decide +kernel
theorem s69_22 : slab false (cut 69 ds0) (share 1 0 deepFar) 69 [22] = true := by decide +kernel
theorem s69_23 : slab false (cut 69 ds0) (share 1 0 deepFar) 69 [23] = true := by decide +kernel
theorem s69_24 : slab false (cut 69 ds0) (share 1 0 deepFar) 69 [24] = true := by decide +kernel
theorem s69_25 : slab false (cut 69 ds0) (share 1 0 deepFar) 69 [25] = true := by decide +kernel
theorem s69_26 : slab false (cut 69 ds0) (share 1 0 deepFar) 69 [26] = true := by decide +kernel
theorem s69_27 : slab false (cut 69 ds0) (share 1 0 deepFar) 69 [27] = true := by decide +kernel
theorem s69_28 : slab false (cut 69 ds0) (share 1 0 deepFar) 69 [28] = true := by decide +kernel
theorem s69_29 : slab false (cut 69 ds0) (share 1 0 deepFar) 69 [29] = true := by decide +kernel
theorem s69_30 : slab false (cut 69 ds0) (share 1 0 deepFar) 69 [30] = true := by decide +kernel
theorem s69_31 : slab false (cut 69 ds0) (share 1 0 deepFar) 69 [31] = true := by decide +kernel
theorem sweep69 : ∀ p < 32, Swept false (cut 69 ds0) deepFar 69 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s69_0)) (.one s69_1)) (.one s69_2)) (.one s69_3)) (.one s69_4)) (.one s69_5)) (.one s69_6)) (.one s69_7)) (.one s69_8)) (.one s69_9)) (.one s69_10)) (.one s69_11)) (.one s69_12)) (.one s69_13)) (.one s69_14)) (.one s69_15)) (.one s69_16)) (.one s69_17)) (.one s69_18)) (.one s69_19)) (.one s69_20)) (.one s69_21)) (.one s69_22)) (.one s69_23)) (.one s69_24)) (.one s69_25)) (.one s69_26)) (.one s69_27)) (.one s69_28)) (.one s69_29)) (.one s69_30)) (.one s69_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 69 ds0) deepFar 69 p) p (Nat.zero_le p) hp

theorem sweeps26 : ∀ e, 67 ≤ e → e < 70 → ∀ p < 32, Swept false (cut e ds0) deepFar e p :=
  rows_add (rows_add (rows_add (rows_none 67) sweep67) sweep68) sweep69

end AsIf.Y0
