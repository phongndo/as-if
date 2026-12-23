import AsIf.MathCore.Y0Far

/-! The sweep of `y0f` from 8 on: the inputs `M*2^(e-20)` for `94 ≤ e < 97`. -/

namespace AsIf.Y0
open MathCore BesselJ

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem s94_0 : slab false (cut 94 ds0) (share 1 0 deepFar) 94 [0] = true := by decide +kernel
theorem s94_1 : slab false (cut 94 ds0) (share 1 0 deepFar) 94 [1] = true := by decide +kernel
theorem s94_2 : slab false (cut 94 ds0) (share 1 0 deepFar) 94 [2] = true := by decide +kernel
theorem s94_3 : slab false (cut 94 ds0) (share 1 0 deepFar) 94 [3] = true := by decide +kernel
theorem s94_4 : slab false (cut 94 ds0) (share 1 0 deepFar) 94 [4] = true := by decide +kernel
theorem s94_5 : slab false (cut 94 ds0) (share 1 0 deepFar) 94 [5] = true := by decide +kernel
theorem s94_6 : slab false (cut 94 ds0) (share 1 0 deepFar) 94 [6] = true := by decide +kernel
theorem s94_7 : slab false (cut 94 ds0) (share 1 0 deepFar) 94 [7] = true := by decide +kernel
theorem s94_8 : slab false (cut 94 ds0) (share 1 0 deepFar) 94 [8] = true := by decide +kernel
theorem s94_9 : slab false (cut 94 ds0) (share 1 0 deepFar) 94 [9] = true := by decide +kernel
theorem s94_10 : slab false (cut 94 ds0) (share 1 0 deepFar) 94 [10] = true := by decide +kernel
theorem s94_11 : slab false (cut 94 ds0) (share 1 0 deepFar) 94 [11] = true := by decide +kernel
theorem s94_12 : slab false (cut 94 ds0) (share 1 0 deepFar) 94 [12] = true := by decide +kernel
theorem s94_13 : slab false (cut 94 ds0) (share 1 0 deepFar) 94 [13] = true := by decide +kernel
theorem s94_14 : slab false (cut 94 ds0) (share 1 0 deepFar) 94 [14] = true := by decide +kernel
theorem s94_15 : slab false (cut 94 ds0) (share 1 0 deepFar) 94 [15] = true := by decide +kernel
theorem s94_16 : slab false (cut 94 ds0) (share 1 0 deepFar) 94 [16] = true := by decide +kernel
theorem s94_17 : slab false (cut 94 ds0) (share 1 0 deepFar) 94 [17] = true := by decide +kernel
theorem s94_18 : slab false (cut 94 ds0) (share 1 0 deepFar) 94 [18] = true := by decide +kernel
theorem s94_19 : slab false (cut 94 ds0) (share 1 0 deepFar) 94 [19] = true := by decide +kernel
theorem s94_20 : slab false (cut 94 ds0) (share 1 0 deepFar) 94 [20] = true := by decide +kernel
theorem s94_21 : slab false (cut 94 ds0) (share 1 0 deepFar) 94 [21] = true := by decide +kernel
theorem s94_22 : slab false (cut 94 ds0) (share 1 0 deepFar) 94 [22] = true := by decide +kernel
theorem s94_23 : slab false (cut 94 ds0) (share 1 0 deepFar) 94 [23] = true := by decide +kernel
theorem s94_24 : slab false (cut 94 ds0) (share 1 0 deepFar) 94 [24] = true := by decide +kernel
theorem s94_25 : slab false (cut 94 ds0) (share 1 0 deepFar) 94 [25] = true := by decide +kernel
theorem s94_26 : slab false (cut 94 ds0) (share 1 0 deepFar) 94 [26] = true := by decide +kernel
theorem s94_27 : slab false (cut 94 ds0) (share 1 0 deepFar) 94 [27] = true := by decide +kernel
theorem s94_28 : slab false (cut 94 ds0) (share 1 0 deepFar) 94 [28] = true := by decide +kernel
theorem s94_29 : slab false (cut 94 ds0) (share 1 0 deepFar) 94 [29] = true := by decide +kernel
theorem s94_30 : slab false (cut 94 ds0) (share 1 0 deepFar) 94 [30] = true := by decide +kernel
theorem s94_31 : slab false (cut 94 ds0) (share 1 0 deepFar) 94 [31] = true := by decide +kernel
theorem sweep94 : ∀ p < 32, Swept false (cut 94 ds0) deepFar 94 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s94_0)) (.one s94_1)) (.one s94_2)) (.one s94_3)) (.one s94_4)) (.one s94_5)) (.one s94_6)) (.one s94_7)) (.one s94_8)) (.one s94_9)) (.one s94_10)) (.one s94_11)) (.one s94_12)) (.one s94_13)) (.one s94_14)) (.one s94_15)) (.one s94_16)) (.one s94_17)) (.one s94_18)) (.one s94_19)) (.one s94_20)) (.one s94_21)) (.one s94_22)) (.one s94_23)) (.one s94_24)) (.one s94_25)) (.one s94_26)) (.one s94_27)) (.one s94_28)) (.one s94_29)) (.one s94_30)) (.one s94_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 94 ds0) deepFar 94 p) p (Nat.zero_le p) hp
theorem s95_0 : slab false (cut 95 ds0) (share 1 0 deepFar) 95 [0] = true := by decide +kernel
theorem s95_1 : slab false (cut 95 ds0) (share 1 0 deepFar) 95 [1] = true := by decide +kernel
theorem s95_2 : slab false (cut 95 ds0) (share 1 0 deepFar) 95 [2] = true := by decide +kernel
theorem s95_3 : slab false (cut 95 ds0) (share 1 0 deepFar) 95 [3] = true := by decide +kernel
theorem s95_4 : slab false (cut 95 ds0) (share 1 0 deepFar) 95 [4] = true := by decide +kernel
theorem s95_5 : slab false (cut 95 ds0) (share 1 0 deepFar) 95 [5] = true := by decide +kernel
theorem s95_6 : slab false (cut 95 ds0) (share 1 0 deepFar) 95 [6] = true := by decide +kernel
theorem s95_7 : slab false (cut 95 ds0) (share 1 0 deepFar) 95 [7] = true := by decide +kernel
theorem s95_8 : slab false (cut 95 ds0) (share 1 0 deepFar) 95 [8] = true := by decide +kernel
theorem s95_9 : slab false (cut 95 ds0) (share 1 0 deepFar) 95 [9] = true := by decide +kernel
theorem s95_10 : slab false (cut 95 ds0) (share 1 0 deepFar) 95 [10] = true := by decide +kernel
theorem s95_11 : slab false (cut 95 ds0) (share 1 0 deepFar) 95 [11] = true := by decide +kernel
theorem s95_12 : slab false (cut 95 ds0) (share 1 0 deepFar) 95 [12] = true := by decide +kernel
theorem s95_13 : slab false (cut 95 ds0) (share 1 0 deepFar) 95 [13] = true := by decide +kernel
theorem s95_14 : slab false (cut 95 ds0) (share 1 0 deepFar) 95 [14] = true := by decide +kernel
theorem s95_15 : slab false (cut 95 ds0) (share 1 0 deepFar) 95 [15] = true := by decide +kernel
theorem s95_16 : slab false (cut 95 ds0) (share 1 0 deepFar) 95 [16] = true := by decide +kernel
theorem s95_17 : slab false (cut 95 ds0) (share 1 0 deepFar) 95 [17] = true := by decide +kernel
theorem s95_18 : slab false (cut 95 ds0) (share 1 0 deepFar) 95 [18] = true := by decide +kernel
theorem s95_19 : slab false (cut 95 ds0) (share 1 0 deepFar) 95 [19] = true := by decide +kernel
theorem s95_20 : slab false (cut 95 ds0) (share 1 0 deepFar) 95 [20] = true := by decide +kernel
theorem s95_21 : slab false (cut 95 ds0) (share 1 0 deepFar) 95 [21] = true := by decide +kernel
theorem s95_22 : slab false (cut 95 ds0) (share 1 0 deepFar) 95 [22] = true := by decide +kernel
theorem s95_23 : slab false (cut 95 ds0) (share 1 0 deepFar) 95 [23] = true := by decide +kernel
theorem s95_24 : slab false (cut 95 ds0) (share 1 0 deepFar) 95 [24] = true := by decide +kernel
theorem s95_25 : slab false (cut 95 ds0) (share 1 0 deepFar) 95 [25] = true := by decide +kernel
theorem s95_26 : slab false (cut 95 ds0) (share 1 0 deepFar) 95 [26] = true := by decide +kernel
theorem s95_27 : slab false (cut 95 ds0) (share 1 0 deepFar) 95 [27] = true := by decide +kernel
theorem s95_28 : slab false (cut 95 ds0) (share 1 0 deepFar) 95 [28] = true := by decide +kernel
theorem s95_29 : slab false (cut 95 ds0) (share 1 0 deepFar) 95 [29] = true := by decide +kernel
theorem s95_30 : slab false (cut 95 ds0) (share 1 0 deepFar) 95 [30] = true := by decide +kernel
theorem s95_31 : slab false (cut 95 ds0) (share 1 0 deepFar) 95 [31] = true := by decide +kernel
theorem sweep95 : ∀ p < 32, Swept false (cut 95 ds0) deepFar 95 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s95_0)) (.one s95_1)) (.one s95_2)) (.one s95_3)) (.one s95_4)) (.one s95_5)) (.one s95_6)) (.one s95_7)) (.one s95_8)) (.one s95_9)) (.one s95_10)) (.one s95_11)) (.one s95_12)) (.one s95_13)) (.one s95_14)) (.one s95_15)) (.one s95_16)) (.one s95_17)) (.one s95_18)) (.one s95_19)) (.one s95_20)) (.one s95_21)) (.one s95_22)) (.one s95_23)) (.one s95_24)) (.one s95_25)) (.one s95_26)) (.one s95_27)) (.one s95_28)) (.one s95_29)) (.one s95_30)) (.one s95_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 95 ds0) deepFar 95 p) p (Nat.zero_le p) hp
theorem s96_0 : slab false (cut 96 ds0) (share 1 0 deepFar) 96 [0] = true := by decide +kernel
theorem s96_1 : slab false (cut 96 ds0) (share 1 0 deepFar) 96 [1] = true := by decide +kernel
theorem s96_2 : slab false (cut 96 ds0) (share 1 0 deepFar) 96 [2] = true := by decide +kernel
theorem s96_3 : slab false (cut 96 ds0) (share 1 0 deepFar) 96 [3] = true := by decide +kernel
theorem s96_4 : slab false (cut 96 ds0) (share 1 0 deepFar) 96 [4] = true := by decide +kernel
theorem s96_5 : slab false (cut 96 ds0) (share 1 0 deepFar) 96 [5] = true := by decide +kernel
theorem s96_6 : slab false (cut 96 ds0) (share 1 0 deepFar) 96 [6] = true := by decide +kernel
theorem s96_7 : slab false (cut 96 ds0) (share 1 0 deepFar) 96 [7] = true := by decide +kernel
theorem s96_8 : slab false (cut 96 ds0) (share 1 0 deepFar) 96 [8] = true := by decide +kernel
theorem s96_9 : slab false (cut 96 ds0) (share 1 0 deepFar) 96 [9] = true := by decide +kernel
theorem s96_10 : slab false (cut 96 ds0) (share 1 0 deepFar) 96 [10] = true := by decide +kernel
theorem s96_11 : slab false (cut 96 ds0) (share 1 0 deepFar) 96 [11] = true := by decide +kernel
theorem s96_12 : slab false (cut 96 ds0) (share 1 0 deepFar) 96 [12] = true := by decide +kernel
theorem s96_13 : slab false (cut 96 ds0) (share 1 0 deepFar) 96 [13] = true := by decide +kernel
theorem s96_14 : slab false (cut 96 ds0) (share 1 0 deepFar) 96 [14] = true := by decide +kernel
theorem s96_15 : slab false (cut 96 ds0) (share 1 0 deepFar) 96 [15] = true := by decide +kernel
theorem s96_16 : slab false (cut 96 ds0) (share 1 0 deepFar) 96 [16] = true := by decide +kernel
theorem s96_17 : slab false (cut 96 ds0) (share 1 0 deepFar) 96 [17] = true := by decide +kernel
theorem s96_18 : slab false (cut 96 ds0) (share 1 0 deepFar) 96 [18] = true := by decide +kernel
theorem s96_19 : slab false (cut 96 ds0) (share 1 0 deepFar) 96 [19] = true := by decide +kernel
theorem s96_20 : slab false (cut 96 ds0) (share 1 0 deepFar) 96 [20] = true := by decide +kernel
theorem s96_21 : slab false (cut 96 ds0) (share 1 0 deepFar) 96 [21] = true := by decide +kernel
theorem s96_22 : slab false (cut 96 ds0) (share 1 0 deepFar) 96 [22] = true := by decide +kernel
theorem s96_23 : slab false (cut 96 ds0) (share 1 0 deepFar) 96 [23] = true := by decide +kernel
theorem s96_24 : slab false (cut 96 ds0) (share 1 0 deepFar) 96 [24] = true := by decide +kernel
theorem s96_25 : slab false (cut 96 ds0) (share 1 0 deepFar) 96 [25] = true := by decide +kernel
theorem s96_26 : slab false (cut 96 ds0) (share 1 0 deepFar) 96 [26] = true := by decide +kernel
theorem s96_27 : slab false (cut 96 ds0) (share 1 0 deepFar) 96 [27] = true := by decide +kernel
theorem s96_28 : slab false (cut 96 ds0) (share 1 0 deepFar) 96 [28] = true := by decide +kernel
theorem s96_29 : slab false (cut 96 ds0) (share 1 0 deepFar) 96 [29] = true := by decide +kernel
theorem s96_30 : slab false (cut 96 ds0) (share 1 0 deepFar) 96 [30] = true := by decide +kernel
theorem s96_31 : slab false (cut 96 ds0) (share 1 0 deepFar) 96 [31] = true := by decide +kernel
theorem sweep96 : ∀ p < 32, Swept false (cut 96 ds0) deepFar 96 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s96_0)) (.one s96_1)) (.one s96_2)) (.one s96_3)) (.one s96_4)) (.one s96_5)) (.one s96_6)) (.one s96_7)) (.one s96_8)) (.one s96_9)) (.one s96_10)) (.one s96_11)) (.one s96_12)) (.one s96_13)) (.one s96_14)) (.one s96_15)) (.one s96_16)) (.one s96_17)) (.one s96_18)) (.one s96_19)) (.one s96_20)) (.one s96_21)) (.one s96_22)) (.one s96_23)) (.one s96_24)) (.one s96_25)) (.one s96_26)) (.one s96_27)) (.one s96_28)) (.one s96_29)) (.one s96_30)) (.one s96_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 96 ds0) deepFar 96 p) p (Nat.zero_le p) hp

theorem sweeps35 : ∀ e, 94 ≤ e → e < 97 → ∀ p < 32, Swept false (cut e ds0) deepFar e p :=
  rows_add (rows_add (rows_add (rows_none 94) sweep94) sweep95) sweep96

end AsIf.Y0
