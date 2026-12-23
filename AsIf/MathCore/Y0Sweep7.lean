import AsIf.MathCore.Y0Far

/-! The sweep of `y0f` from 8 on: the inputs `M*2^(e-20)` for `10 ≤ e < 13`. -/

namespace AsIf.Y0
open MathCore BesselJ

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem s10_0 : slab false (cut 10 ds0) (share 1 0 deepFar) 10 [0] = true := by decide +kernel
theorem s10_1 : slab false (cut 10 ds0) (share 1 0 deepFar) 10 [1] = true := by decide +kernel
theorem s10_2 : slab false (cut 10 ds0) (share 1 0 deepFar) 10 [2] = true := by decide +kernel
theorem s10_3 : slab false (cut 10 ds0) (share 1 0 deepFar) 10 [3] = true := by decide +kernel
theorem s10_4 : slab false (cut 10 ds0) (share 1 0 deepFar) 10 [4] = true := by decide +kernel
theorem s10_5 : slab false (cut 10 ds0) (share 1 0 deepFar) 10 [5] = true := by decide +kernel
theorem s10_6 : slab false (cut 10 ds0) (share 1 0 deepFar) 10 [6] = true := by decide +kernel
theorem s10_7 : slab false (cut 10 ds0) (share 1 0 deepFar) 10 [7] = true := by decide +kernel
theorem s10_8 : slab false (cut 10 ds0) (share 1 0 deepFar) 10 [8] = true := by decide +kernel
theorem s10_9 : slab false (cut 10 ds0) (share 1 0 deepFar) 10 [9] = true := by decide +kernel
theorem s10_10 : slab false (cut 10 ds0) (share 1 0 deepFar) 10 [10] = true := by decide +kernel
theorem s10_11 : slab false (cut 10 ds0) (share 1 0 deepFar) 10 [11] = true := by decide +kernel
theorem s10_12 : slab false (cut 10 ds0) (share 1 0 deepFar) 10 [12] = true := by decide +kernel
theorem s10_13 : slab false (cut 10 ds0) (share 1 0 deepFar) 10 [13] = true := by decide +kernel
theorem s10_14 : slab false (cut 10 ds0) (share 1 0 deepFar) 10 [14] = true := by decide +kernel
theorem s10_15 : slab false (cut 10 ds0) (share 1 0 deepFar) 10 [15] = true := by decide +kernel
theorem s10_16 : slab false (cut 10 ds0) (share 1 0 deepFar) 10 [16] = true := by decide +kernel
theorem s10_17 : slab false (cut 10 ds0) (share 1 0 deepFar) 10 [17] = true := by decide +kernel
theorem s10_18 : slab false (cut 10 ds0) (share 1 0 deepFar) 10 [18] = true := by decide +kernel
theorem s10_19 : slab false (cut 10 ds0) (share 1 0 deepFar) 10 [19] = true := by decide +kernel
theorem s10_20 : slab false (cut 10 ds0) (share 1 0 deepFar) 10 [20] = true := by decide +kernel
theorem s10_21 : slab false (cut 10 ds0) (share 1 0 deepFar) 10 [21] = true := by decide +kernel
theorem s10_22 : slab false (cut 10 ds0) (share 1 0 deepFar) 10 [22] = true := by decide +kernel
theorem s10_23 : slab false (cut 10 ds0) (share 1 0 deepFar) 10 [23] = true := by decide +kernel
theorem s10_24 : slab false (cut 10 ds0) (share 1 0 deepFar) 10 [24] = true := by decide +kernel
theorem s10_25 : slab false (cut 10 ds0) (share 1 0 deepFar) 10 [25] = true := by decide +kernel
theorem s10_26 : slab false (cut 10 ds0) (share 1 0 deepFar) 10 [26] = true := by decide +kernel
theorem s10_27 : slab false (cut 10 ds0) (share 1 0 deepFar) 10 [27] = true := by decide +kernel
theorem s10_28 : slab false (cut 10 ds0) (share 1 0 deepFar) 10 [28] = true := by decide +kernel
theorem s10_29 : slab false (cut 10 ds0) (share 1 0 deepFar) 10 [29] = true := by decide +kernel
theorem s10_30 : slab false (cut 10 ds0) (share 1 0 deepFar) 10 [30] = true := by decide +kernel
theorem s10_31 : slab false (cut 10 ds0) (share 1 0 deepFar) 10 [31] = true := by decide +kernel
theorem sweep10 : ∀ p < 32, Swept false (cut 10 ds0) deepFar 10 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s10_0)) (.one s10_1)) (.one s10_2)) (.one s10_3)) (.one s10_4)) (.one s10_5)) (.one s10_6)) (.one s10_7)) (.one s10_8)) (.one s10_9)) (.one s10_10)) (.one s10_11)) (.one s10_12)) (.one s10_13)) (.one s10_14)) (.one s10_15)) (.one s10_16)) (.one s10_17)) (.one s10_18)) (.one s10_19)) (.one s10_20)) (.one s10_21)) (.one s10_22)) (.one s10_23)) (.one s10_24)) (.one s10_25)) (.one s10_26)) (.one s10_27)) (.one s10_28)) (.one s10_29)) (.one s10_30)) (.one s10_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 10 ds0) deepFar 10 p) p (Nat.zero_le p) hp
theorem s11_0 : slab false (cut 11 ds0) (share 1 0 deepFar) 11 [0] = true := by decide +kernel
theorem s11_1 : slab false (cut 11 ds0) (share 1 0 deepFar) 11 [1] = true := by decide +kernel
theorem s11_2 : slab false (cut 11 ds0) (share 1 0 deepFar) 11 [2] = true := by decide +kernel
theorem s11_3 : slab false (cut 11 ds0) (share 1 0 deepFar) 11 [3] = true := by decide +kernel
theorem s11_4 : slab false (cut 11 ds0) (share 1 0 deepFar) 11 [4] = true := by decide +kernel
theorem s11_5 : slab false (cut 11 ds0) (share 1 0 deepFar) 11 [5] = true := by decide +kernel
theorem s11_6 : slab false (cut 11 ds0) (share 1 0 deepFar) 11 [6] = true := by decide +kernel
theorem s11_7 : slab false (cut 11 ds0) (share 1 0 deepFar) 11 [7] = true := by decide +kernel
theorem s11_8 : slab false (cut 11 ds0) (share 1 0 deepFar) 11 [8] = true := by decide +kernel
theorem s11_9 : slab false (cut 11 ds0) (share 1 0 deepFar) 11 [9] = true := by decide +kernel
theorem s11_10 : slab false (cut 11 ds0) (share 1 0 deepFar) 11 [10] = true := by decide +kernel
theorem s11_11 : slab false (cut 11 ds0) (share 1 0 deepFar) 11 [11] = true := by decide +kernel
theorem s11_12 : slab false (cut 11 ds0) (share 1 0 deepFar) 11 [12] = true := by decide +kernel
theorem s11_13 : slab false (cut 11 ds0) (share 1 0 deepFar) 11 [13] = true := by decide +kernel
theorem s11_14 : slab false (cut 11 ds0) (share 1 0 deepFar) 11 [14] = true := by decide +kernel
theorem s11_15 : slab false (cut 11 ds0) (share 1 0 deepFar) 11 [15] = true := by decide +kernel
theorem s11_16 : slab false (cut 11 ds0) (share 1 0 deepFar) 11 [16] = true := by decide +kernel
theorem s11_17 : slab false (cut 11 ds0) (share 1 0 deepFar) 11 [17] = true := by decide +kernel
theorem s11_18 : slab false (cut 11 ds0) (share 1 0 deepFar) 11 [18] = true := by decide +kernel
theorem s11_19 : slab false (cut 11 ds0) (share 1 0 deepFar) 11 [19] = true := by decide +kernel
theorem s11_20 : slab false (cut 11 ds0) (share 1 0 deepFar) 11 [20] = true := by decide +kernel
theorem s11_21 : slab false (cut 11 ds0) (share 1 0 deepFar) 11 [21] = true := by decide +kernel
theorem s11_22 : slab false (cut 11 ds0) (share 1 0 deepFar) 11 [22] = true := by decide +kernel
theorem s11_23 : slab false (cut 11 ds0) (share 1 0 deepFar) 11 [23] = true := by decide +kernel
theorem s11_24 : slab false (cut 11 ds0) (share 1 0 deepFar) 11 [24] = true := by decide +kernel
theorem s11_25 : slab false (cut 11 ds0) (share 1 0 deepFar) 11 [25] = true := by decide +kernel
theorem s11_26 : slab false (cut 11 ds0) (share 1 0 deepFar) 11 [26] = true := by decide +kernel
theorem s11_27 : slab false (cut 11 ds0) (share 1 0 deepFar) 11 [27] = true := by decide +kernel
theorem s11_28 : slab false (cut 11 ds0) (share 1 0 deepFar) 11 [28] = true := by decide +kernel
theorem s11_29 : slab false (cut 11 ds0) (share 1 0 deepFar) 11 [29] = true := by decide +kernel
theorem s11_30 : slab false (cut 11 ds0) (share 1 0 deepFar) 11 [30] = true := by decide +kernel
theorem s11_31 : slab false (cut 11 ds0) (share 1 0 deepFar) 11 [31] = true := by decide +kernel
theorem sweep11 : ∀ p < 32, Swept false (cut 11 ds0) deepFar 11 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s11_0)) (.one s11_1)) (.one s11_2)) (.one s11_3)) (.one s11_4)) (.one s11_5)) (.one s11_6)) (.one s11_7)) (.one s11_8)) (.one s11_9)) (.one s11_10)) (.one s11_11)) (.one s11_12)) (.one s11_13)) (.one s11_14)) (.one s11_15)) (.one s11_16)) (.one s11_17)) (.one s11_18)) (.one s11_19)) (.one s11_20)) (.one s11_21)) (.one s11_22)) (.one s11_23)) (.one s11_24)) (.one s11_25)) (.one s11_26)) (.one s11_27)) (.one s11_28)) (.one s11_29)) (.one s11_30)) (.one s11_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 11 ds0) deepFar 11 p) p (Nat.zero_le p) hp
theorem s12_0 : slab false (cut 12 ds0) (share 1 0 deepFar) 12 [0] = true := by decide +kernel
theorem s12_1 : slab false (cut 12 ds0) (share 1 0 deepFar) 12 [1] = true := by decide +kernel
theorem s12_2 : slab false (cut 12 ds0) (share 1 0 deepFar) 12 [2] = true := by decide +kernel
theorem s12_3 : slab false (cut 12 ds0) (share 1 0 deepFar) 12 [3] = true := by decide +kernel
theorem s12_4 : slab false (cut 12 ds0) (share 1 0 deepFar) 12 [4] = true := by decide +kernel
theorem s12_5 : slab false (cut 12 ds0) (share 1 0 deepFar) 12 [5] = true := by decide +kernel
theorem s12_6 : slab false (cut 12 ds0) (share 1 0 deepFar) 12 [6] = true := by decide +kernel
theorem s12_7 : slab false (cut 12 ds0) (share 1 0 deepFar) 12 [7] = true := by decide +kernel
theorem s12_8 : slab false (cut 12 ds0) (share 1 0 deepFar) 12 [8] = true := by decide +kernel
theorem s12_9 : slab false (cut 12 ds0) (share 1 0 deepFar) 12 [9] = true := by decide +kernel
theorem s12_10 : slab false (cut 12 ds0) (share 1 0 deepFar) 12 [10] = true := by decide +kernel
theorem s12_11 : slab false (cut 12 ds0) (share 1 0 deepFar) 12 [11] = true := by decide +kernel
theorem s12_12 : slab false (cut 12 ds0) (share 1 0 deepFar) 12 [12] = true := by decide +kernel
theorem s12_13 : slab false (cut 12 ds0) (share 1 0 deepFar) 12 [13] = true := by decide +kernel
theorem s12_14 : slab false (cut 12 ds0) (share 1 0 deepFar) 12 [14] = true := by decide +kernel
theorem s12_15 : slab false (cut 12 ds0) (share 1 0 deepFar) 12 [15] = true := by decide +kernel
theorem s12_16 : slab false (cut 12 ds0) (share 1 0 deepFar) 12 [16] = true := by decide +kernel
theorem s12_17 : slab false (cut 12 ds0) (share 1 0 deepFar) 12 [17] = true := by decide +kernel
theorem s12_18 : slab false (cut 12 ds0) (share 1 0 deepFar) 12 [18] = true := by decide +kernel
theorem s12_19 : slab false (cut 12 ds0) (share 1 0 deepFar) 12 [19] = true := by decide +kernel
theorem s12_20 : slab false (cut 12 ds0) (share 1 0 deepFar) 12 [20] = true := by decide +kernel
theorem s12_21 : slab false (cut 12 ds0) (share 1 0 deepFar) 12 [21] = true := by decide +kernel
theorem s12_22 : slab false (cut 12 ds0) (share 1 0 deepFar) 12 [22] = true := by decide +kernel
theorem s12_23 : slab false (cut 12 ds0) (share 1 0 deepFar) 12 [23] = true := by decide +kernel
theorem s12_24 : slab false (cut 12 ds0) (share 1 0 deepFar) 12 [24] = true := by decide +kernel
theorem s12_25 : slab false (cut 12 ds0) (share 1 0 deepFar) 12 [25] = true := by decide +kernel
theorem s12_26 : slab false (cut 12 ds0) (share 1 0 deepFar) 12 [26] = true := by decide +kernel
theorem s12_27 : slab false (cut 12 ds0) (share 1 0 deepFar) 12 [27] = true := by decide +kernel
theorem s12_28 : slab false (cut 12 ds0) (share 1 0 deepFar) 12 [28] = true := by decide +kernel
theorem s12_29 : slab false (cut 12 ds0) (share 1 0 deepFar) 12 [29] = true := by decide +kernel
theorem s12_30 : slab false (cut 12 ds0) (share 1 0 deepFar) 12 [30] = true := by decide +kernel
theorem s12_31 : slab false (cut 12 ds0) (share 1 0 deepFar) 12 [31] = true := by decide +kernel
theorem sweep12 : ∀ p < 32, Swept false (cut 12 ds0) deepFar 12 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s12_0)) (.one s12_1)) (.one s12_2)) (.one s12_3)) (.one s12_4)) (.one s12_5)) (.one s12_6)) (.one s12_7)) (.one s12_8)) (.one s12_9)) (.one s12_10)) (.one s12_11)) (.one s12_12)) (.one s12_13)) (.one s12_14)) (.one s12_15)) (.one s12_16)) (.one s12_17)) (.one s12_18)) (.one s12_19)) (.one s12_20)) (.one s12_21)) (.one s12_22)) (.one s12_23)) (.one s12_24)) (.one s12_25)) (.one s12_26)) (.one s12_27)) (.one s12_28)) (.one s12_29)) (.one s12_30)) (.one s12_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 12 ds0) deepFar 12 p) p (Nat.zero_le p) hp

theorem sweeps7 : ∀ e, 10 ≤ e → e < 13 → ∀ p < 32, Swept false (cut e ds0) deepFar e p :=
  rows_add (rows_add (rows_add (rows_none 10) sweep10) sweep11) sweep12

end AsIf.Y0
