import AsIf.MathCore.Y0Far

/-! The sweep of `y0f` from 8 on: the inputs `M*2^(e-20)` for `52 ≤ e < 55`. -/

namespace AsIf.Y0
open MathCore BesselJ

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem s52_0 : slab false (cut 52 ds0) (share 1 0 deepFar) 52 [0] = true := by decide +kernel
theorem s52_1 : slab false (cut 52 ds0) (share 1 0 deepFar) 52 [1] = true := by decide +kernel
theorem s52_2 : slab false (cut 52 ds0) (share 1 0 deepFar) 52 [2] = true := by decide +kernel
theorem s52_3 : slab false (cut 52 ds0) (share 1 0 deepFar) 52 [3] = true := by decide +kernel
theorem s52_4 : slab false (cut 52 ds0) (share 1 0 deepFar) 52 [4] = true := by decide +kernel
theorem s52_5 : slab false (cut 52 ds0) (share 1 0 deepFar) 52 [5] = true := by decide +kernel
theorem s52_6 : slab false (cut 52 ds0) (share 1 0 deepFar) 52 [6] = true := by decide +kernel
theorem s52_7 : slab false (cut 52 ds0) (share 1 0 deepFar) 52 [7] = true := by decide +kernel
theorem s52_8 : slab false (cut 52 ds0) (share 1 0 deepFar) 52 [8] = true := by decide +kernel
theorem s52_9 : slab false (cut 52 ds0) (share 1 0 deepFar) 52 [9] = true := by decide +kernel
theorem s52_10 : slab false (cut 52 ds0) (share 1 0 deepFar) 52 [10] = true := by decide +kernel
theorem s52_11 : slab false (cut 52 ds0) (share 1 0 deepFar) 52 [11] = true := by decide +kernel
theorem s52_12 : slab false (cut 52 ds0) (share 1 0 deepFar) 52 [12] = true := by decide +kernel
theorem s52_13 : slab false (cut 52 ds0) (share 1 0 deepFar) 52 [13] = true := by decide +kernel
theorem s52_14 : slab false (cut 52 ds0) (share 1 0 deepFar) 52 [14] = true := by decide +kernel
theorem s52_15 : slab false (cut 52 ds0) (share 1 0 deepFar) 52 [15] = true := by decide +kernel
theorem s52_16 : slab false (cut 52 ds0) (share 1 0 deepFar) 52 [16] = true := by decide +kernel
theorem s52_17 : slab false (cut 52 ds0) (share 1 0 deepFar) 52 [17] = true := by decide +kernel
theorem s52_18 : slab false (cut 52 ds0) (share 1 0 deepFar) 52 [18] = true := by decide +kernel
theorem s52_19 : slab false (cut 52 ds0) (share 1 0 deepFar) 52 [19] = true := by decide +kernel
theorem s52_20 : slab false (cut 52 ds0) (share 1 0 deepFar) 52 [20] = true := by decide +kernel
theorem s52_21 : slab false (cut 52 ds0) (share 1 0 deepFar) 52 [21] = true := by decide +kernel
theorem s52_22 : slab false (cut 52 ds0) (share 1 0 deepFar) 52 [22] = true := by decide +kernel
theorem s52_23 : slab false (cut 52 ds0) (share 1 0 deepFar) 52 [23] = true := by decide +kernel
theorem s52_24 : slab false (cut 52 ds0) (share 1 0 deepFar) 52 [24] = true := by decide +kernel
theorem s52_25 : slab false (cut 52 ds0) (share 1 0 deepFar) 52 [25] = true := by decide +kernel
theorem s52_26 : slab false (cut 52 ds0) (share 1 0 deepFar) 52 [26] = true := by decide +kernel
theorem s52_27 : slab false (cut 52 ds0) (share 1 0 deepFar) 52 [27] = true := by decide +kernel
theorem s52_28 : slab false (cut 52 ds0) (share 1 0 deepFar) 52 [28] = true := by decide +kernel
theorem s52_29 : slab false (cut 52 ds0) (share 1 0 deepFar) 52 [29] = true := by decide +kernel
theorem s52_30 : slab false (cut 52 ds0) (share 1 0 deepFar) 52 [30] = true := by decide +kernel
theorem s52_31 : slab false (cut 52 ds0) (share 1 0 deepFar) 52 [31] = true := by decide +kernel
theorem sweep52 : ∀ p < 32, Swept false (cut 52 ds0) deepFar 52 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s52_0)) (.one s52_1)) (.one s52_2)) (.one s52_3)) (.one s52_4)) (.one s52_5)) (.one s52_6)) (.one s52_7)) (.one s52_8)) (.one s52_9)) (.one s52_10)) (.one s52_11)) (.one s52_12)) (.one s52_13)) (.one s52_14)) (.one s52_15)) (.one s52_16)) (.one s52_17)) (.one s52_18)) (.one s52_19)) (.one s52_20)) (.one s52_21)) (.one s52_22)) (.one s52_23)) (.one s52_24)) (.one s52_25)) (.one s52_26)) (.one s52_27)) (.one s52_28)) (.one s52_29)) (.one s52_30)) (.one s52_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 52 ds0) deepFar 52 p) p (Nat.zero_le p) hp
theorem s53_0 : slab false (cut 53 ds0) (share 1 0 deepFar) 53 [0] = true := by decide +kernel
theorem s53_1 : slab false (cut 53 ds0) (share 1 0 deepFar) 53 [1] = true := by decide +kernel
theorem s53_2 : slab false (cut 53 ds0) (share 1 0 deepFar) 53 [2] = true := by decide +kernel
theorem s53_3 : slab false (cut 53 ds0) (share 1 0 deepFar) 53 [3] = true := by decide +kernel
theorem s53_4 : slab false (cut 53 ds0) (share 1 0 deepFar) 53 [4] = true := by decide +kernel
theorem s53_5 : slab false (cut 53 ds0) (share 1 0 deepFar) 53 [5] = true := by decide +kernel
theorem s53_6 : slab false (cut 53 ds0) (share 1 0 deepFar) 53 [6] = true := by decide +kernel
theorem s53_7 : slab false (cut 53 ds0) (share 1 0 deepFar) 53 [7] = true := by decide +kernel
theorem s53_8 : slab false (cut 53 ds0) (share 1 0 deepFar) 53 [8] = true := by decide +kernel
theorem s53_9 : slab false (cut 53 ds0) (share 1 0 deepFar) 53 [9] = true := by decide +kernel
theorem s53_10 : slab false (cut 53 ds0) (share 1 0 deepFar) 53 [10] = true := by decide +kernel
theorem s53_11 : slab false (cut 53 ds0) (share 1 0 deepFar) 53 [11] = true := by decide +kernel
theorem s53_12 : slab false (cut 53 ds0) (share 1 0 deepFar) 53 [12] = true := by decide +kernel
theorem s53_13 : slab false (cut 53 ds0) (share 1 0 deepFar) 53 [13] = true := by decide +kernel
theorem s53_14 : slab false (cut 53 ds0) (share 1 0 deepFar) 53 [14] = true := by decide +kernel
theorem s53_15 : slab false (cut 53 ds0) (share 1 0 deepFar) 53 [15] = true := by decide +kernel
theorem s53_16 : slab false (cut 53 ds0) (share 1 0 deepFar) 53 [16] = true := by decide +kernel
theorem s53_17 : slab false (cut 53 ds0) (share 1 0 deepFar) 53 [17] = true := by decide +kernel
theorem s53_18 : slab false (cut 53 ds0) (share 1 0 deepFar) 53 [18] = true := by decide +kernel
theorem s53_19 : slab false (cut 53 ds0) (share 1 0 deepFar) 53 [19] = true := by decide +kernel
theorem s53_20 : slab false (cut 53 ds0) (share 1 0 deepFar) 53 [20] = true := by decide +kernel
theorem s53_21 : slab false (cut 53 ds0) (share 1 0 deepFar) 53 [21] = true := by decide +kernel
theorem s53_22 : slab false (cut 53 ds0) (share 1 0 deepFar) 53 [22] = true := by decide +kernel
theorem s53_23 : slab false (cut 53 ds0) (share 1 0 deepFar) 53 [23] = true := by decide +kernel
theorem s53_24 : slab false (cut 53 ds0) (share 1 0 deepFar) 53 [24] = true := by decide +kernel
theorem s53_25 : slab false (cut 53 ds0) (share 1 0 deepFar) 53 [25] = true := by decide +kernel
theorem s53_26 : slab false (cut 53 ds0) (share 1 0 deepFar) 53 [26] = true := by decide +kernel
theorem s53_27 : slab false (cut 53 ds0) (share 1 0 deepFar) 53 [27] = true := by decide +kernel
theorem s53_28 : slab false (cut 53 ds0) (share 1 0 deepFar) 53 [28] = true := by decide +kernel
theorem s53_29 : slab false (cut 53 ds0) (share 1 0 deepFar) 53 [29] = true := by decide +kernel
theorem s53_30 : slab false (cut 53 ds0) (share 1 0 deepFar) 53 [30] = true := by decide +kernel
theorem s53_31 : slab false (cut 53 ds0) (share 1 0 deepFar) 53 [31] = true := by decide +kernel
theorem sweep53 : ∀ p < 32, Swept false (cut 53 ds0) deepFar 53 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s53_0)) (.one s53_1)) (.one s53_2)) (.one s53_3)) (.one s53_4)) (.one s53_5)) (.one s53_6)) (.one s53_7)) (.one s53_8)) (.one s53_9)) (.one s53_10)) (.one s53_11)) (.one s53_12)) (.one s53_13)) (.one s53_14)) (.one s53_15)) (.one s53_16)) (.one s53_17)) (.one s53_18)) (.one s53_19)) (.one s53_20)) (.one s53_21)) (.one s53_22)) (.one s53_23)) (.one s53_24)) (.one s53_25)) (.one s53_26)) (.one s53_27)) (.one s53_28)) (.one s53_29)) (.one s53_30)) (.one s53_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 53 ds0) deepFar 53 p) p (Nat.zero_le p) hp
theorem s54_0 : slab false (cut 54 ds0) (share 1 0 deepFar) 54 [0] = true := by decide +kernel
theorem s54_1 : slab false (cut 54 ds0) (share 1 0 deepFar) 54 [1] = true := by decide +kernel
theorem s54_2 : slab false (cut 54 ds0) (share 1 0 deepFar) 54 [2] = true := by decide +kernel
theorem s54_3 : slab false (cut 54 ds0) (share 1 0 deepFar) 54 [3] = true := by decide +kernel
theorem s54_4 : slab false (cut 54 ds0) (share 1 0 deepFar) 54 [4] = true := by decide +kernel
theorem s54_5 : slab false (cut 54 ds0) (share 1 0 deepFar) 54 [5] = true := by decide +kernel
theorem s54_6 : slab false (cut 54 ds0) (share 1 0 deepFar) 54 [6] = true := by decide +kernel
theorem s54_7 : slab false (cut 54 ds0) (share 1 0 deepFar) 54 [7] = true := by decide +kernel
theorem s54_8 : slab false (cut 54 ds0) (share 1 0 deepFar) 54 [8] = true := by decide +kernel
theorem s54_9 : slab false (cut 54 ds0) (share 1 0 deepFar) 54 [9] = true := by decide +kernel
theorem s54_10 : slab false (cut 54 ds0) (share 1 0 deepFar) 54 [10] = true := by decide +kernel
theorem s54_11 : slab false (cut 54 ds0) (share 1 0 deepFar) 54 [11] = true := by decide +kernel
theorem s54_12 : slab false (cut 54 ds0) (share 1 0 deepFar) 54 [12] = true := by decide +kernel
theorem s54_13 : slab false (cut 54 ds0) (share 1 0 deepFar) 54 [13] = true := by decide +kernel
theorem s54_14 : slab false (cut 54 ds0) (share 1 0 deepFar) 54 [14] = true := by decide +kernel
theorem s54_15 : slab false (cut 54 ds0) (share 1 0 deepFar) 54 [15] = true := by decide +kernel
theorem s54_16 : slab false (cut 54 ds0) (share 1 0 deepFar) 54 [16] = true := by decide +kernel
theorem s54_17 : slab false (cut 54 ds0) (share 1 0 deepFar) 54 [17] = true := by decide +kernel
theorem s54_18 : slab false (cut 54 ds0) (share 1 0 deepFar) 54 [18] = true := by decide +kernel
theorem s54_19 : slab false (cut 54 ds0) (share 1 0 deepFar) 54 [19] = true := by decide +kernel
theorem s54_20 : slab false (cut 54 ds0) (share 1 0 deepFar) 54 [20] = true := by decide +kernel
theorem s54_21 : slab false (cut 54 ds0) (share 1 0 deepFar) 54 [21] = true := by decide +kernel
theorem s54_22 : slab false (cut 54 ds0) (share 1 0 deepFar) 54 [22] = true := by decide +kernel
theorem s54_23 : slab false (cut 54 ds0) (share 1 0 deepFar) 54 [23] = true := by decide +kernel
theorem s54_24 : slab false (cut 54 ds0) (share 1 0 deepFar) 54 [24] = true := by decide +kernel
theorem s54_25 : slab false (cut 54 ds0) (share 1 0 deepFar) 54 [25] = true := by decide +kernel
theorem s54_26 : slab false (cut 54 ds0) (share 1 0 deepFar) 54 [26] = true := by decide +kernel
theorem s54_27 : slab false (cut 54 ds0) (share 1 0 deepFar) 54 [27] = true := by decide +kernel
theorem s54_28 : slab false (cut 54 ds0) (share 1 0 deepFar) 54 [28] = true := by decide +kernel
theorem s54_29 : slab false (cut 54 ds0) (share 1 0 deepFar) 54 [29] = true := by decide +kernel
theorem s54_30 : slab false (cut 54 ds0) (share 1 0 deepFar) 54 [30] = true := by decide +kernel
theorem s54_31 : slab false (cut 54 ds0) (share 1 0 deepFar) 54 [31] = true := by decide +kernel
theorem sweep54 : ∀ p < 32, Swept false (cut 54 ds0) deepFar 54 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s54_0)) (.one s54_1)) (.one s54_2)) (.one s54_3)) (.one s54_4)) (.one s54_5)) (.one s54_6)) (.one s54_7)) (.one s54_8)) (.one s54_9)) (.one s54_10)) (.one s54_11)) (.one s54_12)) (.one s54_13)) (.one s54_14)) (.one s54_15)) (.one s54_16)) (.one s54_17)) (.one s54_18)) (.one s54_19)) (.one s54_20)) (.one s54_21)) (.one s54_22)) (.one s54_23)) (.one s54_24)) (.one s54_25)) (.one s54_26)) (.one s54_27)) (.one s54_28)) (.one s54_29)) (.one s54_30)) (.one s54_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 54 ds0) deepFar 54 p) p (Nat.zero_le p) hp

theorem sweeps21 : ∀ e, 52 ≤ e → e < 55 → ∀ p < 32, Swept false (cut e ds0) deepFar e p :=
  rows_add (rows_add (rows_add (rows_none 52) sweep52) sweep53) sweep54

end AsIf.Y0
