import AsIf.MathCore.Y0Far

/-! The sweep of `y0f` from 8 on: the inputs `M*2^(e-20)` for `76 ≤ e < 79`. -/

namespace AsIf.Y0
open MathCore BesselJ

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem s76_0 : slab false (cut 76 ds0) (share 1 0 deepFar) 76 [0] = true := by decide +kernel
theorem s76_1 : slab false (cut 76 ds0) (share 1 0 deepFar) 76 [1] = true := by decide +kernel
theorem s76_2 : slab false (cut 76 ds0) (share 1 0 deepFar) 76 [2] = true := by decide +kernel
theorem s76_3 : slab false (cut 76 ds0) (share 1 0 deepFar) 76 [3] = true := by decide +kernel
theorem s76_4 : slab false (cut 76 ds0) (share 1 0 deepFar) 76 [4] = true := by decide +kernel
theorem s76_5 : slab false (cut 76 ds0) (share 1 0 deepFar) 76 [5] = true := by decide +kernel
theorem s76_6 : slab false (cut 76 ds0) (share 1 0 deepFar) 76 [6] = true := by decide +kernel
theorem s76_7 : slab false (cut 76 ds0) (share 1 0 deepFar) 76 [7] = true := by decide +kernel
theorem s76_8 : slab false (cut 76 ds0) (share 1 0 deepFar) 76 [8] = true := by decide +kernel
theorem s76_9 : slab false (cut 76 ds0) (share 1 0 deepFar) 76 [9] = true := by decide +kernel
theorem s76_10 : slab false (cut 76 ds0) (share 1 0 deepFar) 76 [10] = true := by decide +kernel
theorem s76_11 : slab false (cut 76 ds0) (share 1 0 deepFar) 76 [11] = true := by decide +kernel
theorem s76_12 : slab false (cut 76 ds0) (share 1 0 deepFar) 76 [12] = true := by decide +kernel
theorem s76_13 : slab false (cut 76 ds0) (share 1 0 deepFar) 76 [13] = true := by decide +kernel
theorem s76_14 : slab false (cut 76 ds0) (share 1 0 deepFar) 76 [14] = true := by decide +kernel
theorem s76_15 : slab false (cut 76 ds0) (share 1 0 deepFar) 76 [15] = true := by decide +kernel
theorem s76_16 : slab false (cut 76 ds0) (share 1 0 deepFar) 76 [16] = true := by decide +kernel
theorem s76_17 : slab false (cut 76 ds0) (share 1 0 deepFar) 76 [17] = true := by decide +kernel
theorem s76_18 : slab false (cut 76 ds0) (share 1 0 deepFar) 76 [18] = true := by decide +kernel
theorem s76_19 : slab false (cut 76 ds0) (share 1 0 deepFar) 76 [19] = true := by decide +kernel
theorem s76_20 : slab false (cut 76 ds0) (share 1 0 deepFar) 76 [20] = true := by decide +kernel
theorem s76_21 : slab false (cut 76 ds0) (share 1 0 deepFar) 76 [21] = true := by decide +kernel
theorem s76_22 : slab false (cut 76 ds0) (share 1 0 deepFar) 76 [22] = true := by decide +kernel
theorem s76_23 : slab false (cut 76 ds0) (share 1 0 deepFar) 76 [23] = true := by decide +kernel
theorem s76_24 : slab false (cut 76 ds0) (share 1 0 deepFar) 76 [24] = true := by decide +kernel
theorem s76_25 : slab false (cut 76 ds0) (share 1 0 deepFar) 76 [25] = true := by decide +kernel
theorem s76_26 : slab false (cut 76 ds0) (share 1 0 deepFar) 76 [26] = true := by decide +kernel
theorem s76_27 : slab false (cut 76 ds0) (share 1 0 deepFar) 76 [27] = true := by decide +kernel
theorem s76_28 : slab false (cut 76 ds0) (share 1 0 deepFar) 76 [28] = true := by decide +kernel
theorem s76_29 : slab false (cut 76 ds0) (share 1 0 deepFar) 76 [29] = true := by decide +kernel
theorem s76_30 : slab false (cut 76 ds0) (share 1 0 deepFar) 76 [30] = true := by decide +kernel
theorem s76_31 : slab false (cut 76 ds0) (share 1 0 deepFar) 76 [31] = true := by decide +kernel
theorem sweep76 : ∀ p < 32, Swept false (cut 76 ds0) deepFar 76 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s76_0)) (.one s76_1)) (.one s76_2)) (.one s76_3)) (.one s76_4)) (.one s76_5)) (.one s76_6)) (.one s76_7)) (.one s76_8)) (.one s76_9)) (.one s76_10)) (.one s76_11)) (.one s76_12)) (.one s76_13)) (.one s76_14)) (.one s76_15)) (.one s76_16)) (.one s76_17)) (.one s76_18)) (.one s76_19)) (.one s76_20)) (.one s76_21)) (.one s76_22)) (.one s76_23)) (.one s76_24)) (.one s76_25)) (.one s76_26)) (.one s76_27)) (.one s76_28)) (.one s76_29)) (.one s76_30)) (.one s76_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 76 ds0) deepFar 76 p) p (Nat.zero_le p) hp
theorem s77_0 : slab false (cut 77 ds0) (share 1 0 deepFar) 77 [0] = true := by decide +kernel
theorem s77_1 : slab false (cut 77 ds0) (share 1 0 deepFar) 77 [1] = true := by decide +kernel
theorem s77_2 : slab false (cut 77 ds0) (share 1 0 deepFar) 77 [2] = true := by decide +kernel
theorem s77_3 : slab false (cut 77 ds0) (share 1 0 deepFar) 77 [3] = true := by decide +kernel
theorem s77_4 : slab false (cut 77 ds0) (share 1 0 deepFar) 77 [4] = true := by decide +kernel
theorem s77_5 : slab false (cut 77 ds0) (share 1 0 deepFar) 77 [5] = true := by decide +kernel
theorem s77_6 : slab false (cut 77 ds0) (share 1 0 deepFar) 77 [6] = true := by decide +kernel
theorem s77_7 : slab false (cut 77 ds0) (share 1 0 deepFar) 77 [7] = true := by decide +kernel
theorem s77_8 : slab false (cut 77 ds0) (share 1 0 deepFar) 77 [8] = true := by decide +kernel
theorem s77_9 : slab false (cut 77 ds0) (share 1 0 deepFar) 77 [9] = true := by decide +kernel
theorem s77_10 : slab false (cut 77 ds0) (share 1 0 deepFar) 77 [10] = true := by decide +kernel
theorem s77_11 : slab false (cut 77 ds0) (share 1 0 deepFar) 77 [11] = true := by decide +kernel
theorem s77_12 : slab false (cut 77 ds0) (share 1 0 deepFar) 77 [12] = true := by decide +kernel
theorem s77_13 : slab false (cut 77 ds0) (share 1 0 deepFar) 77 [13] = true := by decide +kernel
theorem s77_14 : slab false (cut 77 ds0) (share 1 0 deepFar) 77 [14] = true := by decide +kernel
theorem s77_15 : slab false (cut 77 ds0) (share 1 0 deepFar) 77 [15] = true := by decide +kernel
theorem s77_16 : slab false (cut 77 ds0) (share 1 0 deepFar) 77 [16] = true := by decide +kernel
theorem s77_17 : slab false (cut 77 ds0) (share 1 0 deepFar) 77 [17] = true := by decide +kernel
theorem s77_18 : slab false (cut 77 ds0) (share 1 0 deepFar) 77 [18] = true := by decide +kernel
theorem s77_19 : slab false (cut 77 ds0) (share 1 0 deepFar) 77 [19] = true := by decide +kernel
theorem s77_20 : slab false (cut 77 ds0) (share 1 0 deepFar) 77 [20] = true := by decide +kernel
theorem s77_21 : slab false (cut 77 ds0) (share 1 0 deepFar) 77 [21] = true := by decide +kernel
theorem s77_22 : slab false (cut 77 ds0) (share 1 0 deepFar) 77 [22] = true := by decide +kernel
theorem s77_23 : slab false (cut 77 ds0) (share 1 0 deepFar) 77 [23] = true := by decide +kernel
theorem s77_24 : slab false (cut 77 ds0) (share 1 0 deepFar) 77 [24] = true := by decide +kernel
theorem s77_25 : slab false (cut 77 ds0) (share 1 0 deepFar) 77 [25] = true := by decide +kernel
theorem s77_26 : slab false (cut 77 ds0) (share 1 0 deepFar) 77 [26] = true := by decide +kernel
theorem s77_27 : slab false (cut 77 ds0) (share 1 0 deepFar) 77 [27] = true := by decide +kernel
theorem s77_28 : slab false (cut 77 ds0) (share 1 0 deepFar) 77 [28] = true := by decide +kernel
theorem s77_29 : slab false (cut 77 ds0) (share 1 0 deepFar) 77 [29] = true := by decide +kernel
theorem s77_30 : slab false (cut 77 ds0) (share 1 0 deepFar) 77 [30] = true := by decide +kernel
theorem s77_31 : slab false (cut 77 ds0) (share 1 0 deepFar) 77 [31] = true := by decide +kernel
theorem sweep77 : ∀ p < 32, Swept false (cut 77 ds0) deepFar 77 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s77_0)) (.one s77_1)) (.one s77_2)) (.one s77_3)) (.one s77_4)) (.one s77_5)) (.one s77_6)) (.one s77_7)) (.one s77_8)) (.one s77_9)) (.one s77_10)) (.one s77_11)) (.one s77_12)) (.one s77_13)) (.one s77_14)) (.one s77_15)) (.one s77_16)) (.one s77_17)) (.one s77_18)) (.one s77_19)) (.one s77_20)) (.one s77_21)) (.one s77_22)) (.one s77_23)) (.one s77_24)) (.one s77_25)) (.one s77_26)) (.one s77_27)) (.one s77_28)) (.one s77_29)) (.one s77_30)) (.one s77_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 77 ds0) deepFar 77 p) p (Nat.zero_le p) hp
theorem s78_0 : slab false (cut 78 ds0) (share 1 0 deepFar) 78 [0] = true := by decide +kernel
theorem s78_1 : slab false (cut 78 ds0) (share 1 0 deepFar) 78 [1] = true := by decide +kernel
theorem s78_2 : slab false (cut 78 ds0) (share 1 0 deepFar) 78 [2] = true := by decide +kernel
theorem s78_3 : slab false (cut 78 ds0) (share 1 0 deepFar) 78 [3] = true := by decide +kernel
theorem s78_4 : slab false (cut 78 ds0) (share 1 0 deepFar) 78 [4] = true := by decide +kernel
theorem s78_5 : slab false (cut 78 ds0) (share 1 0 deepFar) 78 [5] = true := by decide +kernel
theorem s78_6 : slab false (cut 78 ds0) (share 1 0 deepFar) 78 [6] = true := by decide +kernel
theorem s78_7 : slab false (cut 78 ds0) (share 1 0 deepFar) 78 [7] = true := by decide +kernel
theorem s78_8 : slab false (cut 78 ds0) (share 1 0 deepFar) 78 [8] = true := by decide +kernel
theorem s78_9 : slab false (cut 78 ds0) (share 1 0 deepFar) 78 [9] = true := by decide +kernel
theorem s78_10 : slab false (cut 78 ds0) (share 1 0 deepFar) 78 [10] = true := by decide +kernel
theorem s78_11 : slab false (cut 78 ds0) (share 1 0 deepFar) 78 [11] = true := by decide +kernel
theorem s78_12 : slab false (cut 78 ds0) (share 1 0 deepFar) 78 [12] = true := by decide +kernel
theorem s78_13 : slab false (cut 78 ds0) (share 1 0 deepFar) 78 [13] = true := by decide +kernel
theorem s78_14 : slab false (cut 78 ds0) (share 1 0 deepFar) 78 [14] = true := by decide +kernel
theorem s78_15 : slab false (cut 78 ds0) (share 1 0 deepFar) 78 [15] = true := by decide +kernel
theorem s78_16 : slab false (cut 78 ds0) (share 1 0 deepFar) 78 [16] = true := by decide +kernel
theorem s78_17 : slab false (cut 78 ds0) (share 1 0 deepFar) 78 [17] = true := by decide +kernel
theorem s78_18 : slab false (cut 78 ds0) (share 1 0 deepFar) 78 [18] = true := by decide +kernel
theorem s78_19 : slab false (cut 78 ds0) (share 1 0 deepFar) 78 [19] = true := by decide +kernel
theorem s78_20 : slab false (cut 78 ds0) (share 1 0 deepFar) 78 [20] = true := by decide +kernel
theorem s78_21 : slab false (cut 78 ds0) (share 1 0 deepFar) 78 [21] = true := by decide +kernel
theorem s78_22 : slab false (cut 78 ds0) (share 1 0 deepFar) 78 [22] = true := by decide +kernel
theorem s78_23 : slab false (cut 78 ds0) (share 1 0 deepFar) 78 [23] = true := by decide +kernel
theorem s78_24 : slab false (cut 78 ds0) (share 1 0 deepFar) 78 [24] = true := by decide +kernel
theorem s78_25 : slab false (cut 78 ds0) (share 1 0 deepFar) 78 [25] = true := by decide +kernel
theorem s78_26 : slab false (cut 78 ds0) (share 1 0 deepFar) 78 [26] = true := by decide +kernel
theorem s78_27 : slab false (cut 78 ds0) (share 1 0 deepFar) 78 [27] = true := by decide +kernel
theorem s78_28 : slab false (cut 78 ds0) (share 1 0 deepFar) 78 [28] = true := by decide +kernel
theorem s78_29 : slab false (cut 78 ds0) (share 1 0 deepFar) 78 [29] = true := by decide +kernel
theorem s78_30 : slab false (cut 78 ds0) (share 1 0 deepFar) 78 [30] = true := by decide +kernel
theorem s78_31 : slab false (cut 78 ds0) (share 1 0 deepFar) 78 [31] = true := by decide +kernel
theorem sweep78 : ∀ p < 32, Swept false (cut 78 ds0) deepFar 78 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s78_0)) (.one s78_1)) (.one s78_2)) (.one s78_3)) (.one s78_4)) (.one s78_5)) (.one s78_6)) (.one s78_7)) (.one s78_8)) (.one s78_9)) (.one s78_10)) (.one s78_11)) (.one s78_12)) (.one s78_13)) (.one s78_14)) (.one s78_15)) (.one s78_16)) (.one s78_17)) (.one s78_18)) (.one s78_19)) (.one s78_20)) (.one s78_21)) (.one s78_22)) (.one s78_23)) (.one s78_24)) (.one s78_25)) (.one s78_26)) (.one s78_27)) (.one s78_28)) (.one s78_29)) (.one s78_30)) (.one s78_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 78 ds0) deepFar 78 p) p (Nat.zero_le p) hp

theorem sweeps29 : ∀ e, 76 ≤ e → e < 79 → ∀ p < 32, Swept false (cut e ds0) deepFar e p :=
  rows_add (rows_add (rows_add (rows_none 76) sweep76) sweep77) sweep78

end AsIf.Y0
