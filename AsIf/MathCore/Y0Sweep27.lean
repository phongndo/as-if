import AsIf.MathCore.Y0Far

/-! The sweep of `y0f` from 8 on: the inputs `M*2^(e-20)` for `70 ≤ e < 73`. -/

namespace AsIf.Y0
open MathCore BesselJ

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem s70_0 : slab false (cut 70 ds0) (share 1 0 deepFar) 70 [0] = true := by decide +kernel
theorem s70_1 : slab false (cut 70 ds0) (share 1 0 deepFar) 70 [1] = true := by decide +kernel
theorem s70_2 : slab false (cut 70 ds0) (share 1 0 deepFar) 70 [2] = true := by decide +kernel
theorem s70_3 : slab false (cut 70 ds0) (share 1 0 deepFar) 70 [3] = true := by decide +kernel
theorem s70_4 : slab false (cut 70 ds0) (share 1 0 deepFar) 70 [4] = true := by decide +kernel
theorem s70_5 : slab false (cut 70 ds0) (share 1 0 deepFar) 70 [5] = true := by decide +kernel
theorem s70_6 : slab false (cut 70 ds0) (share 1 0 deepFar) 70 [6] = true := by decide +kernel
theorem s70_7 : slab false (cut 70 ds0) (share 1 0 deepFar) 70 [7] = true := by decide +kernel
theorem s70_8 : slab false (cut 70 ds0) (share 1 0 deepFar) 70 [8] = true := by decide +kernel
theorem s70_9 : slab false (cut 70 ds0) (share 1 0 deepFar) 70 [9] = true := by decide +kernel
theorem s70_10 : slab false (cut 70 ds0) (share 1 0 deepFar) 70 [10] = true := by decide +kernel
theorem s70_11 : slab false (cut 70 ds0) (share 1 0 deepFar) 70 [11] = true := by decide +kernel
theorem s70_12 : slab false (cut 70 ds0) (share 1 0 deepFar) 70 [12] = true := by decide +kernel
theorem s70_13 : slab false (cut 70 ds0) (share 1 0 deepFar) 70 [13] = true := by decide +kernel
theorem s70_14 : slab false (cut 70 ds0) (share 1 0 deepFar) 70 [14] = true := by decide +kernel
theorem s70_15 : slab false (cut 70 ds0) (share 1 0 deepFar) 70 [15] = true := by decide +kernel
theorem s70_16 : slab false (cut 70 ds0) (share 1 0 deepFar) 70 [16] = true := by decide +kernel
theorem s70_17 : slab false (cut 70 ds0) (share 1 0 deepFar) 70 [17] = true := by decide +kernel
theorem s70_18 : slab false (cut 70 ds0) (share 1 0 deepFar) 70 [18] = true := by decide +kernel
theorem s70_19 : slab false (cut 70 ds0) (share 1 0 deepFar) 70 [19] = true := by decide +kernel
theorem s70_20 : slab false (cut 70 ds0) (share 1 0 deepFar) 70 [20] = true := by decide +kernel
theorem s70_21 : slab false (cut 70 ds0) (share 1 0 deepFar) 70 [21] = true := by decide +kernel
theorem s70_22 : slab false (cut 70 ds0) (share 1 0 deepFar) 70 [22] = true := by decide +kernel
theorem s70_23 : slab false (cut 70 ds0) (share 1 0 deepFar) 70 [23] = true := by decide +kernel
theorem s70_24 : slab false (cut 70 ds0) (share 1 0 deepFar) 70 [24] = true := by decide +kernel
theorem s70_25 : slab false (cut 70 ds0) (share 1 0 deepFar) 70 [25] = true := by decide +kernel
theorem s70_26 : slab false (cut 70 ds0) (share 1 0 deepFar) 70 [26] = true := by decide +kernel
theorem s70_27 : slab false (cut 70 ds0) (share 1 0 deepFar) 70 [27] = true := by decide +kernel
theorem s70_28 : slab false (cut 70 ds0) (share 1 0 deepFar) 70 [28] = true := by decide +kernel
theorem s70_29 : slab false (cut 70 ds0) (share 1 0 deepFar) 70 [29] = true := by decide +kernel
theorem s70_30 : slab false (cut 70 ds0) (share 1 0 deepFar) 70 [30] = true := by decide +kernel
theorem s70_31 : slab false (cut 70 ds0) (share 1 0 deepFar) 70 [31] = true := by decide +kernel
theorem sweep70 : ∀ p < 32, Swept false (cut 70 ds0) deepFar 70 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s70_0)) (.one s70_1)) (.one s70_2)) (.one s70_3)) (.one s70_4)) (.one s70_5)) (.one s70_6)) (.one s70_7)) (.one s70_8)) (.one s70_9)) (.one s70_10)) (.one s70_11)) (.one s70_12)) (.one s70_13)) (.one s70_14)) (.one s70_15)) (.one s70_16)) (.one s70_17)) (.one s70_18)) (.one s70_19)) (.one s70_20)) (.one s70_21)) (.one s70_22)) (.one s70_23)) (.one s70_24)) (.one s70_25)) (.one s70_26)) (.one s70_27)) (.one s70_28)) (.one s70_29)) (.one s70_30)) (.one s70_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 70 ds0) deepFar 70 p) p (Nat.zero_le p) hp
theorem s71_0 : slab false (cut 71 ds0) (share 1 0 deepFar) 71 [0] = true := by decide +kernel
theorem s71_1 : slab false (cut 71 ds0) (share 1 0 deepFar) 71 [1] = true := by decide +kernel
theorem s71_2 : slab false (cut 71 ds0) (share 1 0 deepFar) 71 [2] = true := by decide +kernel
theorem s71_3 : slab false (cut 71 ds0) (share 1 0 deepFar) 71 [3] = true := by decide +kernel
theorem s71_4 : slab false (cut 71 ds0) (share 1 0 deepFar) 71 [4] = true := by decide +kernel
theorem s71_5 : slab false (cut 71 ds0) (share 1 0 deepFar) 71 [5] = true := by decide +kernel
theorem s71_6 : slab false (cut 71 ds0) (share 1 0 deepFar) 71 [6] = true := by decide +kernel
theorem s71_7 : slab false (cut 71 ds0) (share 1 0 deepFar) 71 [7] = true := by decide +kernel
theorem s71_8 : slab false (cut 71 ds0) (share 1 0 deepFar) 71 [8] = true := by decide +kernel
theorem s71_9 : slab false (cut 71 ds0) (share 1 0 deepFar) 71 [9] = true := by decide +kernel
theorem s71_10 : slab false (cut 71 ds0) (share 1 0 deepFar) 71 [10] = true := by decide +kernel
theorem s71_11 : slab false (cut 71 ds0) (share 1 0 deepFar) 71 [11] = true := by decide +kernel
theorem s71_12 : slab false (cut 71 ds0) (share 1 0 deepFar) 71 [12] = true := by decide +kernel
theorem s71_13 : slab false (cut 71 ds0) (share 1 0 deepFar) 71 [13] = true := by decide +kernel
theorem s71_14 : slab false (cut 71 ds0) (share 1 0 deepFar) 71 [14] = true := by decide +kernel
theorem s71_15 : slab false (cut 71 ds0) (share 1 0 deepFar) 71 [15] = true := by decide +kernel
theorem s71_16 : slab false (cut 71 ds0) (share 1 0 deepFar) 71 [16] = true := by decide +kernel
theorem s71_17 : slab false (cut 71 ds0) (share 1 0 deepFar) 71 [17] = true := by decide +kernel
theorem s71_18 : slab false (cut 71 ds0) (share 1 0 deepFar) 71 [18] = true := by decide +kernel
theorem s71_19 : slab false (cut 71 ds0) (share 1 0 deepFar) 71 [19] = true := by decide +kernel
theorem s71_20 : slab false (cut 71 ds0) (share 1 0 deepFar) 71 [20] = true := by decide +kernel
theorem s71_21 : slab false (cut 71 ds0) (share 1 0 deepFar) 71 [21] = true := by decide +kernel
theorem s71_22 : slab false (cut 71 ds0) (share 1 0 deepFar) 71 [22] = true := by decide +kernel
theorem s71_23 : slab false (cut 71 ds0) (share 1 0 deepFar) 71 [23] = true := by decide +kernel
theorem s71_24 : slab false (cut 71 ds0) (share 1 0 deepFar) 71 [24] = true := by decide +kernel
theorem s71_25 : slab false (cut 71 ds0) (share 1 0 deepFar) 71 [25] = true := by decide +kernel
theorem s71_26 : slab false (cut 71 ds0) (share 1 0 deepFar) 71 [26] = true := by decide +kernel
theorem s71_27 : slab false (cut 71 ds0) (share 1 0 deepFar) 71 [27] = true := by decide +kernel
theorem s71_28 : slab false (cut 71 ds0) (share 1 0 deepFar) 71 [28] = true := by decide +kernel
theorem s71_29 : slab false (cut 71 ds0) (share 1 0 deepFar) 71 [29] = true := by decide +kernel
theorem s71_30 : slab false (cut 71 ds0) (share 1 0 deepFar) 71 [30] = true := by decide +kernel
theorem s71_31 : slab false (cut 71 ds0) (share 1 0 deepFar) 71 [31] = true := by decide +kernel
theorem sweep71 : ∀ p < 32, Swept false (cut 71 ds0) deepFar 71 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s71_0)) (.one s71_1)) (.one s71_2)) (.one s71_3)) (.one s71_4)) (.one s71_5)) (.one s71_6)) (.one s71_7)) (.one s71_8)) (.one s71_9)) (.one s71_10)) (.one s71_11)) (.one s71_12)) (.one s71_13)) (.one s71_14)) (.one s71_15)) (.one s71_16)) (.one s71_17)) (.one s71_18)) (.one s71_19)) (.one s71_20)) (.one s71_21)) (.one s71_22)) (.one s71_23)) (.one s71_24)) (.one s71_25)) (.one s71_26)) (.one s71_27)) (.one s71_28)) (.one s71_29)) (.one s71_30)) (.one s71_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 71 ds0) deepFar 71 p) p (Nat.zero_le p) hp
theorem s72_0 : slab false (cut 72 ds0) (share 1 0 deepFar) 72 [0] = true := by decide +kernel
theorem s72_1 : slab false (cut 72 ds0) (share 1 0 deepFar) 72 [1] = true := by decide +kernel
theorem s72_2 : slab false (cut 72 ds0) (share 1 0 deepFar) 72 [2] = true := by decide +kernel
theorem s72_3 : slab false (cut 72 ds0) (share 1 0 deepFar) 72 [3] = true := by decide +kernel
theorem s72_4 : slab false (cut 72 ds0) (share 1 0 deepFar) 72 [4] = true := by decide +kernel
theorem s72_5 : slab false (cut 72 ds0) (share 1 0 deepFar) 72 [5] = true := by decide +kernel
theorem s72_6 : slab false (cut 72 ds0) (share 1 0 deepFar) 72 [6] = true := by decide +kernel
theorem s72_7 : slab false (cut 72 ds0) (share 1 0 deepFar) 72 [7] = true := by decide +kernel
theorem s72_8 : slab false (cut 72 ds0) (share 1 0 deepFar) 72 [8] = true := by decide +kernel
theorem s72_9 : slab false (cut 72 ds0) (share 1 0 deepFar) 72 [9] = true := by decide +kernel
theorem s72_10 : slab false (cut 72 ds0) (share 1 0 deepFar) 72 [10] = true := by decide +kernel
theorem s72_11 : slab false (cut 72 ds0) (share 1 0 deepFar) 72 [11] = true := by decide +kernel
theorem s72_12 : slab false (cut 72 ds0) (share 1 0 deepFar) 72 [12] = true := by decide +kernel
theorem s72_13 : slab false (cut 72 ds0) (share 1 0 deepFar) 72 [13] = true := by decide +kernel
theorem s72_14 : slab false (cut 72 ds0) (share 1 0 deepFar) 72 [14] = true := by decide +kernel
theorem s72_15 : slab false (cut 72 ds0) (share 1 0 deepFar) 72 [15] = true := by decide +kernel
theorem s72_16 : slab false (cut 72 ds0) (share 1 0 deepFar) 72 [16] = true := by decide +kernel
theorem s72_17 : slab false (cut 72 ds0) (share 1 0 deepFar) 72 [17] = true := by decide +kernel
theorem s72_18 : slab false (cut 72 ds0) (share 1 0 deepFar) 72 [18] = true := by decide +kernel
theorem s72_19 : slab false (cut 72 ds0) (share 1 0 deepFar) 72 [19] = true := by decide +kernel
theorem s72_20 : slab false (cut 72 ds0) (share 1 0 deepFar) 72 [20] = true := by decide +kernel
theorem s72_21 : slab false (cut 72 ds0) (share 1 0 deepFar) 72 [21] = true := by decide +kernel
theorem s72_22 : slab false (cut 72 ds0) (share 1 0 deepFar) 72 [22] = true := by decide +kernel
theorem s72_23 : slab false (cut 72 ds0) (share 1 0 deepFar) 72 [23] = true := by decide +kernel
theorem s72_24 : slab false (cut 72 ds0) (share 1 0 deepFar) 72 [24] = true := by decide +kernel
theorem s72_25 : slab false (cut 72 ds0) (share 1 0 deepFar) 72 [25] = true := by decide +kernel
theorem s72_26 : slab false (cut 72 ds0) (share 1 0 deepFar) 72 [26] = true := by decide +kernel
theorem s72_27 : slab false (cut 72 ds0) (share 1 0 deepFar) 72 [27] = true := by decide +kernel
theorem s72_28 : slab false (cut 72 ds0) (share 1 0 deepFar) 72 [28] = true := by decide +kernel
theorem s72_29 : slab false (cut 72 ds0) (share 1 0 deepFar) 72 [29] = true := by decide +kernel
theorem s72_30 : slab false (cut 72 ds0) (share 1 0 deepFar) 72 [30] = true := by decide +kernel
theorem s72_31 : slab false (cut 72 ds0) (share 1 0 deepFar) 72 [31] = true := by decide +kernel
theorem sweep72 : ∀ p < 32, Swept false (cut 72 ds0) deepFar 72 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s72_0)) (.one s72_1)) (.one s72_2)) (.one s72_3)) (.one s72_4)) (.one s72_5)) (.one s72_6)) (.one s72_7)) (.one s72_8)) (.one s72_9)) (.one s72_10)) (.one s72_11)) (.one s72_12)) (.one s72_13)) (.one s72_14)) (.one s72_15)) (.one s72_16)) (.one s72_17)) (.one s72_18)) (.one s72_19)) (.one s72_20)) (.one s72_21)) (.one s72_22)) (.one s72_23)) (.one s72_24)) (.one s72_25)) (.one s72_26)) (.one s72_27)) (.one s72_28)) (.one s72_29)) (.one s72_30)) (.one s72_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 72 ds0) deepFar 72 p) p (Nat.zero_le p) hp

theorem sweeps27 : ∀ e, 70 ≤ e → e < 73 → ∀ p < 32, Swept false (cut e ds0) deepFar e p :=
  rows_add (rows_add (rows_add (rows_none 70) sweep70) sweep71) sweep72

end AsIf.Y0
