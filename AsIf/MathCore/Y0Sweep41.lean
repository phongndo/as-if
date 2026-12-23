import AsIf.MathCore.Y0Far

/-! The sweep of `y0f` from 8 on: the inputs `M*2^(e-20)` for `112 ≤ e < 115`. -/

namespace AsIf.Y0
open MathCore BesselJ

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem s112_0 : slab false (cut 112 ds0) (share 1 0 deepFar) 112 [0] = true := by decide +kernel
theorem s112_1 : slab false (cut 112 ds0) (share 1 0 deepFar) 112 [1] = true := by decide +kernel
theorem s112_2 : slab false (cut 112 ds0) (share 1 0 deepFar) 112 [2] = true := by decide +kernel
theorem s112_3 : slab false (cut 112 ds0) (share 1 0 deepFar) 112 [3] = true := by decide +kernel
theorem s112_4 : slab false (cut 112 ds0) (share 1 0 deepFar) 112 [4] = true := by decide +kernel
theorem s112_5 : slab false (cut 112 ds0) (share 1 0 deepFar) 112 [5] = true := by decide +kernel
theorem s112_6 : slab false (cut 112 ds0) (share 1 0 deepFar) 112 [6] = true := by decide +kernel
theorem s112_7 : slab false (cut 112 ds0) (share 1 0 deepFar) 112 [7] = true := by decide +kernel
theorem s112_8 : slab false (cut 112 ds0) (share 1 0 deepFar) 112 [8] = true := by decide +kernel
theorem s112_9 : slab false (cut 112 ds0) (share 1 0 deepFar) 112 [9] = true := by decide +kernel
theorem s112_10 : slab false (cut 112 ds0) (share 1 0 deepFar) 112 [10] = true := by decide +kernel
theorem s112_11 : slab false (cut 112 ds0) (share 1 0 deepFar) 112 [11] = true := by decide +kernel
theorem s112_12 : slab false (cut 112 ds0) (share 1 0 deepFar) 112 [12] = true := by decide +kernel
theorem s112_13 : slab false (cut 112 ds0) (share 1 0 deepFar) 112 [13] = true := by decide +kernel
theorem s112_14 : slab false (cut 112 ds0) (share 1 0 deepFar) 112 [14] = true := by decide +kernel
theorem s112_15 : slab false (cut 112 ds0) (share 1 0 deepFar) 112 [15] = true := by decide +kernel
theorem s112_16 : slab false (cut 112 ds0) (share 1 0 deepFar) 112 [16] = true := by decide +kernel
theorem s112_17 : slab false (cut 112 ds0) (share 1 0 deepFar) 112 [17] = true := by decide +kernel
theorem s112_18 : slab false (cut 112 ds0) (share 1 0 deepFar) 112 [18] = true := by decide +kernel
theorem s112_19 : slab false (cut 112 ds0) (share 1 0 deepFar) 112 [19] = true := by decide +kernel
theorem s112_20 : slab false (cut 112 ds0) (share 1 0 deepFar) 112 [20] = true := by decide +kernel
theorem s112_21 : slab false (cut 112 ds0) (share 1 0 deepFar) 112 [21] = true := by decide +kernel
theorem s112_22 : slab false (cut 112 ds0) (share 1 0 deepFar) 112 [22] = true := by decide +kernel
theorem s112_23 : slab false (cut 112 ds0) (share 1 0 deepFar) 112 [23] = true := by decide +kernel
theorem s112_24 : slab false (cut 112 ds0) (share 1 0 deepFar) 112 [24] = true := by decide +kernel
theorem s112_25 : slab false (cut 112 ds0) (share 1 0 deepFar) 112 [25] = true := by decide +kernel
theorem s112_26 : slab false (cut 112 ds0) (share 1 0 deepFar) 112 [26] = true := by decide +kernel
theorem s112_27 : slab false (cut 112 ds0) (share 1 0 deepFar) 112 [27] = true := by decide +kernel
theorem s112_28 : slab false (cut 112 ds0) (share 1 0 deepFar) 112 [28] = true := by decide +kernel
theorem s112_29 : slab false (cut 112 ds0) (share 1 0 deepFar) 112 [29] = true := by decide +kernel
theorem s112_30 : slab false (cut 112 ds0) (share 1 0 deepFar) 112 [30] = true := by decide +kernel
theorem s112_31 : slab false (cut 112 ds0) (share 1 0 deepFar) 112 [31] = true := by decide +kernel
theorem sweep112 : ∀ p < 32, Swept false (cut 112 ds0) deepFar 112 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s112_0)) (.one s112_1)) (.one s112_2)) (.one s112_3)) (.one s112_4)) (.one s112_5)) (.one s112_6)) (.one s112_7)) (.one s112_8)) (.one s112_9)) (.one s112_10)) (.one s112_11)) (.one s112_12)) (.one s112_13)) (.one s112_14)) (.one s112_15)) (.one s112_16)) (.one s112_17)) (.one s112_18)) (.one s112_19)) (.one s112_20)) (.one s112_21)) (.one s112_22)) (.one s112_23)) (.one s112_24)) (.one s112_25)) (.one s112_26)) (.one s112_27)) (.one s112_28)) (.one s112_29)) (.one s112_30)) (.one s112_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 112 ds0) deepFar 112 p) p (Nat.zero_le p) hp
theorem s113_0 : slab false (cut 113 ds0) (share 1 0 deepFar) 113 [0] = true := by decide +kernel
theorem s113_1 : slab false (cut 113 ds0) (share 1 0 deepFar) 113 [1] = true := by decide +kernel
theorem s113_2 : slab false (cut 113 ds0) (share 1 0 deepFar) 113 [2] = true := by decide +kernel
theorem s113_3 : slab false (cut 113 ds0) (share 1 0 deepFar) 113 [3] = true := by decide +kernel
theorem s113_4 : slab false (cut 113 ds0) (share 1 0 deepFar) 113 [4] = true := by decide +kernel
theorem s113_5 : slab false (cut 113 ds0) (share 1 0 deepFar) 113 [5] = true := by decide +kernel
theorem s113_6 : slab false (cut 113 ds0) (share 1 0 deepFar) 113 [6] = true := by decide +kernel
theorem s113_7 : slab false (cut 113 ds0) (share 1 0 deepFar) 113 [7] = true := by decide +kernel
theorem s113_8 : slab false (cut 113 ds0) (share 1 0 deepFar) 113 [8] = true := by decide +kernel
theorem s113_9 : slab false (cut 113 ds0) (share 1 0 deepFar) 113 [9] = true := by decide +kernel
theorem s113_10 : slab false (cut 113 ds0) (share 1 0 deepFar) 113 [10] = true := by decide +kernel
theorem s113_11 : slab false (cut 113 ds0) (share 1 0 deepFar) 113 [11] = true := by decide +kernel
theorem s113_12 : slab false (cut 113 ds0) (share 1 0 deepFar) 113 [12] = true := by decide +kernel
theorem s113_13 : slab false (cut 113 ds0) (share 1 0 deepFar) 113 [13] = true := by decide +kernel
theorem s113_14 : slab false (cut 113 ds0) (share 1 0 deepFar) 113 [14] = true := by decide +kernel
theorem s113_15 : slab false (cut 113 ds0) (share 1 0 deepFar) 113 [15] = true := by decide +kernel
theorem s113_16 : slab false (cut 113 ds0) (share 1 0 deepFar) 113 [16] = true := by decide +kernel
theorem s113_17 : slab false (cut 113 ds0) (share 1 0 deepFar) 113 [17] = true := by decide +kernel
theorem s113_18 : slab false (cut 113 ds0) (share 1 0 deepFar) 113 [18] = true := by decide +kernel
theorem s113_19 : slab false (cut 113 ds0) (share 1 0 deepFar) 113 [19] = true := by decide +kernel
theorem s113_20 : slab false (cut 113 ds0) (share 1 0 deepFar) 113 [20] = true := by decide +kernel
theorem s113_21 : slab false (cut 113 ds0) (share 1 0 deepFar) 113 [21] = true := by decide +kernel
theorem s113_22 : slab false (cut 113 ds0) (share 1 0 deepFar) 113 [22] = true := by decide +kernel
theorem s113_23 : slab false (cut 113 ds0) (share 1 0 deepFar) 113 [23] = true := by decide +kernel
theorem s113_24 : slab false (cut 113 ds0) (share 1 0 deepFar) 113 [24] = true := by decide +kernel
theorem s113_25 : slab false (cut 113 ds0) (share 1 0 deepFar) 113 [25] = true := by decide +kernel
theorem s113_26 : slab false (cut 113 ds0) (share 1 0 deepFar) 113 [26] = true := by decide +kernel
theorem s113_27 : slab false (cut 113 ds0) (share 1 0 deepFar) 113 [27] = true := by decide +kernel
theorem s113_28 : slab false (cut 113 ds0) (share 1 0 deepFar) 113 [28] = true := by decide +kernel
theorem s113_29 : slab false (cut 113 ds0) (share 1 0 deepFar) 113 [29] = true := by decide +kernel
theorem s113_30 : slab false (cut 113 ds0) (share 1 0 deepFar) 113 [30] = true := by decide +kernel
theorem s113_31 : slab false (cut 113 ds0) (share 1 0 deepFar) 113 [31] = true := by decide +kernel
theorem sweep113 : ∀ p < 32, Swept false (cut 113 ds0) deepFar 113 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s113_0)) (.one s113_1)) (.one s113_2)) (.one s113_3)) (.one s113_4)) (.one s113_5)) (.one s113_6)) (.one s113_7)) (.one s113_8)) (.one s113_9)) (.one s113_10)) (.one s113_11)) (.one s113_12)) (.one s113_13)) (.one s113_14)) (.one s113_15)) (.one s113_16)) (.one s113_17)) (.one s113_18)) (.one s113_19)) (.one s113_20)) (.one s113_21)) (.one s113_22)) (.one s113_23)) (.one s113_24)) (.one s113_25)) (.one s113_26)) (.one s113_27)) (.one s113_28)) (.one s113_29)) (.one s113_30)) (.one s113_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 113 ds0) deepFar 113 p) p (Nat.zero_le p) hp
theorem s114_0 : slab false (cut 114 ds0) (share 1 0 deepFar) 114 [0] = true := by decide +kernel
theorem s114_1 : slab false (cut 114 ds0) (share 1 0 deepFar) 114 [1] = true := by decide +kernel
theorem s114_2 : slab false (cut 114 ds0) (share 1 0 deepFar) 114 [2] = true := by decide +kernel
theorem s114_3 : slab false (cut 114 ds0) (share 1 0 deepFar) 114 [3] = true := by decide +kernel
theorem s114_4 : slab false (cut 114 ds0) (share 1 0 deepFar) 114 [4] = true := by decide +kernel
theorem s114_5 : slab false (cut 114 ds0) (share 1 0 deepFar) 114 [5] = true := by decide +kernel
theorem s114_6 : slab false (cut 114 ds0) (share 1 0 deepFar) 114 [6] = true := by decide +kernel
theorem s114_7 : slab false (cut 114 ds0) (share 1 0 deepFar) 114 [7] = true := by decide +kernel
theorem s114_8 : slab false (cut 114 ds0) (share 1 0 deepFar) 114 [8] = true := by decide +kernel
theorem s114_9 : slab false (cut 114 ds0) (share 1 0 deepFar) 114 [9] = true := by decide +kernel
theorem s114_10 : slab false (cut 114 ds0) (share 1 0 deepFar) 114 [10] = true := by decide +kernel
theorem s114_11 : slab false (cut 114 ds0) (share 1 0 deepFar) 114 [11] = true := by decide +kernel
theorem s114_12 : slab false (cut 114 ds0) (share 1 0 deepFar) 114 [12] = true := by decide +kernel
theorem s114_13 : slab false (cut 114 ds0) (share 1 0 deepFar) 114 [13] = true := by decide +kernel
theorem s114_14 : slab false (cut 114 ds0) (share 1 0 deepFar) 114 [14] = true := by decide +kernel
theorem s114_15 : slab false (cut 114 ds0) (share 1 0 deepFar) 114 [15] = true := by decide +kernel
theorem s114_16 : slab false (cut 114 ds0) (share 1 0 deepFar) 114 [16] = true := by decide +kernel
theorem s114_17 : slab false (cut 114 ds0) (share 1 0 deepFar) 114 [17] = true := by decide +kernel
theorem s114_18 : slab false (cut 114 ds0) (share 1 0 deepFar) 114 [18] = true := by decide +kernel
theorem s114_19 : slab false (cut 114 ds0) (share 1 0 deepFar) 114 [19] = true := by decide +kernel
theorem s114_20 : slab false (cut 114 ds0) (share 1 0 deepFar) 114 [20] = true := by decide +kernel
theorem s114_21 : slab false (cut 114 ds0) (share 1 0 deepFar) 114 [21] = true := by decide +kernel
theorem s114_22 : slab false (cut 114 ds0) (share 1 0 deepFar) 114 [22] = true := by decide +kernel
theorem s114_23 : slab false (cut 114 ds0) (share 1 0 deepFar) 114 [23] = true := by decide +kernel
theorem s114_24 : slab false (cut 114 ds0) (share 1 0 deepFar) 114 [24] = true := by decide +kernel
theorem s114_25 : slab false (cut 114 ds0) (share 1 0 deepFar) 114 [25] = true := by decide +kernel
theorem s114_26 : slab false (cut 114 ds0) (share 1 0 deepFar) 114 [26] = true := by decide +kernel
theorem s114_27 : slab false (cut 114 ds0) (share 1 0 deepFar) 114 [27] = true := by decide +kernel
theorem s114_28 : slab false (cut 114 ds0) (share 1 0 deepFar) 114 [28] = true := by decide +kernel
theorem s114_29 : slab false (cut 114 ds0) (share 1 0 deepFar) 114 [29] = true := by decide +kernel
theorem s114_30 : slab false (cut 114 ds0) (share 1 0 deepFar) 114 [30] = true := by decide +kernel
theorem s114_31 : slab false (cut 114 ds0) (share 1 0 deepFar) 114 [31] = true := by decide +kernel
theorem sweep114 : ∀ p < 32, Swept false (cut 114 ds0) deepFar 114 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s114_0)) (.one s114_1)) (.one s114_2)) (.one s114_3)) (.one s114_4)) (.one s114_5)) (.one s114_6)) (.one s114_7)) (.one s114_8)) (.one s114_9)) (.one s114_10)) (.one s114_11)) (.one s114_12)) (.one s114_13)) (.one s114_14)) (.one s114_15)) (.one s114_16)) (.one s114_17)) (.one s114_18)) (.one s114_19)) (.one s114_20)) (.one s114_21)) (.one s114_22)) (.one s114_23)) (.one s114_24)) (.one s114_25)) (.one s114_26)) (.one s114_27)) (.one s114_28)) (.one s114_29)) (.one s114_30)) (.one s114_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 114 ds0) deepFar 114 p) p (Nat.zero_le p) hp

theorem sweeps41 : ∀ e, 112 ≤ e → e < 115 → ∀ p < 32, Swept false (cut e ds0) deepFar e p :=
  rows_add (rows_add (rows_add (rows_none 112) sweep112) sweep113) sweep114

end AsIf.Y0
