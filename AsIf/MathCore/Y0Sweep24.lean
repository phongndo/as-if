import AsIf.MathCore.Y0Far

/-! The sweep of `y0f` from 8 on: the inputs `M*2^(e-20)` for `61 ≤ e < 64`. -/

namespace AsIf.Y0
open MathCore BesselJ

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem s61_0 : slab false (cut 61 ds0) (share 1 0 deepFar) 61 [0] = true := by decide +kernel
theorem s61_1 : slab false (cut 61 ds0) (share 1 0 deepFar) 61 [1] = true := by decide +kernel
theorem s61_2 : slab false (cut 61 ds0) (share 1 0 deepFar) 61 [2] = true := by decide +kernel
theorem s61_3 : slab false (cut 61 ds0) (share 1 0 deepFar) 61 [3] = true := by decide +kernel
theorem s61_4 : slab false (cut 61 ds0) (share 1 0 deepFar) 61 [4] = true := by decide +kernel
theorem s61_5 : slab false (cut 61 ds0) (share 1 0 deepFar) 61 [5] = true := by decide +kernel
theorem s61_6 : slab false (cut 61 ds0) (share 1 0 deepFar) 61 [6] = true := by decide +kernel
theorem s61_7 : slab false (cut 61 ds0) (share 1 0 deepFar) 61 [7] = true := by decide +kernel
theorem s61_8 : slab false (cut 61 ds0) (share 1 0 deepFar) 61 [8] = true := by decide +kernel
theorem s61_9 : slab false (cut 61 ds0) (share 1 0 deepFar) 61 [9] = true := by decide +kernel
theorem s61_10 : slab false (cut 61 ds0) (share 1 0 deepFar) 61 [10] = true := by decide +kernel
theorem s61_11 : slab false (cut 61 ds0) (share 1 0 deepFar) 61 [11] = true := by decide +kernel
theorem s61_12 : slab false (cut 61 ds0) (share 1 0 deepFar) 61 [12] = true := by decide +kernel
theorem s61_13 : slab false (cut 61 ds0) (share 1 0 deepFar) 61 [13] = true := by decide +kernel
theorem s61_14 : slab false (cut 61 ds0) (share 1 0 deepFar) 61 [14] = true := by decide +kernel
theorem s61_15 : slab false (cut 61 ds0) (share 1 0 deepFar) 61 [15] = true := by decide +kernel
theorem s61_16 : slab false (cut 61 ds0) (share 1 0 deepFar) 61 [16] = true := by decide +kernel
theorem s61_17 : slab false (cut 61 ds0) (share 1 0 deepFar) 61 [17] = true := by decide +kernel
theorem s61_18 : slab false (cut 61 ds0) (share 1 0 deepFar) 61 [18] = true := by decide +kernel
theorem s61_19 : slab false (cut 61 ds0) (share 1 0 deepFar) 61 [19] = true := by decide +kernel
theorem s61_20 : slab false (cut 61 ds0) (share 1 0 deepFar) 61 [20] = true := by decide +kernel
theorem s61_21 : slab false (cut 61 ds0) (share 1 0 deepFar) 61 [21] = true := by decide +kernel
theorem s61_22 : slab false (cut 61 ds0) (share 1 0 deepFar) 61 [22] = true := by decide +kernel
theorem s61_23 : slab false (cut 61 ds0) (share 1 0 deepFar) 61 [23] = true := by decide +kernel
theorem s61_24 : slab false (cut 61 ds0) (share 1 0 deepFar) 61 [24] = true := by decide +kernel
theorem s61_25 : slab false (cut 61 ds0) (share 1 0 deepFar) 61 [25] = true := by decide +kernel
theorem s61_26 : slab false (cut 61 ds0) (share 1 0 deepFar) 61 [26] = true := by decide +kernel
theorem s61_27 : slab false (cut 61 ds0) (share 1 0 deepFar) 61 [27] = true := by decide +kernel
theorem s61_28 : slab false (cut 61 ds0) (share 1 0 deepFar) 61 [28] = true := by decide +kernel
theorem s61_29 : slab false (cut 61 ds0) (share 1 0 deepFar) 61 [29] = true := by decide +kernel
theorem s61_30 : slab false (cut 61 ds0) (share 1 0 deepFar) 61 [30] = true := by decide +kernel
theorem s61_31 : slab false (cut 61 ds0) (share 1 0 deepFar) 61 [31] = true := by decide +kernel
theorem sweep61 : ∀ p < 32, Swept false (cut 61 ds0) deepFar 61 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s61_0)) (.one s61_1)) (.one s61_2)) (.one s61_3)) (.one s61_4)) (.one s61_5)) (.one s61_6)) (.one s61_7)) (.one s61_8)) (.one s61_9)) (.one s61_10)) (.one s61_11)) (.one s61_12)) (.one s61_13)) (.one s61_14)) (.one s61_15)) (.one s61_16)) (.one s61_17)) (.one s61_18)) (.one s61_19)) (.one s61_20)) (.one s61_21)) (.one s61_22)) (.one s61_23)) (.one s61_24)) (.one s61_25)) (.one s61_26)) (.one s61_27)) (.one s61_28)) (.one s61_29)) (.one s61_30)) (.one s61_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 61 ds0) deepFar 61 p) p (Nat.zero_le p) hp
theorem s62_0 : slab false (cut 62 ds0) (share 1 0 deepFar) 62 [0] = true := by decide +kernel
theorem s62_1 : slab false (cut 62 ds0) (share 1 0 deepFar) 62 [1] = true := by decide +kernel
theorem s62_2 : slab false (cut 62 ds0) (share 1 0 deepFar) 62 [2] = true := by decide +kernel
theorem s62_3 : slab false (cut 62 ds0) (share 1 0 deepFar) 62 [3] = true := by decide +kernel
theorem s62_4 : slab false (cut 62 ds0) (share 1 0 deepFar) 62 [4] = true := by decide +kernel
theorem s62_5 : slab false (cut 62 ds0) (share 1 0 deepFar) 62 [5] = true := by decide +kernel
theorem s62_6 : slab false (cut 62 ds0) (share 1 0 deepFar) 62 [6] = true := by decide +kernel
theorem s62_7 : slab false (cut 62 ds0) (share 1 0 deepFar) 62 [7] = true := by decide +kernel
theorem s62_8 : slab false (cut 62 ds0) (share 1 0 deepFar) 62 [8] = true := by decide +kernel
theorem s62_9 : slab false (cut 62 ds0) (share 1 0 deepFar) 62 [9] = true := by decide +kernel
theorem s62_10 : slab false (cut 62 ds0) (share 1 0 deepFar) 62 [10] = true := by decide +kernel
theorem s62_11 : slab false (cut 62 ds0) (share 1 0 deepFar) 62 [11] = true := by decide +kernel
theorem s62_12 : slab false (cut 62 ds0) (share 1 0 deepFar) 62 [12] = true := by decide +kernel
theorem s62_13 : slab false (cut 62 ds0) (share 1 0 deepFar) 62 [13] = true := by decide +kernel
theorem s62_14 : slab false (cut 62 ds0) (share 1 0 deepFar) 62 [14] = true := by decide +kernel
theorem s62_15 : slab false (cut 62 ds0) (share 1 0 deepFar) 62 [15] = true := by decide +kernel
theorem s62_16 : slab false (cut 62 ds0) (share 1 0 deepFar) 62 [16] = true := by decide +kernel
theorem s62_17 : slab false (cut 62 ds0) (share 1 0 deepFar) 62 [17] = true := by decide +kernel
theorem s62_18 : slab false (cut 62 ds0) (share 1 0 deepFar) 62 [18] = true := by decide +kernel
theorem s62_19 : slab false (cut 62 ds0) (share 1 0 deepFar) 62 [19] = true := by decide +kernel
theorem s62_20 : slab false (cut 62 ds0) (share 1 0 deepFar) 62 [20] = true := by decide +kernel
theorem s62_21 : slab false (cut 62 ds0) (share 1 0 deepFar) 62 [21] = true := by decide +kernel
theorem s62_22 : slab false (cut 62 ds0) (share 1 0 deepFar) 62 [22] = true := by decide +kernel
theorem s62_23 : slab false (cut 62 ds0) (share 1 0 deepFar) 62 [23] = true := by decide +kernel
theorem s62_24 : slab false (cut 62 ds0) (share 1 0 deepFar) 62 [24] = true := by decide +kernel
theorem s62_25 : slab false (cut 62 ds0) (share 1 0 deepFar) 62 [25] = true := by decide +kernel
theorem s62_26 : slab false (cut 62 ds0) (share 1 0 deepFar) 62 [26] = true := by decide +kernel
theorem s62_27 : slab false (cut 62 ds0) (share 1 0 deepFar) 62 [27] = true := by decide +kernel
theorem s62_28 : slab false (cut 62 ds0) (share 1 0 deepFar) 62 [28] = true := by decide +kernel
theorem s62_29 : slab false (cut 62 ds0) (share 1 0 deepFar) 62 [29] = true := by decide +kernel
theorem s62_30 : slab false (cut 62 ds0) (share 1 0 deepFar) 62 [30] = true := by decide +kernel
theorem s62_31 : slab false (cut 62 ds0) (share 1 0 deepFar) 62 [31] = true := by decide +kernel
theorem sweep62 : ∀ p < 32, Swept false (cut 62 ds0) deepFar 62 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s62_0)) (.one s62_1)) (.one s62_2)) (.one s62_3)) (.one s62_4)) (.one s62_5)) (.one s62_6)) (.one s62_7)) (.one s62_8)) (.one s62_9)) (.one s62_10)) (.one s62_11)) (.one s62_12)) (.one s62_13)) (.one s62_14)) (.one s62_15)) (.one s62_16)) (.one s62_17)) (.one s62_18)) (.one s62_19)) (.one s62_20)) (.one s62_21)) (.one s62_22)) (.one s62_23)) (.one s62_24)) (.one s62_25)) (.one s62_26)) (.one s62_27)) (.one s62_28)) (.one s62_29)) (.one s62_30)) (.one s62_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 62 ds0) deepFar 62 p) p (Nat.zero_le p) hp
theorem s63_0 : slab false (cut 63 ds0) (share 1 0 deepFar) 63 [0] = true := by decide +kernel
theorem s63_1 : slab false (cut 63 ds0) (share 1 0 deepFar) 63 [1] = true := by decide +kernel
theorem s63_2 : slab false (cut 63 ds0) (share 1 0 deepFar) 63 [2] = true := by decide +kernel
theorem s63_3 : slab false (cut 63 ds0) (share 1 0 deepFar) 63 [3] = true := by decide +kernel
theorem s63_4 : slab false (cut 63 ds0) (share 1 0 deepFar) 63 [4] = true := by decide +kernel
theorem s63_5 : slab false (cut 63 ds0) (share 1 0 deepFar) 63 [5] = true := by decide +kernel
theorem s63_6 : slab false (cut 63 ds0) (share 1 0 deepFar) 63 [6] = true := by decide +kernel
theorem s63_7 : slab false (cut 63 ds0) (share 1 0 deepFar) 63 [7] = true := by decide +kernel
theorem s63_8 : slab false (cut 63 ds0) (share 1 0 deepFar) 63 [8] = true := by decide +kernel
theorem s63_9 : slab false (cut 63 ds0) (share 1 0 deepFar) 63 [9] = true := by decide +kernel
theorem s63_10 : slab false (cut 63 ds0) (share 1 0 deepFar) 63 [10] = true := by decide +kernel
theorem s63_11 : slab false (cut 63 ds0) (share 1 0 deepFar) 63 [11] = true := by decide +kernel
theorem s63_12 : slab false (cut 63 ds0) (share 1 0 deepFar) 63 [12] = true := by decide +kernel
theorem s63_13 : slab false (cut 63 ds0) (share 1 0 deepFar) 63 [13] = true := by decide +kernel
theorem s63_14 : slab false (cut 63 ds0) (share 1 0 deepFar) 63 [14] = true := by decide +kernel
theorem s63_15 : slab false (cut 63 ds0) (share 1 0 deepFar) 63 [15] = true := by decide +kernel
theorem s63_16 : slab false (cut 63 ds0) (share 1 0 deepFar) 63 [16] = true := by decide +kernel
theorem s63_17 : slab false (cut 63 ds0) (share 1 0 deepFar) 63 [17] = true := by decide +kernel
theorem s63_18 : slab false (cut 63 ds0) (share 1 0 deepFar) 63 [18] = true := by decide +kernel
theorem s63_19 : slab false (cut 63 ds0) (share 1 0 deepFar) 63 [19] = true := by decide +kernel
theorem s63_20 : slab false (cut 63 ds0) (share 1 0 deepFar) 63 [20] = true := by decide +kernel
theorem s63_21 : slab false (cut 63 ds0) (share 1 0 deepFar) 63 [21] = true := by decide +kernel
theorem s63_22 : slab false (cut 63 ds0) (share 1 0 deepFar) 63 [22] = true := by decide +kernel
theorem s63_23 : slab false (cut 63 ds0) (share 1 0 deepFar) 63 [23] = true := by decide +kernel
theorem s63_24 : slab false (cut 63 ds0) (share 1 0 deepFar) 63 [24] = true := by decide +kernel
theorem s63_25 : slab false (cut 63 ds0) (share 1 0 deepFar) 63 [25] = true := by decide +kernel
theorem s63_26 : slab false (cut 63 ds0) (share 1 0 deepFar) 63 [26] = true := by decide +kernel
theorem s63_27 : slab false (cut 63 ds0) (share 1 0 deepFar) 63 [27] = true := by decide +kernel
theorem s63_28 : slab false (cut 63 ds0) (share 1 0 deepFar) 63 [28] = true := by decide +kernel
theorem s63_29 : slab false (cut 63 ds0) (share 1 0 deepFar) 63 [29] = true := by decide +kernel
theorem s63_30 : slab false (cut 63 ds0) (share 1 0 deepFar) 63 [30] = true := by decide +kernel
theorem s63_31 : slab false (cut 63 ds0) (share 1 0 deepFar) 63 [31] = true := by decide +kernel
theorem sweep63 : ∀ p < 32, Swept false (cut 63 ds0) deepFar 63 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s63_0)) (.one s63_1)) (.one s63_2)) (.one s63_3)) (.one s63_4)) (.one s63_5)) (.one s63_6)) (.one s63_7)) (.one s63_8)) (.one s63_9)) (.one s63_10)) (.one s63_11)) (.one s63_12)) (.one s63_13)) (.one s63_14)) (.one s63_15)) (.one s63_16)) (.one s63_17)) (.one s63_18)) (.one s63_19)) (.one s63_20)) (.one s63_21)) (.one s63_22)) (.one s63_23)) (.one s63_24)) (.one s63_25)) (.one s63_26)) (.one s63_27)) (.one s63_28)) (.one s63_29)) (.one s63_30)) (.one s63_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 63 ds0) deepFar 63 p) p (Nat.zero_le p) hp

theorem sweeps24 : ∀ e, 61 ≤ e → e < 64 → ∀ p < 32, Swept false (cut e ds0) deepFar e p :=
  rows_add (rows_add (rows_add (rows_none 61) sweep61) sweep62) sweep63

end AsIf.Y0
