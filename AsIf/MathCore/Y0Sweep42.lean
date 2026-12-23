import AsIf.MathCore.Y0Far

/-! The sweep of `y0f` from 8 on: the inputs `M*2^(e-20)` for `115 ≤ e < 118`. -/

namespace AsIf.Y0
open MathCore BesselJ

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem s115_0 : slab false (cut 115 ds0) (share 1 0 deepFar) 115 [0] = true := by decide +kernel
theorem s115_1 : slab false (cut 115 ds0) (share 1 0 deepFar) 115 [1] = true := by decide +kernel
theorem s115_2 : slab false (cut 115 ds0) (share 1 0 deepFar) 115 [2] = true := by decide +kernel
theorem s115_3 : slab false (cut 115 ds0) (share 1 0 deepFar) 115 [3] = true := by decide +kernel
theorem s115_4 : slab false (cut 115 ds0) (share 1 0 deepFar) 115 [4] = true := by decide +kernel
theorem s115_5 : slab false (cut 115 ds0) (share 1 0 deepFar) 115 [5] = true := by decide +kernel
theorem s115_6 : slab false (cut 115 ds0) (share 1 0 deepFar) 115 [6] = true := by decide +kernel
theorem s115_7 : slab false (cut 115 ds0) (share 1 0 deepFar) 115 [7] = true := by decide +kernel
theorem s115_8 : slab false (cut 115 ds0) (share 1 0 deepFar) 115 [8] = true := by decide +kernel
theorem s115_9 : slab false (cut 115 ds0) (share 1 0 deepFar) 115 [9] = true := by decide +kernel
theorem s115_10 : slab false (cut 115 ds0) (share 1 0 deepFar) 115 [10] = true := by decide +kernel
theorem s115_11 : slab false (cut 115 ds0) (share 1 0 deepFar) 115 [11] = true := by decide +kernel
theorem s115_12 : slab false (cut 115 ds0) (share 1 0 deepFar) 115 [12] = true := by decide +kernel
theorem s115_13 : slab false (cut 115 ds0) (share 1 0 deepFar) 115 [13] = true := by decide +kernel
theorem s115_14 : slab false (cut 115 ds0) (share 1 0 deepFar) 115 [14] = true := by decide +kernel
theorem s115_15 : slab false (cut 115 ds0) (share 1 0 deepFar) 115 [15] = true := by decide +kernel
theorem s115_16 : slab false (cut 115 ds0) (share 1 0 deepFar) 115 [16] = true := by decide +kernel
theorem s115_17 : slab false (cut 115 ds0) (share 1 0 deepFar) 115 [17] = true := by decide +kernel
theorem s115_18 : slab false (cut 115 ds0) (share 1 0 deepFar) 115 [18] = true := by decide +kernel
theorem s115_19 : slab false (cut 115 ds0) (share 1 0 deepFar) 115 [19] = true := by decide +kernel
theorem s115_20 : slab false (cut 115 ds0) (share 1 0 deepFar) 115 [20] = true := by decide +kernel
theorem s115_21 : slab false (cut 115 ds0) (share 1 0 deepFar) 115 [21] = true := by decide +kernel
theorem s115_22 : slab false (cut 115 ds0) (share 1 0 deepFar) 115 [22] = true := by decide +kernel
theorem s115_23 : slab false (cut 115 ds0) (share 1 0 deepFar) 115 [23] = true := by decide +kernel
theorem s115_24 : slab false (cut 115 ds0) (share 1 0 deepFar) 115 [24] = true := by decide +kernel
theorem s115_25 : slab false (cut 115 ds0) (share 1 0 deepFar) 115 [25] = true := by decide +kernel
theorem s115_26 : slab false (cut 115 ds0) (share 1 0 deepFar) 115 [26] = true := by decide +kernel
theorem s115_27 : slab false (cut 115 ds0) (share 1 0 deepFar) 115 [27] = true := by decide +kernel
theorem s115_28 : slab false (cut 115 ds0) (share 1 0 deepFar) 115 [28] = true := by decide +kernel
theorem s115_29 : slab false (cut 115 ds0) (share 1 0 deepFar) 115 [29] = true := by decide +kernel
theorem s115_30 : slab false (cut 115 ds0) (share 1 0 deepFar) 115 [30] = true := by decide +kernel
theorem s115_31 : slab false (cut 115 ds0) (share 1 0 deepFar) 115 [31] = true := by decide +kernel
theorem sweep115 : ∀ p < 32, Swept false (cut 115 ds0) deepFar 115 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s115_0)) (.one s115_1)) (.one s115_2)) (.one s115_3)) (.one s115_4)) (.one s115_5)) (.one s115_6)) (.one s115_7)) (.one s115_8)) (.one s115_9)) (.one s115_10)) (.one s115_11)) (.one s115_12)) (.one s115_13)) (.one s115_14)) (.one s115_15)) (.one s115_16)) (.one s115_17)) (.one s115_18)) (.one s115_19)) (.one s115_20)) (.one s115_21)) (.one s115_22)) (.one s115_23)) (.one s115_24)) (.one s115_25)) (.one s115_26)) (.one s115_27)) (.one s115_28)) (.one s115_29)) (.one s115_30)) (.one s115_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 115 ds0) deepFar 115 p) p (Nat.zero_le p) hp
theorem s116_0 : slab false (cut 116 ds0) (share 1 0 deepFar) 116 [0] = true := by decide +kernel
theorem s116_1 : slab false (cut 116 ds0) (share 1 0 deepFar) 116 [1] = true := by decide +kernel
theorem s116_2 : slab false (cut 116 ds0) (share 1 0 deepFar) 116 [2] = true := by decide +kernel
theorem s116_3 : slab false (cut 116 ds0) (share 1 0 deepFar) 116 [3] = true := by decide +kernel
theorem s116_4 : slab false (cut 116 ds0) (share 1 0 deepFar) 116 [4] = true := by decide +kernel
theorem s116_5 : slab false (cut 116 ds0) (share 1 0 deepFar) 116 [5] = true := by decide +kernel
theorem s116_6 : slab false (cut 116 ds0) (share 1 0 deepFar) 116 [6] = true := by decide +kernel
theorem s116_7 : slab false (cut 116 ds0) (share 1 0 deepFar) 116 [7] = true := by decide +kernel
theorem s116_8 : slab false (cut 116 ds0) (share 1 0 deepFar) 116 [8] = true := by decide +kernel
theorem s116_9 : slab false (cut 116 ds0) (share 1 0 deepFar) 116 [9] = true := by decide +kernel
theorem s116_10 : slab false (cut 116 ds0) (share 1 0 deepFar) 116 [10] = true := by decide +kernel
theorem s116_11 : slab false (cut 116 ds0) (share 1 0 deepFar) 116 [11] = true := by decide +kernel
theorem s116_12 : slab false (cut 116 ds0) (share 1 0 deepFar) 116 [12] = true := by decide +kernel
theorem s116_13 : slab false (cut 116 ds0) (share 1 0 deepFar) 116 [13] = true := by decide +kernel
theorem s116_14 : slab false (cut 116 ds0) (share 1 0 deepFar) 116 [14] = true := by decide +kernel
theorem s116_15 : slab false (cut 116 ds0) (share 1 0 deepFar) 116 [15] = true := by decide +kernel
theorem s116_16 : slab false (cut 116 ds0) (share 1 0 deepFar) 116 [16] = true := by decide +kernel
theorem s116_17 : slab false (cut 116 ds0) (share 1 0 deepFar) 116 [17] = true := by decide +kernel
theorem s116_18 : slab false (cut 116 ds0) (share 1 0 deepFar) 116 [18] = true := by decide +kernel
theorem s116_19 : slab false (cut 116 ds0) (share 1 0 deepFar) 116 [19] = true := by decide +kernel
theorem s116_20 : slab false (cut 116 ds0) (share 1 0 deepFar) 116 [20] = true := by decide +kernel
theorem s116_21 : slab false (cut 116 ds0) (share 1 0 deepFar) 116 [21] = true := by decide +kernel
theorem s116_22 : slab false (cut 116 ds0) (share 1 0 deepFar) 116 [22] = true := by decide +kernel
theorem s116_23 : slab false (cut 116 ds0) (share 1 0 deepFar) 116 [23] = true := by decide +kernel
theorem s116_24 : slab false (cut 116 ds0) (share 1 0 deepFar) 116 [24] = true := by decide +kernel
theorem s116_25 : slab false (cut 116 ds0) (share 1 0 deepFar) 116 [25] = true := by decide +kernel
theorem s116_26 : slab false (cut 116 ds0) (share 1 0 deepFar) 116 [26] = true := by decide +kernel
theorem s116_27 : slab false (cut 116 ds0) (share 1 0 deepFar) 116 [27] = true := by decide +kernel
theorem s116_28 : slab false (cut 116 ds0) (share 1 0 deepFar) 116 [28] = true := by decide +kernel
theorem s116_29 : slab false (cut 116 ds0) (share 1 0 deepFar) 116 [29] = true := by decide +kernel
theorem s116_30 : slab false (cut 116 ds0) (share 1 0 deepFar) 116 [30] = true := by decide +kernel
theorem s116_31 : slab false (cut 116 ds0) (share 1 0 deepFar) 116 [31] = true := by decide +kernel
theorem sweep116 : ∀ p < 32, Swept false (cut 116 ds0) deepFar 116 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s116_0)) (.one s116_1)) (.one s116_2)) (.one s116_3)) (.one s116_4)) (.one s116_5)) (.one s116_6)) (.one s116_7)) (.one s116_8)) (.one s116_9)) (.one s116_10)) (.one s116_11)) (.one s116_12)) (.one s116_13)) (.one s116_14)) (.one s116_15)) (.one s116_16)) (.one s116_17)) (.one s116_18)) (.one s116_19)) (.one s116_20)) (.one s116_21)) (.one s116_22)) (.one s116_23)) (.one s116_24)) (.one s116_25)) (.one s116_26)) (.one s116_27)) (.one s116_28)) (.one s116_29)) (.one s116_30)) (.one s116_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 116 ds0) deepFar 116 p) p (Nat.zero_le p) hp
theorem s117_0 : slab false (cut 117 ds0) (share 1 0 deepFar) 117 [0] = true := by decide +kernel
theorem s117_1 : slab false (cut 117 ds0) (share 1 0 deepFar) 117 [1] = true := by decide +kernel
theorem s117_2 : slab false (cut 117 ds0) (share 1 0 deepFar) 117 [2] = true := by decide +kernel
theorem s117_3 : slab false (cut 117 ds0) (share 1 0 deepFar) 117 [3] = true := by decide +kernel
theorem s117_4 : slab false (cut 117 ds0) (share 1 0 deepFar) 117 [4] = true := by decide +kernel
theorem s117_5 : slab false (cut 117 ds0) (share 1 0 deepFar) 117 [5] = true := by decide +kernel
theorem s117_6 : slab false (cut 117 ds0) (share 1 0 deepFar) 117 [6] = true := by decide +kernel
theorem s117_7 : slab false (cut 117 ds0) (share 1 0 deepFar) 117 [7] = true := by decide +kernel
theorem s117_8 : slab false (cut 117 ds0) (share 1 0 deepFar) 117 [8] = true := by decide +kernel
theorem s117_9 : slab false (cut 117 ds0) (share 1 0 deepFar) 117 [9] = true := by decide +kernel
theorem s117_10 : slab false (cut 117 ds0) (share 1 0 deepFar) 117 [10] = true := by decide +kernel
theorem s117_11 : slab false (cut 117 ds0) (share 1 0 deepFar) 117 [11] = true := by decide +kernel
theorem s117_12 : slab false (cut 117 ds0) (share 1 0 deepFar) 117 [12] = true := by decide +kernel
theorem s117_13 : slab false (cut 117 ds0) (share 1 0 deepFar) 117 [13] = true := by decide +kernel
theorem s117_14 : slab false (cut 117 ds0) (share 1 0 deepFar) 117 [14] = true := by decide +kernel
theorem s117_15 : slab false (cut 117 ds0) (share 1 0 deepFar) 117 [15] = true := by decide +kernel
theorem s117_16 : slab false (cut 117 ds0) (share 1 0 deepFar) 117 [16] = true := by decide +kernel
theorem s117_17 : slab false (cut 117 ds0) (share 1 0 deepFar) 117 [17] = true := by decide +kernel
theorem s117_18 : slab false (cut 117 ds0) (share 1 0 deepFar) 117 [18] = true := by decide +kernel
theorem s117_19 : slab false (cut 117 ds0) (share 1 0 deepFar) 117 [19] = true := by decide +kernel
theorem s117_20 : slab false (cut 117 ds0) (share 1 0 deepFar) 117 [20] = true := by decide +kernel
theorem s117_21 : slab false (cut 117 ds0) (share 1 0 deepFar) 117 [21] = true := by decide +kernel
theorem s117_22 : slab false (cut 117 ds0) (share 1 0 deepFar) 117 [22] = true := by decide +kernel
theorem s117_23 : slab false (cut 117 ds0) (share 1 0 deepFar) 117 [23] = true := by decide +kernel
theorem s117_24 : slab false (cut 117 ds0) (share 1 0 deepFar) 117 [24] = true := by decide +kernel
theorem s117_25 : slab false (cut 117 ds0) (share 1 0 deepFar) 117 [25] = true := by decide +kernel
theorem s117_26 : slab false (cut 117 ds0) (share 1 0 deepFar) 117 [26] = true := by decide +kernel
theorem s117_27 : slab false (cut 117 ds0) (share 1 0 deepFar) 117 [27] = true := by decide +kernel
theorem s117_28 : slab false (cut 117 ds0) (share 1 0 deepFar) 117 [28] = true := by decide +kernel
theorem s117_29 : slab false (cut 117 ds0) (share 1 0 deepFar) 117 [29] = true := by decide +kernel
theorem s117_30 : slab false (cut 117 ds0) (share 1 0 deepFar) 117 [30] = true := by decide +kernel
theorem s117_31 : slab false (cut 117 ds0) (share 1 0 deepFar) 117 [31] = true := by decide +kernel
theorem sweep117 : ∀ p < 32, Swept false (cut 117 ds0) deepFar 117 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s117_0)) (.one s117_1)) (.one s117_2)) (.one s117_3)) (.one s117_4)) (.one s117_5)) (.one s117_6)) (.one s117_7)) (.one s117_8)) (.one s117_9)) (.one s117_10)) (.one s117_11)) (.one s117_12)) (.one s117_13)) (.one s117_14)) (.one s117_15)) (.one s117_16)) (.one s117_17)) (.one s117_18)) (.one s117_19)) (.one s117_20)) (.one s117_21)) (.one s117_22)) (.one s117_23)) (.one s117_24)) (.one s117_25)) (.one s117_26)) (.one s117_27)) (.one s117_28)) (.one s117_29)) (.one s117_30)) (.one s117_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 117 ds0) deepFar 117 p) p (Nat.zero_le p) hp

theorem sweeps42 : ∀ e, 115 ≤ e → e < 118 → ∀ p < 32, Swept false (cut e ds0) deepFar e p :=
  rows_add (rows_add (rows_add (rows_none 115) sweep115) sweep116) sweep117

end AsIf.Y0
