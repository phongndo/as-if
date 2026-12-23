import AsIf.MathCore.Y0Far

/-! The sweep of `y0f` from 8 on: the inputs `M*2^(e-20)` for `103 ≤ e < 106`. -/

namespace AsIf.Y0
open MathCore BesselJ

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem s103_0 : slab false (cut 103 ds0) (share 1 0 deepFar) 103 [0] = true := by decide +kernel
theorem s103_1 : slab false (cut 103 ds0) (share 1 0 deepFar) 103 [1] = true := by decide +kernel
theorem s103_2 : slab false (cut 103 ds0) (share 1 0 deepFar) 103 [2] = true := by decide +kernel
theorem s103_3 : slab false (cut 103 ds0) (share 1 0 deepFar) 103 [3] = true := by decide +kernel
theorem s103_4 : slab false (cut 103 ds0) (share 1 0 deepFar) 103 [4] = true := by decide +kernel
theorem s103_5 : slab false (cut 103 ds0) (share 1 0 deepFar) 103 [5] = true := by decide +kernel
theorem s103_6 : slab false (cut 103 ds0) (share 1 0 deepFar) 103 [6] = true := by decide +kernel
theorem s103_7 : slab false (cut 103 ds0) (share 1 0 deepFar) 103 [7] = true := by decide +kernel
theorem s103_8 : slab false (cut 103 ds0) (share 1 0 deepFar) 103 [8] = true := by decide +kernel
theorem s103_9 : slab false (cut 103 ds0) (share 1 0 deepFar) 103 [9] = true := by decide +kernel
theorem s103_10 : slab false (cut 103 ds0) (share 1 0 deepFar) 103 [10] = true := by decide +kernel
theorem s103_11 : slab false (cut 103 ds0) (share 1 0 deepFar) 103 [11] = true := by decide +kernel
theorem s103_12 : slab false (cut 103 ds0) (share 1 0 deepFar) 103 [12] = true := by decide +kernel
theorem s103_13 : slab false (cut 103 ds0) (share 1 0 deepFar) 103 [13] = true := by decide +kernel
theorem s103_14 : slab false (cut 103 ds0) (share 1 0 deepFar) 103 [14] = true := by decide +kernel
theorem s103_15 : slab false (cut 103 ds0) (share 1 0 deepFar) 103 [15] = true := by decide +kernel
theorem s103_16 : slab false (cut 103 ds0) (share 1 0 deepFar) 103 [16] = true := by decide +kernel
theorem s103_17 : slab false (cut 103 ds0) (share 1 0 deepFar) 103 [17] = true := by decide +kernel
theorem s103_18 : slab false (cut 103 ds0) (share 1 0 deepFar) 103 [18] = true := by decide +kernel
theorem s103_19 : slab false (cut 103 ds0) (share 1 0 deepFar) 103 [19] = true := by decide +kernel
theorem s103_20 : slab false (cut 103 ds0) (share 1 0 deepFar) 103 [20] = true := by decide +kernel
theorem s103_21 : slab false (cut 103 ds0) (share 1 0 deepFar) 103 [21] = true := by decide +kernel
theorem s103_22 : slab false (cut 103 ds0) (share 1 0 deepFar) 103 [22] = true := by decide +kernel
theorem s103_23 : slab false (cut 103 ds0) (share 1 0 deepFar) 103 [23] = true := by decide +kernel
theorem s103_24 : slab false (cut 103 ds0) (share 1 0 deepFar) 103 [24] = true := by decide +kernel
theorem s103_25 : slab false (cut 103 ds0) (share 1 0 deepFar) 103 [25] = true := by decide +kernel
theorem s103_26 : slab false (cut 103 ds0) (share 1 0 deepFar) 103 [26] = true := by decide +kernel
theorem s103_27 : slab false (cut 103 ds0) (share 1 0 deepFar) 103 [27] = true := by decide +kernel
theorem s103_28 : slab false (cut 103 ds0) (share 1 0 deepFar) 103 [28] = true := by decide +kernel
theorem s103_29 : slab false (cut 103 ds0) (share 1 0 deepFar) 103 [29] = true := by decide +kernel
theorem s103_30 : slab false (cut 103 ds0) (share 1 0 deepFar) 103 [30] = true := by decide +kernel
theorem s103_31 : slab false (cut 103 ds0) (share 1 0 deepFar) 103 [31] = true := by decide +kernel
theorem sweep103 : ∀ p < 32, Swept false (cut 103 ds0) deepFar 103 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s103_0)) (.one s103_1)) (.one s103_2)) (.one s103_3)) (.one s103_4)) (.one s103_5)) (.one s103_6)) (.one s103_7)) (.one s103_8)) (.one s103_9)) (.one s103_10)) (.one s103_11)) (.one s103_12)) (.one s103_13)) (.one s103_14)) (.one s103_15)) (.one s103_16)) (.one s103_17)) (.one s103_18)) (.one s103_19)) (.one s103_20)) (.one s103_21)) (.one s103_22)) (.one s103_23)) (.one s103_24)) (.one s103_25)) (.one s103_26)) (.one s103_27)) (.one s103_28)) (.one s103_29)) (.one s103_30)) (.one s103_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 103 ds0) deepFar 103 p) p (Nat.zero_le p) hp
theorem s104_0 : slab false (cut 104 ds0) (share 1 0 deepFar) 104 [0] = true := by decide +kernel
theorem s104_1 : slab false (cut 104 ds0) (share 1 0 deepFar) 104 [1] = true := by decide +kernel
theorem s104_2 : slab false (cut 104 ds0) (share 1 0 deepFar) 104 [2] = true := by decide +kernel
theorem s104_3 : slab false (cut 104 ds0) (share 1 0 deepFar) 104 [3] = true := by decide +kernel
theorem s104_4 : slab false (cut 104 ds0) (share 1 0 deepFar) 104 [4] = true := by decide +kernel
theorem s104_5 : slab false (cut 104 ds0) (share 1 0 deepFar) 104 [5] = true := by decide +kernel
theorem s104_6 : slab false (cut 104 ds0) (share 1 0 deepFar) 104 [6] = true := by decide +kernel
theorem s104_7 : slab false (cut 104 ds0) (share 1 0 deepFar) 104 [7] = true := by decide +kernel
theorem s104_8 : slab false (cut 104 ds0) (share 1 0 deepFar) 104 [8] = true := by decide +kernel
theorem s104_9 : slab false (cut 104 ds0) (share 1 0 deepFar) 104 [9] = true := by decide +kernel
theorem s104_10 : slab false (cut 104 ds0) (share 1 0 deepFar) 104 [10] = true := by decide +kernel
theorem s104_11 : slab false (cut 104 ds0) (share 1 0 deepFar) 104 [11] = true := by decide +kernel
theorem s104_12 : slab false (cut 104 ds0) (share 1 0 deepFar) 104 [12] = true := by decide +kernel
theorem s104_13 : slab false (cut 104 ds0) (share 1 0 deepFar) 104 [13] = true := by decide +kernel
theorem s104_14 : slab false (cut 104 ds0) (share 1 0 deepFar) 104 [14] = true := by decide +kernel
theorem s104_15 : slab false (cut 104 ds0) (share 1 0 deepFar) 104 [15] = true := by decide +kernel
theorem s104_16 : slab false (cut 104 ds0) (share 1 0 deepFar) 104 [16] = true := by decide +kernel
theorem s104_17 : slab false (cut 104 ds0) (share 1 0 deepFar) 104 [17] = true := by decide +kernel
theorem s104_18 : slab false (cut 104 ds0) (share 1 0 deepFar) 104 [18] = true := by decide +kernel
theorem s104_19 : slab false (cut 104 ds0) (share 1 0 deepFar) 104 [19] = true := by decide +kernel
theorem s104_20 : slab false (cut 104 ds0) (share 1 0 deepFar) 104 [20] = true := by decide +kernel
theorem s104_21 : slab false (cut 104 ds0) (share 1 0 deepFar) 104 [21] = true := by decide +kernel
theorem s104_22 : slab false (cut 104 ds0) (share 1 0 deepFar) 104 [22] = true := by decide +kernel
theorem s104_23 : slab false (cut 104 ds0) (share 1 0 deepFar) 104 [23] = true := by decide +kernel
theorem s104_24 : slab false (cut 104 ds0) (share 1 0 deepFar) 104 [24] = true := by decide +kernel
theorem s104_25 : slab false (cut 104 ds0) (share 1 0 deepFar) 104 [25] = true := by decide +kernel
theorem s104_26 : slab false (cut 104 ds0) (share 1 0 deepFar) 104 [26] = true := by decide +kernel
theorem s104_27 : slab false (cut 104 ds0) (share 1 0 deepFar) 104 [27] = true := by decide +kernel
theorem s104_28 : slab false (cut 104 ds0) (share 1 0 deepFar) 104 [28] = true := by decide +kernel
theorem s104_29 : slab false (cut 104 ds0) (share 1 0 deepFar) 104 [29] = true := by decide +kernel
theorem s104_30 : slab false (cut 104 ds0) (share 1 0 deepFar) 104 [30] = true := by decide +kernel
theorem s104_31 : slab false (cut 104 ds0) (share 1 0 deepFar) 104 [31] = true := by decide +kernel
theorem sweep104 : ∀ p < 32, Swept false (cut 104 ds0) deepFar 104 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s104_0)) (.one s104_1)) (.one s104_2)) (.one s104_3)) (.one s104_4)) (.one s104_5)) (.one s104_6)) (.one s104_7)) (.one s104_8)) (.one s104_9)) (.one s104_10)) (.one s104_11)) (.one s104_12)) (.one s104_13)) (.one s104_14)) (.one s104_15)) (.one s104_16)) (.one s104_17)) (.one s104_18)) (.one s104_19)) (.one s104_20)) (.one s104_21)) (.one s104_22)) (.one s104_23)) (.one s104_24)) (.one s104_25)) (.one s104_26)) (.one s104_27)) (.one s104_28)) (.one s104_29)) (.one s104_30)) (.one s104_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 104 ds0) deepFar 104 p) p (Nat.zero_le p) hp
theorem s105_0 : slab false (cut 105 ds0) (share 1 0 deepFar) 105 [0] = true := by decide +kernel
theorem s105_1 : slab false (cut 105 ds0) (share 1 0 deepFar) 105 [1] = true := by decide +kernel
theorem s105_2 : slab false (cut 105 ds0) (share 1 0 deepFar) 105 [2] = true := by decide +kernel
theorem s105_3 : slab false (cut 105 ds0) (share 1 0 deepFar) 105 [3] = true := by decide +kernel
theorem s105_4 : slab false (cut 105 ds0) (share 1 0 deepFar) 105 [4] = true := by decide +kernel
theorem s105_5 : slab false (cut 105 ds0) (share 1 0 deepFar) 105 [5] = true := by decide +kernel
theorem s105_6 : slab false (cut 105 ds0) (share 1 0 deepFar) 105 [6] = true := by decide +kernel
theorem s105_7 : slab false (cut 105 ds0) (share 1 0 deepFar) 105 [7] = true := by decide +kernel
theorem s105_8 : slab false (cut 105 ds0) (share 1 0 deepFar) 105 [8] = true := by decide +kernel
theorem s105_9 : slab false (cut 105 ds0) (share 1 0 deepFar) 105 [9] = true := by decide +kernel
theorem s105_10 : slab false (cut 105 ds0) (share 1 0 deepFar) 105 [10] = true := by decide +kernel
theorem s105_11 : slab false (cut 105 ds0) (share 1 0 deepFar) 105 [11] = true := by decide +kernel
theorem s105_12 : slab false (cut 105 ds0) (share 1 0 deepFar) 105 [12] = true := by decide +kernel
theorem s105_13 : slab false (cut 105 ds0) (share 1 0 deepFar) 105 [13] = true := by decide +kernel
theorem s105_14 : slab false (cut 105 ds0) (share 1 0 deepFar) 105 [14] = true := by decide +kernel
theorem s105_15 : slab false (cut 105 ds0) (share 1 0 deepFar) 105 [15] = true := by decide +kernel
theorem s105_16 : slab false (cut 105 ds0) (share 1 0 deepFar) 105 [16] = true := by decide +kernel
theorem s105_17 : slab false (cut 105 ds0) (share 1 0 deepFar) 105 [17] = true := by decide +kernel
theorem s105_18 : slab false (cut 105 ds0) (share 1 0 deepFar) 105 [18] = true := by decide +kernel
theorem s105_19 : slab false (cut 105 ds0) (share 1 0 deepFar) 105 [19] = true := by decide +kernel
theorem s105_20 : slab false (cut 105 ds0) (share 1 0 deepFar) 105 [20] = true := by decide +kernel
theorem s105_21 : slab false (cut 105 ds0) (share 1 0 deepFar) 105 [21] = true := by decide +kernel
theorem s105_22 : slab false (cut 105 ds0) (share 1 0 deepFar) 105 [22] = true := by decide +kernel
theorem s105_23 : slab false (cut 105 ds0) (share 1 0 deepFar) 105 [23] = true := by decide +kernel
theorem s105_24 : slab false (cut 105 ds0) (share 1 0 deepFar) 105 [24] = true := by decide +kernel
theorem s105_25 : slab false (cut 105 ds0) (share 1 0 deepFar) 105 [25] = true := by decide +kernel
theorem s105_26 : slab false (cut 105 ds0) (share 1 0 deepFar) 105 [26] = true := by decide +kernel
theorem s105_27 : slab false (cut 105 ds0) (share 1 0 deepFar) 105 [27] = true := by decide +kernel
theorem s105_28 : slab false (cut 105 ds0) (share 1 0 deepFar) 105 [28] = true := by decide +kernel
theorem s105_29 : slab false (cut 105 ds0) (share 1 0 deepFar) 105 [29] = true := by decide +kernel
theorem s105_30 : slab false (cut 105 ds0) (share 1 0 deepFar) 105 [30] = true := by decide +kernel
theorem s105_31 : slab false (cut 105 ds0) (share 1 0 deepFar) 105 [31] = true := by decide +kernel
theorem sweep105 : ∀ p < 32, Swept false (cut 105 ds0) deepFar 105 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s105_0)) (.one s105_1)) (.one s105_2)) (.one s105_3)) (.one s105_4)) (.one s105_5)) (.one s105_6)) (.one s105_7)) (.one s105_8)) (.one s105_9)) (.one s105_10)) (.one s105_11)) (.one s105_12)) (.one s105_13)) (.one s105_14)) (.one s105_15)) (.one s105_16)) (.one s105_17)) (.one s105_18)) (.one s105_19)) (.one s105_20)) (.one s105_21)) (.one s105_22)) (.one s105_23)) (.one s105_24)) (.one s105_25)) (.one s105_26)) (.one s105_27)) (.one s105_28)) (.one s105_29)) (.one s105_30)) (.one s105_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 105 ds0) deepFar 105 p) p (Nat.zero_le p) hp

theorem sweeps38 : ∀ e, 103 ≤ e → e < 106 → ∀ p < 32, Swept false (cut e ds0) deepFar e p :=
  rows_add (rows_add (rows_add (rows_none 103) sweep103) sweep104) sweep105

end AsIf.Y0
