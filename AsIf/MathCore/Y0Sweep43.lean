import AsIf.MathCore.Y0Far

/-! The sweep of `y0f` from 8 on: the inputs `M*2^(e-20)` for `118 ≤ e < 121`. -/

namespace AsIf.Y0
open MathCore BesselJ

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem s118_0 : slab false (cut 118 ds0) (share 1 0 deepFar) 118 [0] = true := by decide +kernel
theorem s118_1 : slab false (cut 118 ds0) (share 1 0 deepFar) 118 [1] = true := by decide +kernel
theorem s118_2 : slab false (cut 118 ds0) (share 1 0 deepFar) 118 [2] = true := by decide +kernel
theorem s118_3 : slab false (cut 118 ds0) (share 1 0 deepFar) 118 [3] = true := by decide +kernel
theorem s118_4 : slab false (cut 118 ds0) (share 1 0 deepFar) 118 [4] = true := by decide +kernel
theorem s118_5 : slab false (cut 118 ds0) (share 1 0 deepFar) 118 [5] = true := by decide +kernel
theorem s118_6 : slab false (cut 118 ds0) (share 1 0 deepFar) 118 [6] = true := by decide +kernel
theorem s118_7 : slab false (cut 118 ds0) (share 1 0 deepFar) 118 [7] = true := by decide +kernel
theorem s118_8 : slab false (cut 118 ds0) (share 1 0 deepFar) 118 [8] = true := by decide +kernel
theorem s118_9 : slab false (cut 118 ds0) (share 1 0 deepFar) 118 [9] = true := by decide +kernel
theorem s118_10 : slab false (cut 118 ds0) (share 1 0 deepFar) 118 [10] = true := by decide +kernel
theorem s118_11 : slab false (cut 118 ds0) (share 1 0 deepFar) 118 [11] = true := by decide +kernel
theorem s118_12 : slab false (cut 118 ds0) (share 1 0 deepFar) 118 [12] = true := by decide +kernel
theorem s118_13 : slab false (cut 118 ds0) (share 1 0 deepFar) 118 [13] = true := by decide +kernel
theorem s118_14 : slab false (cut 118 ds0) (share 1 0 deepFar) 118 [14] = true := by decide +kernel
theorem s118_15 : slab false (cut 118 ds0) (share 1 0 deepFar) 118 [15] = true := by decide +kernel
theorem s118_16 : slab false (cut 118 ds0) (share 1 0 deepFar) 118 [16] = true := by decide +kernel
theorem s118_17 : slab false (cut 118 ds0) (share 1 0 deepFar) 118 [17] = true := by decide +kernel
theorem s118_18 : slab false (cut 118 ds0) (share 1 0 deepFar) 118 [18] = true := by decide +kernel
theorem s118_19 : slab false (cut 118 ds0) (share 1 0 deepFar) 118 [19] = true := by decide +kernel
theorem s118_20 : slab false (cut 118 ds0) (share 1 0 deepFar) 118 [20] = true := by decide +kernel
theorem s118_21 : slab false (cut 118 ds0) (share 1 0 deepFar) 118 [21] = true := by decide +kernel
theorem s118_22 : slab false (cut 118 ds0) (share 1 0 deepFar) 118 [22] = true := by decide +kernel
theorem s118_23 : slab false (cut 118 ds0) (share 1 0 deepFar) 118 [23] = true := by decide +kernel
theorem s118_24 : slab false (cut 118 ds0) (share 1 0 deepFar) 118 [24] = true := by decide +kernel
theorem s118_25 : slab false (cut 118 ds0) (share 1 0 deepFar) 118 [25] = true := by decide +kernel
theorem s118_26 : slab false (cut 118 ds0) (share 1 0 deepFar) 118 [26] = true := by decide +kernel
theorem s118_27 : slab false (cut 118 ds0) (share 1 0 deepFar) 118 [27] = true := by decide +kernel
theorem s118_28 : slab false (cut 118 ds0) (share 1 0 deepFar) 118 [28] = true := by decide +kernel
theorem s118_29 : slab false (cut 118 ds0) (share 1 0 deepFar) 118 [29] = true := by decide +kernel
theorem s118_30 : slab false (cut 118 ds0) (share 1 0 deepFar) 118 [30] = true := by decide +kernel
theorem s118_31 : slab false (cut 118 ds0) (share 1 0 deepFar) 118 [31] = true := by decide +kernel
theorem sweep118 : ∀ p < 32, Swept false (cut 118 ds0) deepFar 118 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s118_0)) (.one s118_1)) (.one s118_2)) (.one s118_3)) (.one s118_4)) (.one s118_5)) (.one s118_6)) (.one s118_7)) (.one s118_8)) (.one s118_9)) (.one s118_10)) (.one s118_11)) (.one s118_12)) (.one s118_13)) (.one s118_14)) (.one s118_15)) (.one s118_16)) (.one s118_17)) (.one s118_18)) (.one s118_19)) (.one s118_20)) (.one s118_21)) (.one s118_22)) (.one s118_23)) (.one s118_24)) (.one s118_25)) (.one s118_26)) (.one s118_27)) (.one s118_28)) (.one s118_29)) (.one s118_30)) (.one s118_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 118 ds0) deepFar 118 p) p (Nat.zero_le p) hp
theorem s119_0 : slab false (cut 119 ds0) (share 1 0 deepFar) 119 [0] = true := by decide +kernel
theorem s119_1 : slab false (cut 119 ds0) (share 1 0 deepFar) 119 [1] = true := by decide +kernel
theorem s119_2 : slab false (cut 119 ds0) (share 1 0 deepFar) 119 [2] = true := by decide +kernel
theorem s119_3 : slab false (cut 119 ds0) (share 1 0 deepFar) 119 [3] = true := by decide +kernel
theorem s119_4 : slab false (cut 119 ds0) (share 1 0 deepFar) 119 [4] = true := by decide +kernel
theorem s119_5 : slab false (cut 119 ds0) (share 1 0 deepFar) 119 [5] = true := by decide +kernel
theorem s119_6 : slab false (cut 119 ds0) (share 1 0 deepFar) 119 [6] = true := by decide +kernel
theorem s119_7 : slab false (cut 119 ds0) (share 1 0 deepFar) 119 [7] = true := by decide +kernel
theorem s119_8 : slab false (cut 119 ds0) (share 1 0 deepFar) 119 [8] = true := by decide +kernel
theorem s119_9 : slab false (cut 119 ds0) (share 1 0 deepFar) 119 [9] = true := by decide +kernel
theorem s119_10 : slab false (cut 119 ds0) (share 1 0 deepFar) 119 [10] = true := by decide +kernel
theorem s119_11 : slab false (cut 119 ds0) (share 1 0 deepFar) 119 [11] = true := by decide +kernel
theorem s119_12 : slab false (cut 119 ds0) (share 1 0 deepFar) 119 [12] = true := by decide +kernel
theorem s119_13 : slab false (cut 119 ds0) (share 1 0 deepFar) 119 [13] = true := by decide +kernel
theorem s119_14 : slab false (cut 119 ds0) (share 1 0 deepFar) 119 [14] = true := by decide +kernel
theorem s119_15 : slab false (cut 119 ds0) (share 1 0 deepFar) 119 [15] = true := by decide +kernel
theorem s119_16 : slab false (cut 119 ds0) (share 1 0 deepFar) 119 [16] = true := by decide +kernel
theorem s119_17 : slab false (cut 119 ds0) (share 1 0 deepFar) 119 [17] = true := by decide +kernel
theorem s119_18 : slab false (cut 119 ds0) (share 1 0 deepFar) 119 [18] = true := by decide +kernel
theorem s119_19 : slab false (cut 119 ds0) (share 1 0 deepFar) 119 [19] = true := by decide +kernel
theorem s119_20 : slab false (cut 119 ds0) (share 1 0 deepFar) 119 [20] = true := by decide +kernel
theorem s119_21 : slab false (cut 119 ds0) (share 1 0 deepFar) 119 [21] = true := by decide +kernel
theorem s119_22 : slab false (cut 119 ds0) (share 1 0 deepFar) 119 [22] = true := by decide +kernel
theorem s119_23 : slab false (cut 119 ds0) (share 1 0 deepFar) 119 [23] = true := by decide +kernel
theorem s119_24 : slab false (cut 119 ds0) (share 1 0 deepFar) 119 [24] = true := by decide +kernel
theorem s119_25 : slab false (cut 119 ds0) (share 1 0 deepFar) 119 [25] = true := by decide +kernel
theorem s119_26 : slab false (cut 119 ds0) (share 1 0 deepFar) 119 [26] = true := by decide +kernel
theorem s119_27 : slab false (cut 119 ds0) (share 1 0 deepFar) 119 [27] = true := by decide +kernel
theorem s119_28 : slab false (cut 119 ds0) (share 1 0 deepFar) 119 [28] = true := by decide +kernel
theorem s119_29 : slab false (cut 119 ds0) (share 1 0 deepFar) 119 [29] = true := by decide +kernel
theorem s119_30 : slab false (cut 119 ds0) (share 1 0 deepFar) 119 [30] = true := by decide +kernel
theorem s119_31 : slab false (cut 119 ds0) (share 1 0 deepFar) 119 [31] = true := by decide +kernel
theorem sweep119 : ∀ p < 32, Swept false (cut 119 ds0) deepFar 119 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s119_0)) (.one s119_1)) (.one s119_2)) (.one s119_3)) (.one s119_4)) (.one s119_5)) (.one s119_6)) (.one s119_7)) (.one s119_8)) (.one s119_9)) (.one s119_10)) (.one s119_11)) (.one s119_12)) (.one s119_13)) (.one s119_14)) (.one s119_15)) (.one s119_16)) (.one s119_17)) (.one s119_18)) (.one s119_19)) (.one s119_20)) (.one s119_21)) (.one s119_22)) (.one s119_23)) (.one s119_24)) (.one s119_25)) (.one s119_26)) (.one s119_27)) (.one s119_28)) (.one s119_29)) (.one s119_30)) (.one s119_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 119 ds0) deepFar 119 p) p (Nat.zero_le p) hp
theorem s120_0 : slab false (cut 120 ds0) (share 1 0 deepFar) 120 [0] = true := by decide +kernel
theorem s120_1 : slab false (cut 120 ds0) (share 1 0 deepFar) 120 [1] = true := by decide +kernel
theorem s120_2 : slab false (cut 120 ds0) (share 1 0 deepFar) 120 [2] = true := by decide +kernel
theorem s120_3 : slab false (cut 120 ds0) (share 1 0 deepFar) 120 [3] = true := by decide +kernel
theorem s120_4 : slab false (cut 120 ds0) (share 1 0 deepFar) 120 [4] = true := by decide +kernel
theorem s120_5 : slab false (cut 120 ds0) (share 1 0 deepFar) 120 [5] = true := by decide +kernel
theorem s120_6 : slab false (cut 120 ds0) (share 1 0 deepFar) 120 [6] = true := by decide +kernel
theorem s120_7 : slab false (cut 120 ds0) (share 1 0 deepFar) 120 [7] = true := by decide +kernel
theorem s120_8 : slab false (cut 120 ds0) (share 1 0 deepFar) 120 [8] = true := by decide +kernel
theorem s120_9 : slab false (cut 120 ds0) (share 1 0 deepFar) 120 [9] = true := by decide +kernel
theorem s120_10 : slab false (cut 120 ds0) (share 1 0 deepFar) 120 [10] = true := by decide +kernel
theorem s120_11 : slab false (cut 120 ds0) (share 1 0 deepFar) 120 [11] = true := by decide +kernel
theorem s120_12 : slab false (cut 120 ds0) (share 1 0 deepFar) 120 [12] = true := by decide +kernel
theorem s120_13 : slab false (cut 120 ds0) (share 1 0 deepFar) 120 [13] = true := by decide +kernel
theorem s120_14 : slab false (cut 120 ds0) (share 1 0 deepFar) 120 [14] = true := by decide +kernel
theorem s120_15 : slab false (cut 120 ds0) (share 1 0 deepFar) 120 [15] = true := by decide +kernel
theorem s120_16 : slab false (cut 120 ds0) (share 1 0 deepFar) 120 [16] = true := by decide +kernel
theorem s120_17 : slab false (cut 120 ds0) (share 1 0 deepFar) 120 [17] = true := by decide +kernel
theorem s120_18 : slab false (cut 120 ds0) (share 1 0 deepFar) 120 [18] = true := by decide +kernel
theorem s120_19 : slab false (cut 120 ds0) (share 1 0 deepFar) 120 [19] = true := by decide +kernel
theorem s120_20 : slab false (cut 120 ds0) (share 1 0 deepFar) 120 [20] = true := by decide +kernel
theorem s120_21 : slab false (cut 120 ds0) (share 1 0 deepFar) 120 [21] = true := by decide +kernel
theorem s120_22 : slab false (cut 120 ds0) (share 1 0 deepFar) 120 [22] = true := by decide +kernel
theorem s120_23 : slab false (cut 120 ds0) (share 1 0 deepFar) 120 [23] = true := by decide +kernel
theorem s120_24 : slab false (cut 120 ds0) (share 1 0 deepFar) 120 [24] = true := by decide +kernel
theorem s120_25 : slab false (cut 120 ds0) (share 1 0 deepFar) 120 [25] = true := by decide +kernel
theorem s120_26 : slab false (cut 120 ds0) (share 1 0 deepFar) 120 [26] = true := by decide +kernel
theorem s120_27 : slab false (cut 120 ds0) (share 1 0 deepFar) 120 [27] = true := by decide +kernel
theorem s120_28 : slab false (cut 120 ds0) (share 1 0 deepFar) 120 [28] = true := by decide +kernel
theorem s120_29 : slab false (cut 120 ds0) (share 1 0 deepFar) 120 [29] = true := by decide +kernel
theorem s120_30 : slab false (cut 120 ds0) (share 1 0 deepFar) 120 [30] = true := by decide +kernel
theorem s120_31 : slab false (cut 120 ds0) (share 1 0 deepFar) 120 [31] = true := by decide +kernel
theorem sweep120 : ∀ p < 32, Swept false (cut 120 ds0) deepFar 120 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s120_0)) (.one s120_1)) (.one s120_2)) (.one s120_3)) (.one s120_4)) (.one s120_5)) (.one s120_6)) (.one s120_7)) (.one s120_8)) (.one s120_9)) (.one s120_10)) (.one s120_11)) (.one s120_12)) (.one s120_13)) (.one s120_14)) (.one s120_15)) (.one s120_16)) (.one s120_17)) (.one s120_18)) (.one s120_19)) (.one s120_20)) (.one s120_21)) (.one s120_22)) (.one s120_23)) (.one s120_24)) (.one s120_25)) (.one s120_26)) (.one s120_27)) (.one s120_28)) (.one s120_29)) (.one s120_30)) (.one s120_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 120 ds0) deepFar 120 p) p (Nat.zero_le p) hp

theorem sweeps43 : ∀ e, 118 ≤ e → e < 121 → ∀ p < 32, Swept false (cut e ds0) deepFar e p :=
  rows_add (rows_add (rows_add (rows_none 118) sweep118) sweep119) sweep120

end AsIf.Y0
