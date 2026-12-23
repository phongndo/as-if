import AsIf.MathCore.Y0Far

/-! The sweep of `y0f` from 8 on: the inputs `M*2^(e-20)` for `37 ≤ e < 40`. -/

namespace AsIf.Y0
open MathCore BesselJ

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem s37_0 : slab false (cut 37 ds0) (share 1 0 deepFar) 37 [0] = true := by decide +kernel
theorem s37_1 : slab false (cut 37 ds0) (share 1 0 deepFar) 37 [1] = true := by decide +kernel
theorem s37_2 : slab false (cut 37 ds0) (share 1 0 deepFar) 37 [2] = true := by decide +kernel
theorem s37_3 : slab false (cut 37 ds0) (share 1 0 deepFar) 37 [3] = true := by decide +kernel
theorem s37_4 : slab false (cut 37 ds0) (share 1 0 deepFar) 37 [4] = true := by decide +kernel
theorem s37_5 : slab false (cut 37 ds0) (share 1 0 deepFar) 37 [5] = true := by decide +kernel
theorem s37_6 : slab false (cut 37 ds0) (share 1 0 deepFar) 37 [6] = true := by decide +kernel
theorem s37_7 : slab false (cut 37 ds0) (share 1 0 deepFar) 37 [7] = true := by decide +kernel
theorem s37_8 : slab false (cut 37 ds0) (share 1 0 deepFar) 37 [8] = true := by decide +kernel
theorem s37_9 : slab false (cut 37 ds0) (share 1 0 deepFar) 37 [9] = true := by decide +kernel
theorem s37_10 : slab false (cut 37 ds0) (share 1 0 deepFar) 37 [10] = true := by decide +kernel
theorem s37_11 : slab false (cut 37 ds0) (share 1 0 deepFar) 37 [11] = true := by decide +kernel
theorem s37_12 : slab false (cut 37 ds0) (share 1 0 deepFar) 37 [12] = true := by decide +kernel
theorem s37_13 : slab false (cut 37 ds0) (share 1 0 deepFar) 37 [13] = true := by decide +kernel
theorem s37_14 : slab false (cut 37 ds0) (share 1 0 deepFar) 37 [14] = true := by decide +kernel
theorem s37_15 : slab false (cut 37 ds0) (share 1 0 deepFar) 37 [15] = true := by decide +kernel
theorem s37_16 : slab false (cut 37 ds0) (share 1 0 deepFar) 37 [16] = true := by decide +kernel
theorem s37_17 : slab false (cut 37 ds0) (share 1 0 deepFar) 37 [17] = true := by decide +kernel
theorem s37_18 : slab false (cut 37 ds0) (share 1 0 deepFar) 37 [18] = true := by decide +kernel
theorem s37_19 : slab false (cut 37 ds0) (share 1 0 deepFar) 37 [19] = true := by decide +kernel
theorem s37_20 : slab false (cut 37 ds0) (share 1 0 deepFar) 37 [20] = true := by decide +kernel
theorem s37_21 : slab false (cut 37 ds0) (share 1 0 deepFar) 37 [21] = true := by decide +kernel
theorem s37_22 : slab false (cut 37 ds0) (share 1 0 deepFar) 37 [22] = true := by decide +kernel
theorem s37_23 : slab false (cut 37 ds0) (share 1 0 deepFar) 37 [23] = true := by decide +kernel
theorem s37_24 : slab false (cut 37 ds0) (share 1 0 deepFar) 37 [24] = true := by decide +kernel
theorem s37_25 : slab false (cut 37 ds0) (share 1 0 deepFar) 37 [25] = true := by decide +kernel
theorem s37_26 : slab false (cut 37 ds0) (share 1 0 deepFar) 37 [26] = true := by decide +kernel
theorem s37_27 : slab false (cut 37 ds0) (share 1 0 deepFar) 37 [27] = true := by decide +kernel
theorem s37_28 : slab false (cut 37 ds0) (share 1 0 deepFar) 37 [28] = true := by decide +kernel
theorem s37_29 : slab false (cut 37 ds0) (share 1 0 deepFar) 37 [29] = true := by decide +kernel
theorem s37_30 : slab false (cut 37 ds0) (share 1 0 deepFar) 37 [30] = true := by decide +kernel
theorem s37_31 : slab false (cut 37 ds0) (share 1 0 deepFar) 37 [31] = true := by decide +kernel
theorem sweep37 : ∀ p < 32, Swept false (cut 37 ds0) deepFar 37 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s37_0)) (.one s37_1)) (.one s37_2)) (.one s37_3)) (.one s37_4)) (.one s37_5)) (.one s37_6)) (.one s37_7)) (.one s37_8)) (.one s37_9)) (.one s37_10)) (.one s37_11)) (.one s37_12)) (.one s37_13)) (.one s37_14)) (.one s37_15)) (.one s37_16)) (.one s37_17)) (.one s37_18)) (.one s37_19)) (.one s37_20)) (.one s37_21)) (.one s37_22)) (.one s37_23)) (.one s37_24)) (.one s37_25)) (.one s37_26)) (.one s37_27)) (.one s37_28)) (.one s37_29)) (.one s37_30)) (.one s37_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 37 ds0) deepFar 37 p) p (Nat.zero_le p) hp
theorem s38_0 : slab false (cut 38 ds0) (share 1 0 deepFar) 38 [0] = true := by decide +kernel
theorem s38_1 : slab false (cut 38 ds0) (share 1 0 deepFar) 38 [1] = true := by decide +kernel
theorem s38_2 : slab false (cut 38 ds0) (share 1 0 deepFar) 38 [2] = true := by decide +kernel
theorem s38_3 : slab false (cut 38 ds0) (share 1 0 deepFar) 38 [3] = true := by decide +kernel
theorem s38_4 : slab false (cut 38 ds0) (share 1 0 deepFar) 38 [4] = true := by decide +kernel
theorem s38_5 : slab false (cut 38 ds0) (share 1 0 deepFar) 38 [5] = true := by decide +kernel
theorem s38_6 : slab false (cut 38 ds0) (share 1 0 deepFar) 38 [6] = true := by decide +kernel
theorem s38_7 : slab false (cut 38 ds0) (share 1 0 deepFar) 38 [7] = true := by decide +kernel
theorem s38_8 : slab false (cut 38 ds0) (share 1 0 deepFar) 38 [8] = true := by decide +kernel
theorem s38_9 : slab false (cut 38 ds0) (share 1 0 deepFar) 38 [9] = true := by decide +kernel
theorem s38_10 : slab false (cut 38 ds0) (share 1 0 deepFar) 38 [10] = true := by decide +kernel
theorem s38_11 : slab false (cut 38 ds0) (share 1 0 deepFar) 38 [11] = true := by decide +kernel
theorem s38_12 : slab false (cut 38 ds0) (share 1 0 deepFar) 38 [12] = true := by decide +kernel
theorem s38_13 : slab false (cut 38 ds0) (share 1 0 deepFar) 38 [13] = true := by decide +kernel
theorem s38_14 : slab false (cut 38 ds0) (share 1 0 deepFar) 38 [14] = true := by decide +kernel
theorem s38_15 : slab false (cut 38 ds0) (share 1 0 deepFar) 38 [15] = true := by decide +kernel
theorem s38_16 : slab false (cut 38 ds0) (share 1 0 deepFar) 38 [16] = true := by decide +kernel
theorem s38_17 : slab false (cut 38 ds0) (share 1 0 deepFar) 38 [17] = true := by decide +kernel
theorem s38_18 : slab false (cut 38 ds0) (share 1 0 deepFar) 38 [18] = true := by decide +kernel
theorem s38_19 : slab false (cut 38 ds0) (share 1 0 deepFar) 38 [19] = true := by decide +kernel
theorem s38_20 : slab false (cut 38 ds0) (share 1 0 deepFar) 38 [20] = true := by decide +kernel
theorem s38_21 : slab false (cut 38 ds0) (share 1 0 deepFar) 38 [21] = true := by decide +kernel
theorem s38_22 : slab false (cut 38 ds0) (share 1 0 deepFar) 38 [22] = true := by decide +kernel
theorem s38_23 : slab false (cut 38 ds0) (share 1 0 deepFar) 38 [23] = true := by decide +kernel
theorem s38_24 : slab false (cut 38 ds0) (share 1 0 deepFar) 38 [24] = true := by decide +kernel
theorem s38_25 : slab false (cut 38 ds0) (share 1 0 deepFar) 38 [25] = true := by decide +kernel
theorem s38_26 : slab false (cut 38 ds0) (share 1 0 deepFar) 38 [26] = true := by decide +kernel
theorem s38_27 : slab false (cut 38 ds0) (share 1 0 deepFar) 38 [27] = true := by decide +kernel
theorem s38_28 : slab false (cut 38 ds0) (share 1 0 deepFar) 38 [28] = true := by decide +kernel
theorem s38_29 : slab false (cut 38 ds0) (share 1 0 deepFar) 38 [29] = true := by decide +kernel
theorem s38_30 : slab false (cut 38 ds0) (share 1 0 deepFar) 38 [30] = true := by decide +kernel
theorem s38_31 : slab false (cut 38 ds0) (share 1 0 deepFar) 38 [31] = true := by decide +kernel
theorem sweep38 : ∀ p < 32, Swept false (cut 38 ds0) deepFar 38 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s38_0)) (.one s38_1)) (.one s38_2)) (.one s38_3)) (.one s38_4)) (.one s38_5)) (.one s38_6)) (.one s38_7)) (.one s38_8)) (.one s38_9)) (.one s38_10)) (.one s38_11)) (.one s38_12)) (.one s38_13)) (.one s38_14)) (.one s38_15)) (.one s38_16)) (.one s38_17)) (.one s38_18)) (.one s38_19)) (.one s38_20)) (.one s38_21)) (.one s38_22)) (.one s38_23)) (.one s38_24)) (.one s38_25)) (.one s38_26)) (.one s38_27)) (.one s38_28)) (.one s38_29)) (.one s38_30)) (.one s38_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 38 ds0) deepFar 38 p) p (Nat.zero_le p) hp
theorem s39_0 : slab false (cut 39 ds0) (share 1 0 deepFar) 39 [0] = true := by decide +kernel
theorem s39_1 : slab false (cut 39 ds0) (share 1 0 deepFar) 39 [1] = true := by decide +kernel
theorem s39_2 : slab false (cut 39 ds0) (share 1 0 deepFar) 39 [2] = true := by decide +kernel
theorem s39_3 : slab false (cut 39 ds0) (share 1 0 deepFar) 39 [3] = true := by decide +kernel
theorem s39_4 : slab false (cut 39 ds0) (share 1 0 deepFar) 39 [4] = true := by decide +kernel
theorem s39_5 : slab false (cut 39 ds0) (share 1 0 deepFar) 39 [5] = true := by decide +kernel
theorem s39_6 : slab false (cut 39 ds0) (share 1 0 deepFar) 39 [6] = true := by decide +kernel
theorem s39_7 : slab false (cut 39 ds0) (share 1 0 deepFar) 39 [7] = true := by decide +kernel
theorem s39_8 : slab false (cut 39 ds0) (share 1 0 deepFar) 39 [8] = true := by decide +kernel
theorem s39_9 : slab false (cut 39 ds0) (share 1 0 deepFar) 39 [9] = true := by decide +kernel
theorem s39_10 : slab false (cut 39 ds0) (share 1 0 deepFar) 39 [10] = true := by decide +kernel
theorem s39_11 : slab false (cut 39 ds0) (share 1 0 deepFar) 39 [11] = true := by decide +kernel
theorem s39_12 : slab false (cut 39 ds0) (share 1 0 deepFar) 39 [12] = true := by decide +kernel
theorem s39_13 : slab false (cut 39 ds0) (share 1 0 deepFar) 39 [13] = true := by decide +kernel
theorem s39_14 : slab false (cut 39 ds0) (share 1 0 deepFar) 39 [14] = true := by decide +kernel
theorem s39_15 : slab false (cut 39 ds0) (share 1 0 deepFar) 39 [15] = true := by decide +kernel
theorem s39_16 : slab false (cut 39 ds0) (share 1 0 deepFar) 39 [16] = true := by decide +kernel
theorem s39_17 : slab false (cut 39 ds0) (share 1 0 deepFar) 39 [17] = true := by decide +kernel
theorem s39_18 : slab false (cut 39 ds0) (share 1 0 deepFar) 39 [18] = true := by decide +kernel
theorem s39_19 : slab false (cut 39 ds0) (share 1 0 deepFar) 39 [19] = true := by decide +kernel
theorem s39_20 : slab false (cut 39 ds0) (share 1 0 deepFar) 39 [20] = true := by decide +kernel
theorem s39_21 : slab false (cut 39 ds0) (share 1 0 deepFar) 39 [21] = true := by decide +kernel
theorem s39_22 : slab false (cut 39 ds0) (share 1 0 deepFar) 39 [22] = true := by decide +kernel
theorem s39_23 : slab false (cut 39 ds0) (share 1 0 deepFar) 39 [23] = true := by decide +kernel
theorem s39_24 : slab false (cut 39 ds0) (share 1 0 deepFar) 39 [24] = true := by decide +kernel
theorem s39_25 : slab false (cut 39 ds0) (share 1 0 deepFar) 39 [25] = true := by decide +kernel
theorem s39_26 : slab false (cut 39 ds0) (share 1 0 deepFar) 39 [26] = true := by decide +kernel
theorem s39_27 : slab false (cut 39 ds0) (share 1 0 deepFar) 39 [27] = true := by decide +kernel
theorem s39_28 : slab false (cut 39 ds0) (share 1 0 deepFar) 39 [28] = true := by decide +kernel
theorem s39_29 : slab false (cut 39 ds0) (share 1 0 deepFar) 39 [29] = true := by decide +kernel
theorem s39_30 : slab false (cut 39 ds0) (share 1 0 deepFar) 39 [30] = true := by decide +kernel
theorem s39_31 : slab false (cut 39 ds0) (share 1 0 deepFar) 39 [31] = true := by decide +kernel
theorem sweep39 : ∀ p < 32, Swept false (cut 39 ds0) deepFar 39 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s39_0)) (.one s39_1)) (.one s39_2)) (.one s39_3)) (.one s39_4)) (.one s39_5)) (.one s39_6)) (.one s39_7)) (.one s39_8)) (.one s39_9)) (.one s39_10)) (.one s39_11)) (.one s39_12)) (.one s39_13)) (.one s39_14)) (.one s39_15)) (.one s39_16)) (.one s39_17)) (.one s39_18)) (.one s39_19)) (.one s39_20)) (.one s39_21)) (.one s39_22)) (.one s39_23)) (.one s39_24)) (.one s39_25)) (.one s39_26)) (.one s39_27)) (.one s39_28)) (.one s39_29)) (.one s39_30)) (.one s39_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 39 ds0) deepFar 39 p) p (Nat.zero_le p) hp

theorem sweeps16 : ∀ e, 37 ≤ e → e < 40 → ∀ p < 32, Swept false (cut e ds0) deepFar e p :=
  rows_add (rows_add (rows_add (rows_none 37) sweep37) sweep38) sweep39

end AsIf.Y0
