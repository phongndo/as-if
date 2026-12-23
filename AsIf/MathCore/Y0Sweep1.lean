import AsIf.MathCore.Y0Far

/-! The sweep of `y0f` from 8 on: the inputs `M*2^(e-20)` for `0 ≤ e < 1`. -/

namespace AsIf.Y0
open MathCore BesselJ

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem s0_0 : slab false (cut 0 ds0) (share 1 0 deepFar) 0 [0] = true := by decide +kernel
theorem s0_1 : slab false (cut 0 ds0) (share 1 0 deepFar) 0 [1] = true := by decide +kernel
theorem s0_2 : slab false (cut 0 ds0) (share 1 0 deepFar) 0 [2] = true := by decide +kernel
theorem s0_3 : slab false (cut 0 ds0) (share 1 0 deepFar) 0 [3] = true := by decide +kernel
theorem s0_4 : slab false (cut 0 ds0) (share 1 0 deepFar) 0 [4] = true := by decide +kernel
theorem s0_5 : slab false (cut 0 ds0) (share 1 0 deepFar) 0 [5] = true := by decide +kernel
theorem s0_6 : slab false (cut 0 ds0) (share 1 0 deepFar) 0 [6] = true := by decide +kernel
theorem s0_7 : slab false (cut 0 ds0) (share 1 0 deepFar) 0 [7] = true := by decide +kernel
theorem s0_8a : slab false (cut 0 ds0) (share 8 0 deepFar) 0 [8] = true := by decide +kernel
theorem s0_8b : slab false (cut 0 ds0) (share 8 1 deepFar) 0 [8] = true := by decide +kernel
theorem s0_8c : slab false (cut 0 ds0) (share 8 2 deepFar) 0 [8] = true := by decide +kernel
theorem s0_8d : slab false (cut 0 ds0) (share 8 3 deepFar) 0 [8] = true := by decide +kernel
theorem s0_8e : slab false (cut 0 ds0) (share 8 4 deepFar) 0 [8] = true := by decide +kernel
theorem s0_8f : slab false (cut 0 ds0) (share 8 5 deepFar) 0 [8] = true := by decide +kernel
theorem s0_8g : slab false (cut 0 ds0) (share 8 6 deepFar) 0 [8] = true := by decide +kernel
theorem s0_8h : slab false (cut 0 ds0) (share 8 7 deepFar) 0 [8] = true := by decide +kernel
theorem s0_9 : slab false (cut 0 ds0) (share 1 0 deepFar) 0 [9] = true := by decide +kernel
theorem s0_10 : slab false (cut 0 ds0) (share 1 0 deepFar) 0 [10] = true := by decide +kernel
theorem s0_11 : slab false (cut 0 ds0) (share 1 0 deepFar) 0 [11] = true := by decide +kernel
theorem s0_12 : slab false (cut 0 ds0) (share 1 0 deepFar) 0 [12] = true := by decide +kernel
theorem s0_13 : slab false (cut 0 ds0) (share 1 0 deepFar) 0 [13] = true := by decide +kernel
theorem s0_14 : slab false (cut 0 ds0) (share 1 0 deepFar) 0 [14] = true := by decide +kernel
theorem s0_15 : slab false (cut 0 ds0) (share 1 0 deepFar) 0 [15] = true := by decide +kernel
theorem s0_16 : slab false (cut 0 ds0) (share 1 0 deepFar) 0 [16] = true := by decide +kernel
theorem s0_17 : slab false (cut 0 ds0) (share 1 0 deepFar) 0 [17] = true := by decide +kernel
theorem s0_18 : slab false (cut 0 ds0) (share 1 0 deepFar) 0 [18] = true := by decide +kernel
theorem s0_19 : slab false (cut 0 ds0) (share 1 0 deepFar) 0 [19] = true := by decide +kernel
theorem s0_20 : slab false (cut 0 ds0) (share 1 0 deepFar) 0 [20] = true := by decide +kernel
theorem s0_21a : slab false (cut 0 ds0) (share 8 0 deepFar) 0 [21] = true := by decide +kernel
theorem s0_21b : slab false (cut 0 ds0) (share 8 1 deepFar) 0 [21] = true := by decide +kernel
theorem s0_21c : slab false (cut 0 ds0) (share 8 2 deepFar) 0 [21] = true := by decide +kernel
theorem s0_21d : slab false (cut 0 ds0) (share 8 3 deepFar) 0 [21] = true := by decide +kernel
theorem s0_21e : slab false (cut 0 ds0) (share 8 4 deepFar) 0 [21] = true := by decide +kernel
theorem s0_21f : slab false (cut 0 ds0) (share 8 5 deepFar) 0 [21] = true := by decide +kernel
theorem s0_21g : slab false (cut 0 ds0) (share 8 6 deepFar) 0 [21] = true := by decide +kernel
theorem s0_21h : slab false (cut 0 ds0) (share 8 7 deepFar) 0 [21] = true := by decide +kernel
theorem s0_22 : slab false (cut 0 ds0) (share 1 0 deepFar) 0 [22] = true := by decide +kernel
theorem s0_23 : slab false (cut 0 ds0) (share 1 0 deepFar) 0 [23] = true := by decide +kernel
theorem s0_24 : slab false (cut 0 ds0) (share 1 0 deepFar) 0 [24] = true := by decide +kernel
theorem s0_25 : slab false (cut 0 ds0) (share 1 0 deepFar) 0 [25] = true := by decide +kernel
theorem s0_26 : slab false (cut 0 ds0) (share 1 0 deepFar) 0 [26] = true := by decide +kernel
theorem s0_27 : slab false (cut 0 ds0) (share 1 0 deepFar) 0 [27] = true := by decide +kernel
theorem s0_28 : slab false (cut 0 ds0) (share 1 0 deepFar) 0 [28] = true := by decide +kernel
theorem s0_29 : slab false (cut 0 ds0) (share 1 0 deepFar) 0 [29] = true := by decide +kernel
theorem s0_30 : slab false (cut 0 ds0) (share 1 0 deepFar) 0 [30] = true := by decide +kernel
theorem s0_31 : slab false (cut 0 ds0) (share 1 0 deepFar) 0 [31] = true := by decide +kernel
theorem sweep0 : ∀ p < 32, Swept false (cut 0 ds0) deepFar 0 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s0_0)) (.one s0_1)) (.one s0_2)) (.one s0_3)) (.one s0_4)) (.one s0_5)) (.one s0_6)) (.one s0_7)) ⟨8, by decide, fun r hr => (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) s0_8a) s0_8b) s0_8c) s0_8d) s0_8e) s0_8f) s0_8g) s0_8h : ∀ r, 0 ≤ r → r < 8 → slab false (cut 0 ds0) (share 8 r deepFar) 0 [8] = true) r (Nat.zero_le r) hr⟩) (.one s0_9)) (.one s0_10)) (.one s0_11)) (.one s0_12)) (.one s0_13)) (.one s0_14)) (.one s0_15)) (.one s0_16)) (.one s0_17)) (.one s0_18)) (.one s0_19)) (.one s0_20)) ⟨8, by decide, fun r hr => (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) s0_21a) s0_21b) s0_21c) s0_21d) s0_21e) s0_21f) s0_21g) s0_21h : ∀ r, 0 ≤ r → r < 8 → slab false (cut 0 ds0) (share 8 r deepFar) 0 [21] = true) r (Nat.zero_le r) hr⟩) (.one s0_22)) (.one s0_23)) (.one s0_24)) (.one s0_25)) (.one s0_26)) (.one s0_27)) (.one s0_28)) (.one s0_29)) (.one s0_30)) (.one s0_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 0 ds0) deepFar 0 p) p (Nat.zero_le p) hp

theorem sweeps1 : ∀ e, 0 ≤ e → e < 1 → ∀ p < 32, Swept false (cut e ds0) deepFar e p :=
  rows_add (rows_none 0) sweep0

end AsIf.Y0
