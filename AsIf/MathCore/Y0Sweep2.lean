import AsIf.MathCore.Y0Far

/-! The sweep of `y0f` from 8 on: the inputs `M*2^(e-20)` for `1 ≤ e < 2`. -/

namespace AsIf.Y0
open MathCore BesselJ

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem s1_0a : slab false (cut 1 ds0) (share 4 0 deepFar) 1 [0] = true := by decide +kernel
theorem s1_0b : slab false (cut 1 ds0) (share 4 1 deepFar) 1 [0] = true := by decide +kernel
theorem s1_0c : slab false (cut 1 ds0) (share 4 2 deepFar) 1 [0] = true := by decide +kernel
theorem s1_0d : slab false (cut 1 ds0) (share 4 3 deepFar) 1 [0] = true := by decide +kernel
theorem s1_1a : slab false (cut 1 ds0) (share 4 0 deepFar) 1 [1] = true := by decide +kernel
theorem s1_1b : slab false (cut 1 ds0) (share 4 1 deepFar) 1 [1] = true := by decide +kernel
theorem s1_1c : slab false (cut 1 ds0) (share 4 2 deepFar) 1 [1] = true := by decide +kernel
theorem s1_1d : slab false (cut 1 ds0) (share 4 3 deepFar) 1 [1] = true := by decide +kernel
theorem s1_2 : slab false (cut 1 ds0) (share 1 0 deepFar) 1 [2] = true := by decide +kernel
theorem s1_3 : slab false (cut 1 ds0) (share 1 0 deepFar) 1 [3] = true := by decide +kernel
theorem s1_4 : slab false (cut 1 ds0) (share 1 0 deepFar) 1 [4] = true := by decide +kernel
theorem s1_5 : slab false (cut 1 ds0) (share 1 0 deepFar) 1 [5] = true := by decide +kernel
theorem s1_6 : slab false (cut 1 ds0) (share 1 0 deepFar) 1 [6] = true := by decide +kernel
theorem s1_7a : slab false (cut 1 ds0) (share 4 0 deepFar) 1 [7] = true := by decide +kernel
theorem s1_7b : slab false (cut 1 ds0) (share 4 1 deepFar) 1 [7] = true := by decide +kernel
theorem s1_7c : slab false (cut 1 ds0) (share 4 2 deepFar) 1 [7] = true := by decide +kernel
theorem s1_7d : slab false (cut 1 ds0) (share 4 3 deepFar) 1 [7] = true := by decide +kernel
theorem s1_8 : slab false (cut 1 ds0) (share 1 0 deepFar) 1 [8] = true := by decide +kernel
theorem s1_9 : slab false (cut 1 ds0) (share 1 0 deepFar) 1 [9] = true := by decide +kernel
theorem s1_10 : slab false (cut 1 ds0) (share 1 0 deepFar) 1 [10] = true := by decide +kernel
theorem s1_11 : slab false (cut 1 ds0) (share 1 0 deepFar) 1 [11] = true := by decide +kernel
theorem s1_12 : slab false (cut 1 ds0) (share 1 0 deepFar) 1 [12] = true := by decide +kernel
theorem s1_13a : slab false (cut 1 ds0) (share 4 0 deepFar) 1 [13] = true := by decide +kernel
theorem s1_13b : slab false (cut 1 ds0) (share 4 1 deepFar) 1 [13] = true := by decide +kernel
theorem s1_13c : slab false (cut 1 ds0) (share 4 2 deepFar) 1 [13] = true := by decide +kernel
theorem s1_13d : slab false (cut 1 ds0) (share 4 3 deepFar) 1 [13] = true := by decide +kernel
theorem s1_14 : slab false (cut 1 ds0) (share 1 0 deepFar) 1 [14] = true := by decide +kernel
theorem s1_15 : slab false (cut 1 ds0) (share 1 0 deepFar) 1 [15] = true := by decide +kernel
theorem s1_16 : slab false (cut 1 ds0) (share 1 0 deepFar) 1 [16] = true := by decide +kernel
theorem s1_17 : slab false (cut 1 ds0) (share 1 0 deepFar) 1 [17] = true := by decide +kernel
theorem s1_18 : slab false (cut 1 ds0) (share 1 0 deepFar) 1 [18] = true := by decide +kernel
theorem s1_19a : slab false (cut 1 ds0) (share 4 0 deepFar) 1 [19] = true := by decide +kernel
theorem s1_19b : slab false (cut 1 ds0) (share 4 1 deepFar) 1 [19] = true := by decide +kernel
theorem s1_19c : slab false (cut 1 ds0) (share 4 2 deepFar) 1 [19] = true := by decide +kernel
theorem s1_19d : slab false (cut 1 ds0) (share 4 3 deepFar) 1 [19] = true := by decide +kernel
theorem s1_20 : slab false (cut 1 ds0) (share 1 0 deepFar) 1 [20] = true := by decide +kernel
theorem s1_21 : slab false (cut 1 ds0) (share 1 0 deepFar) 1 [21] = true := by decide +kernel
theorem s1_22 : slab false (cut 1 ds0) (share 1 0 deepFar) 1 [22] = true := by decide +kernel
theorem s1_23 : slab false (cut 1 ds0) (share 1 0 deepFar) 1 [23] = true := by decide +kernel
theorem s1_24 : slab false (cut 1 ds0) (share 1 0 deepFar) 1 [24] = true := by decide +kernel
theorem s1_25 : slab false (cut 1 ds0) (share 1 0 deepFar) 1 [25] = true := by decide +kernel
theorem s1_26a : slab false (cut 1 ds0) (share 4 0 deepFar) 1 [26] = true := by decide +kernel
theorem s1_26b : slab false (cut 1 ds0) (share 4 1 deepFar) 1 [26] = true := by decide +kernel
theorem s1_26c : slab false (cut 1 ds0) (share 4 2 deepFar) 1 [26] = true := by decide +kernel
theorem s1_26d : slab false (cut 1 ds0) (share 4 3 deepFar) 1 [26] = true := by decide +kernel
theorem s1_27 : slab false (cut 1 ds0) (share 1 0 deepFar) 1 [27] = true := by decide +kernel
theorem s1_28 : slab false (cut 1 ds0) (share 1 0 deepFar) 1 [28] = true := by decide +kernel
theorem s1_29 : slab false (cut 1 ds0) (share 1 0 deepFar) 1 [29] = true := by decide +kernel
theorem s1_30 : slab false (cut 1 ds0) (share 1 0 deepFar) 1 [30] = true := by decide +kernel
theorem s1_31 : slab false (cut 1 ds0) (share 1 0 deepFar) 1 [31] = true := by decide +kernel
theorem sweep1 : ∀ p < 32, Swept false (cut 1 ds0) deepFar 1 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) ⟨4, by decide, fun r hr => (rows_add (rows_add (rows_add (rows_add (rows_none 0) s1_0a) s1_0b) s1_0c) s1_0d : ∀ r, 0 ≤ r → r < 4 → slab false (cut 1 ds0) (share 4 r deepFar) 1 [0] = true) r (Nat.zero_le r) hr⟩) ⟨4, by decide, fun r hr => (rows_add (rows_add (rows_add (rows_add (rows_none 0) s1_1a) s1_1b) s1_1c) s1_1d : ∀ r, 0 ≤ r → r < 4 → slab false (cut 1 ds0) (share 4 r deepFar) 1 [1] = true) r (Nat.zero_le r) hr⟩) (.one s1_2)) (.one s1_3)) (.one s1_4)) (.one s1_5)) (.one s1_6)) ⟨4, by decide, fun r hr => (rows_add (rows_add (rows_add (rows_add (rows_none 0) s1_7a) s1_7b) s1_7c) s1_7d : ∀ r, 0 ≤ r → r < 4 → slab false (cut 1 ds0) (share 4 r deepFar) 1 [7] = true) r (Nat.zero_le r) hr⟩) (.one s1_8)) (.one s1_9)) (.one s1_10)) (.one s1_11)) (.one s1_12)) ⟨4, by decide, fun r hr => (rows_add (rows_add (rows_add (rows_add (rows_none 0) s1_13a) s1_13b) s1_13c) s1_13d : ∀ r, 0 ≤ r → r < 4 → slab false (cut 1 ds0) (share 4 r deepFar) 1 [13] = true) r (Nat.zero_le r) hr⟩) (.one s1_14)) (.one s1_15)) (.one s1_16)) (.one s1_17)) (.one s1_18)) ⟨4, by decide, fun r hr => (rows_add (rows_add (rows_add (rows_add (rows_none 0) s1_19a) s1_19b) s1_19c) s1_19d : ∀ r, 0 ≤ r → r < 4 → slab false (cut 1 ds0) (share 4 r deepFar) 1 [19] = true) r (Nat.zero_le r) hr⟩) (.one s1_20)) (.one s1_21)) (.one s1_22)) (.one s1_23)) (.one s1_24)) (.one s1_25)) ⟨4, by decide, fun r hr => (rows_add (rows_add (rows_add (rows_add (rows_none 0) s1_26a) s1_26b) s1_26c) s1_26d : ∀ r, 0 ≤ r → r < 4 → slab false (cut 1 ds0) (share 4 r deepFar) 1 [26] = true) r (Nat.zero_le r) hr⟩) (.one s1_27)) (.one s1_28)) (.one s1_29)) (.one s1_30)) (.one s1_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept false (cut 1 ds0) deepFar 1 p) p (Nat.zero_le p) hp

theorem sweeps2 : ∀ e, 1 ≤ e → e < 2 → ∀ p < 32, Swept false (cut e ds0) deepFar e p :=
  rows_add (rows_none 1) sweep1

end AsIf.Y0
