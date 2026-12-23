import AsIf.MathCore.Y1Far

/-! The sweep of `y1f` from 8 on: the inputs `M*2^(e-20)` for `1 ≤ e < 2`. -/

namespace AsIf.Y1
open MathCore BesselJ

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem s1_0 : slab true (cut 1 ds1) (share 1 0 deepFar) 1 [0] = true := by decide +kernel
theorem s1_1 : slab true (cut 1 ds1) (share 1 0 deepFar) 1 [1] = true := by decide +kernel
theorem s1_2 : slab true (cut 1 ds1) (share 1 0 deepFar) 1 [2] = true := by decide +kernel
theorem s1_3 : slab true (cut 1 ds1) (share 1 0 deepFar) 1 [3] = true := by decide +kernel
theorem s1_4a : slab true (cut 1 ds1) (share 4 0 deepFar) 1 [4] = true := by decide +kernel
theorem s1_4b : slab true (cut 1 ds1) (share 4 1 deepFar) 1 [4] = true := by decide +kernel
theorem s1_4c : slab true (cut 1 ds1) (share 4 2 deepFar) 1 [4] = true := by decide +kernel
theorem s1_4d : slab true (cut 1 ds1) (share 4 3 deepFar) 1 [4] = true := by decide +kernel
theorem s1_5 : slab true (cut 1 ds1) (share 1 0 deepFar) 1 [5] = true := by decide +kernel
theorem s1_6 : slab true (cut 1 ds1) (share 1 0 deepFar) 1 [6] = true := by decide +kernel
theorem s1_7 : slab true (cut 1 ds1) (share 1 0 deepFar) 1 [7] = true := by decide +kernel
theorem s1_8 : slab true (cut 1 ds1) (share 1 0 deepFar) 1 [8] = true := by decide +kernel
theorem s1_9 : slab true (cut 1 ds1) (share 1 0 deepFar) 1 [9] = true := by decide +kernel
theorem s1_10a : slab true (cut 1 ds1) (share 4 0 deepFar) 1 [10] = true := by decide +kernel
theorem s1_10b : slab true (cut 1 ds1) (share 4 1 deepFar) 1 [10] = true := by decide +kernel
theorem s1_10c : slab true (cut 1 ds1) (share 4 2 deepFar) 1 [10] = true := by decide +kernel
theorem s1_10d : slab true (cut 1 ds1) (share 4 3 deepFar) 1 [10] = true := by decide +kernel
theorem s1_11 : slab true (cut 1 ds1) (share 1 0 deepFar) 1 [11] = true := by decide +kernel
theorem s1_12 : slab true (cut 1 ds1) (share 1 0 deepFar) 1 [12] = true := by decide +kernel
theorem s1_13 : slab true (cut 1 ds1) (share 1 0 deepFar) 1 [13] = true := by decide +kernel
theorem s1_14 : slab true (cut 1 ds1) (share 1 0 deepFar) 1 [14] = true := by decide +kernel
theorem s1_15 : slab true (cut 1 ds1) (share 1 0 deepFar) 1 [15] = true := by decide +kernel
theorem s1_16a : slab true (cut 1 ds1) (share 4 0 deepFar) 1 [16] = true := by decide +kernel
theorem s1_16b : slab true (cut 1 ds1) (share 4 1 deepFar) 1 [16] = true := by decide +kernel
theorem s1_16c : slab true (cut 1 ds1) (share 4 2 deepFar) 1 [16] = true := by decide +kernel
theorem s1_16d : slab true (cut 1 ds1) (share 4 3 deepFar) 1 [16] = true := by decide +kernel
theorem s1_17 : slab true (cut 1 ds1) (share 1 0 deepFar) 1 [17] = true := by decide +kernel
theorem s1_18 : slab true (cut 1 ds1) (share 1 0 deepFar) 1 [18] = true := by decide +kernel
theorem s1_19 : slab true (cut 1 ds1) (share 1 0 deepFar) 1 [19] = true := by decide +kernel
theorem s1_20 : slab true (cut 1 ds1) (share 1 0 deepFar) 1 [20] = true := by decide +kernel
theorem s1_21 : slab true (cut 1 ds1) (share 1 0 deepFar) 1 [21] = true := by decide +kernel
theorem s1_22a : slab true (cut 1 ds1) (share 4 0 deepFar) 1 [22] = true := by decide +kernel
theorem s1_22b : slab true (cut 1 ds1) (share 4 1 deepFar) 1 [22] = true := by decide +kernel
theorem s1_22c : slab true (cut 1 ds1) (share 4 2 deepFar) 1 [22] = true := by decide +kernel
theorem s1_22d : slab true (cut 1 ds1) (share 4 3 deepFar) 1 [22] = true := by decide +kernel
theorem s1_23 : slab true (cut 1 ds1) (share 1 0 deepFar) 1 [23] = true := by decide +kernel
theorem s1_24 : slab true (cut 1 ds1) (share 1 0 deepFar) 1 [24] = true := by decide +kernel
theorem s1_25 : slab true (cut 1 ds1) (share 1 0 deepFar) 1 [25] = true := by decide +kernel
theorem s1_26 : slab true (cut 1 ds1) (share 1 0 deepFar) 1 [26] = true := by decide +kernel
theorem s1_27 : slab true (cut 1 ds1) (share 1 0 deepFar) 1 [27] = true := by decide +kernel
theorem s1_28 : slab true (cut 1 ds1) (share 1 0 deepFar) 1 [28] = true := by decide +kernel
theorem s1_29a : slab true (cut 1 ds1) (share 4 0 deepFar) 1 [29] = true := by decide +kernel
theorem s1_29b : slab true (cut 1 ds1) (share 4 1 deepFar) 1 [29] = true := by decide +kernel
theorem s1_29c : slab true (cut 1 ds1) (share 4 2 deepFar) 1 [29] = true := by decide +kernel
theorem s1_29d : slab true (cut 1 ds1) (share 4 3 deepFar) 1 [29] = true := by decide +kernel
theorem s1_30 : slab true (cut 1 ds1) (share 1 0 deepFar) 1 [30] = true := by decide +kernel
theorem s1_31 : slab true (cut 1 ds1) (share 1 0 deepFar) 1 [31] = true := by decide +kernel
theorem sweep1 : ∀ p < 32, Swept true (cut 1 ds1) deepFar 1 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s1_0)) (.one s1_1)) (.one s1_2)) (.one s1_3)) ⟨4, by decide, fun r hr => (rows_add (rows_add (rows_add (rows_add (rows_none 0) s1_4a) s1_4b) s1_4c) s1_4d : ∀ r, 0 ≤ r → r < 4 → slab true (cut 1 ds1) (share 4 r deepFar) 1 [4] = true) r (Nat.zero_le r) hr⟩) (.one s1_5)) (.one s1_6)) (.one s1_7)) (.one s1_8)) (.one s1_9)) ⟨4, by decide, fun r hr => (rows_add (rows_add (rows_add (rows_add (rows_none 0) s1_10a) s1_10b) s1_10c) s1_10d : ∀ r, 0 ≤ r → r < 4 → slab true (cut 1 ds1) (share 4 r deepFar) 1 [10] = true) r (Nat.zero_le r) hr⟩) (.one s1_11)) (.one s1_12)) (.one s1_13)) (.one s1_14)) (.one s1_15)) ⟨4, by decide, fun r hr => (rows_add (rows_add (rows_add (rows_add (rows_none 0) s1_16a) s1_16b) s1_16c) s1_16d : ∀ r, 0 ≤ r → r < 4 → slab true (cut 1 ds1) (share 4 r deepFar) 1 [16] = true) r (Nat.zero_le r) hr⟩) (.one s1_17)) (.one s1_18)) (.one s1_19)) (.one s1_20)) (.one s1_21)) ⟨4, by decide, fun r hr => (rows_add (rows_add (rows_add (rows_add (rows_none 0) s1_22a) s1_22b) s1_22c) s1_22d : ∀ r, 0 ≤ r → r < 4 → slab true (cut 1 ds1) (share 4 r deepFar) 1 [22] = true) r (Nat.zero_le r) hr⟩) (.one s1_23)) (.one s1_24)) (.one s1_25)) (.one s1_26)) (.one s1_27)) (.one s1_28)) ⟨4, by decide, fun r hr => (rows_add (rows_add (rows_add (rows_add (rows_none 0) s1_29a) s1_29b) s1_29c) s1_29d : ∀ r, 0 ≤ r → r < 4 → slab true (cut 1 ds1) (share 4 r deepFar) 1 [29] = true) r (Nat.zero_le r) hr⟩) (.one s1_30)) (.one s1_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept true (cut 1 ds1) deepFar 1 p) p (Nat.zero_le p) hp

theorem sweeps2 : ∀ e, 1 ≤ e → e < 2 → ∀ p < 32, Swept true (cut e ds1) deepFar e p :=
  rows_add (rows_none 1) sweep1

end AsIf.Y1
