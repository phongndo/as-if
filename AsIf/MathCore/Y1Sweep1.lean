import AsIf.MathCore.Y1Far

/-! The sweep of `y1f` from 8 on: the inputs `M*2^(e-20)` for `0 ≤ e < 1`. -/

namespace AsIf.Y1
open MathCore BesselJ

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem s0_0 : slab true (cut 0 ds1) (share 1 0 deepFar) 0 [0] = true := by decide +kernel
theorem s0_1 : slab true (cut 0 ds1) (share 1 0 deepFar) 0 [1] = true := by decide +kernel
theorem s0_2a : slab true (cut 0 ds1) (share 8 0 deepFar) 0 [2] = true := by decide +kernel
theorem s0_2b : slab true (cut 0 ds1) (share 8 1 deepFar) 0 [2] = true := by decide +kernel
theorem s0_2c : slab true (cut 0 ds1) (share 8 2 deepFar) 0 [2] = true := by decide +kernel
theorem s0_2d : slab true (cut 0 ds1) (share 8 3 deepFar) 0 [2] = true := by decide +kernel
theorem s0_2e : slab true (cut 0 ds1) (share 8 4 deepFar) 0 [2] = true := by decide +kernel
theorem s0_2f : slab true (cut 0 ds1) (share 8 5 deepFar) 0 [2] = true := by decide +kernel
theorem s0_2g : slab true (cut 0 ds1) (share 8 6 deepFar) 0 [2] = true := by decide +kernel
theorem s0_2h : slab true (cut 0 ds1) (share 8 7 deepFar) 0 [2] = true := by decide +kernel
theorem s0_3 : slab true (cut 0 ds1) (share 1 0 deepFar) 0 [3] = true := by decide +kernel
theorem s0_4 : slab true (cut 0 ds1) (share 1 0 deepFar) 0 [4] = true := by decide +kernel
theorem s0_5 : slab true (cut 0 ds1) (share 1 0 deepFar) 0 [5] = true := by decide +kernel
theorem s0_6 : slab true (cut 0 ds1) (share 1 0 deepFar) 0 [6] = true := by decide +kernel
theorem s0_7 : slab true (cut 0 ds1) (share 1 0 deepFar) 0 [7] = true := by decide +kernel
theorem s0_8 : slab true (cut 0 ds1) (share 1 0 deepFar) 0 [8] = true := by decide +kernel
theorem s0_9 : slab true (cut 0 ds1) (share 1 0 deepFar) 0 [9] = true := by decide +kernel
theorem s0_10 : slab true (cut 0 ds1) (share 1 0 deepFar) 0 [10] = true := by decide +kernel
theorem s0_11 : slab true (cut 0 ds1) (share 1 0 deepFar) 0 [11] = true := by decide +kernel
theorem s0_12 : slab true (cut 0 ds1) (share 1 0 deepFar) 0 [12] = true := by decide +kernel
theorem s0_13 : slab true (cut 0 ds1) (share 1 0 deepFar) 0 [13] = true := by decide +kernel
theorem s0_14a : slab true (cut 0 ds1) (share 8 0 deepFar) 0 [14] = true := by decide +kernel
theorem s0_14b : slab true (cut 0 ds1) (share 8 1 deepFar) 0 [14] = true := by decide +kernel
theorem s0_14c : slab true (cut 0 ds1) (share 8 2 deepFar) 0 [14] = true := by decide +kernel
theorem s0_14d : slab true (cut 0 ds1) (share 8 3 deepFar) 0 [14] = true := by decide +kernel
theorem s0_14e : slab true (cut 0 ds1) (share 8 4 deepFar) 0 [14] = true := by decide +kernel
theorem s0_14f : slab true (cut 0 ds1) (share 8 5 deepFar) 0 [14] = true := by decide +kernel
theorem s0_14g : slab true (cut 0 ds1) (share 8 6 deepFar) 0 [14] = true := by decide +kernel
theorem s0_14h : slab true (cut 0 ds1) (share 8 7 deepFar) 0 [14] = true := by decide +kernel
theorem s0_15a : slab true (cut 0 ds1) (share 8 0 deepFar) 0 [15] = true := by decide +kernel
theorem s0_15b : slab true (cut 0 ds1) (share 8 1 deepFar) 0 [15] = true := by decide +kernel
theorem s0_15c : slab true (cut 0 ds1) (share 8 2 deepFar) 0 [15] = true := by decide +kernel
theorem s0_15d : slab true (cut 0 ds1) (share 8 3 deepFar) 0 [15] = true := by decide +kernel
theorem s0_15e : slab true (cut 0 ds1) (share 8 4 deepFar) 0 [15] = true := by decide +kernel
theorem s0_15f : slab true (cut 0 ds1) (share 8 5 deepFar) 0 [15] = true := by decide +kernel
theorem s0_15g : slab true (cut 0 ds1) (share 8 6 deepFar) 0 [15] = true := by decide +kernel
theorem s0_15h : slab true (cut 0 ds1) (share 8 7 deepFar) 0 [15] = true := by decide +kernel
theorem s0_16 : slab true (cut 0 ds1) (share 1 0 deepFar) 0 [16] = true := by decide +kernel
theorem s0_17 : slab true (cut 0 ds1) (share 1 0 deepFar) 0 [17] = true := by decide +kernel
theorem s0_18 : slab true (cut 0 ds1) (share 1 0 deepFar) 0 [18] = true := by decide +kernel
theorem s0_19 : slab true (cut 0 ds1) (share 1 0 deepFar) 0 [19] = true := by decide +kernel
theorem s0_20 : slab true (cut 0 ds1) (share 1 0 deepFar) 0 [20] = true := by decide +kernel
theorem s0_21 : slab true (cut 0 ds1) (share 1 0 deepFar) 0 [21] = true := by decide +kernel
theorem s0_22 : slab true (cut 0 ds1) (share 1 0 deepFar) 0 [22] = true := by decide +kernel
theorem s0_23 : slab true (cut 0 ds1) (share 1 0 deepFar) 0 [23] = true := by decide +kernel
theorem s0_24 : slab true (cut 0 ds1) (share 1 0 deepFar) 0 [24] = true := by decide +kernel
theorem s0_25 : slab true (cut 0 ds1) (share 1 0 deepFar) 0 [25] = true := by decide +kernel
theorem s0_26 : slab true (cut 0 ds1) (share 1 0 deepFar) 0 [26] = true := by decide +kernel
theorem s0_27a : slab true (cut 0 ds1) (share 8 0 deepFar) 0 [27] = true := by decide +kernel
theorem s0_27b : slab true (cut 0 ds1) (share 8 1 deepFar) 0 [27] = true := by decide +kernel
theorem s0_27c : slab true (cut 0 ds1) (share 8 2 deepFar) 0 [27] = true := by decide +kernel
theorem s0_27d : slab true (cut 0 ds1) (share 8 3 deepFar) 0 [27] = true := by decide +kernel
theorem s0_27e : slab true (cut 0 ds1) (share 8 4 deepFar) 0 [27] = true := by decide +kernel
theorem s0_27f : slab true (cut 0 ds1) (share 8 5 deepFar) 0 [27] = true := by decide +kernel
theorem s0_27g : slab true (cut 0 ds1) (share 8 6 deepFar) 0 [27] = true := by decide +kernel
theorem s0_27h : slab true (cut 0 ds1) (share 8 7 deepFar) 0 [27] = true := by decide +kernel
theorem s0_28 : slab true (cut 0 ds1) (share 1 0 deepFar) 0 [28] = true := by decide +kernel
theorem s0_29 : slab true (cut 0 ds1) (share 1 0 deepFar) 0 [29] = true := by decide +kernel
theorem s0_30 : slab true (cut 0 ds1) (share 1 0 deepFar) 0 [30] = true := by decide +kernel
theorem s0_31 : slab true (cut 0 ds1) (share 1 0 deepFar) 0 [31] = true := by decide +kernel
theorem sweep0 : ∀ p < 32, Swept true (cut 0 ds1) deepFar 0 p := fun p hp => (
  rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) (.one s0_0)) (.one s0_1)) ⟨8, by decide, fun r hr => (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) s0_2a) s0_2b) s0_2c) s0_2d) s0_2e) s0_2f) s0_2g) s0_2h : ∀ r, 0 ≤ r → r < 8 → slab true (cut 0 ds1) (share 8 r deepFar) 0 [2] = true) r (Nat.zero_le r) hr⟩) (.one s0_3)) (.one s0_4)) (.one s0_5)) (.one s0_6)) (.one s0_7)) (.one s0_8)) (.one s0_9)) (.one s0_10)) (.one s0_11)) (.one s0_12)) (.one s0_13)) ⟨8, by decide, fun r hr => (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) s0_14a) s0_14b) s0_14c) s0_14d) s0_14e) s0_14f) s0_14g) s0_14h : ∀ r, 0 ≤ r → r < 8 → slab true (cut 0 ds1) (share 8 r deepFar) 0 [14] = true) r (Nat.zero_le r) hr⟩) ⟨8, by decide, fun r hr => (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) s0_15a) s0_15b) s0_15c) s0_15d) s0_15e) s0_15f) s0_15g) s0_15h : ∀ r, 0 ≤ r → r < 8 → slab true (cut 0 ds1) (share 8 r deepFar) 0 [15] = true) r (Nat.zero_le r) hr⟩) (.one s0_16)) (.one s0_17)) (.one s0_18)) (.one s0_19)) (.one s0_20)) (.one s0_21)) (.one s0_22)) (.one s0_23)) (.one s0_24)) (.one s0_25)) (.one s0_26)) ⟨8, by decide, fun r hr => (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_add (rows_none 0) s0_27a) s0_27b) s0_27c) s0_27d) s0_27e) s0_27f) s0_27g) s0_27h : ∀ r, 0 ≤ r → r < 8 → slab true (cut 0 ds1) (share 8 r deepFar) 0 [27] = true) r (Nat.zero_le r) hr⟩) (.one s0_28)) (.one s0_29)) (.one s0_30)) (.one s0_31)
    : ∀ p, 0 ≤ p → p < 32 → Swept true (cut 0 ds1) deepFar 0 p) p (Nat.zero_le p) hp

theorem sweeps1 : ∀ e, 0 ≤ e → e < 1 → ∀ p < 32, Swept true (cut e ds1) deepFar e p :=
  rows_add (rows_none 0) sweep0

end AsIf.Y1
