import AsIf.Math64.DefinedRound
import AsIf.Math64.DefinedLnSide
import AsIf.Math64.Defined.ExpCore
import AsIf.Math64.Defined.PowerRound

/-!
C defines every operation of `kernels/math64/exp_core.h` and `power_round.h`, for all numbers, if
the index is inside of the table, the exponent is small and the mantissa of the base is in its
range.
-/

namespace AsIf.Math64.Defined

theorem exp_core_defined (rh rl : W64) {j : W} (h : j.toNat < 128) :
    asif_m64_exp_core_defined rh rl j = true := by
  unfold asif_m64_exp_core_defined
  simp only [blt h, Bool.and_true]

/-- The low 7 bits of an integer are an index into the table. -/
theorem exp_index (n : W) : (n &&& 127#32).toNat < 128 := by
  rw [and_low n (k := 7) rfl]
  exact Nat.mod_lt _ (by decide)

/-- The other bits of an integer are a small exponent. -/
theorem exp_shift (n : W) : -2^24 ≤ (n.sshiftRight 7).toInt ∧ (n.sshiftRight 7).toInt < 2^24 := by
  have := n.le_toInt
  have := n.toInt_lt
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  omega

/-- The mantissa of a midpoint, without its low 6 bits. -/
theorem mid_mantissa (c : W64) : Mantissa ((asif_m64_mid c).m >>> 6) := by
  have := (mid_facts c).2.1
  have := (asif_m64_mid c).m.isLt
  unfold Mantissa
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

theorem power_near_defined (fuel : Nat) (c y : W64) {mb : W64} (eb : W)
    (hb : mb = 0#64 ∨ Mantissa mb) : asif_m64_power_near_defined fuel c y mb eb = true := by
  obtain ⟨d, -, e1, e2⟩ := mid_facts c
  have o : (63#32).toInt = 63 := rfl
  have s := add_iff (a := (asif_m64_mid c).e) (b := 63#32) |>.mpr (by omega)
  unfold asif_m64_power_near_defined
  simp only [d, s, Bool.true_and]
  exact ln_side_defined fuel _ _ _ eb _ hb (mid_mantissa c)

theorem power_hard_defined (fuel : Nat) (p : Sdd) {k : W} (y : W64) {mb : W64} (eb : W)
    (k1 : -2^29 ≤ k.toInt) (k2 : k.toInt ≤ 2^29) (hb : mb = 0#64 ∨ Mantissa mb) :
    asif_m64_power_hard_defined fuel p k y mb eb = true := by
  unfold asif_m64_power_hard_defined
  dsimp only
  generalize asif_m64_fast_two_sum p.hi p.lo = s
  have v := (to_fix_range s.hi s.lo).1
  have d : (0x480000000000#128).toNat = 0x480000000000 := rfl
  generalize 0x480000000000#128 = error at *
  obtain ⟨a1, a2, a3⟩ := around (hi := s.hi) (lo := s.lo) (d := error) (k := k) (by omega)
    (by omega) k1 k2
  simp only [to_fix_defined, a1, a2, a3, power_near_defined fuel _ y eb hb, Bool.true_and, cond_iff,
    implies_true, and_true]

/-- **`asif_m64_power_round` executes no undefined operation**, for all numbers `p` and `y`. -/
theorem power_round_defined (fuel : Nat) (p : Sdd) {k : W} (y : W64) {mb : W64} (eb : W)
    (k1 : -2^29 ≤ k.toInt) (k2 : k.toInt ≤ 2^29) (hb : mb = 0#64 ∨ Mantissa mb) :
    asif_m64_power_round_defined fuel p k y mb eb = true := by
  unfold asif_m64_power_round_defined
  simp only [power_hard_defined fuel p y eb k1 k2 hb, cond_iff, implies_true, and_true]

end AsIf.Math64.Defined
