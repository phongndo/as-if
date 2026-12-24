import AsIf.Math64.Definedness
import AsIf.Math64.DefinedPowerRound
import AsIf.Math64.Defined.LogCore
import AsIf.Math64.Defined.LogRound

/-!
C defines every operation of `kernels/math64/log_core.h` and `log_round.h`, for the scaled numbers
that `asif_m64_normalize` returns and for all approximations of their logarithms.
-/

namespace AsIf.Math64.Defined

/-- What `asif_m64_normalize` returns: a significand of 53 bits. -/
def Significand (n : Sscaled) : Prop := 2^52 ≤ n.m.toNat ∧ n.m.toNat < 2^53

/-- For every positive finite number. -/
theorem normalize_of_positive {u : W64} (h0 : 0 < u.toNat) (h : u.toNat < 0x7ff0000000000000) :
    asif_m64_normalize_defined u = true ∧ Significand (asif_m64_normalize u) := by
  obtain ⟨lo, hi, -⟩ := normalize_eq h0 h
  exact ⟨Definedness.normalize h0, lo, hi⟩

/-- The same after the test of the programs for zeros, infinities and NaNs. -/
theorem normalize_significand {u : W64}
    (h : BitVec.ule 0x7fefffffffffffff#64 (u - 1#64) = false) :
    asif_m64_normalize_defined u = true ∧ Significand (asif_m64_normalize u) := by
  have := mt (special_iff u).mpr (by rw [h]; decide)
  exact normalize_of_positive (by omega) (by omega)

/-- The step with the table, which `asif_m64_ln` and `pow` share. -/
theorem ln_reduce_defined {n : Sscaled} (h : Significand n) :
    asif_m64_ln_reduce_defined n = true := by
  obtain ⟨lo, hi⟩ := h
  have i : ((n.m - 0x10000000000000#64) >>> 45).toNat < 128 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_sub,
      show (0x10000000000000#64).toNat = 2^52 from rfl]
    omega
  unfold asif_m64_ln_reduce_defined
  simp only [blt i, Bool.and_true]

theorem ln_defined {n : Sscaled} (h : Significand n) : asif_m64_ln_defined n = true :=
  ln_reduce_defined h

/-- **`asif_m64_log_exact` executes no undefined operation**, for all `hi` and `lo`. -/
theorem log_exact_defined (fuel : Nat) (hi lo : W64) {n : Sscaled} {mb : W64} (eb : W)
    (h : Significand n) (hb : mb = 0#64 ∨ Mantissa mb) :
    asif_m64_log_exact_defined fuel hi lo n mb eb = true := by
  have mz : Mantissa (n.m <<< 5) := by
    obtain ⟨lo, hi⟩ := h
    unfold Mantissa
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  unfold asif_m64_log_exact_defined
  dsimp only
  generalize hi ^^^ (hi &&& 0x8000000000000000#64) = a
  generalize lo ^^^ (hi &&& 0x8000000000000000#64) = b
  obtain ⟨-, -, e1, e2⟩ := to_fix_range a b
  obtain ⟨small, room⟩ := shifted_error a b (bits := 64) (by decide)
  obtain ⟨n1, n2⟩ := interval (e := (asif_m64_to_fix a b).e) small room (by omega) (by omega)
  simp only [to_fix_defined, n1, n2, Bool.true_and, cond_iff, implies_true, true_and]
  intro _
  generalize asif_m64_nearest _ _ = c
  obtain ⟨d, -, y1, y2⟩ := mid_facts c
  have o : (0#32).toInt = 0 := rfl
  have s := sub_iff (a := 0#32) (b := (asif_m64_mid c).e) |>.mpr (by omega)
  simp only [d, s, Bool.true_and]
  exact ln_side_defined fuel _ _ _ eb _ hb mz

end AsIf.Math64.Defined
