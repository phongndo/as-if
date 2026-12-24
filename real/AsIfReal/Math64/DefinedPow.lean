import AsIf.Math64.DefinedLogRound
import AsIf.Math64.DefinedPowNear
import AsIf.Math64.DefinedPowerRound
import AsIf.Math64.DefinedRound
import AsIf.Math64.Defined.Pow
import AsIfReal.Math64.DefinedConvert
import AsIfReal.Math64.DefinedExp
import AsIfReal.Math64.Pow

/-!
C defines every operation that `pow` of `kernels/math64` executes, for every pair of arguments.
-/

namespace AsIf.Math64.Defined
open AsIf.Math64

theorem parity64_defined (u : W64) : asif_m64_parity64_defined u = true := by
  have hb : (BitVec.setWidth 32 (u >>> 52)).toNat = u.toNat / 2^52 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
  unfold asif_m64_parity64_defined
  dsimp only
  rw [cond_iff]
  refine ⟨fun _ => rfl, fun low => ?_⟩
  rw [cond_iff]
  refine ⟨fun _ => rfl, fun high => ?_⟩
  rw [BitVec.ult_eq_decide, hb, decide_eq_false_iff_not,
    show (1023#32).toNat = 1023 from rfl] at low
  rw [BitVec.ult_eq_decide, hb, decide_eq_false_iff_not,
    show (0x433#32).toNat = 1075 from rfl] at high
  have s : (0x433#32 - BitVec.setWidth 32 (u >>> 52)).toNat < 64 := by
    rw [BitVec.toNat_sub, hb, show (0x433#32).toNat = 1075 from rfl]
    omega
  simp only [blt s, Bool.cond_self, Bool.and_self]

end AsIf.Math64.Defined

namespace AsIf.Math64
open Defined Float64 AsIfReal.Math64 AsIfReal.Math64.Defined

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

theorem Defined.pow_exp_defined {t : Sdd} (ft : finite t.hi) (h : |real64 t.hi| ≤ 2^14) :
    asif_m64_pow_exp_defined t = true := by
  obtain ⟨⟨fc, vc⟩, -⟩ := factors
  have k := exp_shift (d2i32 (drint (dmul t.hi 0x40671547652b82fe#64)))
  unfold asif_m64_pow_exp_defined
  simp only [fits_rint_mul ft fc h vc, exp_core_defined _ _ (exp_index _), Bool.true_and,
    dd_near_defined _ (bits := 66#32) (by decide) (by decide),
    dd_code_defined _ (bits := 66#32) (k := (d2i32 (drint (dmul t.hi
      0x40671547652b82fe#64))).sshiftRight 7) (by omega) (by omega) (by decide) (by decide),
    Bool.cond_self]

/-- **`as_if_pow_cr` executes no undefined operation**, for every pair of words. -/
theorem as_if_pow_cr_is_defined (fuel : Nat) (x y : W64) :
    as_if_pow_cr_defined fuel x y = true := by
  have low := Pow.and_low x
  have lowy := Pow.and_low y
  have ex {u v : W64} (h : (u == v) = false) : u ≠ v := beq_eq_false_iff_ne.mp h
  unfold as_if_pow_cr_defined
  dsimp only
  rw [cond_iff]
  refine ⟨fun _ => rfl, fun c1 => ?_⟩
  rw [cond_iff]
  refine ⟨fun _ => rfl, fun c2 => ?_⟩
  rw [parity64_defined, Bool.true_and, cond_iff]
  refine ⟨fun _ => rfl, fun c3 => ?_⟩
  rw [cond_iff]
  refine ⟨fun _ => rfl, fun c4 => ?_⟩
  rw [cond_iff]
  refine ⟨fun _ => rfl, fun c5 => ?_⟩
  rw [cond_iff]
  refine ⟨fun _ => rfl, fun c6 => ?_⟩
  -- What is left has `2^-64 ≤ |y| < 2^64`, and an `|x|` that is neither 0, 1 nor infinite.
  rw [Bool.or_eq_false_iff] at c1 c2 c4
  rw [Bool.or_eq_false_iff] at c4
  have x1 := ex c1.2
  have x0 := ex c4.1.1
  have x2 := ex c4.1.2
  have y2 : (y &&& 0x7fffffffffffffff#64).toNat < 0x43f0000000000000 := by
    simpa [BitVec.ule] using c4.2
  have y1 : 0x3bf0000000000000 ≤ (y &&& 0x7fffffffffffffff#64).toNat := by
    simpa [BitVec.ult] using c6
  rw [lowy] at y1 y2
  have not_one : x &&& 0x7fffffffffffffff#64 ≠ 0x3ff0000000000000#64 := by
    intro e
    rw [e, beq_self_eq_true, Bool.true_and, bne_eq_false_iff_eq] at c3
    rw [c3, e, beq_self_eq_true, Bool.and_true, bne_eq_false_iff_eq] at c5
    exact x1 c5
  have a1 : (x &&& 0x7fffffffffffffff#64).toNat < 0x7ff0000000000000 := by
    have h : ¬ 0x7ff0000000000000 < (x &&& 0x7fffffffffffffff#64).toNat := by
      simpa [BitVec.ult] using c2.1
    have n : (x &&& 0x7fffffffffffffff#64).toNat ≠ 0x7ff0000000000000 :=
      fun e => x2 (BitVec.eq_of_toNat_eq e)
    omega
  have a0 : 0 < (x &&& 0x7fffffffffffffff#64).toNat :=
    Nat.pos_of_ne_zero fun e => x0 (BitVec.eq_of_toNat_eq e)
  have ne : real64 (x &&& 0x7fffffffffffffff#64) ≠ 1 :=
    fun e => not_one (LogRound.eq_one (by omega) e)
  have fy : finite y := Nat.lt_trans y2 (by decide +kernel)
  obtain ⟨⟨⟨ft, -⟩, -⟩, -⟩ := AsIfReal.Math64.Pow.exponent a0 a1 ne fy
    (AsIfReal.Math64.Pow.not_tiny y1) (AsIfReal.Math64.Pow.not_large y2)
  have n := normalize_of_positive a0 a1
  rw [n.1, show asif_m64_pow_ln_defined (asif_m64_normalize (x &&& 0x7fffffffffffffff#64)) = true
    from ln_reduce_defined n.2, Bool.true_and, Bool.true_and]
  generalize asif_m64_dd_mul_d (asif_m64_pow_ln (asif_m64_normalize
    (x &&& 0x7fffffffffffffff#64))) y = t at *
  rw [cond_iff]
  refine ⟨fun _ => rfl, fun t1 => ?_⟩
  rw [cond_iff]
  refine ⟨fun _ => rfl, fun t2 => ?_⟩
  obtain ⟨⟨fA, -, A2⟩, fB, B1, -⟩ := AsIfReal.Math64.Pow.constants
  have t1 := not_lt.mp (mt (dlt_iff fA ft).mpr (by rw [t1]; decide))
  have t2 := not_lt.mp (mt (dlt_iff ft fB).mpr (by rw [t2]; decide))
  have s : |real64 t.hi| ≤ 2^14 := abs_le.mpr ⟨by norm_num at B1 ⊢; linarith,
    by norm_num at A2 ⊢; linarith⟩
  rw [pow_exp_defined ft s, Bool.true_and, cond_iff]
  exact ⟨fun _ => rfl, fun _ => pow_near_defined fuel _ a0 (by omega) y2⟩

end AsIf.Math64
