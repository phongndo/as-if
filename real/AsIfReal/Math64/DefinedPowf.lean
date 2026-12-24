import AsIf.Math64.DefinedLogRound
import AsIf.Math64.DefinedPowfNear
import AsIf.Math64.Defined.Powf
import AsIfReal.Math64.DefinedExp
import AsIfReal.Math64.Powf

/-!
C defines every operation that `powf` of `kernels/math64` executes, for every pair of words. The
conversion in `asif_m64_exp_near` needs a number: `PowfFast.exponent_near` gives it for `|x| ≠ 1`,
and the program has returned before for `|x| = 1`.
-/

namespace AsIf.Math64.Defined

theorem parity32_defined (u : W) : asif_m64_parity32_defined u = true := by
  have hb : (u >>> 23).toNat = u.toNat / 2^23 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  unfold asif_m64_parity32_defined
  dsimp only
  rw [cond_iff]
  refine ⟨fun _ => rfl, fun low => ?_⟩
  rw [cond_iff]
  refine ⟨fun _ => rfl, fun high => ?_⟩
  have low : ¬ (u >>> 23).toNat < 127 := by simpa [BitVec.ult] using low
  have high : ¬ 150 < (u >>> 23).toNat := by simpa [BitVec.ult] using high
  have s : (150#32 - u >>> 23).toNat < 32 := by
    rw [BitVec.toNat_sub, show (150#32).toNat = 150 from rfl]
    omega
  simp only [blt s, Bool.cond_self, Bool.and_self]

theorem widen32_defined {u : W} (h : 0 < u.toNat) : asif_m64_widen32_defined u = true := by
  have e : (BitVec.setWidth 64 u).toNat = u.toNat := by
    rw [BitVec.toNat_setWidth]
    omega
  unfold asif_m64_widen32_defined
  dsimp only
  rw [cond_iff]
  refine ⟨fun _ => rfl, fun low => ?_⟩
  have low : ¬ 0x800000 ≤ (BitVec.setWidth 64 u).toNat := by simpa [BitVec.ule] using low
  generalize BitVec.setWidth 64 u = v at *
  have nz : v.toNat ≠ 0 := by omega
  have l : v.toNat.log2 < 23 := (Nat.log2_lt nz).mpr (by omega)
  have c := clzll_eq v
  have ne : (v != 0#64) = true := by
    rw [bne_iff_ne]
    rintro rfl
    exact nz rfl
  have i : (BitVec.signExtend 64 (clzll v)).toNat = 63 - v.toNat.log2 := by
    rw [BitVec.signExtend_eq_setWidth_of_msb_false (by
      rw [BitVec.msb_eq_decide, decide_eq_false_iff_not]; omega), BitVec.toNat_setWidth, c]
    omega
  have s : (BitVec.signExtend 64 (clzll v) - 11#64).toNat < 64 := by
    rw [BitVec.toNat_sub, i, show (11#64).toNat = 11 from rfl]
    omega
  simp only [ne, blt s, Bool.and_self]

end AsIf.Math64.Defined

namespace AsIf.Math64
open Defined Float64 AsIfReal AsIfReal.Math64 AsIfReal.Math64.Defined

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

theorem Defined.exp_near_defined {t : W64} (ft : finite t) (h : |real64 t| ≤ 2^14) :
    asif_m64_exp_near_defined t = true := by
  obtain ⟨⟨fc, vc⟩, -⟩ := factors
  have k := exp_shift (d2i32 (drint (dmul t 0x40671547652b82fe#64)))
  have o : (1023#32).toInt = 1023 := rfl
  have s := add_iff (a := (d2i32 (drint (dmul t 0x40671547652b82fe#64))).sshiftRight 7)
    (b := 1023#32) |>.mpr (by omega)
  unfold asif_m64_exp_near_defined
  simp only [fits_rint_mul ft fc h vc, exp_core_defined _ _ (exp_index _), s, Bool.true_and]

/-- **`as_if_powf_cr` executes no undefined operation**, for every pair of words. -/
theorem as_if_powf_cr_is_defined (fuel : Nat) (x y : W) :
    as_if_powf_cr_defined fuel x y = true := by
  have low := Fmodf.and_low x
  have lowy := Fmodf.and_low y
  have ex {u v : W} (h : (u == v) = false) : u ≠ v := beq_eq_false_iff_ne.mp h
  unfold as_if_powf_cr_defined
  dsimp only
  rw [cond_iff]
  refine ⟨fun _ => rfl, fun c1 => ?_⟩
  rw [cond_iff]
  refine ⟨fun _ => rfl, fun c2 => ?_⟩
  rw [parity32_defined, Bool.true_and, cond_iff]
  refine ⟨fun _ => rfl, fun c3 => ?_⟩
  rw [cond_iff]
  refine ⟨fun _ => rfl, fun c4 => ?_⟩
  rw [cond_iff]
  refine ⟨fun _ => rfl, fun c5 => ?_⟩
  -- What is left has a finite `y`, and an `|x|` that is neither 0, 1 nor infinite.
  rw [Bool.or_eq_false_iff] at c1 c2 c4
  rw [Bool.or_eq_false_iff] at c4
  have y0 := ex c1.1
  have x1 := ex c1.2
  have x0 := ex c4.1.1
  have x2 := ex c4.1.2
  have y2 := ex c4.2
  have not_one : x &&& 0x7fffffff#32 ≠ 0x3f800000#32 := by
    intro e
    rw [e, beq_self_eq_true, Bool.true_and, bne_eq_false_iff_eq] at c3
    rw [c3, e, beq_self_eq_true, Bool.and_true, bne_eq_false_iff_eq] at c5
    exact x1 c5
  have big {u : W} (h : BitVec.ult 0x7f800000#32 u = false) (n : u ≠ 0x7f800000#32) :
      u.toNat < 0x7f800000 := by
    have h : ¬ 0x7f800000 < u.toNat := by simpa [BitVec.ult] using h
    have n : u.toNat ≠ 0x7f800000 := fun e => n (BitVec.eq_of_toNat_eq e)
    omega
  have a1 := big c2.1 x2
  have yf := big c2.2 y2
  have a0 : 0 < (x &&& 0x7fffffff#32).toNat :=
    Nat.pos_of_ne_zero fun e => x0 (BitVec.eq_of_toNat_eq e)
  have ne := Powf.real_ne_one (a := x &&& 0x7fffffff#32) (by omega)
    fun e => not_one (BitVec.eq_of_toNat_eq e)
  have fy : EFT.Lane.finite y := by rw [lowy] at yf; exact yf
  obtain ⟨-, u0, u1⟩ := PowfFast.f2d_code a0 a1
  obtain ⟨ft, -⟩ := PowfFast.exponent_near a0 a1 ne fy
  have n := normalize_of_positive u0 u1
  rw [AsIf.Math64.Powf.widen32_eq a0 a1]
  simp only [widen32_defined a0, n.1, ln_defined n.2, Bool.true_and]
  generalize dmul (f2d y) (asif_m64_ln (asif_m64_normalize (f2d (x &&& 0x7fffffff#32)))).hi = t
    at *
  rw [cond_iff]
  refine ⟨fun _ => rfl, fun t1 => ?_⟩
  rw [cond_iff]
  refine ⟨fun _ => rfl, fun t2 => ?_⟩
  obtain ⟨⟨fA, eA⟩, ⟨fB, eB⟩, -⟩ := Powf.constants
  have t1 := mt (dlt_iff fA ft).mpr (by rw [t1]; decide)
  have t2 := mt (dlt_iff ft fB).mpr (by rw [t2]; decide)
  rw [eA] at t1
  rw [eB] at t2
  have s : |real64 t| ≤ 2^14 := abs_le.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  rw [exp_near_defined ft s, Bool.true_and, cond_iff]
  exact ⟨fun _ => rfl, fun _ => powf_near_defined fuel _ x0 y0⟩

end AsIf.Math64
