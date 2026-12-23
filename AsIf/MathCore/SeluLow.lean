import AsIf.MathCore.SeluSum
import AsIf.MathCore.Coshm1Low

/-!
The scaling steps of `as_if_seluf_cr`: a pair that is not normalized, a result in `[1, 4)` whose exponent moves down,
and the multiplication by 16 before an overflow.
-/

namespace AsIf.Selu
open MathCore EFT EFT.Lane Alg Grid Fused

set_option exponentiation.threshold 700
set_option maxRecDepth 100000

theorem value_step (b : Nat) (h : 1 ≤ b) : value F.n (b*2^23) = 2^(b+22) := by
  rw [value_fields (by omega), show b*2^23 % 2^23 = 0 by omega, show b*2^23/2^23 = b by omega, Nat.add_zero, ← Nat.pow_add]
  congr 1; omega

theorem field_lo {w : W} {b : Nat} (h1 : 1 ≤ b) (h : 2^(b+22) ≤ (val w).natAbs) : b*2^23 ≤ w.toNat % 2^31 := by
  rw [(val_code w).1, ← value_step b h1] at h
  exact value_le.mp h

theorem field_hi {w : W} {b : Nat} (h1 : 1 ≤ b) (h : (val w).natAbs ≤ 2^(b+22)) : w.toNat % 2^31 ≤ b*2^23 := by
  rw [(val_code w).1, ← value_step b h1] at h
  exact value_le.mp h

theorem exponent (w : W) : ((w &&& 0x7fffffff#32) >>> 23).toNat = w.toNat % 2^31 / 2^23 := by
  rw [BitVec.toNat_ushiftRight, mag_eq, Nat.shiftRight_eq_div_pow]

theorem exponent_ne {w : W} {a : Nat} (ha : a < 2^32) (d : w.toNat % 2^31 / 2^23 ≠ a) :
    ((w &&& 0x7fffffff#32) >>> 23 == BitVec.ofNat 32 a) = false := by
  rw [beq_eq_false_iff_ne]
  intro e
  have := exponent w
  rw [e, toNat_small ha] at this
  exact d this.symm

/-- `scale_code` for a pair that is not normalized: the C function normalizes it. -/
theorem scale_loose {h l k : W} {p q : Nat} (fh : finite h) (fl : finite l)
    (order : 2^10*(val l).natAbs ≤ (val h).natAbs) (lo : 2^101 ≤ (val h).natAbs)
    (hi : (val h).natAbs ≤ 2^199) (hk : k.toInt = (p:Int) - q) (k1 : -2^30 ≤ k.toInt) (k2 : k.toInt ≤ 2^30) :
    (asif_mc_scale_df_pow2 ⟨h, l⟩ k).toNat =
      round F (2^q) ((val h + val l).natAbs*2^p) + (if val h + val l < 0 then 2^31 else 0) := by
  have h1 := field_lo (b := 79) (by decide) lo
  have h2 := field_hi (b := 177) (by decide) hi
  have s1 : 2^100 ≤ (val h + val l).natAbs := by omega
  have s2 : (val h + val l).natAbs ≤ 2^200 := by omega
  by_cases big : 25 ≤ l.toNat % 2^31 / 2^23
  · have v := pair_fast fh fl (fadd_finite fh fl (by omega)) (.inl (by omega))
    have norm : fadd (asif_df_fast2sum h l).hi (asif_df_fast2sum h l).lo = (asif_df_fast2sum h l).hi := by
      apply BitVec.eq_of_toNat_eq
      change _ = (fadd h l).toNat
      rw [(LogTools.sum_code v.hi v.lo (by rw [v.sum]; omega)).1, (LogTools.sum_code fh fl (by omega)).1, v.sum]
    have sum := v.sum
    have small := v.small
    have e : asif_mc_scale_df_pow2 ⟨h, l⟩ k = finish (asif_df_fast2sum h l).hi (asif_df_fast2sum h l).lo
        (((asif_df_fast2sum h l).hi &&& 0x7fffffff#32) >>> 23) k := by
      have t1 : BitVec.ult (h &&& 0x7fffffff#32) (l &&& 0x7fffffff#32) = false := by
        have le : (val l).natAbs ≤ (val h).natAbs := by omega
        rw [(val_code l).1, (val_code h).1, value_le] at le
        unfold BitVec.ult
        rw [mag_eq, mag_eq]
        exact decide_eq_false (by omega)
      have t2 : BitVec.slt ((h &&& 0x7fffffff#32) >>> 23) 50#32 = false := by
        rw [Bool.eq_false_iff, ne_eq, BitVec.slt_iff_toInt_lt, BitVec.toInt_eq_toNat_of_lt (by rw [exponent]; omega),
          exponent, show (50#32 : W).toInt = 50 by decide]
        omega
      have t3 : BitVec.ule 25#32 ((l &&& 0x7fffffff#32) >>> 23) = true := by
        rw [BitVec.ule, exponent]; exact decide_eq_true big
      have h3 := field_lo (w := (asif_df_fast2sum h l).hi) (b := 77) (by decide) (by omega)
      unfold asif_mc_scale_df_pow2
      simp only [t1, cond_f, exponent_ne (show 255 < 2^32 by decide) (show h.toNat % 2^31 / 2^23 ≠ 255 by omega),
        exponent_ne (show 254 < 2^32 by decide) (show h.toNat % 2^31 / 2^23 ≠ 254 by omega),
        mag_beq_f (show h.toNat % 2^31 ≠ (0#32 : W).toNat by change _ ≠ 0; omega),
        mag_beq_f (show (asif_df_fast2sum h l).hi.toNat % 2^31 ≠ (0#32 : W).toNat by change _ ≠ 0; omega),
        t2, t3, Bool.or_true, cond_t, BitVec.sub_zero]
      rfl
    generalize asif_df_fast2sum h l = w at *
    have h3 := field_lo (w := w.hi) (b := 77) (by decide) (by omega)
    have h4 := field_hi (w := w.hi) (b := 179) (by decide) (by omega)
    have sign := val_signed w.hi
    have lt := w.hi.isLt
    rw [e, finish_spec v.hi v.lo norm (exponent _) (by rw [exponent]; omega) (by rw [exponent]; omega) hk k1 k2, sum]
    split at sign <;> split <;> omega
  · have tiny : (val l).natAbs ≤ 2^47 := by
      rw [(val_code l).1, ← value_step 25 (by decide)]
      exact value_le.mpr (by omega)
    exact Hyp.scale_code ⟨fh, fl, Coshm1.absorb fh fl (by omega)⟩ s1 s2 hk k1 k2

/-- A result between 1 and 4 whose exponent field moves down by `q`. -/
theorem shift_code {S : Int} {y d : W} {q : Nat} (h : y.toNat = round F 1 S.natAbs + (if S < 0 then 2^31 else 0))
    (lo : 2^149 ≤ S.natAbs) (hi : S.natAbs ≤ 2^151) (hq : q ≤ 126) (hd : d.toNat = 2^32 - q*2^23) :
    (y + d).toNat = round F (2^q) (S.natAbs*2^0) + (if S < 0 then 2^31 else 0) := by
  have b := round_between (T := S.natAbs) (b := 127*2^23) (c := 129*2^23)
    (by rw [value_step _ (by decide)]; exact lo) (by rw [value_step _ (by decide)]; exact hi) (by decide)
  have r := round_shift (p := 0) (q := q) (T := S.natAbs) (c := round F 1 S.natAbs)
    (c' := round F 1 S.natAbs - q*2^23) rfl (by omega) (by omega) (by omega) (by rw [F_inf]; omega) (by rw [F_inf]; omega)
  rw [r, BitVec.toNat_add, h, hd]
  split <;> omega

/-- The word of a positive product that is a multiple of the smallest number. An overflow gives infinity. -/
theorem mul_code {a b : W} (fa : finite a) (fb : finite b) {n : Nat} (n0 : 0 < n)
    (e : val a*val b = 2^149*(n : Int)) : (fmul a b).toNat = round F 1 n := by
  change (mul a b).toNat = _
  have room := (round_correct F (show 0 < 1 by decide) n).1
  rw [F_inf] at room
  have sc : Product.scale F = 2^149 := by decide
  unfold mul
  rw [read_val fa, read_val fb]
  have x : (val a*val b).natAbs = 2^149*n := by rw [e, Int.natAbs_mul]; rfl
  have neg : ¬ val a*val b < 0 := by omega
  have ne : val a*val b ≠ 0 := by omega
  rw [BitVec.toNat_ofNat]
  change F.pack (negative (val a*val b) _) (round F (Product.scale F) (val a*val b).natAbs) % 2^32 = _
  rw [x, sc, LogNormPdf.round_scaled]
  unfold negative Format.pack
  simp only [neg, ne, decide_false, Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  omega

/-- `16*y` for a result `y` near the top of the exponent range. An overflow gives infinity. -/
theorem sixteen {S : Int} {y : W} (h : y.toNat = round F 1 S.natAbs) (lo : 2^270 ≤ S.natAbs)
    (hi : S.natAbs ≤ 2^275) : (fmul y 0x41800000#32).toNat = round F 1 (S.natAbs*2^4) := by
  have b := round_between (T := S.natAbs) (b := 248*2^23) (c := 253*2^23)
    (by rw [value_step _ (by decide)]; exact lo) (by rw [value_step _ (by decide)]; exact hi) (by decide)
  have f16 : finite (0x41800000#32 : W) ∧ val 0x41800000#32 = 2^153 := by unfold finite; decide +kernel
  have fy : finite y := by unfold finite; rw [F_sign, F_inf]; omega
  have vy : val y = value F.n y.toNat := by
    rw [val_signed, ite_eq_right (by omega), Nat.mod_eq_of_lt (by omega)]
  have pos : 0 < value F.n y.toNat := by
    have := value_strict (show 0 < y.toNat by omega); omega
  -- The product is rounded once.
  rw [mul_code fy f16.1 (n := value F.n y.toNat*2^4) (by omega) (by
    rw [vy, f16.2, Int.natCast_mul]; generalize ((value F.n y.toNat : Nat) : Int) = v; omega), h]
  by_cases c : round F 1 S.natAbs < 251*2^23
  · have r := round_shift (p := 4) (q := 0) (T := S.natAbs) (c := round F 1 S.natAbs)
      (c' := round F 1 S.natAbs + 4*2^23) rfl (by omega) (by omega) (by omega) (by rw [F_inf]; omega) (by rw [F_inf]; omega)
    rw [show (2:Nat)^0 = 1 from rfl] at r
    rw [r]
    have e : value F.n (round F 1 S.natAbs)*2^4 = 1*value F.n (round F 1 S.natAbs + 4*2^23) := by
      rw [LogNormPdf.value_shift (by omega)]; omega
    rw [e]
    exact round_exact F (by decide) (by rw [F_inf]; omega)
  · -- Both are infinity.
    have top (T : Nat) (hT : 251*2^23 ≤ round F 1 T) : round F 1 (T*2^4) = 0x7f800000 := by
      have a := round_correct F (show 0 < 1 by decide) (T*2^4)
      have b := ((round_correct F (show 0 < 1 by decide) T).2 (251*2^23-1) (by decide)).mp (by omega)
      have v1 : value F.n (251*2^23-1) = (2^24-1)*2^249 := by decide +kernel
      have v2 : value F.n (251*2^23-1+1) = 2^273 := by decide +kernel
      have v3 : value F.n (0x7f800000-1) = (2^24-1)*2^253 := by decide +kernel
      have v4 : value F.n (0x7f800000-1+1) = 2^277 := by decide +kernel
      have c := (a.2 (0x7f800000-1) (by decide)).mpr (by
        unfold Above at b ⊢
        rw [v1, v2] at b
        rw [v3, v4]
        omega)
      have a := a.1
      rw [F_inf] at a
      omega
    have e := round_exact F (d := 1) (by decide) (show round F 1 S.natAbs ≤ F.inf by rw [F_inf]; omega)
    rw [Nat.one_mul] at e
    rw [top _ (by omega), top _ (by omega)]

end AsIf.Selu
