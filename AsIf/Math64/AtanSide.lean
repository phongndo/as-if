import AsIf.Math64.TrigSide
import AsIf.Math64.Source.AtanSide

/-!
The function `asif_m64_atanpi_side` of `kernels/math64/atan_side.h` as arithmetic of natural
numbers, for any number `n` of limbs. It is `asif_m64_atan2_side` for the angle `π ym/2^yk`. What
these numbers have to do with the arctangent is in `real/AsIfReal/Math64/AtanSide.lean`.
-/

namespace AsIf.Math64.AtanSide
open TrigSide

variable {n : Nat}

theorem atanpi_side_eq (b : W64) (kb : W) (a : W64) (ka : W) (ym : W64) (yk : W) (n : Nat)
    (t s c o : List W64)
    (ht : asif_m64_shr (asif_m64_mul_limb (asif_m64_pi (limbs n) n) n ym).2 n yk = t)
    (hs : asif_m64_shr (asif_m64_mul_limb (asif_m64_sin_rest (limbs n) t n) n a).2 n ka = s)
    (hc : asif_m64_shr (asif_m64_mul_limb (asif_m64_cos_rest (limbs n) t n) n b).2 n kb = c)
    (ho : asif_m64_dyadic (limbs n) b kb n = o) :
    asif_m64_atanpi_side b kb a ka ym yk n =
      asif_m64_order (asif_m64_add o s n).2
        (asif_m64_add c (asif_m64_shr (asif_m64_mul_limb t n a).2 n ka) n).2 n := by
  subst ht hs hc ho
  rfl

/-- The angle, `b` and `a` with at most 53 bits. -/
theorem atanpi_side_spec (b : W64) (kb : W) (a : W64) (ka : W) (ym : W64) (yk : W) (hn : 0 < n)
    (hb : b.toNat < 2^53) (ha : a.toNat < 2^53) (hy : ym.toNat < 2^62)
    (small : (piNat n * ym.toNat / 2^yk.toNat) * (piNat n * ym.toNat / 2^yk.toNat) ≤
      10 * (one n * one n)) :
    asif_m64_atanpi_side b kb a ka ym yk n = atan2Nat false n b.toNat kb.toNat a.toNat
      ka.toNat (piNat n * ym.toNat / 2^yk.toNat) := by
  have top := one_top hn
  have := one_pos n
  have p := piNat_le n
  obtain ⟨l1, e1⟩ := pi_spec hn (limbs_length n)
  obtain ⟨l2, e2⟩ := mul_limb_exact ym l1 (by
    rw [e1, top]
    calc piNat n * ym.toNat ≤ (4 * one n) * (2^62 - 1) := Nat.mul_le_mul p (by omega)
      _ < 2^64 * one n := by omega)
  obtain ⟨lt, et⟩ := shr_spec yk l2
  rw [e2, e1] at et
  rw [← et] at small ⊢
  rw [atanpi_side_eq b kb a ka ym yk n _ _ _ _ rfl rfl rfl rfl]
  unfold atan2Nat
  rw [Bool.cond_false]
  generalize asif_m64_shr (asif_m64_mul_limb (asif_m64_pi (limbs n) n) n ym).2 n yk = t
    at lt et small ⊢
  obtain ⟨h4, -⟩ := square_le (one_pos n) small
  have hs := sinNat_le small
  have hc := cosNat_le small
  -- Every product stays below `2^57`.
  have bound {x : Nat} (c : W64) (hx : x ≤ 7 * one n) (hc : c.toNat < 2^53) :
      x * c.toNat ≤ 2^56 * one n := by
    calc x * c.toNat ≤ (7 * one n) * 2^53 := Nat.mul_le_mul hx (by omega)
      _ ≤ 2^56 * one n := by omega
  obtain ⟨ls, es⟩ := sin_rest_spec hn (limbs_length n) lt small
  obtain ⟨lc, ec⟩ := cos_rest_spec hn (limbs_length n) lt small
  obtain ⟨lo, eo⟩ := dyadic_spec b kb hn (limbs_length n)
  have bs := bound a hs ha
  have bc := bound b (by omega : cosNat n (big t) ≤ 7 * one n) hb
  have bt := bound a (by omega : big t ≤ 7 * one n) ha
  have bo := bound b (by omega : one n ≤ 7 * one n) hb
  rw [Nat.mul_comm] at bo
  obtain ⟨lc1, ec1⟩ := mul_limb_exact b lc (by rw [ec, top]; omega)
  obtain ⟨lc2, ec2⟩ := shr_spec kb lc1
  obtain ⟨lt1, et1⟩ := mul_limb_exact a lt (by rw [top]; omega)
  obtain ⟨lt2, et2⟩ := shr_spec ka lt1
  obtain ⟨ls1, es1⟩ := mul_limb_exact a ls (by rw [es, top]; omega)
  obtain ⟨ls2, es2⟩ := shr_spec ka ls1
  rw [ec1, ec] at ec2
  rw [et1] at et2
  rw [es1, es] at es2
  have ds := Nat.div_le_self (sinNat n (big t) * a.toNat) (2^ka.toNat)
  have dc := Nat.div_le_self (cosNat n (big t) * b.toNat) (2^kb.toNat)
  have dt := Nat.div_le_self (big t * a.toNat) (2^ka.toNat)
  have d1 := Nat.div_le_self (b.toNat * one n) (2^kb.toNat)
  obtain ⟨m1, f1⟩ := add_exact lo ls2 (by rw [eo, es2, top]; omega)
  obtain ⟨m2, f2⟩ := add_exact lc2 lt2 (by rw [ec2, et2, top]; omega)
  rw [order_spec m1 m2, f1, f2, eo, es2, ec2, et2]

theorem atanpi_above_eq (fuel : Nat) (b : W64) (kb : W) (a : W64) (ka : W) (ym : W64) (yk : W) :
    asif_m64_atanpi_above fuel b kb a ka ym yk =
      doubling (asif_m64_atanpi_side b kb a ka ym yk) fuel (yk.toNat/64 + 5) := by
  rw [← start_eq]; rfl

end AsIf.Math64.AtanSide
