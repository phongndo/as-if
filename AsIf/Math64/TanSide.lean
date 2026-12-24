import AsIf.Math64.TrigSide
import AsIf.Math64.Source.TanSide

/-!
The functions of `kernels/math64/tan_side.h` as arithmetic of natural numbers, for any number `n`
of limbs. What these numbers have to do with the tangent is in `real/AsIfReal/Math64/TanSide.lean`.
-/

namespace AsIf.Math64.TanSide
open TrigSide

variable {n : Nat} {a b c d : List W64}

/-- The comparison of `(a - b)/2^10` with `ym/2^k * (c - d)`. -/
def settle (a b c d : List W64) (ym : W64) (k : W) (n : Nat) : W :=
  asif_m64_order
    (asif_m64_add (asif_m64_shr a n 10#32)
      (asif_m64_shr (asif_m64_mul_limb d n ym).2 n k) n).2
    (asif_m64_add (asif_m64_shr b n 10#32)
      (asif_m64_shr (asif_m64_mul_limb c n ym).2 n k) n).2 n

theorem settle_spec (ym : W64) (k : W) (hn : 0 < n) (la : a.length = n) (lb : b.length = n)
    (lc : c.length = n) (ld : d.length = n) (ha : big a ≤ 7 * one n) (hb : big b ≤ 7 * one n)
    (hc : big c ≤ 7 * one n) (hd : big d ≤ 7 * one n) (hy : ym.toNat < 2^54) :
    settle a b c d ym k n = sideNat (big a / 2^10 + big d * ym.toNat / 2^k.toNat)
      (big b / 2^10 + big c * ym.toNat / 2^k.toNat) := by
  have top := one_top hn
  have := one_pos n
  have bound {x : Nat} (hx : x ≤ 7 * one n) : x * ym.toNat ≤ 2^57 * one n := by
    calc x * ym.toNat ≤ (7 * one n) * 2^54 := Nat.mul_le_mul hx (by omega)
      _ ≤ 2^57 * one n := by omega
  have pc := bound hc
  have pd := bound hd
  obtain ⟨l1, e1⟩ := shr_spec 10#32 la
  obtain ⟨l2, e2⟩ := shr_spec 10#32 lb
  obtain ⟨l3, e3⟩ := mul_limb_exact ym lc (by rw [top]; omega)
  obtain ⟨l4, e4⟩ := shr_spec k l3
  obtain ⟨l5, e5⟩ := mul_limb_exact ym ld (by rw [top]; omega)
  obtain ⟨l6, e6⟩ := shr_spec k l5
  rw [show (10#32).toNat = 10 from rfl] at e1 e2
  rw [e3] at e4
  rw [e5] at e6
  have q1 := Nat.div_le_self (big a) (2^10)
  have q2 := Nat.div_le_self (big b) (2^10)
  have q3 := Nat.div_le_self (big c * ym.toNat) (2^k.toNat)
  have q4 := Nat.div_le_self (big d * ym.toNat) (2^k.toNat)
  obtain ⟨m1, f1⟩ := add_exact l1 l6 (by rw [e1, e6, top]; omega)
  obtain ⟨m2, f2⟩ := add_exact l2 l4 (by rw [e2, e4, top]; omega)
  unfold settle
  rw [order_spec m1 m2, f1, f2, e1, e2, e4, e6]

theorem ratio_side_eq (flip : W) (t : List W64) (ym : W64) (k : W) (n : Nat) :
    asif_m64_ratio_side flip t ym k n = cond (flip != 0#32)
      (settle (asif_m64_whole (limbs n) 1#64 n) (asif_m64_cos_rest (limbs n) t n)
        (asif_m64_copy (limbs n) t n) (asif_m64_sin_rest (limbs n) t n) ym k n)
      (settle (asif_m64_copy (limbs n) t n) (asif_m64_sin_rest (limbs n) t n)
        (asif_m64_whole (limbs n) 1#64 n) (asif_m64_cos_rest (limbs n) t n) ym k n) := by
  unfold asif_m64_ratio_side settle
  cases flip != 0#32 <;> rfl

/-- The comparison of `tan t` with `2^10 * ym/2^k`, or with `flip` that of `cot t`. -/
def ratioNat (flip : Bool) (n t ym k : Nat) : W :=
  cond flip
    (sideNat (one n / 2^10 + sinNat n t * ym / 2^k) (cosNat n t / 2^10 + t * ym / 2^k))
    (sideNat (t / 2^10 + cosNat n t * ym / 2^k) (sinNat n t / 2^10 + one n * ym / 2^k))

theorem ratio_side_spec {t : List W64} (flip : W) (ym : W64) (k : W) (hn : 0 < n)
    (ht : t.length = n) (hy : ym.toNat < 2^54) (small : big t * big t ≤ 10 * (one n * one n)) :
    asif_m64_ratio_side flip t ym k n =
      ratioNat (flip != 0#32) n (big t) ym.toNat k.toNat := by
  obtain ⟨h4, -⟩ := square_le (one_pos n) small
  have hs := sinNat_le small
  have hc := cosNat_le small
  obtain ⟨l1, e1⟩ := whole_spec 1#64 hn (limbs_length n)
  rw [show (1#64).toNat = 1 from rfl, Nat.one_mul] at e1
  obtain ⟨ls, es⟩ := sin_rest_spec hn (limbs_length n) ht small
  obtain ⟨lc, ec⟩ := cos_rest_spec hn (limbs_length n) ht small
  rw [ratio_side_eq, copy_eq (limbs_length n) ht]
  unfold ratioNat
  cases flip != 0#32
  · rw [Bool.cond_false, Bool.cond_false, settle_spec ym k hn ht ls l1 lc (by omega)
      (by omega) (by omega) (by omega) hy, es, ec, e1]
  · rw [Bool.cond_true, Bool.cond_true, settle_spec ym k hn l1 lc ht ls (by omega)
      (by omega) (by omega) (by omega) hy, es, ec, e1]

theorem tanpi_side_spec (m : W64) (s : W) (ym : W64) (k : W) (hn : 0 < n)
    (hm : m.toNat < 2^62) (hy : ym.toNat < 2^54)
    (small : (piNat n * m.toNat / 2^s.toNat) * (piNat n * m.toNat / 2^s.toNat) ≤
      10 * (one n * one n)) :
    asif_m64_tanpi_side m s ym k n =
      ratioNat false n (piNat n * m.toNat / 2^s.toNat) ym.toNat k.toNat := by
  have top := one_top hn
  have p := piNat_le n
  have := one_pos n
  obtain ⟨l1, e1⟩ := pi_spec hn (limbs_length n)
  obtain ⟨l2, e2⟩ := mul_limb_exact m l1 (by
    rw [e1, top]
    calc piNat n * m.toNat ≤ (4 * one n) * (2^62 - 1) := Nat.mul_le_mul p (by omega)
      _ < 2^64 * one n := by omega)
  obtain ⟨l3, e3⟩ := shr_spec s l2
  rw [e2, e1] at e3
  unfold asif_m64_tanpi_side
  dsimp only
  rw [ratio_side_spec 0#32 ym k hn l3 hy (by rw [e3]; exact small), e3]
  rfl

theorem parity (q : W) : ((q &&& 1#32) != 0#32) = (q.toNat % 4 % 2 == 1) := by
  have := other_spec q 0#32
  rw [show (0#32 != 0#32) = false from rfl, show bit false = 0#32 from rfl, BitVec.xor_zero] at this
  rw [this]
  cases q.toNat % 4 % 2 == 1 <;> rfl

theorem tan_side_spec (m : W64) (up down : W) (ym : W64) (k : W) (hn : 0 < n)
    (hy : ym.toNat < 2^54)
    (start : m.toNat * one (n + guardLimbs up) / 2^(down + 53#32).toNat <
      piNat (n + guardLimbs up) / 2)
    (small : (piNat (n + guardLimbs up) / 2 / 2^(64 * guardLimbs up)) *
      (piNat (n + guardLimbs up) / 2 / 2^(64 * guardLimbs up)) ≤ 10 * (one n * one n)) :
    ∃ q r, m.toNat * one (n + guardLimbs up) / 2^(down + 53#32).toNat * 2^up.toNat =
        q * (piNat (n + guardLimbs up) / 2) + r ∧ r < piNat (n + guardLimbs up) / 2 ∧
      asif_m64_tan_side m up down ym k n =
        ratioNat (q % 2 == 1) n (r / 2^(64 * guardLimbs up)) ym.toNat k.toNat := by
  obtain ⟨q, r, e, lt, hq, lt', et⟩ :=
    quarter_spec (t := limbs n) m up down hn (limbs_length n) start
  refine ⟨q, r, e, lt, ?_⟩
  unfold asif_m64_tan_side
  dsimp only
  have le : r / 2^(64 * guardLimbs up) ≤ piNat (n + guardLimbs up) / 2 / 2^(64 * guardLimbs up) :=
    Nat.div_le_div_right (by omega)
  rw [ratio_side_spec _ ym k hn lt' hy (by
    rw [et]; exact Nat.le_trans (Nat.mul_le_mul le le) small), parity, et, hq,
    show q % 4 % 4 % 2 = q % 2 by omega]

theorem tan_above_eq (fuel : Nat) (m : W64) (up down : W) (ym : W64) (k : W) :
    asif_m64_tan_above fuel m up down ym k =
      doubling (asif_m64_tan_side m up down ym k) fuel (k.toNat/64 + 5) := by
  rw [← start_eq]; rfl

theorem tanpi_above_eq (fuel : Nat) (m : W64) (s : W) (ym : W64) (k : W) :
    asif_m64_tanpi_above fuel m s ym k =
      doubling (asif_m64_tanpi_side m s ym k) fuel (k.toNat/64 + 5) := by
  rw [← start_eq]; rfl

end AsIf.Math64.TanSide
