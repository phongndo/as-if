import AsIf.MathCore.Exp10m1Main
import AsIf.MathCore.Exp10m1Tail
import AsIf.MathCore.Exp2m1Near

/-! The error of `as_if_exp10m1f_cr` for `2^-53 ≤ |x| ≤ 1/8`: the pair `x*ln 10`, the series and the sums. -/

namespace AsIf.Exp10m1
open MathCore Real32 Model Program EFT EFT.Lane Grid Hyp Tanpi
open AsIf.Exp2 (series)
open AsIf.Exp2m1 (mul_pair)

set_option exponentiation.threshold 500

/-- The words of `ln 10`. -/
theorem ln10_words : rv 0x40135d8e#32 = 4828871/2^21 ∧ rv 0xb309555d#32 = -9000285/2^48 := by
  constructor <;> decide +kernel

/-- The low word of `x*ln10.hi` is exact. -/
theorem ln10_exact {x : W} (fx : finite x) (dx : (2^21 : Int) ∣ val x) (fp : finite (fmul 0x40135d8e#32 x)) :
    finite (fmaf 0x40135d8e#32 x (fneg (fmul 0x40135d8e#32 x))) ∧
      rv (fmaf 0x40135d8e#32 x (fneg (fmul 0x40135d8e#32 x))) =
        rv 0x40135d8e#32 * rv x - rv (fmul 0x40135d8e#32 x) := by
  have f1 : finite (0x40135d8e#32 : W) := by unfold finite; decide
  have res := product_result f1 fx fp
  obtain ⟨y, hy⟩ := dx
  have eq := res.exact.mpr ⟨4828871*y, by
    rw [show val (0x40135d8e#32 : W) = 2^128*4828871 by decide +kernel, hy]
    change _ = (2^149 : Int)*_
    grind⟩
  refine ⟨res.low, ?_⟩
  have eq : ((val 0x40135d8e#32 * val x : Int) : Rat) =
      ((2^149 * (val (mul 0x40135d8e#32 x) + val (prodError 0x40135d8e#32 x)) : Int) : Rat) := congrArg _ eq
  change rv (prodError 0x40135d8e#32 x) = rv 0x40135d8e#32 * rv x - rv (mul 0x40135d8e#32 x)
  unfold rv
  push_cast at eq
  grind

/-- **The pair `x*ln 10`.** One rounding of the low part, so within `2.85/2^48*|x|`. -/
theorem mul_ln {x : W} {A : Rat} (fx : finite x) (sign : rv x = A ∨ rv x = -A) (A1 : 1/2^53 ≤ A)
    (A2 : A ≤ 2) (dx : (2^21 : Int) ∣ val x) :
    Exp.Pair (asif_df_mul_f ln10 x).hi (asif_df_mul_f ln10 x).lo ∧
      Within (rv (asif_df_mul_f ln10 x).hi + rv (asif_df_mul_f ln10 x).lo - rv x*(4828871/2^21 - 9000285/2^48))
        (285/100*A/2^48) ∧
      Within (rv (asif_df_mul_f ln10 x).hi - rv x*(4828871/2^21)) (A/2^20) := by
  have t0 : 0 ≤ tiny := by decide +kernel
  have t1 : tiny = 1/2^149 := rfl
  have hu : u = 8388609 / 140737488355328 := rfl
  obtain ⟨h1, h2⟩ := ln10_words
  have f1 : finite (0x40135d8e#32 : W) := by unfold finite; decide
  have f2 : finite (0xb309555d#32 : W) := by unfold finite; decide
  have tA : tiny ≤ A/2^96 := by rw [t1]; grind
  have wx : Within (rv x) A := by unfold Within; rcases sign with e | e <;> rw [e] <;> constructor <;> grind
  have e : asif_df_mul_f ln10 x = asif_df_fast2sum (fmul 0x40135d8e#32 x)
      (fmaf 0xb309555d#32 x (fmaf 0x40135d8e#32 x (fneg (fmul 0x40135d8e#32 x)))) := rfl
  rw [e]
  clear e
  obtain ⟨g1, n1⟩ := mul_near (B := 4828871/2^21*A) f1 fx
    (by rw [h1]; unfold Within at *; constructor <;> grind) (by grind)
  obtain ⟨g2, n2⟩ := ln10_exact fx dx g1
  generalize fmul 0x40135d8e#32 x = p at *
  generalize fmaf 0x40135d8e#32 x (fneg p) = e at *
  rw [h1] at n1 n2
  obtain ⟨g3, n3⟩ := fma_near (B := 9000285/2^48*A + (u*(4828871/2^21*A) + tiny)) f2 fx g2
    (by rw [h2, n2]; unfold Within at *; constructor <;> grind) (by rw [hu]; grind)
  rw [h2, n2] at n3
  generalize fmaf 0xb309555d#32 x e = q at *
  have wq : Within (rv q) (A/2^22) := by rw [hu] at *; unfold Within at *; constructor <;> grind
  have bp : 230/100*A ≤ rv p ∨ rv p ≤ -(230/100*A) := by
    rw [hu] at *; unfold Within at *
    rcases sign with s | s <;> rw [s] at n1
    · left; grind
    · right; grind
  have r := fast_exact (S := 23026/10000*A) g1 g3 (order_words wq bp (by grind))
    (by rw [hu] at *; unfold Within at *; constructor <;> grind) (wq.mono (by grind)) (by grind) (by grind)
  dsimp only at r
  obtain ⟨rp, re, rh⟩ := r
  refine ⟨rp, ?_, ?_⟩
  · rw [re]; rw [hu] at *; unfold Within at *; constructor <;> grind
  · rw [hu] at *; unfold Within at *; constructor <;> grind

/-- **The result near 0 is one rounding** of a number close to `T + T^2*(1/2 + T/6 + ...)`, where `T` is the
pair `x*ln 10`. `G` bounds the error of the series: `25/2^50` up to `|x| = 1/16`, `600/2^52` up to `1/8`. -/
theorem near_sum {x : W} {A G : Rat} (fx : finite x) (sign : rv x = A ∨ rv x = -A) (A1 : 1/2^53 ≤ A)
    (hG : (A ≤ 1/16 ∧ G = 25/2^50) ∨ (A ≤ 1/8 ∧ G = 600/2^52)) (dx : (2^21 : Int) ∣ val x) :
    ∃ S : Int, S ≠ 0 ∧ (Power.near ln10 x).toNat = round F 1 S.natAbs + (if S < 0 then 2^31 else 0) ∧
      ∃ T : Rat, Within (T - rv x*(4828871/2^21 - 9000285/2^48)) (285/100*A/2^48) ∧
        Within ((S : Rat)/2^149 - (T + T*T*series Expm1.coeffs T)) ((7*A + 87*(A*A))/2^48 + 531/100*(A*A*G)) := by
  have t0 : 0 ≤ tiny := by decide +kernel
  have t1 : tiny = 1/2^149 := rfl
  have hu : u = 8388609 / 140737488355328 := rfl
  have A2 : A ≤ 1/8 := by rcases hG with ⟨a, -⟩ | ⟨a, -⟩ <;> grind
  have G0 : 0 ≤ G := by rcases hG with ⟨-, g⟩ | ⟨-, g⟩ <;> rw [g] <;> decide +kernel
  have AA : 1/2^106 ≤ A*A := by
    have := Rat.mul_le_mul_of_nonneg_left A1 (show (0:Rat) ≤ 1/2^53 by decide +kernel)
    have := Rat.mul_le_mul_of_nonneg_right A1 (show (0:Rat) ≤ A by grind)
    grind
  have AA' : A*A ≤ A/8 := by
    have := Rat.mul_le_mul_of_nonneg_left A2 (show (0:Rat) ≤ A by grind)
    grind
  have tA : tiny ≤ A*A/2^42 := by rw [t1]; grind
  have tA' : tiny ≤ A/2^96 := by rw [t1]; grind
  obtain ⟨tp, tv, th⟩ := mul_ln fx sign A1 (by grind) dx
  unfold Power.near Power.small
  generalize asif_df_mul_f ln10 x = t at *
  obtain ⟨a, b⟩ := t
  dsimp only at *
  -- The pair `t`.
  have H : Within (rv a) (23027/10000*A) := by
    unfold Within at *; rcases sign with s | s <;> rw [s] at th <;> constructor <;> grind
  have Lo : Within (rv b) (23027/10000*A/2^24) := by
    have := thin_word tp.ratio 1 (B := 23027/10000*A) (by rwa [Rat.one_mul])
    rwa [Rat.one_mul] at this
  have T1 : Within (rv a + rv b) (230271/100000*A) := by unfold Within at *; constructor <;> grind
  -- The square.
  have q := mul_pair (X := 53025/10000*(A*A)) tp.hi tp.lo tp.hi tp.lo
    ((H.mul H).mono (by grind)) ((Lo.mul H).mono (by grind)) ((H.mul Lo).mono (by grind))
    ((Lo.mul Lo).mono (by grind)) (by grind) (by grind)
  dsimp only at q
  generalize asif_df_mul ⟨a, b⟩ ⟨a, b⟩ = t2 at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := q
  have Q3 : Within (rv t2.hi) (53026/10000*(A*A)) := by
    have := (H.mul H)
    rw [hu] at q3; unfold Within at *; constructor <;> grind
  -- The series.
  obtain ⟨pp, ph, ps⟩ : Exp.Pair (Power.tail ⟨a, b⟩).hi (Power.tail ⟨a, b⟩).lo ∧
      Within (rv (Power.tail ⟨a, b⟩).hi) (56/100) ∧
      Within (rv (Power.tail ⟨a, b⟩).hi + rv (Power.tail ⟨a, b⟩).lo - series Expm1.coeffs (rv a + rv b)) G := by
    rcases hG with ⟨a16, g⟩ | ⟨-, g⟩
    · have h16 : 23027/10000*A ≤ 711/4096 := by grind
      have l16 : 23027/10000*A/2^24 ≤ 2^134/2^160 := by grind
      obtain ⟨p1, p2, p3⟩ := Exp2m1.tail_bound (y := ⟨a, b⟩) tp.hi tp.lo (H.mono h16) (Lo.mono l16)
      rw [g]; exact ⟨p1, p2.mono (by decide +kernel), p3⟩
    · have h8 : 23027/10000*A ≤ 1179/4096 := by grind
      have l8 : 23027/10000*A/2^24 ≤ 2^135/2^160 := by grind
      rw [g]; exact tail_bound (y := ⟨a, b⟩) tp.hi tp.lo (H.mono h8) (Lo.mono l8)
  generalize Power.tail ⟨a, b⟩ = p at *
  have pl : Within (rv p.lo) (56/100/2^24) := by
    have := thin_word pp.ratio 1 (B := 56/100) (by rwa [Rat.one_mul])
    rwa [Rat.one_mul] at this
  -- The product of the square and the series.
  have dq := mul_pair (X := 62/100*(53026/10000*(A*A))) q1 q2 pp.hi pp.lo
    ((Q3.mul ph).mono (by grind)) ((q4.mul ph).mono (by rw [hu]; grind)) ((Q3.mul pl).mono (by grind))
    ((q4.mul pl).mono (by rw [hu]; grind)) (by grind) (by grind)
  dsimp only at dq
  rw [show asif_df_mul t2 p = asif_df_mul ⟨t2.hi, t2.lo⟩ ⟨p.hi, p.lo⟩ from rfl]
  generalize asif_df_mul ⟨t2.hi, t2.lo⟩ ⟨p.hi, p.lo⟩ = d at *
  obtain ⟨d1, d2, d3, d4, d5⟩ := dq
  have D3 : Within (rv d.hi) (29696/10000*(A*A)) := by
    have := (Q3.mul ph)
    rw [hu] at d3; unfold Within at *; constructor <;> grind
  have D4 : Within (rv d.lo) (37/10*(A*A)/2^24) := by
    rw [hu] at d4; unfold Within at *; constructor <;> grind
  -- The sum.
  have away : (23027/10000*A + 29696/10000*(A*A))/2^8 ≤ rv a + rv d.hi ∨
      rv a + rv d.hi ≤ -((23027/10000*A + 29696/10000*(A*A))/2^8) := by
    unfold Within at *
    rcases sign with s | s <;> rw [s] at th
    · left; grind
    · right; grind
  have sum := add_tight (S := 23027/10000*A + 29696/10000*(A*A)) (T := 23027/10000*A/2^24 + 37/10*(A*A)/2^24)
    tp.hi tp.lo d1 d2 (H.mono (by grind)) (D3.mono (by grind)) (Lo.mono (by grind)) (D4.mono (by grind))
    (H.add D3) (Lo.add D4) (by grind) (by grind) (by grind) (by grind) away
  dsimp only at sum
  rw [show asif_df_add ⟨a, b⟩ d = asif_df_add ⟨a, b⟩ ⟨d.hi, d.lo⟩ from rfl]
  generalize asif_df_add ⟨a, b⟩ ⟨d.hi, d.lo⟩ = r at *
  obtain ⟨rp, rs⟩ := sum
  have ne : val r.hi + val r.lo ≠ 0 := by
    intro z
    have v : rv r.hi + rv r.lo = 0 := by
      have c : ((val r.hi + val r.lo : Int) : Rat) = 0 := by rw [z]; rfl
      unfold rv; push_cast at c; grind
    unfold Within at rs Lo D4
    rcases away with w | w <;> grind
  have err : Within (rv r.hi + rv r.lo - ((rv a + rv b) + (rv a + rv b)*(rv a + rv b)*series Expm1.coeffs (rv a + rv b)))
      ((7*A + 87*(A*A))/2^48 + 531/100*(A*A*G)) := by
    have split : rv r.hi + rv r.lo - ((rv a + rv b) + (rv a + rv b)*(rv a + rv b)*series Expm1.coeffs (rv a + rv b)) =
        (rv r.hi + rv r.lo - (rv a + rv b + rv d.hi + rv d.lo)) +
        (rv d.hi + rv d.lo - (rv t2.hi + rv t2.lo)*(rv p.hi + rv p.lo)) +
        (rv t2.hi + rv t2.lo - (rv a + rv b)*(rv a + rv b))*(rv p.hi + rv p.lo) +
        (rv a + rv b)*(rv a + rv b)*(rv p.hi + rv p.lo - series Expm1.coeffs (rv a + rv b)) := by grind
    rw [split]
    have wp : Within (rv p.hi + rv p.lo) (5601/10000) := by unfold Within at *; constructor <;> grind
    have e3 := q5.mul wp
    have e4 := ((T1.mul T1).mul ps).mono (show (230271/100000*A)*(230271/100000*A)*G ≤ 531/100*(A*A*G) by
      have : (230271/100000*A)*(230271/100000*A) ≤ 531/100*(A*A) := by grind
      have := Rat.mul_le_mul_of_nonneg_right this G0
      grind)
    have e123 := ((rs.add d5).add e3).mono (show _ ≤ (7*A + 87*(A*A))/2^48 by rw [hu]; grind)
    exact e123.add e4
  refine ⟨val r.hi + val r.lo, ne, add_code rp.hi rp.lo ne, rv a + rv b, tv, ?_⟩
  have e : ((val r.hi + val r.lo : Int) : Rat)/2^149 = rv r.hi + rv r.lo := by unfold rv; push_cast; grind
  rw [e]
  exact err

end AsIf.Exp10m1
