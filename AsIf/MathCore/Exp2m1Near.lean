import AsIf.MathCore.Exp2m1Tail
import AsIf.MathCore.SinhFar

/-! The error of `as_if_exp2m1f_cr` for `2^-51 ≤ |x| ≤ 1/4`: the pair `x*ln 2`, the series and the sums. -/

namespace AsIf.Exp2m1
open MathCore Real32 Model Program EFT EFT.Lane Grid Hyp Tanpi
open AsIf.Exp2 (series)

set_option exponentiation.threshold 500

/-- A product of two pairs, with absolute terms for subnormal parts. `X` bounds the product of the high words. -/
theorem mul_pair {ah al bh bl : W} {X : Rat} (f1 : finite ah) (f2 : finite al) (f3 : finite bh)
    (f4 : finite bl) (hp : Within (rv ah * rv bh) X) (h1 : Within (rv al * rv bh) (X/2^24))
    (h2 : Within (rv ah * rv bl) (X/2^24)) (h3 : Within (rv al * rv bl) (X/2^48)) (X0 : 0 ≤ X)
    (big : X ≤ 2^80) :
    let r := asif_df_mul ⟨ah, al⟩ ⟨bh, bl⟩
    finite r.hi ∧ finite r.lo ∧ Within (rv r.hi - rv ah * rv bh) (6*u*X + 10*tiny) ∧
      Within (rv r.lo) (11/10*u*X + 8*tiny) ∧
      Within (rv r.hi + rv r.lo - (rv ah + rv al) * (rv bh + rv bl)) (122/10*u^2*X + 8*tiny) := by
  dsimp only [asif_df_mul, asif_df_2prod]
  have t0 : 0 ≤ tiny := by decide +kernel
  have t1 : tiny ≤ 1/2^140 := by decide +kernel
  have hu : u = 8388609 / 140737488355328 := rfl
  obtain ⟨g1, n1⟩ := mul_near f1 f3 hp (by grind)
  generalize fmul ah bh = p at *
  have vn : rv (fneg p) = -rv p := rv_neg p
  obtain ⟨g2, n2⟩ := fma_near (c := fneg p) (B := u*X + tiny) f1 f3 (finite_neg g1)
    (by rw [vn]; unfold Within at *; constructor <;> grind) (by rw [hu]; grind)
  rw [vn] at n2
  generalize fmaf ah bh (fneg p) = e at *
  obtain ⟨g3, n3⟩ := fma_near (c := e) (B := X/2^24 + (u*X + tiny) + (u*(u*X+tiny) + tiny)) f2 f3 g2
    (by unfold Within at *; constructor <;> grind) (by rw [hu]; grind)
  generalize fmaf al bh e = d at *
  obtain ⟨g4, n4⟩ := fma_near (c := d) (B := 301/100*u*X + 4*tiny) f1 f4 g3
    (by rw [hu] at *; unfold Within at *; constructor <;> grind) (by rw [hu]; grind)
  generalize fmaf ah bl d = c at *
  have r := fast_near (S := X + 6*u*X + 8*tiny) (T := 302/100*u*X + 6*tiny) g1 g4
    (by rw [hu] at *; unfold Within at *; constructor <;> grind)
    (by rw [hu] at *; unfold Within at *; constructor <;> grind)
    (by rw [hu]; grind) (by rw [hu]; grind) (by rw [hu]; grind)
  dsimp only at r
  generalize asif_df_fast2sum p c = r at *
  have split : (rv ah + rv al) * (rv bh + rv bl) =
      rv ah * rv bh + rv al * rv bh + rv ah * rv bl + rv al * rv bl := by grind
  rw [split]
  generalize rv ah * rv bh = P at *
  generalize rv al * rv bh = P1 at *
  generalize rv ah * rv bl = P2 at *
  generalize rv al * rv bl = P3 at *
  obtain ⟨k1, k2, r1, r2, r3⟩ := r
  rw [hu] at *
  unfold Within at *
  refine ⟨k1, k2, ?_, ?_, ?_⟩ <;> constructor <;> grind

/-- The words of `ln 2`. -/
theorem ln2_words : rv 0x3f317218#32 = 11629080/2^24 ∧ rv 0xb102e308#32 = -8577800/2^52 := by
  constructor <;> decide +kernel

/-- The low word of `x*ln2.hi` is exact. -/
theorem ln2_exact {x : W} (fx : finite x) (dx : (2^21 : Int) ∣ val x) (fp : finite (fmul 0x3f317218#32 x)) :
    finite (fmaf 0x3f317218#32 x (fneg (fmul 0x3f317218#32 x))) ∧
      rv (fmaf 0x3f317218#32 x (fneg (fmul 0x3f317218#32 x))) =
        rv 0x3f317218#32 * rv x - rv (fmul 0x3f317218#32 x) := by
  have f1 : finite (0x3f317218#32 : W) := by unfold finite; decide
  have res := product_result f1 fx fp
  obtain ⟨y, hy⟩ := dx
  have eq := res.exact.mpr ⟨1453635*y, by
    rw [show val (0x3f317218#32 : W) = 2^128*1453635 by decide +kernel, hy]
    change _ = (2^149 : Int)*_
    grind⟩
  refine ⟨res.low, ?_⟩
  have eq : ((val 0x3f317218#32 * val x : Int) : Rat) =
      ((2^149 * (val (mul 0x3f317218#32 x) + val (prodError 0x3f317218#32 x)) : Int) : Rat) := congrArg _ eq
  change rv (prodError 0x3f317218#32 x) = rv 0x3f317218#32 * rv x - rv (mul 0x3f317218#32 x)
  unfold rv
  push_cast at eq
  grind

/-- **The pair `x*ln 2`.** One rounding of the low part, so within `0.73/2^48` relative. -/
theorem mul_ln {x : W} {A : Rat} (fx : finite x) (sign : rv x = A ∨ rv x = -A) (A1 : 1/2^51 ≤ A)
    (A2 : A ≤ 1/4) (dx : (2^21 : Int) ∣ val x) :
    Exp.Pair (asif_df_mul_f ln2 x).hi (asif_df_mul_f ln2 x).lo ∧
      Within (rv (asif_df_mul_f ln2 x).hi + rv (asif_df_mul_f ln2 x).lo - rv x*(11629080/2^24 - 8577800/2^52))
        (73/100*A/2^48) ∧
      Within (rv (asif_df_mul_f ln2 x).hi - rv x*(11629080/2^24)) (A/2^23) := by
  have t0 : 0 ≤ tiny := by decide +kernel
  have t1 : tiny = 1/2^149 := rfl
  have hu : u = 8388609 / 140737488355328 := rfl
  obtain ⟨h1, h2⟩ := ln2_words
  have f1 : finite (0x3f317218#32 : W) := by unfold finite; decide
  have f2 : finite (0xb102e308#32 : W) := by unfold finite; decide
  have tA : tiny ≤ A/2^98 := by rw [t1]; grind
  have wx : Within (rv x) A := by unfold Within; rcases sign with e | e <;> rw [e] <;> constructor <;> grind
  have e : asif_df_mul_f ln2 x = asif_df_fast2sum (fmul 0x3f317218#32 x)
      (fmaf 0xb102e308#32 x (fmaf 0x3f317218#32 x (fneg (fmul 0x3f317218#32 x)))) := rfl
  rw [e]
  clear e
  obtain ⟨g1, n1⟩ := mul_near (B := 11629080/2^24*A) f1 fx
    (by rw [h1]; unfold Within at *; constructor <;> grind) (by grind)
  obtain ⟨g2, n2⟩ := ln2_exact fx dx g1
  generalize fmul 0x3f317218#32 x = p at *
  generalize fmaf 0x3f317218#32 x (fneg p) = e at *
  rw [h1] at n1 n2
  obtain ⟨g3, n3⟩ := fma_near (B := 8577800/2^52*A + (u*(11629080/2^24*A) + tiny)) f2 fx g2
    (by rw [h2, n2]; unfold Within at *; constructor <;> grind) (by rw [hu]; grind)
  rw [h2, n2] at n3
  generalize fmaf 0xb102e308#32 x e = q at *
  have wq : Within (rv q) (A/2^24) := by rw [hu] at *; unfold Within at *; constructor <;> grind
  have bp : 69/100*A ≤ rv p ∨ rv p ≤ -(69/100*A) := by
    rw [hu] at *; unfold Within at *
    rcases sign with s | s <;> rw [s] at n1
    · left; grind
    · right; grind
  have r := fast_exact (S := 6932/10000*A) g1 g3 (order_words wq bp (by grind))
    (by rw [hu] at *; unfold Within at *; constructor <;> grind) (wq.mono (by grind)) (by grind) (by grind)
  dsimp only at r
  obtain ⟨rp, re, rh⟩ := r
  refine ⟨rp, ?_, ?_⟩
  · rw [re]; rw [hu] at *; unfold Within at *; constructor <;> grind
  · rw [hu] at *; unfold Within at *; constructor <;> grind

/-- **The result near 0 is one rounding** of a number close to `T + T^2*(1/2 + T/6 + ...)`, where `T` is the
pair `x*ln 2`. -/
theorem near_sum {x : W} {A : Rat} (fx : finite x) (sign : rv x = A ∨ rv x = -A) (A1 : 1/2^51 ≤ A)
    (A2 : A ≤ 1/4) (dx : (2^21 : Int) ∣ val x) :
    ∃ S : Int, S ≠ 0 ∧ (Power.near ln2 x).toNat = round F 1 S.natAbs + (if S < 0 then 2^31 else 0) ∧
      ∃ T : Rat, Within (T - rv x*(11629080/2^24 - 8577800/2^52)) (73/100*A/2^48) ∧
        Within ((S : Rat)/2^149 - (T + T*T*series Expm1.coeffs T)) ((2101/1000*A + 11*(A*A))/2^48) := by
  have t0 : 0 ≤ tiny := by decide +kernel
  have t1 : tiny = 1/2^149 := rfl
  have hu : u = 8388609 / 140737488355328 := rfl
  have AA : 1/2^102 ≤ A*A := by
    have := Rat.mul_le_mul_of_nonneg_left A1 (show (0:Rat) ≤ 1/2^51 by decide +kernel)
    have := Rat.mul_le_mul_of_nonneg_right A1 (show (0:Rat) ≤ A by grind)
    grind
  have AA' : A*A ≤ A/4 := by
    have := Rat.mul_le_mul_of_nonneg_left A2 (show (0:Rat) ≤ A by grind)
    grind
  have tA : tiny ≤ A*A/2^46 := by rw [t1]; grind
  have tA' : tiny ≤ A/2^98 := by rw [t1]; grind
  obtain ⟨tp, tv, th⟩ := mul_ln fx sign A1 A2 dx
  unfold Power.near Power.small
  generalize asif_df_mul_f ln2 x = t at *
  obtain ⟨a, b⟩ := t
  dsimp only at *
  -- The pair `t`.
  have H : Within (rv a) (6932/10000*A) := by
    unfold Within at *; rcases sign with s | s <;> rw [s] at th <;> constructor <;> grind
  have Lo : Within (rv b) (6932/10000*A/2^24) := by
    have := thin_word tp.ratio 1 (B := 6932/10000*A) (by rwa [Rat.one_mul])
    rwa [Rat.one_mul] at this
  have T1 : Within (rv a + rv b) (69321/100000*A) := by unfold Within at *; constructor <;> grind
  -- The square.
  have q := mul_pair (X := 4806/10000*(A*A)) tp.hi tp.lo tp.hi tp.lo
    ((H.mul H).mono (by grind)) ((Lo.mul H).mono (by grind)) ((H.mul Lo).mono (by grind))
    ((Lo.mul Lo).mono (by grind)) (by grind) (by grind)
  dsimp only at q
  generalize asif_df_mul ⟨a, b⟩ ⟨a, b⟩ = t2 at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := q
  have Q3 : Within (rv t2.hi) (4807/10000*(A*A)) := by
    have := (H.mul H)
    rw [hu] at q3; unfold Within at *; constructor <;> grind
  -- The series.
  obtain ⟨pp, ph, ps⟩ := tail_bound (y := ⟨a, b⟩) tp.hi tp.lo
    (H.mono (by grind)) (Lo.mono (by grind))
  dsimp only at pp ph ps
  generalize Power.tail ⟨a, b⟩ = p at *
  have pl : Within (rv p.lo) (55/100/2^24) := by
    have := thin_word pp.ratio 1 (B := 55/100) (by rwa [Rat.one_mul])
    rwa [Rat.one_mul] at this
  -- The product of the square and the series.
  have dq := mul_pair (X := 61/100*(4806/10000*(A*A))) q1 q2 pp.hi pp.lo
    ((Q3.mul ph).mono (by grind)) ((q4.mul ph).mono (by rw [hu]; grind)) ((Q3.mul pl).mono (by grind))
    ((q4.mul pl).mono (by rw [hu]; grind)) (by grind) (by grind)
  dsimp only at dq
  rw [show asif_df_mul t2 p = asif_df_mul ⟨t2.hi, t2.lo⟩ ⟨p.hi, p.lo⟩ from rfl]
  generalize asif_df_mul ⟨t2.hi, t2.lo⟩ ⟨p.hi, p.lo⟩ = d at *
  obtain ⟨d1, d2, d3, d4, d5⟩ := dq
  have D3 : Within (rv d.hi) (2645/10000*(A*A)) := by
    have := (Q3.mul ph)
    rw [hu] at d3; unfold Within at *; constructor <;> grind
  have D4 : Within (rv d.lo) (33/100*(A*A)/2^24) := by
    rw [hu] at d4; unfold Within at *; constructor <;> grind
  -- The sum.
  have away : (6932/10000*A + 2645/10000*(A*A))/2^8 ≤ rv a + rv d.hi ∨
      rv a + rv d.hi ≤ -((6932/10000*A + 2645/10000*(A*A))/2^8) := by
    unfold Within at *
    rcases sign with s | s <;> rw [s] at th
    · left; grind
    · right; grind
  have sum := add_tight (S := 6932/10000*A + 2645/10000*(A*A)) (T := 6932/10000*A/2^24 + 33/100*(A*A)/2^24)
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
      ((2101/1000*A + 11*(A*A))/2^48) := by
    have split : rv r.hi + rv r.lo - ((rv a + rv b) + (rv a + rv b)*(rv a + rv b)*series Expm1.coeffs (rv a + rv b)) =
        (rv r.hi + rv r.lo - (rv a + rv b + rv d.hi + rv d.lo)) +
        (rv d.hi + rv d.lo - (rv t2.hi + rv t2.lo)*(rv p.hi + rv p.lo)) +
        (rv t2.hi + rv t2.lo - (rv a + rv b)*(rv a + rv b))*(rv p.hi + rv p.lo) +
        (rv a + rv b)*(rv a + rv b)*(rv p.hi + rv p.lo - series Expm1.coeffs (rv a + rv b)) := by grind
    rw [split]
    have wp : Within (rv p.hi + rv p.lo) (5501/10000) := by unfold Within at *; constructor <;> grind
    have e3 := q5.mul wp
    have e4 := (T1.mul T1).mul ps
    generalize series Expm1.coeffs (rv a + rv b) = z at *
    generalize (rv a + rv b)*(rv a + rv b) = y at *
    rw [hu] at *
    unfold Within at rs d5 e3 e4 ⊢
    constructor <;> grind
  refine ⟨val r.hi + val r.lo, ne, add_code rp.hi rp.lo ne, rv a + rv b, tv, ?_⟩
  have e : ((val r.hi + val r.lo : Int) : Rat)/2^149 = rv r.hi + rv r.lo := by unfold rv; push_cast; grind
  rw [e]
  exact err

end AsIf.Exp2m1
