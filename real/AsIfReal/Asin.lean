import AsIfReal.Rsqrt1p
import AsIfReal.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import AsIf.MathCore.AsinPoints

/-!
The arcsine on real numbers. The first part bounds the error of the arithmetic that `asinf`, `acosf`,
`asinpif` and `acospif` share: the polynomial `asif_asin_poly_df` and the root `asif_sqrt_df`.
-/

namespace AsIfReal.Asin
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Alg
open AsIfReal.Softsign AsIfReal.Hypot1 AsIfReal.Rsqrt1p
open Real (arcsin arccos)
open Sqrt1pm1 (real_code finite_of)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

variable {a : W} {r s : DF}

/-- `asif_df_add` when the sum does not cancel more than 12 bits. `L` bounds the low parts. -/
theorem df_add_real {L : ℝ} (r1 : finite r.hi) (r2 : finite r.lo) (s1 : finite s.hi)
    (s2 : finite s.lo) (hl : |real r.lo| + |real s.lo| ≤ L)
    (small : L ≤ 1/2^12 * |real r.hi + real s.hi|) (big : |real r.hi| + |real s.hi| ≤ 2^90) :
    Ok (asif_df_add r s) ∧ |dv (asif_df_add r s) - (dv r + dv s)| ≤
      1/2^24*(1+1/2^10) * (2/2^24 * |real r.hi + real s.hi| + L) := by
  obtain ⟨H, hH⟩ : ∃ H, H = |real r.hi + real s.hi| := ⟨_, rfl⟩
  have H0 : 0 ≤ H := hH ▸ abs_nonneg _
  have t1 := abs_add_le (real r.hi) (real s.hi)
  have t2 := abs_add_le (real r.lo) (real s.lo)
  have l0 := abs_nonneg (real r.lo)
  have l1 := abs_nonneg (real s.lo)
  obtain ⟨o1, e1⟩ := two_real r1 s1 (by norm_num [-abs_nonneg] at *; linarith)
  obtain ⟨o2, e2⟩ := two_real r2 s2 (by norm_num [-abs_nonneg] at *; linarith)
  unfold asif_df_add
  dsimp only
  have p1 := ok_parts o1
  have p2 := ok_parts o2
  have q1 := o1.small
  have q2 := o2.small
  rw [e1, ← hH] at p1
  rw [e2] at p2
  rw [← hH] at small t1 ⊢
  generalize asif_df_2sum r.hi s.hi = S at *
  generalize asif_df_2sum r.lo s.lo = T at *
  have Hb : H ≤ 2^90 := by linarith
  have Sl : |real S.lo| ≤ 1/2^24*(1+1/2^23)*H := by norm_num [-abs_nonneg] at *; linarith
  have Th : |real T.hi| ≤ (1+1/2^23)*L := by norm_num [-abs_nonneg] at *; linarith
  have Tl : |real T.lo| ≤ 1/2^23*L := by norm_num [-abs_nonneg] at *; linarith
  have L0 : 0 ≤ L := by linarith
  clear p2 q1 q2 t1 t2 l0 l1 big hl
  have t4 := abs_add_le (real S.lo) (real T.hi)
  obtain ⟨f1, d1⟩ := add_real o1.lo o2.hi (by norm_num [-abs_nonneg] at *; linarith)
  have n1 := abs_near d1
  generalize fadd S.lo T.hi = U at *
  have Lb : |real U| ≤ (1+1/2^21)*(1/2^24*H + L) := by norm_num [-abs_nonneg] at *; linarith
  have t5 := abs_add_le (real S.hi) (real U)
  obtain ⟨o3, e3⟩ := fast_real o1.hi f1 (by norm_num [-abs_nonneg] at *; linarith)
    (by norm_num [-abs_nonneg] at *; linarith)
  have p3 := ok_parts o3
  rw [e3] at p3
  generalize asif_df_fast2sum S.hi U = V at *
  have Vh1 : (1-1/2^11)*H ≤ |real V.hi| := by
    have t6 := abs_add_le (real S.hi + real U) (-real U)
    rw [abs_neg, add_neg_cancel_right] at t6
    norm_num [-abs_nonneg] at *; linarith
  have Vh2 : |real V.hi| ≤ (1+1/2^11)*H := by norm_num [-abs_nonneg] at *; linarith
  have Vl : |real V.lo| ≤ 1/2^24*(1+1/2^11)*H := by
    have := o3.small
    norm_num [-abs_nonneg] at *; linarith
  clear p3 t5 t4 n1
  have t7 := abs_add_le (real V.lo) (real T.lo)
  obtain ⟨f2, d2⟩ := add_real o3.lo o2.lo (by norm_num [-abs_nonneg] at *; linarith)
  have n2 := abs_near d2
  generalize fadd V.lo T.lo = N at *
  have Nb : |real N| ≤ (1+1/2^10-1/2^20)*(1/2^24*H) + 1/2^22*L := by
    norm_num [-abs_nonneg] at *; linarith
  have t8 := abs_add_le (real V.hi) (real N)
  obtain ⟨o4, e4⟩ := fast_real o3.hi f2 (by norm_num [-abs_nonneg] at *; linarith)
    (by norm_num [-abs_nonneg] at *; linarith)
  refine ⟨o4, ?_⟩
  have split : real V.hi + real N - (dv r + dv s) =
      (real U - (real S.lo + real T.hi)) + (real N - (real V.lo + real T.lo)) := by
    have a1 : dv S = real S.hi + real S.lo := rfl
    have a2 : dv T = real T.hi + real T.lo := rfl
    have a3 : dv V = real V.hi + real V.lo := rfl
    have a4 : dv r = real r.hi + real r.lo := rfl
    have a5 : dv s = real s.hi + real s.lo := rfl
    linarith
  rw [e4, split]
  refine (abs_add_le _ _).trans ?_
  clear split e1 e2 e3 e4 t7 t8 n2 Vh1 Vh2 Vl Tl Th Sl p1 hH
  norm_num [-abs_nonneg] at *; linarith

/-! The constants. -/

theorem real_of {w : W} {k : ℤ} (h : val w = k) : real w = (k : ℝ)/2^149 := by
  unfold real; rw [h]

/-- The six coefficients that are pairs, from `x^3` to `x^13`. -/
def pairs : List (DF × ℚ) := [
  (⟨0x3e2aaaab#32, 0xb1aaaaab#32⟩, 11184811/67108864 - 11184811/2251799813685248),
  (⟨0x3d99999a#32, 0xb14ccd13#32⟩, 5033165/67108864 - 13421843/4503599627370496),
  (⟨0x3d36db6e#32, 0xb091ce0f#32⟩, 5991863/134217728 - 9555471/9007199254740992),
  (⟨0x3cf8e38e#32, 0x2eed8312#32⟩, 8155591/268435456 + 7782793/72057594037927936),
  (⟨0x3cb745d9#32, 0xaf5f7d98#32⟩, 12010969/536870912 - 1830835/9007199254740992),
  (⟨0x3c8e269b#32, 0xaf41aaf8#32⟩, 9315995/536870912 - 1586527/9007199254740992)]

/-- The other seven, up to `x^27`. -/
def singles : List (W × ℚ) := [
  (0x3c64e784#32, 3750369/268435456), (0x3c3c1329#32, 12325673/1073741824),
  (0x3c292106#32, 5542019/536870912), (0x3bb2d4e2#32, 5859953/1073741824),
  (0x3c8e8c4a#32, 4671013/268435456), (0xbc735554#32, -3986773/268435456),
  (0x3ceb9596#32, 7719627/268435456)]

def pairOk (x : DF × ℚ) : Bool :=
  decide (finite x.1.hi) && decide (finite x.1.lo) && decide (x.2*2^149 = val x.1.hi + val x.1.lo) &&
    decide (2^24*(val x.1.lo).natAbs ≤ (val x.1.hi).natAbs) && decide (0 < val x.1.hi)

def singleOk (x : W × ℚ) : Bool := decide (finite x.1) && decide (x.2*2^149 = val x.1)

theorem pairs_ok : pairs.all pairOk = true := by decide +kernel
theorem singles_ok : singles.all singleOk = true := by decide +kernel

theorem pair_const {c : DF} {q : ℚ} (h : (c, q) ∈ pairs) :
    Ok c ∧ dv c = (q:ℝ) ∧ 0 < real c.hi := by
  have := List.all_eq_true.mp pairs_ok _ h
  simp only [pairOk, Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨⟨⟨⟨f1, f2⟩, e⟩, sm⟩, p⟩ := this
  refine ⟨⟨f1, f2, natAbs_real sm⟩, ?_, ?_⟩
  · have e : (q:ℝ)*2^149 = val c.hi + val c.lo := by exact_mod_cast e
    unfold dv real
    rw [← add_div, ← e]; field_simp
  · unfold real
    have : (0:ℝ) < val c.hi := by exact_mod_cast p
    positivity

theorem single_const {c : W} {q : ℚ} (h : (c, q) ∈ singles) : finite c ∧ real c = (q:ℝ) := by
  have := List.all_eq_true.mp singles_ok _ h
  simp only [singleOk, Bool.and_eq_true, decide_eq_true_eq] at this
  have e : (q:ℝ)*2^149 = val c := by exact_mod_cast this.2
  refine ⟨this.1, ?_⟩
  unfold real
  rw [← e]; field_simp

/-! The polynomial. -/

/-- The part in single precision, and the whole polynomial in `x^2`. -/
noncomputable def lowP (z : ℝ) : ℝ := 3750369/268435456 + z*(12325673/1073741824 + z*(
  5542019/536870912 + z*(5859953/1073741824 + z*(4671013/268435456 + z*(-3986773/268435456 +
    z*(7719627/268435456))))))

noncomputable def polyP (z : ℝ) : ℝ := (11184811/67108864 - 11184811/2251799813685248) +
  z*((5033165/67108864 - 13421843/4503599627370496) +
  z*((5991863/134217728 - 9555471/9007199254740992) +
  z*((8155591/268435456 + 7782793/72057594037927936) +
  z*((12010969/536870912 - 1830835/9007199254740992) +
  z*((9315995/536870912 - 1586527/9007199254740992) + z*lowP z)))))

theorem range_step {z l h v : ℝ} (z0 : 0 ≤ z) (z1 : z ≤ 2501/10000) (lv : l ≤ v) (vh : v ≤ h)
    (l0 : l ≤ 0) (h0 : 0 ≤ h) : 2501/10000*l ≤ z*v ∧ z*v ≤ 2501/10000*h := by
  constructor
  · calc 2501/10000*l ≤ z*l := mul_le_mul_of_nonpos_right z1 l0
      _ ≤ z*v := mul_le_mul_of_nonneg_left lv z0
  · calc z*v ≤ z*h := mul_le_mul_of_nonneg_left vh z0
      _ ≤ 2501/10000*h := mul_le_mul_of_nonneg_right z1 h0

/-- One step in single precision. The errors are in units of `2^-24`. -/
theorem fma_step {t p c : W} {z P C e B : ℝ} (ft : finite t) (fp : finite p)
    (hc : finite c ∧ real c = C) (t0 : 0 ≤ real t) (t1 : real t ≤ 1/4)
    (tz : |real t - z| ≤ 1/2^26) (hp : |real p - P| ≤ e/2^24) (e1 : e ≤ 1)
    (hP : |P| ≤ 1/32) (hB : |C + z*P| ≤ B) (B1 : B ≤ 1) :
    finite (fmaf t p c) ∧ |real (fmaf t p c) - (C + z*P)| ≤ (e/4 + B + 1/100)/2^24 := by
  have m : |real t * real p - z*P| ≤ e/2^24/4 + 1/2^31 := by
    have a := abs_add_le (real t * (real p - P)) ((real t - z)*P)
    rw [show real t * (real p - P) + (real t - z)*P = real t * real p - z*P by ring, abs_mul, abs_mul,
      abs_of_nonneg t0] at a
    have b : real t * |real p - P| ≤ 1/4*(e/2^24) := mul_le_mul t1 hp (abs_nonneg _) (by norm_num)
    have c : |real t - z| * |P| ≤ 1/2^26*(1/32) := mul_le_mul tz hP (abs_nonneg _) (by norm_num)
    norm_num [-abs_nonneg] at *; linarith
  have n : |real t * real p + real c| ≤ B + e/2^24/4 + 1/2^31 := by
    have e' : real t * real p + real c - (C + z*P) = real t * real p - z*P := by rw [hc.2]; ring
    have := abs_near (e' ▸ m : |real t * real p + real c - (C + z*P)| ≤ e/2^24/4 + 1/2^31)
    linarith
  obtain ⟨f, d⟩ := fma_real ft fp hc.1 (n.trans (by norm_num; linarith))
  refine ⟨f, ?_⟩
  have a := abs_add_le (real (fmaf t p c) - (real t * real p + real c)) (real t * real p - z*P)
  rw [hc.2] at a d n
  rw [show real (fmaf t p c) - (real t * real p + C) + (real t * real p - z*P) =
    real (fmaf t p c) - (C + z*P) by ring] at a
  have e0 : 0 ≤ e := by
    have := (abs_nonneg _).trans hp
    norm_num at this; linarith
  norm_num [-abs_nonneg] at *; linarith

/-- The product of the first word of `t` and the single-precision part. -/
theorem low_real {t : DF} (ot : Ok t) (z0 : 1/2^54 ≤ real t.hi) (z1 : real t.hi ≤ 1/4) :
    let p := fmaf t.hi (fmaf t.hi (fmaf t.hi (fmaf t.hi (fmaf t.hi (fmaf t.hi 0x3ceb9596#32
      0xbc735554#32) 0x3c8e8c4a#32) 0x3bb2d4e2#32) 0x3c292106#32) 0x3c3c1329#32) 0x3c64e784#32
    finite (fmul t.hi p) ∧ 1/80 ≤ lowP (dv t) ∧ lowP (dv t) ≤ 18/1000 ∧
      |real (fmul t.hi p) - dv t * lowP (dv t)| ≤ dv t * (73/1000/2^24) := by
  intro p
  have sm := ot.small
  have T0 : 0 < real t.hi := lt_of_lt_of_le (by positivity) z0
  rw [abs_of_pos T0] at sm
  have d : dv t = real t.hi + real t.lo := rfl
  have tz : |real t.hi - dv t| ≤ 1/2^24*real t.hi := by
    rw [d, show real t.hi - (real t.hi + real t.lo) = -real t.lo by ring, abs_neg]; exact sm
  have tz' := abs_le.mp tz
  generalize dv t = z at *
  have Z0 : 0 ≤ z := by norm_num at *; linarith
  have Z1 : z ≤ 2501/10000 := by norm_num at *; linarith
  have tz2 : |real t.hi - z| ≤ 1/2^26 := tz.trans (by norm_num at *; linarith)
  have T0' := T0.le
  -- The exact values.
  obtain ⟨v5, h5⟩ : ∃ v : ℝ, v = -3986773/268435456 + z*(7719627/268435456) := ⟨_, rfl⟩
  obtain ⟨v4, h4⟩ : ∃ v : ℝ, v = 4671013/268435456 + z*v5 := ⟨_, rfl⟩
  obtain ⟨v3, h3⟩ : ∃ v : ℝ, v = 5859953/1073741824 + z*v4 := ⟨_, rfl⟩
  obtain ⟨v2, h2⟩ : ∃ v : ℝ, v = 5542019/536870912 + z*v3 := ⟨_, rfl⟩
  obtain ⟨v1, h1⟩ : ∃ v : ℝ, v = 12325673/1073741824 + z*v2 := ⟨_, rfl⟩
  have h0 : lowP z = 3750369/268435456 + z*v1 := by rw [h1, h2, h3, h4, h5]; rfl
  have r5 := range_step (l := 0) (h := 29/1000) (v := 7719627/268435456) Z0 Z1 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have b5 : -149/10000 ≤ v5 ∧ v5 ≤ 0 := by rw [h5]; constructor <;> norm_num at r5 ⊢ <;> linarith
  have r4 := range_step Z0 Z1 b5.1 b5.2 (by norm_num) (by norm_num)
  have b4 : 0 ≤ v4 ∧ v4 ≤ 175/10000 := by rw [h4]; constructor <;> norm_num at r4 ⊢ <;> linarith
  have r3 := range_step Z0 Z1 b4.1 b4.2 (by norm_num) (by norm_num)
  have b3 : 0 ≤ v3 ∧ v3 ≤ 99/10000 := by rw [h3]; constructor <;> norm_num at r3 ⊢ <;> linarith
  have r2 := range_step Z0 Z1 b3.1 b3.2 (by norm_num) (by norm_num)
  have b2 : 0 ≤ v2 ∧ v2 ≤ 129/10000 := by rw [h2]; constructor <;> norm_num at r2 ⊢ <;> linarith
  have r1 := range_step Z0 Z1 b2.1 b2.2 (by norm_num) (by norm_num)
  have b1 : 0 ≤ v1 ∧ v1 ≤ 148/10000 := by rw [h1]; constructor <;> norm_num at r1 ⊢ <;> linarith
  have r0 := range_step Z0 Z1 b1.1 b1.2 (by norm_num) (by norm_num)
  have b0 : 1/80 ≤ lowP z ∧ lowP z ≤ 177/10000 := by
    rw [h0]; constructor <;> norm_num at r0 ⊢ <;> linarith
  clear r5 r4 r3 r2 r1 r0
  -- The computed ones.
  have w {c : W} {q : ℚ} (h : (c, q) ∈ singles) := single_const h
  have c6 := w (c := 0x3ceb9596#32) (q := 7719627/268435456) (by decide +kernel)
  have c5 := w (c := 0xbc735554#32) (q := -3986773/268435456) (by decide +kernel)
  have c4 := w (c := 0x3c8e8c4a#32) (q := 4671013/268435456) (by decide +kernel)
  have c3 := w (c := 0x3bb2d4e2#32) (q := 5859953/1073741824) (by decide +kernel)
  have c2 := w (c := 0x3c292106#32) (q := 5542019/536870912) (by decide +kernel)
  have c1 := w (c := 0x3c3c1329#32) (q := 12325673/1073741824) (by decide +kernel)
  have c0 := w (c := 0x3c64e784#32) (q := 3750369/268435456) (by decide +kernel)
  push_cast at c0 c1 c2 c3 c4 c5 c6
  have s5 := fma_step ot.hi c6.1 c5 T0' z1 tz2 (P := 7719627/268435456) (e := 0) (B := 149/10000)
    (by rw [c6.2]; norm_num) (by norm_num) (by norm_num [abs_of_pos])
    (by rw [← h5, abs_le]; constructor <;> linarith) (by norm_num)
  rw [← h5] at s5
  have s4 := fma_step ot.hi s5.1 c4 T0' z1 tz2 s5.2 (by norm_num) (B := 175/10000)
    (by rw [abs_le]; constructor <;> linarith) (by rw [← h4, abs_le]; constructor <;> linarith)
    (by norm_num)
  rw [← h4] at s4
  have s3 := fma_step ot.hi s4.1 c3 T0' z1 tz2 s4.2 (by norm_num) (B := 99/10000)
    (by rw [abs_le]; constructor <;> linarith) (by rw [← h3, abs_le]; constructor <;> linarith)
    (by norm_num)
  rw [← h3] at s3
  have s2 := fma_step ot.hi s3.1 c2 T0' z1 tz2 s3.2 (by norm_num) (B := 129/10000)
    (by rw [abs_le]; constructor <;> linarith) (by rw [← h2, abs_le]; constructor <;> linarith)
    (by norm_num)
  rw [← h2] at s2
  have s1 := fma_step ot.hi s2.1 c1 T0' z1 tz2 s2.2 (by norm_num) (B := 148/10000)
    (by rw [abs_le]; constructor <;> linarith) (by rw [← h1, abs_le]; constructor <;> linarith)
    (by norm_num)
  rw [← h1] at s1
  have s0 := fma_step ot.hi s1.1 c0 T0' z1 tz2 s1.2 (by norm_num) (B := 177/10000)
    (by rw [abs_le]; constructor <;> linarith) (by rw [← h0, abs_le]; constructor <;> linarith)
    (by norm_num)
  rw [← h0] at s0
  change finite p ∧ |real p - _| ≤ _ at s0
  generalize p = q at s0 ⊢
  clear s1 s2 s3 s4 s5 c0 c1 c2 c3 c4 c5 c6 h0 h1 h2 h3 h4 h5 b1 b2 b3 b4 b5 w
  generalize lowP z = P at *
  obtain ⟨fq, e⟩ := s0
  have qb : |real q| ≤ 178/10000 := by
    have := abs_near e
    rw [abs_of_nonneg (by linarith : 0 ≤ P)] at this
    norm_num at *; linarith
  have m : |real t.hi * real q - z*P| ≤ real t.hi * (539/10000)/2^24 := by
    have a := abs_add_le (real t.hi * (real q - P)) ((real t.hi - z)*P)
    rw [show real t.hi * (real q - P) + (real t.hi - z)*P = real t.hi * real q - z*P by ring,
      abs_mul, abs_mul, abs_of_pos T0, abs_of_nonneg (by linarith : 0 ≤ P)] at a
    have b := mul_le_mul_of_nonneg_left e T0.le
    have c : |real t.hi - z| * P ≤ 1/2^24*real t.hi*(177/10000) :=
      mul_le_mul tz b0.2 (by linarith) (by positivity)
    norm_num at *; linarith
  have M : |real t.hi * real q| ≤ real t.hi * (178/10000) := by
    rw [abs_mul, abs_of_pos T0]; exact mul_le_mul_of_nonneg_left qb T0.le
  obtain ⟨f, d⟩ := mul_real ot.hi fq (M.trans (by norm_num at *; linarith))
  refine ⟨f, b0.1, b0.2.trans (by norm_num), ?_⟩
  have a := abs_add_le (real (fmul t.hi q) - real t.hi * real q) (real t.hi * real q - z*P)
  rw [sub_add_sub_cancel] at a
  norm_num [-abs_nonneg] at *; linarith

/-- One step of the scheme on pairs. `A` and `F` bound the error of `p`. -/
theorem horner_step {c p t : DF} {P C Pm A F : ℝ} (oc : Ok c) (op : Ok p) (ot : Ok t)
    (z0 : 1/2^54 ≤ real t.hi) (z1 : real t.hi ≤ 1/4) (hc : dv c = C) (c0 : 0 < real c.hi)
    (c1 : 1/60 ≤ C) (c2 : C ≤ 1/5) (hp : |dv p - P| ≤ A/2^48 + F) (p0 : 1/60 ≤ P) (p1 : P ≤ Pm)
    (pm : Pm ≤ 1/5) (A0 : 0 ≤ A) (A1 : A ≤ 1) (F1 : F ≤ 1/2^24) :
    Ok (asif_df_add c (asif_df_mul p t)) ∧ |dv (asif_df_add c (asif_df_mul p t)) - (C + dv t*P)| ≤
      (A*(251/1000) + 151/100*Pm + 302/100*(C + 251/1000*Pm))/2^48 + dv t*F := by
  have T0 : 0 < real t.hi := lt_of_lt_of_le (by positivity) z0
  have ts := ot.small
  have cs := oc.small
  have ps := op.small
  rw [abs_of_pos T0] at ts
  rw [abs_of_pos c0] at cs
  have ts' := abs_le.mp ts
  have cs' := abs_le.mp cs
  have hp' := abs_le.mp hp
  have dt : dv t = real t.hi + real t.lo := rfl
  have dc : dv c = real c.hi + real c.lo := rfl
  have dp : dv p = real p.hi + real p.lo := rfl
  have P0 : 0 < real p.hi := by
    by_contra h
    have h := not_lt.mp h
    rw [abs_of_nonpos h] at ps
    have := abs_le.mp ps
    norm_num at *; linarith
  rw [abs_of_pos P0] at ps
  have ps' := abs_le.mp ps
  have ph0 : 1/64 ≤ real p.hi := by norm_num at *; linarith
  have ph1 : real p.hi ≤ Pm + 1/2^22 := by norm_num at *; linarith
  have Z0 : 0 < dv t := by norm_num at *; linarith
  have Z1 : dv t ≤ 2501/10000 := by norm_num at *; linarith
  have ch0 : real c.hi ≤ C + 1/2^24 := by norm_num at *; linarith
  have ch1 : C - 1/2^24 ≤ real c.hi := by norm_num at *; linarith
  have M0 : 0 < real p.hi * real t.hi := mul_pos P0 T0
  have M1 : real p.hi * real t.hi ≤ 1/4*(Pm + 1/2^22) := by
    calc real p.hi * real t.hi ≤ (Pm + 1/2^22) * (1/4) := mul_le_mul ph1 z1 T0.le (by linarith)
      _ = _ := by ring
  have M2 : 1/2^60 ≤ real p.hi * real t.hi := by
    calc (1:ℝ)/2^60 = 1/64*(1/2^54) := by norm_num
      _ ≤ _ := mul_le_mul ph0 z0 (by positivity) P0.le
  obtain ⟨om, em⟩ := df_mul_real op.hi op.lo ot.hi ot.lo
    (by rw [abs_of_pos P0]; norm_num [-abs_nonneg] at *; linarith)
    (by rw [abs_of_pos T0]; norm_num [-abs_nonneg] at *; linarith)
    (by rw [abs_of_pos M0]; norm_num at *; linarith) (by rw [abs_of_pos M0]; exact M2)
  rw [abs_of_pos M0] at em
  have e1 : |dv p * dv t - dv t*P| ≤ A*(2501/10000)/2^48 + dv t*F := by
    rw [show dv p * dv t - dv t*P = dv t*(dv p - P) by ring, abs_mul, abs_of_pos Z0]
    have := mul_le_mul_of_nonneg_left hp Z0.le
    have := mul_le_mul_of_nonneg_right Z1 (by positivity : 0 ≤ A/2^48)
    rw [mul_add] at *
    norm_num [-abs_nonneg] at *; linarith
  have q0 : dv p * dv t ≤ 1/2^20 + 1/4*Pm + 1/2^20 := by
    have a : dv p ≤ Pm + 1/2^21 := by norm_num at *; linarith
    have b : dv t ≤ 1/4 + 1/2^26 := by norm_num at *; linarith
    have := mul_le_mul a b Z0.le (by linarith : 0 ≤ Pm + 1/2^21)
    norm_num at *; linarith
  have q1 : 0 ≤ dv p * dv t := mul_nonneg (by norm_num at *; linarith) Z0.le
  generalize asif_df_mul p t = m at *
  have ms := om.small
  have em' := abs_le.mp em
  have dm : dv m = real m.hi + real m.lo := rfl
  have mh : |real m.hi| ≤ 1/4*Pm + 1/2^18 := by
    have a := abs_sub_abs_le_abs_sub (real m.hi) (-real m.lo)
    rw [sub_neg_eq_add, ← dm, abs_neg] at a
    have b := abs_near em
    rw [abs_of_nonneg q1] at b
    norm_num [-abs_nonneg] at *; linarith
  have mh' := abs_le.mp mh
  have ml : -(1/2^20) ≤ real m.hi := by
    have := (abs_le.mp ms).2
    norm_num [-abs_nonneg] at *; linarith
  have S0 : 0 < real c.hi + real m.hi := by norm_num at *; linarith
  have S1 : real c.hi + real m.hi ≤ C + 1/4*Pm + 1/2^17 := by norm_num at *; linarith
  have S2 : 1/64 ≤ real c.hi + real m.hi := by norm_num at *; linarith
  obtain ⟨oa, ea⟩ := df_add_real (r := c) (s := m) (L := 1/2^24*(C + 1/4*Pm + 1/2^17)) oc.hi oc.lo
    om.hi om.lo (by norm_num [-abs_nonneg] at *; linarith)
    (by rw [abs_of_pos S0]; norm_num [-abs_nonneg] at *; linarith)
    (by rw [abs_of_pos c0]; norm_num [-abs_nonneg] at *; linarith)
  rw [abs_of_pos S0] at ea
  refine ⟨oa, ?_⟩
  generalize asif_df_add c m = R at *
  have t1 := abs_add_le (dv R - (dv c + dv m)) ((dv m - dv p*dv t) + (dv p*dv t - dv t*P))
  have t2 := abs_add_le (dv m - dv p*dv t) (dv p*dv t - dv t*P)
  rw [show dv R - (dv c + dv m) + ((dv m - dv p*dv t) + (dv p*dv t - dv t*P)) =
    dv R - (C + dv t*P) by rw [hc]; ring] at t1
  generalize dv t*F = X at *
  clear ts cs ps ts' cs' ps' hp hp' dt dc dp em' dm mh mh' ml q0 q1 S0 S2 hc ms
  norm_num [-abs_nonneg] at *; linarith

/-- The first sum on pairs. -/
theorem poly_start {t : DF} (ot : Ok t) (z0 : 1/2^54 ≤ real t.hi) (z1 : real t.hi ≤ 1/4) :
    let p := asif_df_add_f ⟨0x3c8e269b#32, 0xaf41aaf8#32⟩ (fmul t.hi (fmaf t.hi (fmaf t.hi (fmaf t.hi
      (fmaf t.hi (fmaf t.hi (fmaf t.hi 0x3ceb9596#32 0xbc735554#32) 0x3c8e8c4a#32) 0x3bb2d4e2#32)
      0x3c292106#32) 0x3c3c1329#32) 0x3c64e784#32))
    let P := (9315995/536870912 - 1586527/9007199254740992) + dv t*lowP (dv t)
    Ok p ∧ 1/60 ≤ P ∧ P ≤ 219/10000 ∧ |dv p - P| ≤ (4/100)/2^48 + dv t*(73/1000/2^24) := by
  intro p P
  obtain ⟨fq, l0, l1, el⟩ := low_real ot z0 z1
  have T0 : 0 < real t.hi := lt_of_lt_of_le (by positivity) z0
  have ts := ot.small
  rw [abs_of_pos T0] at ts
  have ts' := abs_le.mp ts
  have dt : dv t = real t.hi + real t.lo := rfl
  have Z0 : 0 < dv t := by norm_num at *; linarith
  have Z1 : dv t ≤ 2501/10000 := by norm_num at *; linarith
  have c5 := pair_const (c := ⟨0x3c8e269b#32, 0xaf41aaf8#32⟩)
    (q := 9315995/536870912 - 1586527/9007199254740992) (by decide +kernel)
  push_cast at c5
  obtain ⟨P5, h5⟩ : ∃ v, v = P := ⟨_, rfl⟩
  have h5' : P5 = (9315995/536870912 - 1586527/9007199254740992) + dv t*lowP (dv t) := h5
  change Ok (asif_df_add_f _ (fmul _ _)) ∧ _
  rw [← h5]
  have hp : p = asif_df_add_f ⟨0x3c8e269b#32, 0xaf41aaf8#32⟩ (fmul t.hi _) := rfl
  rw [hp]
  clear hp h5
  clear p P
  rename' h5' => h5
  generalize fmul t.hi _ = m at fq el ⊢
  have q0 := mul_le_mul Z1 l1 (by linarith) (by norm_num)
  have q1 := mul_nonneg Z0.le (by linarith : 0 ≤ lowP (dv t))
  have el' := abs_le.mp el
  have g1 := c5.1.small
  rw [abs_of_pos c5.2.2] at g1
  have g2 := abs_le.mp g1
  have g3 : dv (⟨0x3c8e269b#32, 0xaf41aaf8#32⟩ : DF) = real 0x3c8e269b#32 + real 0xaf41aaf8#32 := rfl
  have g4 := c5.2.1
  have g5 := c5.2.2
  dsimp only at g1 g2 g5
  obtain ⟨o5, v, -, -, v1, e5⟩ := addf_real (r := ⟨0x3c8e269b#32, 0xaf41aaf8#32⟩) (q := m) c5.1.hi
    c5.1.lo (by dsimp only; rw [abs_of_pos g5]; norm_num [-abs_nonneg] at *; linarith) fq
    (by dsimp only; rw [abs_of_pos g5]
        have := abs_near el; rw [abs_of_nonneg q1] at this; norm_num [-abs_nonneg] at *; linarith)
    (by dsimp only; rw [abs_of_pos g5, abs_of_pos (by norm_num at *; linarith)]
        norm_num at *; linarith)
  dsimp only at v1 e5
  rw [abs_of_pos (show 0 < real 0x3c8e269b#32 + real m by norm_num at *; linarith)] at v1
  have k5 : |dv (asif_df_add_f ⟨0x3c8e269b#32, 0xaf41aaf8#32⟩ m) - P5| ≤
      (4/100)/2^48 + dv t*(73/1000/2^24) := by
    have a := abs_add_le (dv (asif_df_add_f ⟨0x3c8e269b#32, 0xaf41aaf8#32⟩ m) -
      (dv (⟨0x3c8e269b#32, 0xaf41aaf8#32⟩ : DF) + real m)) (real m - dv t*lowP (dv t))
    rw [show dv (asif_df_add_f ⟨0x3c8e269b#32, 0xaf41aaf8#32⟩ m) -
      (dv (⟨0x3c8e269b#32, 0xaf41aaf8#32⟩ : DF) + real m) + (real m - dv t*lowP (dv t)) =
      dv (asif_df_add_f ⟨0x3c8e269b#32, 0xaf41aaf8#32⟩ m) - P5 by rw [h5, g4]; ring] at a
    norm_num [-abs_nonneg] at *; linarith
  have b5 : 1/60 ≤ P5 ∧ P5 ≤ 219/10000 := by rw [h5]; constructor <;> norm_num at * <;> linarith
  exact ⟨o5, b5.1, b5.2, k5⟩

/-- The polynomial, for a pair `t` up to 1/4. -/
theorem poly_real {t : DF} (ot : Ok t) (z0 : 1/2^54 ≤ real t.hi) (z1 : real t.hi ≤ 1/4) :
    Ok (asif_asin_poly_df t) ∧ 1/7 ≤ polyP (dv t) ∧ polyP (dv t) ≤ 19/100 ∧
      |dv (asif_asin_poly_df t) - polyP (dv t)| ≤ 82/100/2^48 + (dv t)^6*(73/1000/2^24) := by
  have T0 : 0 < real t.hi := lt_of_lt_of_le (by positivity) z0
  have ts := ot.small
  rw [abs_of_pos T0] at ts
  have ts' := abs_le.mp ts
  have dt : dv t = real t.hi + real t.lo := rfl
  have Z0 : 0 < dv t := by norm_num at *; linarith
  have Z1 : dv t ≤ 2501/10000 := by norm_num at *; linarith
  have w {c : DF} {q : ℚ} (h : (c, q) ∈ pairs) := pair_const h
  have c4 := w (c := ⟨0x3cb745d9#32, 0xaf5f7d98#32⟩)
    (q := 12010969/536870912 - 1830835/9007199254740992) (by decide +kernel)
  have c3 := w (c := ⟨0x3cf8e38e#32, 0x2eed8312#32⟩)
    (q := 8155591/268435456 + 7782793/72057594037927936) (by decide +kernel)
  have c2 := w (c := ⟨0x3d36db6e#32, 0xb091ce0f#32⟩)
    (q := 5991863/134217728 - 9555471/9007199254740992) (by decide +kernel)
  have c1 := w (c := ⟨0x3d99999a#32, 0xb14ccd13#32⟩)
    (q := 5033165/67108864 - 13421843/4503599627370496) (by decide +kernel)
  have c0 := w (c := ⟨0x3e2aaaab#32, 0xb1aaaaab#32⟩)
    (q := 11184811/67108864 - 11184811/2251799813685248) (by decide +kernel)
  push_cast at c0 c1 c2 c3 c4
  obtain ⟨o5, b50, b51, k5⟩ := poly_start ot z0 z1
  have b5 := And.intro b50 b51
  obtain ⟨P5, h5⟩ : ∃ v : ℝ, v = (9315995/536870912 - 1586527/9007199254740992) + dv t*lowP (dv t) :=
    ⟨_, rfl⟩
  rw [← h5] at b5 k5
  clear b50 b51
  -- The powers of `t`.
  have f1 : dv t*(73/1000/2^24) ≤ 1/2^24 := by norm_num at *; linarith
  have f0 : 0 ≤ dv t*(73/1000/2^24) := by positivity
  have down {F : ℝ} (h0 : 0 ≤ F) (h : F ≤ 1/2^24) : 0 ≤ dv t*F ∧ dv t*F ≤ 1/2^24 :=
    ⟨by positivity, by
      have := mul_le_mul Z1 h h0 (by norm_num); norm_num at *; linarith⟩
  have f2 := down f0 f1
  have f3 := down f2.1 f2.2
  have f4 := down f3.1 f3.2
  have f5 := down f4.1 f4.2
  clear f0 down ts ts' dt
  have whole : asif_asin_poly_df t = asif_df_add ⟨0x3e2aaaab#32, 0xb1aaaaab#32⟩ (asif_df_mul
    (asif_df_add ⟨0x3d99999a#32, 0xb14ccd13#32⟩ (asif_df_mul
    (asif_df_add ⟨0x3d36db6e#32, 0xb091ce0f#32⟩ (asif_df_mul
    (asif_df_add ⟨0x3cf8e38e#32, 0x2eed8312#32⟩ (asif_df_mul
    (asif_df_add ⟨0x3cb745d9#32, 0xaf5f7d98#32⟩ (asif_df_mul
    (asif_df_add_f ⟨0x3c8e269b#32, 0xaf41aaf8#32⟩ (fmul t.hi _)) t)) t)) t)) t)) t) := rfl
  rw [whole]
  clear whole
  generalize asif_df_add_f _ (fmul t.hi _) = p5 at o5 k5 ⊢
  have step {l h v c : ℝ} (lv : l ≤ v) (vh : v ≤ h) (l0 : 0 ≤ l) (h0 : 0 ≤ h) :
      c ≤ c + dv t*v ∧ c + dv t*v ≤ c + 2501/10000*h := by
    have a := range_step Z0.le Z1 (l := 0) (by linarith : (0:ℝ) ≤ v) vh le_rfl h0
    constructor <;> linarith
  obtain ⟨P4, h4⟩ : ∃ v : ℝ, v = (12010969/536870912 - 1830835/9007199254740992) + dv t*P5 := ⟨_, rfl⟩
  obtain ⟨P3, h3⟩ : ∃ v : ℝ, v = (8155591/268435456 + 7782793/72057594037927936) + dv t*P4 := ⟨_, rfl⟩
  obtain ⟨P2, h2⟩ : ∃ v : ℝ, v = (5991863/134217728 - 9555471/9007199254740992) + dv t*P3 := ⟨_, rfl⟩
  obtain ⟨P1, h1⟩ : ∃ v : ℝ, v = (5033165/67108864 - 13421843/4503599627370496) + dv t*P2 := ⟨_, rfl⟩
  have h0 : polyP (dv t) = (11184811/67108864 - 11184811/2251799813685248) + dv t*P1 := by
    rw [h1, h2, h3, h4, h5]; rfl
  have b4 : 1/60 ≤ P4 ∧ P4 ≤ 279/10000 := by
    have := h4 ▸ step b5.1 b5.2 (by norm_num) (by norm_num)
    constructor <;> norm_num at * <;> linarith
  have b3 : 1/60 ≤ P3 ∧ P3 ≤ 374/10000 := by
    have := h3 ▸ step b4.1 b4.2 (by norm_num) (by norm_num)
    constructor <;> norm_num at * <;> linarith
  have b2 : 1/60 ≤ P2 ∧ P2 ≤ 541/10000 := by
    have := h2 ▸ step b3.1 b3.2 (by norm_num) (by norm_num)
    constructor <;> norm_num at * <;> linarith
  have b1 : 1/60 ≤ P1 ∧ P1 ≤ 886/10000 := by
    have := h1 ▸ step b2.1 b2.2 (by norm_num) (by norm_num)
    constructor <;> norm_num at * <;> linarith
  have b0 : 1/7 ≤ polyP (dv t) ∧ polyP (dv t) ≤ 19/100 := by
    have := h0 ▸ step b1.1 b1.2 (by norm_num) (by norm_num)
    constructor <;> norm_num at * <;> linarith
  clear step w
  obtain ⟨o4, k4⟩ := horner_step c4.1 o5 ot z0 z1 c4.2.1 c4.2.2 (by norm_num) (by norm_num) k5 b5.1
    b5.2 (by norm_num) (by norm_num) (by norm_num) f1
  rw [← h4] at k4
  have k4 := k4.trans (add_le_add_left (show _ ≤ (13/100:ℝ)/2^48 by norm_num) _)
  obtain ⟨o3, k3⟩ := horner_step c3.1 o4 ot z0 z1 c3.2.1 c3.2.2 (by norm_num) (by norm_num) k4 b4.1
    b4.2 (by norm_num) (by norm_num) (by norm_num) f2.2
  rw [← h3] at k3
  have k3 := k3.trans (add_le_add_left (show _ ≤ (19/100:ℝ)/2^48 by norm_num) _)
  obtain ⟨o2, k2⟩ := horner_step c2.1 o3 ot z0 z1 c2.2.1 c2.2.2 (by norm_num) (by norm_num) k3 b3.1
    b3.2 (by norm_num) (by norm_num) (by norm_num) f3.2
  rw [← h2] at k2
  have k2 := k2.trans (add_le_add_left (show _ ≤ (27/100:ℝ)/2^48 by norm_num) _)
  obtain ⟨o1, k1⟩ := horner_step c1.1 o2 ot z0 z1 c1.2.1 c1.2.2 (by norm_num) (by norm_num) k2 b2.1
    b2.2 (by norm_num) (by norm_num) (by norm_num) f4.2
  rw [← h1] at k1
  have k1 := k1.trans (add_le_add_left (show _ ≤ (42/100:ℝ)/2^48 by norm_num) _)
  obtain ⟨o0, k0⟩ := horner_step c0.1 o1 ot z0 z1 c0.2.1 c0.2.2 (by norm_num) (by norm_num) k1 b1.1
    b1.2 (by norm_num) (by norm_num) (by norm_num) f5.2
  rw [← h0] at k0
  have k0 := k0.trans (add_le_add_left (show _ ≤ (82/100:ℝ)/2^48 by norm_num) _)
  refine ⟨o0, b0.1, b0.2, ?_⟩
  rw [show (dv t)^6*(73/1000/2^24) = dv t*(dv t*(dv t*(dv t*(dv t*(dv t*(73/1000/2^24)))))) by ring]
  exact k0

/-! Polynomials with integer coefficients on real numbers. -/

noncomputable def ev : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c::l, x => (c:ℝ) + x*ev l x

theorem ev_int (l : List ℤ) (x : ℤ) : ((Poly.eval l x : ℤ) : ℝ) = ev l x := by
  induction l with
  | nil => simp [Poly.eval, ev]
  | cons c l ih => rw [Poly.eval, ev, ← ih]; push_cast; ring

theorem ev_blend (s : ℤ) {x y : List ℤ} (h : y.length ≤ x.length) (t : ℝ) :
    ev (Sweep.blend s x y) t = ev x t + s * ev y t := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [Sweep.blend, ev]
  | cons a x ih =>
    cases y with
    | nil => simp [Sweep.blend, ev]
    | cons b y => simp only [Sweep.blend, ev, ih (by simpa using h)]; push_cast; ring

theorem ev_move (s : ℤ) (l : List ℤ) (t : ℝ) : ev (Sweep.move s l) t = ev l (t+s) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [Sweep.move, ev_blend s (by simp [Sweep.move_length]), ev, ev, ih]; ring

theorem ev_line (g n : ℕ) (l : List ℤ) (h : l.length ≤ n+1) (y : ℝ) :
    ev (Arc.lineFrom g n l) y = 2^(g*n) * ev l (y/2^g) := by
  induction l generalizing n with
  | nil => simp [Arc.lineFrom, ev]
  | cons c l ih =>
    rw [Arc.lineFrom, ev, ev]
    push_cast
    cases l with
    | nil => simp [Arc.lineFrom, ev]; ring
    | cons d l =>
      simp only [List.length_cons] at h ih
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
      rw [ih (k+1-1) (by omega), show k+1-1 = k by omega, show g*(k+1) = g*k+g by ring, pow_add]
      field_simp

theorem ev_size (l : List ℤ) {t : ℝ} {H : ℕ} (h : |t| ≤ H) : |ev l t| ≤ (Poly.size l H : ℝ) := by
  induction l with
  | nil => simp [ev, Poly.size]
  | cons c l ih =>
    rw [ev, Poly.size]
    push_cast
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_int]
    gcongr

def addL : List ℤ → List ℤ → List ℤ
  | [], b => b
  | a, [] => a
  | c::a, d::b => (c+d) :: addL a b

def mulL : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | c::a, b => addL (b.map (c*·)) (0 :: mulL a b)

theorem ev_add (a b : List ℤ) (x : ℝ) : ev (addL a b) x = ev a x + ev b x := by
  induction a generalizing b with
  | nil => simp [addL, ev]
  | cons c a ih => cases b with
    | nil => simp [addL, ev]
    | cons d b => simp only [addL, ev, ih]; push_cast; ring

theorem ev_smul (c : ℤ) (b : List ℤ) (x : ℝ) : ev (b.map (c*·)) x = c * ev b x := by
  induction b with
  | nil => simp [ev]
  | cons d b ih => simp only [List.map_cons, ev, ih]; push_cast; ring

theorem ev_mul (a b : List ℤ) (x : ℝ) : ev (mulL a b) x = ev a x * ev b x := by
  induction a with
  | nil => simp [mulL, ev]
  | cons c a ih => simp only [mulL, ev_add, ev_smul, ev, ih]; push_cast; ring

/-- The polynomial is not negative on the cell of half-width `H/2^q` around `s/2^q`. -/
def posCell (l : List ℤ) (q H s : ℕ) : Bool :=
  match Sweep.move s (Arc.lineFrom q (l.length-1) l) with
  | [] => true
  | c::r => decide (((H*Poly.size r H : ℕ) : ℤ) ≤ c)

theorem posCell_sound {l : List ℤ} {q H s : ℕ} (h : posCell l q H s = true) {z : ℝ}
    (near : |2^q*z - s| ≤ H) : 0 ≤ ev l z := by
  have e := ev_line q (l.length-1) l (by omega) (2^q*z)
  rw [mul_div_cancel_left₀ _ (by positivity)] at e
  have m := ev_move s (Arc.lineFrom q (l.length-1) l) (2^q*z - s)
  rw [Int.cast_natCast, sub_add_cancel, e] at m
  have p : (0:ℝ) < 2^(q*(l.length-1)) := by positivity
  refine nonneg_of_mul_nonneg_right (a := 2^(q*(l.length-1))) ?_ p
  rw [← m]
  unfold posCell at h
  split at h
  · rename_i e; rw [e]; simp [ev]
  · rename_i c r e
    rw [e, ev]
    have h := of_decide_eq_true h
    have h : ((H:ℝ)*Poly.size r H) ≤ c := by exact_mod_cast h
    have b := ev_size r near
    have := mul_le_mul near b (abs_nonneg _) (by positivity)
    rw [← abs_mul] at this
    linarith [(abs_le.mp this).1]

/-! The distance between the polynomial and the arcsine. -/

/-- The coefficients of `x*(1 + x^2*P(x^2))` in units of `2^-60`. -/
def odd : List ℤ := [
  1152921504606846976, 192153584101140992, 86469112845495552, 51469710031124608,
  35027996749076624, 25793359289788032, 20005946724274304, 16107712202932224,
  13234590609047552, 11901395179405312, 6292076622774272, 20061848074190848,
  -17123059651575808, 33155545502318592]

/-- The coefficients of the derivative of `x^(2n+1) * p(x^2)`. -/
def weights : ℕ → List ℤ → List ℤ
  | _, [] => []
  | n, c::l => (2*n+1)*c :: weights (n+1) l

def slope : List ℤ := weights 0 odd

/-- `(slope^2*(1-z) - 1)/z` in units of `2^-120`. -/
def defect : List ℤ := (mulL (mulL slope slope) [1, -1]).tail

/-- 100 times the bound of the derivative, in units of `2^-120`. -/
def allowance : List ℤ := [300*2^120/(8*2^48), 0, 0, 0, 0, 1300*2^120/2^33]

theorem slope_ok : (slope.head? = some (2^60)) ∧ posCell slope.tail 2 1 0 = true := by decide +kernel
theorem defect_ok : mulL (mulL slope slope) [1, -1] = 2^120 :: defect := by decide +kernel
theorem defect_small : ((List.range 16).all fun j =>
    posCell (addL allowance (defect.map (62*·))) 10 8 (16*j+8) &&
    posCell (addL allowance (defect.map (-62*·))) 10 8 (16*j+8)) = true := by decide +kernel

theorem odd_eq (z : ℝ) : ev odd z = 2^60*(1 + z*polyP z) := by
  simp only [odd, ev, polyP, lowP]; push_cast; ring

theorem odd_deriv (n : ℕ) (l : List ℤ) (x : ℝ) :
    HasDerivAt (fun x => x^(2*n+1)*ev l (x^2)) (x^(2*n)*ev (weights n l) (x^2)) x := by
  induction l generalizing n with
  | nil => simpa [ev, weights] using hasDerivAt_const x (0:ℝ)
  | cons c l ih =>
    have a := ((hasDerivAt_pow (2*n+1) x).mul_const (c:ℝ)).add (ih (n+1))
    convert a using 1
    · funext x; simp only [ev, Pi.add_apply]; ring
    · simp only [ev, weights, Nat.add_sub_cancel]; push_cast; ring

theorem slope_near {z w : ℝ} (z0 : 0 ≤ z) (z1 : z ≤ 1/4) (w0 : 0 < w) (hw : w^2*(1-z) = 1) :
    |ev slope z/2^60 - w| ≤ z*(3/8/2^48 + 13*z^5/2^33) := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 3/8/2^48 + 13*z^5/2^33 := ⟨_, rfl⟩
  -- The bound of `E`.
  obtain ⟨j, hj⟩ : ∃ j : ℕ, j = min 15 ⌊2^10*z/16⌋₊ := ⟨_, rfl⟩
  have near : |2^10*z - ((16*j+8 : ℕ) : ℝ)| ≤ ((8:ℕ) : ℝ) := by
    have p : 0 ≤ 2^10*z/16 := by positivity
    have f1 := Nat.floor_le p
    have f2 := Nat.lt_floor_add_one (2^10*z/16)
    generalize ⌊2^10*z/16⌋₊ = f at *
    push_cast
    rw [abs_le]
    rcases Nat.le_total f 15 with h | h
    · rw [Nat.min_eq_right h] at hj
      rw [hj]; constructor <;> linarith
    · rw [Nat.min_eq_left h] at hj
      have h : (15:ℝ) ≤ f := by exact_mod_cast h
      rw [hj]; push_cast; constructor <;> linarith
  have c := List.all_eq_true.mp defect_small j (List.mem_range.mpr (by omega))
  rw [Bool.and_eq_true] at c
  have c1 := posCell_sound c.1 near
  have c2 := posCell_sound c.2 near
  rw [ev_add, ev_smul] at c1 c2
  have al : ev allowance z = 100*2^120*A := by
    rw [hA]; simp only [allowance, ev]; push_cast; norm_num; ring
  rw [al] at c1 c2
  push_cast at c1 c2
  -- The defining equation of the defect.
  have d := congrArg (ev · z) defect_ok
  simp only [ev_mul, ev] at d
  push_cast at d
  obtain ⟨S, hS⟩ : ∃ S, S = ev slope z/2^60 := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = ev defect z/2^120 := ⟨_, rfl⟩
  have d' : S^2*(1-z) = 1 + z*E := by
    rw [hS, hE]; field_simp; linear_combination d
  have S1 : 1 ≤ S := by
    have h := slope_ok
    generalize slope = l at h hS
    cases l with
    | nil => simp at h
    | cons c r =>
      simp only [List.head?_cons, Option.some.injEq, List.tail_cons] at h
      have p := posCell_sound (z := z) h.2 (by
        rw [abs_of_nonneg] <;> push_cast <;> norm_num <;> linarith)
      rw [hS, ev, h.1, le_div_iff₀ (by positivity)]
      push_cast
      have := mul_nonneg z0 p
      linarith
  rw [← hS, ← hA]
  have E1 : 62/100*|E| ≤ A := by
    have : 62*|ev defect z| ≤ 100*2^120*A := by
      rw [show 62*|ev defect z| = |62*ev defect z| by rw [abs_mul]; norm_num, abs_le]
      constructor <;> linarith
    rw [hE, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^120), mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith
  clear c1 c2 al d hS hE hA near hj c
  have w2 : w^2 ≤ 4/3 := by nlinarith
  have w1 : 1 ≤ w := by nlinarith
  have w3 : w ≤ 1155/1000 := by nlinarith
  have w4 : w^2 ≤ 62/100*(1+w) := by nlinarith
  have key : (S-w)*(S+w) = z*E*w^2 := by linear_combination w^2*d' - S^2*hw
  have key' : abs (S-w)*(S+w) = z*abs E*w^2 := by
    have := congrArg abs key
    rwa [abs_mul, abs_mul, abs_mul, abs_of_pos (by linarith : 0 < S+w), abs_of_nonneg z0,
      abs_of_nonneg (sq_nonneg w)] at this
  have p : 0 ≤ z*abs E := by positivity
  have le : abs (S-w)*(1+w) ≤ (z*A)*(1+w) := by
    calc abs (S-w)*(1+w) ≤ abs (S-w)*(S+w) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ = z*abs E*w^2 := key'
      _ ≤ z*abs E*(62/100*(1+w)) := mul_le_mul_of_nonneg_left w4 p
      _ = z*(62/100*abs E)*(1+w) := by ring
      _ ≤ z*A*(1+w) := by gcongr
  exact le_of_mul_le_mul_right le (by linarith)

/-- **The polynomial is close to the arcsine.** -/
theorem arcsin_poly {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1/2) :
    |x + x^3*polyP (x^2) - arcsin x| ≤ x^3/8/2^48 + x^13/2^33 := by
  have key (s : ℝ) (hs : s = 1 ∨ s = -1) :
      0 ≤ s*(x^(2*0+1)*ev odd (x^2)/2^60 - arcsin x) + (x^3/8/2^48 + x^13/2^33) := by
    let f : ℝ → ℝ := fun x => s*(x^(2*0+1)*ev odd (x^2)/2^60 - arcsin x) + (x^3/8/2^48 + x^13/2^33)
    let f' : ℝ → ℝ := fun x => s*(x^(2*0)*ev (weights 0 odd) (x^2)/2^60 - 1/√(1-x^2)) +
      ((3:ℕ)*x^(3-1)/8/2^48 + (13:ℕ)*x^(13-1)/2^33)
    have der : ∀ y ∈ Set.Icc (0:ℝ) (1/2), HasDerivAt f (f' y) y := by
      intro y hy
      have a := Real.hasDerivAt_arcsin (x := y) (by linarith [hy.1]) (by linarith [hy.2])
      exact ((((odd_deriv 0 odd y).div_const _).sub a).const_mul s).add
        ((((hasDerivAt_pow 3 y).div_const 8).div_const _).add ((hasDerivAt_pow 13 y).div_const _))
    have mono : MonotoneOn f (Set.Icc 0 (1/2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun y hy => (der y hy).continuousAt.continuousWithinAt)
        (fun y hy => (der y (interior_subset hy)).differentiableAt.differentiableWithinAt) ?_
      intro y hy
      have hy := interior_subset hy
      rw [(der y hy).deriv]
      have y2 : y^2 ≤ 1/4 := by nlinarith [hy.1, hy.2]
      have p : 0 < 1 - y^2 := by linarith
      have q := Real.sqrt_pos.mpr p
      have b := slope_near (sq_nonneg y) y2 (w := 1/√(1-y^2)) (by positivity) (by
        rw [div_pow, Real.sq_sqrt p.le]; field_simp)
      have b := abs_le.mp b
      change 0 ≤ s*(y^(2*0)*ev slope (y^2)/2^60 - 1/√(1-y^2)) + _
      have e : ((3:ℕ):ℝ)*y^(3-1)/8/2^48 + (13:ℕ)*y^(13-1)/2^33 =
        y^2*(3/8/2^48 + 13*(y^2)^5/2^33) := by push_cast; ring
      rw [e, mul_zero, pow_zero, one_mul]
      rcases hs with rfl | rfl <;> linarith [b.1, b.2]
    have := mono (Set.left_mem_Icc.mpr (by norm_num)) ⟨x0, x1⟩ x0
    have z : f 0 = 0 := by simp [f]
    rw [z] at this
    exact this
  have a := key 1 (.inl rfl)
  have b := key (-1) (.inr rfl)
  have e : x^(2*0+1)*ev odd (x^2)/2^60 = x + x^3*polyP (x^2) := by rw [odd_eq]; field_simp; ring
  rw [e] at a b
  rw [abs_le]
  constructor <;> linarith

/-! Exact operations. -/

/-- A word of at least `2^-40` is a multiple of `2^-63`. -/
theorem dvd_big {a : W} (h : 1/2^40 ≤ real a) : (2^86 : ℤ) ∣ val a := by
  apply Program.dvd_of_large
  rw [real_rv] at h
  have h' : ((1/2^40 : ℚ) : ℝ) ≤ ((Real32.rv a : ℚ) : ℝ) := by push_cast; exact h
  exact Rat.cast_le.mp h'

/-- `TwoProd` of factors of at least `2^-40` is exact, and its low part is at most half a unit
of its high part. -/
theorem prod_ok {a b : W} (ha : finite a) (hb : finite b) (hp : finite (fmul a b)) (la : 1/2^40 ≤ real a)
    (lb : 1/2^40 ≤ real b) : Ok (asif_df_2prod a b) ∧ dv (asif_df_2prod a b) = real a * real b := by
  have r := product_result ha hb hp
  obtain ⟨x, hx⟩ := dvd_big la
  obtain ⟨y, hy⟩ := dvd_big lb
  have eq := r.exact.mpr ⟨2^23*x*y, by rw [hx, hy]; change _ = (2^149 : Int)*_; grind⟩
  change val a * val b = (2^149 : ℤ) * (val (fmul a b) + val (prodError a b)) at eq
  have bd := r.product.bound
  have mg := r.product.mag
  generalize round F (Product.scale F) (val a * val b).natAbs = i at bd mg
  change 2 * (val a * val b - ((2^149 : ℕ) : ℤ) * val (fmul a b)).natAbs ≤ 2^149 * spacing F.n i
    at bd
  have k : (val a * val b - ((2^149 : ℕ) : ℤ) * val (fmul a b)).natAbs =
      2^149 * (val (prodError a b)).natAbs := by
    rw [eq, show (2^149 : ℤ) * (val (fmul a b) + val (prodError a b)) -
      ((2^149 : ℕ) : ℤ) * val (fmul a b) = (2^149 : ℤ) * val (prodError a b) by push_cast; ring,
      Int.natAbs_mul]
    rfl
  rw [k] at bd
  have two : 2 * (val (prodError a b)).natAbs ≤ spacing F.n i := by
    generalize (val (prodError a b)).natAbs = E at bd
    generalize spacing F.n i = S at bd ⊢
    rw [← Nat.mul_assoc, Nat.mul_comm 2 (2^149), Nat.mul_assoc] at bd
    exact Nat.le_of_mul_le_mul_left bd (Nat.two_pow_pos 149)
  have small : 2^24 * (val (prodError a b)).natAbs ≤ (val (fmul a b)).natAbs := by
    change _ ≤ (val (mul a b)).natAbs
    rw [← mg]
    rcases Real32.spacing_le i with h | h <;> omega
  refine ⟨⟨hp, r.low, ?_⟩, ?_⟩
  · unfold real; exact natAbs_real small
  · have eqR : (val a : ℝ) * val b = 2^149 * (val (fmul a b) + val (prodError a b)) := by
      exact_mod_cast eq
    unfold dv real
    change (val (fmul a b) : ℝ)/2^149 + (val (prodError a b) : ℝ)/2^149 =
      (val a : ℝ)/2^149 * ((val b : ℝ)/2^149)
    rw [div_mul_div_comm, eqR]
    field_simp

theorem of_val {w : W} {k : ℤ} {y : ℝ} (h : val w = k) (e : (k:ℝ)/2^149 = y) : real w = y := by
  rw [real_of h, e]

theorem two_word : finite 0x40000000#32 ∧ real 0x40000000#32 = 2 :=
  ⟨by unfold finite; decide +kernel, of_val (k := 2^150) (by decide +kernel) (by push_cast; norm_num)⟩

/-- Doubling is exact. -/
theorem twice_real {x : W} (fx : finite x) (h : |real x| ≤ 2^100) :
    finite (fmul 0x40000000#32 x) ∧ real (fmul 0x40000000#32 x) = 2*real x := by
  obtain ⟨m, s, e, lt, big, -⟩ := mantissa fx
  have hs : s + 1 ≤ 252 := by
    by_contra n
    have m1 : 2^23 ≤ m := by omega
    have : 2^23*2^252 ≤ m*2^s := Nat.mul_le_mul m1 (Nat.pow_le_pow_right (by decide) (by omega))
    rw [← e] at this
    have : ((2^23*2^252 : ℕ) : ℝ) ≤ (val x).natAbs := by exact_mod_cast this
    unfold real at h
    rw [abs_div, abs_int, abs_of_pos (by positivity : (0:ℝ) < 2^149), div_le_iff₀ (by positivity)] at h
    norm_num at this h; linarith
  obtain ⟨f, v⟩ := mul_exact (y := 2*val x) two_word.1 fx
    (by rw [show val 0x40000000#32 = 2^150 by decide +kernel]; ring)
    (fits_of m (s+1) (by rw [Int.natAbs_mul, e, Nat.pow_succ]; simp; ring) lt.le hs)
  refine ⟨f, ?_⟩
  change real (mul _ _) = _
  unfold real; rw [v]; push_cast; ring

/-- `1-a` and its half are exact for `a` from 1/2 to 1. -/
theorem rest_real {a : W} (fa : finite a) (lo : 1/2 ≤ real a) (hi : real a < 1) :
    finite (Arc.rest a) ∧ real (Arc.rest a) = (1 - real a)/2 ∧ 1/2^25 ≤ (1 - real a)/2 := by
  have h := lo
  rw [real_rv] at h
  have h' : ((1/2 : ℚ) : ℝ) ≤ ((Real32.rv a : ℚ) : ℝ) := by push_cast; exact h
  obtain ⟨_, eq, pos⟩ := Real32.code_of_pos (lt_of_lt_of_le (by norm_num) (Rat.cast_le.mp h'))
  have p : (0:ℝ) < 2^149 := by positivity
  -- `a` is `n/2^24`.
  obtain ⟨n, hn⟩ : ∃ n : ℤ, val a = n*2^125 := by
    have big : 2^148 ≤ value F.n a.toNat := by
      unfold real at lo
      rw [eq, le_div_iff₀ p] at lo
      have : ((2^148 : ℕ) : ℝ) ≤ (value F.n a.toNat : ℕ) := by push_cast at lo ⊢; linarith
      exact_mod_cast this
    have c : 0x3f000000 ≤ a.toNat := by
      by_contra n
      have := value_strict (not_le.mp n)
      rw [show value F.n 0x3f000000 = 2^148 by decide +kernel] at this
      omega
    rw [eq, value_fields (by omega)]
    obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le (show 125 ≤ a.toNat/2^23 - 1 by omega)
    exact ⟨((2^23 + a.toNat % 2^23)*2^s : ℕ), by rw [hs, pow_add]; push_cast; ring⟩
  have ra : real a = n/2^24 := by unfold real; rw [hn]; push_cast; field_simp; norm_num
  rw [ra] at lo hi
  rw [ra]
  have n0 : 2^23 ≤ n := by
    have : ((2^23 : ℤ) : ℝ) ≤ n := by push_cast; linarith
    exact_mod_cast this
  have n1 : n < 2^24 := by
    have : (n:ℝ) < ((2^24 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  obtain ⟨one, r1⟩ := real_one
  have v1 : val 0x3f800000#32 = 2^149 := by decide +kernel
  obtain ⟨f1, e1⟩ := (sub_result one fa).exact (fits_of (Int.toNat (2^24-n)) 125
    (by rw [v1, hn, show (2:ℤ)^149 - n*2^125 = (2^24-n)*2^125 by ring, Int.natAbs_mul,
          show Int.natAbs (2^24-n) = Int.toNat (2^24-n) by omega]; rfl) (by omega) (by omega))
  rw [v1, hn] at e1
  obtain ⟨f2, e2⟩ := mul_exact (a := sub 0x3f800000#32 a) (b := 0x3f000000#32) (y := (2^24-n)*2^124) f1
    (by unfold finite; decide +kernel)
    (by rw [e1, show val 0x3f000000#32 = 2^148 by decide +kernel]; ring)
    (fits_of (Int.toNat (2^24-n)) 124 (by rw [Int.natAbs_mul,
      show Int.natAbs (2^24-n) = Int.toNat (2^24-n) by omega]; rfl) (by omega) (by omega))
  refine ⟨f2, ?_, ?_⟩
  · change real (mul (sub 0x3f800000#32 a) 0x3f000000#32) = _
    unfold real; rw [e2]; push_cast; field_simp; ring
  · have : (n:ℝ) ≤ ((2^24-1 : ℤ) : ℝ) := by exact_mod_cast (by omega : n ≤ 2^24-1)
    push_cast at this; norm_num; linarith

/-- **The square root of a word as a pair.** Only the first word of the residual is needed. -/
theorem sqrt_word {z : W} (hz : finite z) (lo : 1/2^40 ≤ real z) (hi : real z ≤ 1) :
    Ok (asif_sqrt_df z) ∧ |dv (asif_sqrt_df z) - √(real z)| ≤ 251/100/2^48 * √(real z) := by
  have Zp : 0 < real z := lt_of_lt_of_le (by positivity) lo
  obtain ⟨fs, S0, se⟩ := sqrt_real hz Zp
  unfold asif_sqrt_df
  dsimp only
  generalize sqrtf z = sh at *
  obtain ⟨S, hS⟩ : ∃ S, S = real sh := ⟨_, rfl⟩
  rw [← hS] at S0 se
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = S*S := ⟨_, rfl⟩
  rw [← hQ] at se
  have se' := abs_le.mp se
  have Q1 : 1/2^41 ≤ Q := by norm_num at *; linarith
  have Q2 : Q ≤ 2 := by norm_num at *; linarith
  have S1 : 1/2^21 ≤ S := by
    by_contra n
    have := mul_lt_mul'' (not_le.mp n) (not_le.mp n) S0.le S0.le
    rw [← hQ] at this; norm_num at this Q1; linarith
  have S2 : S ≤ 2 := by
    by_contra n
    have := mul_lt_mul'' (not_le.mp n) (not_le.mp n) (by positivity) (by positivity)
    rw [← hQ] at this; norm_num at this Q2; linarith
  have Sa : |S| = S := abs_of_pos S0
  -- The residual.
  have ex1 : real (fneg sh) * real sh + real z = real z - Q := by rw [real_neg, ← hS, hQ]; ring
  obtain ⟨f1, e1⟩ := fma_real (finite_neg fs) fs hz (by
    change |real (fneg sh) * real sh + _| ≤ _
    rw [ex1]; refine se.trans ?_; norm_num at *; linarith)
  change |real (fmaf (fneg sh) sh z) - (real (fneg sh) * real sh + _)| ≤
    _ * |real (fneg sh) * real sh + _| + _ at e1
  change finite (fmaf (fneg sh) sh z) at f1
  rw [ex1] at e1
  generalize fmaf (fneg sh) sh z = r1 at *
  have n1 := abs_near e1
  -- The divisor and the quotient.
  obtain ⟨f3, e3⟩ := twice_real fs (by rw [← hS, Sa]; exact S2.trans (by norm_num))
  rw [← hS] at e3
  generalize fmul 0x40000000#32 sh = d2 at *
  have SQ : 1/2^21 * S ≤ Q := by rw [hQ]; exact mul_le_mul_of_nonneg_right S1 S0.le
  obtain ⟨f4, e4⟩ := div_real f1 f3 (by rw [e3]; positivity) (by
    rw [e3, abs_of_pos (by positivity : 0 < 2*S)]; norm_num [-abs_nonneg] at *; linarith)
  rw [e3, abs_of_pos (by positivity : 0 < 2*S)] at e4
  generalize fdiv r1 d2 = sl at *
  obtain ⟨w, hw⟩ : ∃ w, w = 2*S*real sl := ⟨_, rfl⟩
  have m2 : 2*S*(1/2^24*|real sl| + 1/2^150) ≤ 1/2^24*|w| + 1/2^128*Q := by
    rw [hw, abs_mul, abs_of_pos (by positivity : 0 < 2*S)]
    norm_num [-abs_nonneg] at *; linarith
  have e4 := e4.trans m2
  rw [← hw] at e4
  have n4 := abs_near e4
  have W1 : |w| ≤ (1+1/2^20)/2^23*Q := by norm_num [-abs_nonneg] at *; linarith
  have slb : |real sl| ≤ (1+1/2^20)/2^24*S := by
    rw [hw, hQ, abs_mul, abs_of_pos (by positivity : 0 < 2*S)] at W1
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 2*S)
    refine W1.trans (le_of_eq ?_); norm_num; ring
  have sq : (real sl)^2 ≤ (1+1/2^18)/2^48*Q := by
    rw [← sq_abs, hQ]
    calc |real sl|^2 ≤ ((1+1/2^20)/2^24*S)^2 := by gcongr
      _ ≤ _ := by
        rw [mul_pow, pow_two S]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  obtain ⟨o5, e5⟩ := two_real fs f4 (by rw [← hS, Sa]; norm_num [-abs_nonneg] at *; linarith)
  rw [← hS] at e5
  refine ⟨o5, ?_⟩
  have slb' := abs_le.mp slb
  have y0 := Real.sqrt_pos.mpr Zp
  refine (sqrt_rel (c := 5001/1000/2^48) (by rw [e5]; norm_num at *; linarith) y0 (by positivity)
    (by norm_num) ?_).trans (mul_le_mul_of_nonneg_right (by norm_num) y0.le)
  rw [Real.sq_sqrt Zp.le, e5, show (S + real sl)^2 - real z = (real sl)^2 + (real r1 - (real z - Q)) +
    (w - real r1) by rw [hQ, hw]; ring]
  have b1 := abs_le.mp e1
  have b4 := abs_le.mp e4
  have b6 := sq_nonneg (real sl)
  clear e5 o5 slb slb' ex1 e3 hw m2 y0
  rw [abs_le]
  constructor <;> norm_num [-abs_nonneg] at * <;> linarith


/-! The two branches. -/

set_option maxHeartbeats 1000000 in
/-- `s + s^3*P` on pairs. The errors of the inputs are in units of `2^-48`. -/
theorem core_sum {r c p : DF} {s P η γ l F : ℝ} (o : Ok r) (hr : |dv r - s| ≤ η/2^48*s)
    (hl : |real r.lo| ≤ l/2^24*s)
    (s0 : 1/2^14 ≤ s) (s1 : s ≤ 1/2) (oc : Ok c) (hc : |dv c - s^3| ≤ γ/2^48*s^3)
    (op : Ok p) (hp : |dv p - P| ≤ 82/100/2^48 + F) (p0 : 1/7 ≤ P) (p1 : P ≤ 19/100)
    (η0 : 0 ≤ η) (η1 : η ≤ 6) (γ0 : 0 ≤ γ) (γ1 : γ ≤ 6) (l0 : 0 ≤ l) (l1 : l ≤ 2)
    (F0 : 0 ≤ F) (F1 : F ≤ 1/2^24) :
    Ok (asif_df_add r (asif_df_mul c p)) ∧
      |dv (asif_df_add r (asif_df_mul c p)) - (s + s^3*P)| ≤
        ((η+201/100+101/100*l)*s + (191/1000*γ + 256/100)*s^3)/2^48 + (1+1/2^20)*s^3*F := by
  have S0 : 0 < s := lt_of_lt_of_le (by positivity) s0
  obtain ⟨C, hC⟩ : ∃ C, C = s^3 := ⟨_, rfl⟩
  have C0 : 1/2^42 ≤ C := by
    rw [hC]; exact le_trans (le_of_eq (by norm_num)) (pow_le_pow_left₀ (by positivity) s0 3)
  have C1 : C ≤ 1/4*s := by
    rw [hC, show s^3 = s^2*s by ring]
    exact mul_le_mul_of_nonneg_right (by nlinarith) S0.le
  rw [← hC] at hc ⊢
  have Cp : 0 < C := lt_of_lt_of_le (by positivity) C0
  have ηs : η*s ≤ 6*s := mul_le_mul_of_nonneg_right η1 S0.le
  have ηs0 : 0 ≤ η*s := by positivity
  have γC : γ*C ≤ 6*C := mul_le_mul_of_nonneg_right γ1 Cp.le
  have γC0 : 0 ≤ γ*C := by positivity
  rw [div_mul_eq_mul_div] at hr hc
  have pr := ok_parts o
  have pc := ok_parts oc
  have pp := ok_parts op
  have hr' := abs_le.mp hr
  have hc' := abs_le.mp hc
  have hp' := abs_le.mp hp
  have R0 : 0 < dv r := by norm_num at *; linarith
  have Cv : 0 < dv c := by norm_num at *; linarith
  have P0 : 0 < dv p := by norm_num at *; linarith
  rw [abs_of_pos R0] at pr
  rw [abs_of_pos Cv] at pc
  rw [abs_of_pos P0] at pp
  have rh := hi_pos o R0
  have ch := hi_pos oc Cv
  have ph := hi_pos op P0
  rw [abs_of_pos rh] at pr
  rw [abs_of_pos ch] at pc
  rw [abs_of_pos ph] at pp
  -- The product.
  have ch1 : real c.hi ≤ (1+1/2^22)*C := by norm_num at *; linarith
  have ch0 : (1-1/2^22)*C ≤ real c.hi := by norm_num at *; linarith
  have ph1 : real p.hi ≤ 1901/10000 := by norm_num at *; linarith
  have ph0 : 1/8 ≤ real p.hi := by norm_num at *; linarith
  have cp0 : 0 < real c.hi * real p.hi := mul_pos ch ph
  have cp1 : real c.hi * real p.hi ≤ 1901/10000*(1+1/2^22)*C := by
    calc _ ≤ (1+1/2^22)*C*(1901/10000) := mul_le_mul ch1 ph1 ph.le (by positivity)
      _ = _ := by ring
  have cp2 : 1/2^60 ≤ real c.hi * real p.hi := by
    calc (1:ℝ)/2^60 ≤ (1-1/2^22)*C*(1/8) := by norm_num at *; linarith
      _ ≤ _ := mul_le_mul ch0 ph0 (by norm_num) ch.le
  obtain ⟨om, em⟩ := df_mul_real oc.hi oc.lo op.hi op.lo
    (oc.small.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)))
    (op.small.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)))
    (by rw [abs_of_pos cp0]; norm_num at *; linarith) (by rw [abs_of_pos cp0]; exact cp2)
  rw [abs_of_pos cp0] at em
  generalize asif_df_mul c p = m at *
  -- The exact product of the two values.
  have e1 : |dv c*dv p - C*P| ≤ (191/1000*γ*C + 821/1000*C)/2^48 + (1+1/2^20)*C*F := by
    have a := abs_add_le ((dv c - C)*dv p) (C*(dv p - P))
    rw [show (dv c - C)*dv p + C*(dv p - P) = dv c*dv p - C*P by ring, abs_mul, abs_mul,
      abs_of_pos Cp, abs_of_pos P0] at a
    have b1 : |dv c - C| * dv p ≤ γ*C/2^48*(191/1000) :=
      mul_le_mul hc (by norm_num at *; linarith) P0.le (by positivity)
    have b2 := mul_le_mul_of_nonneg_left hp Cp.le
    have b3 : 0 ≤ C*F := by positivity
    norm_num [-abs_nonneg] at *; linarith
  have CF : C*F ≤ C*(1/2^24) := mul_le_mul_of_nonneg_left F1 Cp.le
  have CF0 : 0 ≤ C*F := by positivity
  have CP1 : C*P ≤ 19/100*C := by linarith [mul_le_mul_of_nonneg_left p1 Cp.le]
  have CP0 : 0 < C*P := by positivity
  have e2 := abs_add_le (dv m - dv c*dv p) (dv c*dv p - C*P)
  rw [sub_add_sub_cancel] at e2
  have e3 : |dv m - C*P| ≤ (191/1000*γ*C + 1963/1000*C)/2^48 + (1+1/2^20)*C*F := by
    norm_num [-abs_nonneg] at *; linarith
  clear e1 e2 em cp0 cp1 cp2 ch0 ch1 ph0 ph1 pc pp hc hp hc' hp' hC
  have e3' := abs_le.mp e3
  have pm := ok_parts om
  have M0 : |dv m| ≤ 1901/10000*C := by rw [abs_le]; constructor <;> norm_num at * <;> linarith
  -- The sum.
  have M1 := pm.1.trans (mul_le_mul_of_nonneg_left M0 (by norm_num))
  have small : |real r.lo| + |real m.lo| ≤ 1/2^24*(l*s + 1902/10000*C) := by
    have b := om.small
    norm_num [-abs_nonneg] at *; linarith
  have M2 := abs_le.mp M1
  have H0 : 0 < real r.hi + real m.hi := by norm_num at *; linarith
  have H1 : real r.hi + real m.hi ≤ (1+1/2^20)*(s + 1902/10000*C) := by norm_num at *; linarith
  have H2 : s/2 ≤ real r.hi + real m.hi := by norm_num at *; linarith
  have ls : l*s ≤ 2*s := mul_le_mul_of_nonneg_right l1 S0.le
  have ls0 : 0 ≤ l*s := by positivity
  obtain ⟨oa, ea⟩ := df_add_real o.hi o.lo om.hi om.lo small
    (by rw [abs_of_pos H0]; norm_num at *; linarith)
    (by rw [abs_of_pos rh]; norm_num [-abs_nonneg] at *; linarith)
  rw [abs_of_pos H0] at ea
  refine ⟨oa, ?_⟩
  generalize asif_df_add r m = R at *
  have t1 := abs_add_le (dv R - (dv r + dv m)) ((dv r - s) + (dv m - C*P))
  have t2 := abs_add_le (dv r - s) (dv m - C*P)
  rw [show dv R - (dv r + dv m) + ((dv r - s) + (dv m - C*P)) = dv R - (s + C*P) by ring] at t1
  clear hr' e3' pr M2 small M1 M0 hl
  norm_num [-abs_nonneg] at *; linarith


/-- The product of a pair and a word, relative to the exact product. -/
theorem mulf_rel {r : DF} {q : W} (o : Ok r) (fq : finite q) (r0 : 1/2^30 ≤ dv r) (r1 : dv r ≤ 1)
    (q0 : 1/2^29 ≤ real q) (q1 : real q ≤ 1) : Ok (asif_df_mul_f r q) ∧
      |dv (asif_df_mul_f r q) - dv r*real q| ≤ 201/100/2^48*(dv r*real q) := by
  have p := ok_parts o
  have R0 : 0 < dv r := lt_of_lt_of_le (by positivity) r0
  have Q0 : 0 < real q := lt_of_lt_of_le (by positivity) q0
  have h := hi_pos o R0
  rw [abs_of_pos h, abs_of_pos R0] at p
  have a := mul_le_mul_of_nonneg_right p.1 Q0.le
  have b := mul_le_mul_of_nonneg_right p.2.1 Q0.le
  have c := mul_le_mul r0 q0 (by positivity) R0.le
  have d := mul_le_mul r1 q1 Q0.le (by norm_num)
  have M : 0 < real r.hi*real q := by positivity
  obtain ⟨⟨x, pr⟩, -, e⟩ := mulf_real o fq (by rw [abs_of_pos M]; norm_num at *; linarith)
    (by rw [abs_of_pos M]; norm_num at *; linarith)
  refine ⟨(ok_of_pair pr).1, e.trans ?_⟩
  rw [abs_of_pos M]
  norm_num at *; linarith

theorem zero_word : finite 0#32 ∧ real 0#32 = 0 :=
  ⟨by unfold finite; decide +kernel, of_val (k := 0) (by decide +kernel) (by push_cast; norm_num)⟩

theorem word_pair {a : W} (fa : finite a) : Ok ⟨a, 0#32⟩ ∧ dv ⟨a, 0#32⟩ = real a := by
  refine ⟨⟨fa, zero_word.1, ?_⟩, ?_⟩
  · dsimp only; rw [zero_word.2, abs_zero]; positivity
  · unfold dv; dsimp only; rw [zero_word.2, add_zero]

/-- **The arcsine up to 1/2.** -/
theorem small_real {a : W} (fa : finite a) (lo : 1/2^14 ≤ real a) (hi : real a ≤ 1/2) :
    Ok (Arc.small a) ∧ |dv (Arc.small a) - arcsin (real a)| ≤
      (201/100*real a + 31/10*real a^3)/2^48 + 13/10/2^30*real a^13 := by
  have A0 : 0 < real a := lt_of_lt_of_le (by positivity) lo
  have sq0 := mul_le_mul lo lo (by positivity) A0.le
  have sq1 := mul_le_mul hi hi A0.le (by norm_num)
  obtain ⟨f2, -⟩ := mul_real fa fa (by rw [abs_of_pos (by positivity)]; norm_num at *; linarith)
  obtain ⟨o2, e2⟩ := prod_ok fa fa f2 (le_trans (by norm_num) lo) (le_trans (by norm_num) lo)
  obtain ⟨o3, e3⟩ := mulf_rel o2 fa (by rw [e2]; norm_num at *; linarith)
    (by rw [e2]; norm_num at *; linarith) (le_trans (by norm_num) lo) (hi.trans (by norm_num))
  have pr := ok_parts o2
  have h2 := hi_pos o2 (by rw [e2]; positivity)
  rw [abs_of_pos h2, abs_of_pos (by rw [e2]; positivity : 0 < dv (asif_df_2prod a a))] at pr
  have z1 : real (asif_df_2prod a a).hi ≤ 1/4 := by
    -- The next word is too large for the pair.
    by_contra n
    have c : 0x3e800001 ≤ (asif_df_2prod a a).hi.toNat % 2^31 := by
      by_contra m
      have := (abs_between (x := (asif_df_2prod a a).hi) (i := 0) (j := 0x3e800000) (by omega) (by omega)).2
      rw [show value F.n 0x3e800000 = 2^147 by decide +kernel, abs_of_pos h2] at this
      norm_num at this n; linarith
    have := (abs_between (j := 0x7f800000) c (by have := o2.hi; unfold finite at this
                                                 rw [F_sign, F_inf] at this; omega)).1
    rw [show value F.n 0x3e800001 = 2^147 + 2^124 by decide +kernel, abs_of_pos h2] at this
    have s := o2.small
    rw [abs_of_pos h2] at s
    have s := abs_le.mp s
    have d : dv (asif_df_2prod a a) = real (asif_df_2prod a a).hi + real (asif_df_2prod a a).lo := rfl
    push_cast at this
    norm_num at *; linarith
  obtain ⟨op, p0, p1, ep⟩ := poly_real o2 (by rw [e2] at pr; norm_num at *; linarith) z1
  rw [e2] at p0 p1 ep e3
  have q : real a*real a = real a^2 := by ring
  rw [q] at p0 p1 ep e3
  have c : real a^2*real a = real a^3 := by ring
  rw [c] at e3
  have z6 : 0 ≤ (real a^2)^6*(73/1000/2^24) := by positivity
  have z6' : (real a^2)^6 ≤ 1 := by
    apply pow_le_one₀ (by positivity); nlinarith
  obtain ⟨oa, ea⟩ := core_sum (r := ⟨a, 0#32⟩) (η := 0) (γ := 201/100) (l := 0) (word_pair fa).1
    (by rw [(word_pair fa).2]; simp) (by dsimp only; rw [zero_word.2]; simp) lo hi o3 e3 op ep p0 p1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) z6
    (by norm_num at *; linarith)
  refine ⟨oa, ?_⟩
  change |dv (asif_df_add _ _) - _| ≤ _
  have ap := arcsin_poly A0.le hi
  have t := abs_add_le (dv (asif_df_add ⟨a, 0#32⟩ (asif_df_mul (asif_df_mul_f (asif_df_2prod a a) a)
    (asif_asin_poly_df (asif_df_2prod a a)))) - (real a + real a^3*polyP (real a^2)))
    (real a + real a^3*polyP (real a^2) - arcsin (real a))
  rw [sub_add_sub_cancel] at t
  refine t.trans ((add_le_add ea ap).trans ?_)
  have x15 : real a^3*(real a^2)^6 ≤ 1/4*real a^13 := by
    rw [show real a^3*(real a^2)^6 = real a^2*real a^13 by ring]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have x3 : 0 ≤ real a^3 := by positivity
  have x13 : 0 ≤ real a^13 := by positivity
  rw [show (1+1/2^20)*real a^3*((real a^2)^6*(73/1000/2^24)) =
    (1+1/2^20)*(73/1000/2^24)*(real a^3*(real a^2)^6) by ring]
  clear t ea ap
  generalize real a^3*(real a^2)^6 = X15 at *
  generalize real a^13 = X13 at *
  generalize real a^3 = X3 at *
  norm_num at *; linarith

/-- **The arcsine of a square root up to 1/2.** -/
theorem root_real {z : W} (fz : finite z) (lo : 1/2^26 ≤ real z) (hi : real z ≤ 1/4) :
    Ok (Arc.root z) ∧ |dv (Arc.root z) - arcsin √(real z)| ≤
      (554/100*√(real z) + 356/100*√(real z)^3)/2^48 + 13/10/2^30*√(real z)^13 := by
  have Z0 : 0 < real z := lt_of_lt_of_le (by positivity) lo
  obtain ⟨os, es⟩ := sqrt_word fz (le_trans (by norm_num) lo) (hi.trans (by norm_num))
  obtain ⟨s, hs⟩ : ∃ s, s = √(real z) := ⟨_, rfl⟩
  have sq : s^2 = real z := by rw [hs, Real.sq_sqrt Z0.le]
  have S0 : 0 < s := hs ▸ Real.sqrt_pos.mpr Z0
  have s0 : 1/2^13 ≤ s := by
    by_contra n
    have := mul_lt_mul'' (not_le.mp n) (not_le.mp n) S0.le S0.le
    rw [← pow_two, sq] at this; norm_num at this lo; linarith
  have s1 : s ≤ 1/2 := by
    by_contra n
    have := mul_lt_mul'' (not_le.mp n) (not_le.mp n) (by norm_num) (by norm_num)
    rw [← pow_two s, sq] at this; norm_num at this hi; linarith
  rw [← hs] at es ⊢
  have es' := abs_le.mp es
  have V0 : 0 < dv (asif_sqrt_df z) := by norm_num at *; linarith
  obtain ⟨o3, e3⟩ := mulf_rel os fz (by norm_num at *; linarith) (by norm_num at *; linarith)
    (le_trans (by norm_num) lo) (hi.trans (by norm_num))
  have e3' : |dv (asif_df_mul_f (asif_sqrt_df z) z) - s^3| ≤ 453/100/2^48*s^3 := by
    have b : |dv (asif_sqrt_df z)*real z - s^3| ≤ 251/100/2^48*s^3 := by
      rw [show dv (asif_sqrt_df z)*real z - s^3 = (dv (asif_sqrt_df z) - s)*real z by rw [← sq]; ring,
        abs_mul, abs_of_pos Z0, show 251/100/2^48*s^3 = 251/100/2^48*s*real z by rw [← sq]; ring]
      exact mul_le_mul_of_nonneg_right es Z0.le
    have t := abs_add_le (dv (asif_df_mul_f (asif_sqrt_df z) z) - dv (asif_sqrt_df z)*real z)
      (dv (asif_sqrt_df z)*real z - s^3)
    rw [sub_add_sub_cancel] at t
    have b' := (abs_le.mp b).2
    have c0 : 0 < s^3 := by positivity
    norm_num [-abs_nonneg] at *; linarith
  obtain ⟨op, p0, p1, ep⟩ := poly_real (word_pair fz).1 (le_trans (by norm_num) lo) hi
  rw [(word_pair fz).2, ← sq] at p0 p1 ep
  have z6 : 0 ≤ (s^2)^6*(73/1000/2^24) := by positivity
  have z6' : (s^2)^6 ≤ 1 := by
    apply pow_le_one₀ (by positivity); nlinarith
  have low : |real (asif_sqrt_df z).lo| ≤ (1001/1000)/2^24*s := by
    have a := os.small
    have b := ok_parts os
    rw [abs_of_pos V0] at b
    norm_num [-abs_nonneg] at *; linarith
  obtain ⟨oa, ea⟩ := core_sum (η := 251/100) (γ := 453/100) (l := 1001/1000) os es low
    (le_trans (by norm_num) s0) s1 o3 e3' op ep p0 p1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) z6
    (by norm_num at *; linarith)
  refine ⟨oa, ?_⟩
  change |dv (asif_df_add _ _) - _| ≤ _
  have ap := arcsin_poly S0.le s1
  have t := abs_add_le (dv (asif_df_add (asif_sqrt_df z) (asif_df_mul (asif_df_mul_f (asif_sqrt_df z) z)
    (asif_asin_poly_df ⟨z, 0#32⟩))) - (s + s^3*polyP (s^2))) (s + s^3*polyP (s^2) - arcsin s)
  rw [sub_add_sub_cancel] at t
  refine t.trans ((add_le_add ea ap).trans ?_)
  have x15 : s^3*(s^2)^6 ≤ 1/4*s^13 := by
    rw [show s^3*(s^2)^6 = s^2*s^13 by ring]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have x3 : 0 ≤ s^3 := by positivity
  have x13 : 0 ≤ s^13 := by positivity
  rw [show (1+1/2^20)*s^3*((s^2)^6*(73/1000/2^24)) = (1+1/2^20)*(73/1000/2^24)*(s^3*(s^2)^6) by ring]
  clear t ea ap
  generalize s^3*(s^2)^6 = X15 at *
  generalize s^13 = X13 at *
  generalize s^3 = X3 at *
  norm_num at *; linarith

/-- The half-angle identity. -/
theorem arccos_half {X : ℝ} (x0 : -1 ≤ X) (x1 : X ≤ 1) : arccos X = 2*arcsin √((1-X)/2) := by
  have z0 : 0 ≤ (1-X)/2 := by linarith
  have s0 := Real.sqrt_nonneg ((1-X)/2)
  have s1 : √((1-X)/2) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have c : Real.cos (2*arcsin √((1-X)/2)) = X := by
    rw [Real.cos_two_mul, Real.cos_sq', Real.sin_arcsin (by linarith) s1, Real.sq_sqrt z0]; ring
  rw [← c, Real.arccos_cos (by linarith [Real.arcsin_nonneg.mpr s0])
    (by linarith [Real.arcsin_le_pi_div_two √((1-X)/2)]), c]

theorem self_le_arcsin {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) : s ≤ arcsin s := by
  have := Real.sin_le (Real.arcsin_nonneg.mpr s0)
  rwa [Real.sin_arcsin (by linarith) s1] at this

/-- **The arccosine above 1/2.** `s` is `sqrt((1-x)/2)`. -/
theorem twice_near {a : W} (fa : finite a) (lo : 1/2 ≤ real a) (hi : real a < 1) :
    ∃ s, s^2 = (1 - real a)/2 ∧ 1/2^13 ≤ s ∧ s ≤ 1/2 ∧ 2*s ≤ arccos (real a) ∧ Ok (Arc.twice a) ∧
      |dv (Arc.twice a) - arccos (real a)| ≤ (1108/100*s + 712/100*s^3)/2^48 + 26/10/2^30*s^13 := by
  obtain ⟨fz, ez, z0⟩ := rest_real fa lo hi
  have z0' : 0 ≤ (1 - real a)/2 := by linarith
  obtain ⟨o, e⟩ := root_real fz (by rw [ez]; exact le_trans (by norm_num) z0) (by rw [ez]; linarith)
  rw [ez] at e
  obtain ⟨s, hs⟩ : ∃ s, s = √((1 - real a)/2) := ⟨_, rfl⟩
  have sq : s^2 = (1 - real a)/2 := by rw [hs, Real.sq_sqrt z0']
  have S0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg _
  have s0 : 1/2^13 ≤ s := by
    by_contra n
    have := mul_lt_mul'' (not_le.mp n) (not_le.mp n) S0 S0
    rw [← pow_two, sq] at this; norm_num at this z0; linarith
  have s1 : s ≤ 1/2 := by
    by_contra n
    have := mul_lt_mul'' (not_le.mp n) (not_le.mp n) (by norm_num) (by norm_num)
    rw [← pow_two s, sq] at this; norm_num at this; linarith
  have e2 := arccos_half (X := real a) (by linarith) hi.le
  rw [← hs] at e e2
  have up : arcsin s ≤ 2 := (Real.arcsin_le_pi_div_two s).trans (by linarith [Real.pi_le_four])
  have dn := self_le_arcsin S0 (by linarith)
  have c1 : s^3 ≤ 1 := pow_le_one₀ S0 (by linarith)
  have c2 : s^13 ≤ 1 := pow_le_one₀ S0 (by linarith)
  have sz : |dv (Arc.root (Arc.rest a))| ≤ 3 := by
    have := abs_near e
    rw [abs_of_nonneg (by linarith : 0 ≤ arcsin s)] at this
    norm_num at *; linarith
  have p := ok_parts o
  obtain ⟨f1, e3⟩ := twice_real o.hi (by norm_num [-abs_nonneg] at *; linarith)
  obtain ⟨f2, e4⟩ := twice_real o.lo (by norm_num [-abs_nonneg] at *; linarith)
  have d : dv (Arc.twice a) = 2*dv (Arc.root (Arc.rest a)) := by
    change real (fmul 0x40000000#32 _) + real (fmul 0x40000000#32 _) = _
    rw [e3, e4]; unfold dv; ring
  refine ⟨s, sq, s0, s1, by linarith, ⟨f1, f2, ?_⟩, ?_⟩
  · change |real (fmul 0x40000000#32 _)| ≤ _ * |real (fmul 0x40000000#32 _)|
    rw [e3, e4, abs_mul, abs_mul]
    have := o.small
    rw [abs_two]; linarith
  · rw [d, e2, ← mul_sub, abs_mul, abs_two]
    norm_num [-abs_nonneg] at *; linarith

theorem half_pi : Ok Arc.halfPi ∧ real Arc.halfPi.hi = 13176795/2^23 ∧
    real Arc.halfPi.lo = -6151831/2^47 ∧ |dv Arc.halfPi - Real.pi/2| ≤ 49/100/2^48 := by
  have h : real Arc.halfPi.hi = 13176795/2^23 :=
    of_val (k := 13176795*2^126) (by decide +kernel) (by push_cast; norm_num)
  have l : real Arc.halfPi.lo = -6151831/2^47 :=
    of_val (k := -6151831*2^102) (by decide +kernel) (by push_cast; norm_num)
  refine ⟨⟨by unfold finite; decide +kernel, by unfold finite; decide +kernel, ?_⟩, h, l, ?_⟩
  · rw [h, l, abs_div, abs_div, abs_neg]
    norm_num [abs_of_pos]
  · have q : |(piQ : ℝ) - 3982441812995697363688351113952/2^100| = 0 := by
      unfold piQ AsIf.Sincos.pi100; push_cast; simp
    have p := pi_near
    rw [abs_eq_zero, _root_.sub_eq_zero] at q
    rw [q] at p
    unfold dv; rw [h, l]
    rw [abs_le] at p ⊢
    constructor <;> norm_num at * <;> linarith

/-- **The arcsine above 1/2.** -/
theorem upper_real {a : W} (fa : finite a) (lo : 1/2 ≤ real a) (hi : real a < 1) :
    let r := asif_df_add Arc.halfPi (Arc.opp (Arc.twice a))
    Ok r ∧ |dv r - arcsin (real a)| ≤ 10/2^48 + 13/10/2^30*((1 - real a)/2)^6 := by
  intro r
  obtain ⟨s, sq, s0, s1, sφ, o, e⟩ := twice_near fa lo hi
  obtain ⟨hp, ph, pl, pe⟩ := half_pi
  have on := ok_neg o
  have pi1 := Real.pi_gt_d4
  have pi2 := Real.pi_lt_d4
  have φ1 : arccos (real a) ≤ Real.pi/3 := by
    have h : arccos (1/2) = Real.pi/3 := by
      rw [← Real.cos_pi_div_three, Real.arccos_cos (by linarith) (by linarith)]
    rw [← h]; exact Real.arccos_le_arccos lo
  have as : arcsin (real a) = Real.pi/2 - arccos (real a) := by rw [Real.arccos]; ring
  rw [as]
  generalize arccos (real a) = φ at *
  have c1 : s^3 ≤ 1/4*s := by
    rw [show s^3 = s^2*s by ring]; exact mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  have z6 : 0 ≤ ((1 - real a)/2)^6 := by rw [← sq]; positivity
  have c2 : s^13 ≤ 1/2*((1 - real a)/2)^6 := by
    rw [← sq, show s^13 = s*(s^2)^6 by ring]; exact mul_le_mul_of_nonneg_right s1 (by positivity)
  have z61 : ((1 - real a)/2)^6 ≤ 1 := by rw [← sq]; exact pow_le_one₀ (by positivity) (by nlinarith)
  generalize ((1 - real a)/2)^6 = Z at *
  generalize s^13 = S13 at *
  generalize s^3 = S3 at *
  have e' := abs_le.mp e
  have V0 : 0 < dv (Arc.twice a) := by norm_num at *; linarith
  have h0 := hi_pos o V0
  have ps := ok_parts o
  have sm := o.small
  rw [abs_of_pos h0, abs_of_pos V0] at ps
  rw [abs_of_pos h0] at sm
  have H0 : 0 < real Arc.halfPi.hi + -real (Arc.twice a).hi := by rw [ph]; norm_num at *; linarith
  obtain ⟨oa, ea⟩ := df_add_real (r := Arc.halfPi) (s := Arc.opp (Arc.twice a))
    (L := 1/2^24*(7334/10000 + real (Arc.twice a).hi)) hp.hi hp.lo on.hi on.lo
    (by change |_| + |real (fneg _)| ≤ _
        rw [real_neg, abs_neg, pl]; norm_num [abs_of_pos] at *; linarith)
    (by change _ ≤ _ * |_ + real (fneg _)|
        rw [real_neg, abs_of_pos H0, ph]; norm_num at *; linarith)
    (by change |_| + |real (fneg _)| ≤ _
        rw [real_neg, abs_neg, abs_of_pos h0, ph]; norm_num [abs_of_pos] at *; linarith)
  refine ⟨oa, ?_⟩
  change |dv r - _| ≤ _ at ea
  have ne : dv (Arc.opp (Arc.twice a)) = -dv (Arc.twice a) := by
    change real (fneg _) + real (fneg _) = -(_ + _); rw [real_neg, real_neg]; ring
  have eH : |real Arc.halfPi.hi + real (Arc.opp (Arc.twice a)).hi| =
      real Arc.halfPi.hi + -real (Arc.twice a).hi := by
    change |_ + real (fneg _)| = _; rw [real_neg, abs_of_pos H0]
  rw [ne, eH, ph] at ea
  generalize dv r = R at *
  have t1 := abs_add_le (R - (dv Arc.halfPi + -dv (Arc.twice a)))
    ((dv Arc.halfPi - Real.pi/2) - (dv (Arc.twice a) - φ))
  have t2 := abs_sub (dv Arc.halfPi - Real.pi/2) (dv (Arc.twice a) - φ)
  rw [show R - (dv Arc.halfPi + -dv (Arc.twice a)) + ((dv Arc.halfPi - Real.pi/2) -
    (dv (Arc.twice a) - φ)) = R - (Real.pi/2 - φ) by ring] at t1
  clear eH ne as hp on sq pi1 pi2 H0 lo hi o oa sm
  norm_num [-abs_nonneg] at *; linarith

/-! The Taylor polynomials of the cells. -/

theorem ev_sum (l : List ℤ) (x : ℝ) : ev l x = ∑ i ∈ Finset.range l.length, ((l.getD i 0 : ℤ) : ℝ)*x^i := by
  induction l with
  | nil => simp [ev]
  | cons c l ih =>
    rw [ev, ih, List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [pow_succ]; ring

theorem taylor_coeff : ∀ cos : Bool, (Arc.taylor cos).length = 36 ∧ ∀ i < 36,
    |((Arc.taylor cos).getD i 0 : ℚ)/2^160 - coeff cos i| ≤ 1/2^160 := by decide +kernel

theorem taylor_near (cos : Bool) {x : ℝ} (h : |x| ≤ 63/20) :
    |ev (Arc.taylor cos) x/2^160 - trig cos x| < 1/2^77 := by
  obtain ⟨len, co⟩ := taylor_coeff cos
  have a := trig_near cos (x := x) (n := 36) (by
    rw [div_le_iff₀ (by positivity)]; push_cast; linarith)
  have b : |ev (Arc.taylor cos) x/2^160 - series cos 36 x| ≤ 36*(1/2^160*(63/20)^36) := by
    rw [ev_sum, len, div_eq_mul_inv, Finset.sum_mul, series, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => 1/2^160*(63/20)^36) fun i hi => ?_).trans (by simp)
    have c : |(((Arc.taylor cos).getD i 0 : ℤ) : ℝ)/2^160 - (coeff cos i : ℝ)| ≤ 1/2^160 := by
      have := co i (Finset.mem_range.mp hi)
      have := (Rat.cast_le (K := ℝ)).mpr this
      push_cast at this; exact this
    rw [mul_right_comm, ← div_eq_mul_inv, ← sub_mul, abs_mul, abs_pow]
    refine mul_le_mul c ?_ (by positivity) (by positivity)
    calc |x|^i ≤ (63/20)^i := pow_le_pow_left₀ (abs_nonneg _) h i
      _ ≤ (63/20)^36 := pow_le_pow_right₀ (by norm_num) (by have := Finset.mem_range.mp hi; omega)
  have c : |x|^36/((Nat.factorial 36 : ℕ) : ℝ)*2 ≤ (63/20)^36/((Nat.factorial 36 : ℕ) : ℝ)*2 := by gcongr
  have d : (63/20:ℝ)^36/((Nat.factorial 36 : ℕ) : ℝ)*2 + 36*(1/2^160*(63/20)^36) < 1/2^77 := by
    norm_num [Nat.factorial]
  have t := abs_sub_le (ev (Arc.taylor cos) x/2^160) (series cos 36 x) (trig cos x)
  rw [abs_sub_comm (series cos 36 x)] at t
  linarith

/-- The polynomial of a cell in terms of the polynomial of the family. -/
theorem line_eq {T : Bool → List ℤ} (len : ∀ c, (T c).length ≤ 36) (u : Arc.Cell) (i : ℕ) :
    ((Poly.eval (u.line T) i : ℤ) : ℝ)/2^u.unit =
      ev (T u.cos) (((u.m0+2*i : ℕ) : ℝ)/2^u.g)/2^160 := by
  rw [Arc.Cell.line, Cell.eval_affine, one_mul, ev_int, ev_line u.g 35 _ (by simpa using len u.cos)]
  unfold Arc.Cell.unit
  rw [pow_add, mul_comm u.g 35]
  push_cast
  rw [add_comm (2*(i:ℝ))]
  field_simp

/-- A word of size at least `2^23` steps of the grid `2^-h` is on the grid. -/
theorem on_grid {x : W} {h : ℕ} (fx : finite x) (hh : h ≤ 149) (lo : 2^23/2^h ≤ |real x|)
    (hi : |real x| < 1) : ∃ N : ℤ, val x = N*2^(149-h) ∧ real x = N/2^h ∧ 2^23 ≤ N.natAbs ∧
      N.natAbs < 2^h := by
  obtain ⟨m, s, e, lt, -, -⟩ := mantissa fx
  have split : (2:ℝ)^149 = 2^h*2^(149-h) := by rw [← pow_add]; congr 1; omega
  have p : (0:ℝ) < 2^(149-h) := by positivity
  have hs : 149-h ≤ s := by
    by_contra n
    have a : m*2^s < 2^24*2^s := Nat.mul_lt_mul_of_pos_right lt (Nat.two_pow_pos s)
    have b : 2^24*2^s ≤ 2^23*2^(149-h) := by
      rw [show 2^24*2^s = 2^23*2^(s+1) by rw [pow_succ]; ring]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    have c : (((val x).natAbs : ℕ) : ℝ) < 2^23*2^(149-h) := by
      rw [e]; exact_mod_cast lt_of_lt_of_le a b
    unfold real at lo
    rw [abs_div, abs_int, abs_of_pos (by positivity : (0:ℝ) < 2^149), split,
      div_le_div_iff₀ (by positivity) (by positivity)] at lo
    have : 2^23*2^(149-h)*(2:ℝ)^h ≤ ((val x).natAbs : ℝ)*2^h := by linarith
    have := le_of_mul_le_mul_right this (by positivity)
    linarith
  obtain ⟨N, hN⟩ : (2:ℤ)^(149-h) ∣ val x := by
    apply Int.natAbs_dvd_natAbs.mp
    rw [e, Int.natAbs_pow]
    exact Dvd.dvd.mul_left (Nat.pow_dvd_pow 2 hs) m
  have v : real x = N/2^h := by
    unfold real; rw [hN, split]; push_cast; field_simp
  have n : |real x| = (N.natAbs : ℝ)/2^h := by
    rw [v, abs_div, abs_int, abs_of_pos (by positivity : (0:ℝ) < 2^h)]
  rw [n] at lo hi
  refine ⟨N, by rw [hN]; ring, v, ?_, ?_⟩
  · have := (div_le_div_iff_of_pos_right (by positivity)).mp lo
    exact_mod_cast this
  · have := (div_lt_one (by positivity)).mp hi
    exact_mod_cast this

/-- **An input near the value at a midpoint has been checked.** `V` is the exact value there. -/
theorem cell_real {T : Bool → List ℤ} (len : ∀ c, (T c).length ≤ 36) {u : Arc.Cell} {good : W → Bool}
    (cl : u.clear T = true) (ho : u.hitsOk T good = true) (en : u.ends T = true) {i : ℕ} (hi : i < u.n)
    {V : ℝ} (hV : |ev (T u.cos) (((u.m0+2*i : ℕ) : ℝ)/2^u.g)/2^160 - V| < 1/2^77)
    {x : W} (fx : finite x) (near : |V - real x| ≤ u.d/2^88 - 1/2^77) (lo : 2^23/2^u.h ≤ |real x|)
    (x1 : |real x| < 1) : good x = true := by
  have h88 : 88 ≤ u.unit := by unfold Arc.Cell.unit; omega
  have h149 : u.h ≤ 149 := by
    simp only [Arc.Cell.ends, Bool.and_eq_true, Nat.ble_eq] at en; exact en.1.2
  have hu : u.h ≤ u.unit := by unfold Arc.Cell.unit; omega
  obtain ⟨N, e, r, n0, n1⟩ := on_grid fx h149 lo x1
  refine Arc.Cell.sound T cl ho hi ?_ n0 n1 fx e
  rw [← line_eq len] at hV
  rw [r] at near
  have t := abs_sub_le (((Poly.eval (u.line T) i : ℤ) : ℝ)/2^u.unit) V (N/2^u.h)
  have U : (0:ℝ) < 2^u.unit := by positivity
  have e1 : ((2:ℝ)^u.unit)/2^u.h = 2^(u.unit-u.h) := by
    rw [div_eq_iff (by positivity), ← pow_add]; congr 1; omega
  have e2 : ((2:ℝ)^u.unit)/2^88 = 2^(u.unit-88) := by
    rw [div_eq_iff (by positivity), ← pow_add]; congr 1; omega
  have key : |((Poly.eval (u.line T) i - N*u.step : ℤ) : ℝ)| < (u.near : ℝ) := by
    unfold Arc.Cell.step Arc.Cell.near
    push_cast
    rw [← e1, ← e2, show ((Poly.eval (u.line T) i : ℤ) : ℝ) - N*(2^u.unit/2^u.h) =
      (((Poly.eval (u.line T) i : ℤ) : ℝ)/2^u.unit - N/2^u.h)*2^u.unit by field_simp, abs_mul,
      abs_of_pos U, show (u.d:ℝ)*(2^u.unit/2^88) = u.d/2^88*2^u.unit by ring]
    exact mul_lt_mul_of_pos_right (by linarith) U
  rw [abs_int] at key
  exact_mod_cast key


/-! The checked words. -/

/-- The polynomial at the midpoint after the word `i`. -/
theorem mid_line {T : Bool → List ℤ} (len : ∀ c, (T c).length ≤ 36) (cos : Bool) (i : ℕ) :
    ((Poly.eval (Arc.lineFrom 150 35 (T cos)) (mid i : ℕ) : ℤ) : ℝ) =
      2^5410*(ev (T cos) (cut i)/2^160) := by
  rw [ev_int, ev_line 150 35 _ (by simpa using len cos), Int.cast_natCast]
  unfold cut
  rw [show (2:ℝ)^5410 = 2^(150*35)*2^160 by rw [← pow_add]]
  field_simp

theorem scale_val (x : W) (k : ℕ) : ((val x*2^k : ℤ) : ℝ) = 2^(k+149)*real x := by
  unfold real; rw [pow_add]; push_cast; field_simp

theorem scale_pow (k : ℕ) : (((2^k : ℕ) : ℤ) : ℝ) = 2^(k+77)*(1/2^77) := by
  rw [pow_add]; push_cast; field_simp

set_option exponentiation.threshold 6000 in
set_option linter.constructorNameAsVariable false in
/-- What the check of a word says about the exact values `V` at the two midpoints. -/
theorem between_real {T : Bool → List ℤ} (len : ∀ c, (T c).length ≤ 36) {cos : Bool} {top : ℕ}
    {V : ℕ → ℝ} (hV : ∀ i ≤ top, |ev (T cos) (cut i)/2^160 - V i| < 1/2^77) {x y : W}
    (h : Arc.between T cos 77 top x y = true) : 0 < y.toNat ∧ y.toNat ≤ top ∧
      if cos = true then real x < V (y.toNat-1) ∧ V y.toNat < real x
      else V (y.toNat-1) < real x ∧ real x < V y.toNat := by
  obtain ⟨y0, y1, h⟩ := Arc.between_spec h
  refine ⟨y0, y1, ?_⟩
  have a := abs_lt.mp (hV (y.toNat-1) (by omega))
  have b := abs_lt.mp (hV y.toNat y1)
  have U : (0:ℝ) < 2^5410 := by positivity
  have ex := scale_val x 5261
  have eE := scale_pow (5410-77)
  rw [show 5261+149 = 5410 from rfl] at ex
  rw [show 5410-77+77 = 5410 from rfl] at eE
  have le {p q : ℤ} (h : p ≤ q) : (p:ℝ) ≤ q := by exact_mod_cast h
  cases cos
  · simp only [Bool.false_eq_true, ite_false] at h ⊢
    have h1 := le h.1
    have h2 := le h.2
    rw [Int.cast_add, mid_line len, eE, ex, ← mul_add] at h1 h2
    clear ex eE
    generalize (2:ℝ)^5410 = K at U h1 h2
    have h1 := le_of_mul_le_mul_left h1 U
    have h2 := le_of_mul_le_mul_left h2 U
    constructor <;> linarith
  · simp only [ite_true] at h ⊢
    have h1 := le h.1
    have h2 := le h.2
    rw [Int.cast_add, mid_line len, eE, ex, ← mul_add] at h1 h2
    clear ex eE
    generalize (2:ℝ)^5410 = K at U h1 h2
    have h1 := le_of_mul_le_mul_left h1 U
    have h2 := le_of_mul_le_mul_left h2 U
    constructor <;> linarith

theorem cut_mono {i j : ℕ} (h : i ≤ j) : cut i ≤ cut j := by
  unfold cut
  have : (mid i : ℝ) ≤ mid j := by exact_mod_cast mid_mono h
  gcongr

theorem cut_pos (i : ℕ) : 0 < cut i := by
  have : cut 0 ≤ cut i := cut_mono (Nat.zero_le i)
  have : 0 < cut 0 := by
    unfold cut; rw [show mid 0 = 1 by decide +kernel]; positivity
  linarith

theorem nearest_between {v : ℝ} {y : W} (y0 : 0 < y.toNat) (y1 : y.toNat < 0x7f800000)
    (lo : cut (y.toNat-1) < v) (hi : v < cut y.toNat) : Nearest v y :=
  nearest_ties y0 y1 (.inl lo) (.inl hi)

/-! The assembly for the arcsine. -/

theorem taylor_len (c : Bool) : (Arc.taylor c).length ≤ 36 := (taylor_coeff c).1.le

theorem good_real {a : W} (g : AsIf.Asin.good a = true) (a0 : 0 ≤ real a) (a1 : real a ≤ 1) :
    Nearest (arcsin (real a)) (AsIf.Asin.fast a) := by
  unfold AsIf.Asin.good at g
  rw [forceWord_eq] at g
  generalize AsIf.Asin.fast a = y at *
  have pi1 := Real.pi_gt_d20
  have c0 : cut 0x3fc90fdb ≤ 63/20 := by
    unfold cut; rw [show mid 0x3fc90fdb = 26353591*2^126 by decide +kernel]; push_cast; norm_num
  have c1 : cut 0x3fc90fda ≤ Real.pi/2 := by
    unfold cut; rw [show mid 0x3fc90fda = 26353589*2^126 by decide +kernel]; push_cast
    norm_num at *; linarith
  obtain ⟨y0, y1, h⟩ := between_real taylor_len (cos := false) (V := fun i => Real.sin (cut i))
    (fun i hi => taylor_near false (by rw [abs_of_pos (cut_pos i)]; exact (cut_mono hi).trans c0)) g
  simp only [Bool.false_eq_true, ite_false] at h
  have s := Real.sin_arcsin (by linarith : -1 ≤ real a) a1
  have p0 := Real.arcsin_nonneg.mpr a0
  have p1 := Real.arcsin_le_pi_div_two (real a)
  refine nearest_between y0 (by omega) ?_ ?_
  · by_contra n
    have := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith)
      ((cut_mono (by omega : y.toNat-1 ≤ 0x3fc90fda)).trans c1) (not_lt.mp n)
    linarith
  · by_contra n
    have := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [cut_pos y.toNat]) p1 (not_lt.mp n)
    linarith

theorem binade {y : ℝ} (n : ℕ) (hi : y < 2) (lo : 1/2^n ≤ y) : ∃ j ≤ n, 1/2^j ≤ y ∧ y < 2/2^j := by
  induction n with
  | zero => exact ⟨0, le_rfl, lo, by simpa using hi⟩
  | succ n ih =>
    by_cases h : 1/2^n ≤ y
    · obtain ⟨j, hj, r⟩ := ih h; exact ⟨j, by omega, r⟩
    · refine ⟨n+1, le_rfl, lo, lt_of_lt_of_eq (not_le.mp h) ?_⟩
      rw [pow_succ]; field_simp


/-! The assembly. -/

theorem ends_real {T : Bool → List ℤ} (len : ∀ c, (T c).length ≤ 36) {u : Arc.Cell}
    (en : u.ends T = true) : 0 < u.n ∧ u.m0 % 2 = 1 ∧
      let P : ℕ → ℝ := fun i => ev (T u.cos) (((u.m0+2*i : ℕ) : ℝ)/2^u.g)/2^160
      let c : ℝ := 2^23/2^u.h + u.d/2^88
      (c ≤ P 0 ∧ c ≤ P (u.n-1)) ∨ (P 0 ≤ -c ∧ P (u.n-1) ≤ -c) := by
  unfold Arc.Cell.ends at en
  rw [Arc.Cell.withLine_eq] at en
  simp only [Sweep.forceNat_eq, Arc.evalI_eq, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.beq_eq,
    Nat.ble_eq, decide_eq_true_eq] at en
  obtain ⟨⟨⟨⟨n0, odd⟩, h88⟩, h149⟩, en⟩ := en
  refine ⟨n0, odd, ?_⟩
  intro P c
  have U : (0:ℝ) < 2^u.unit := by positivity
  have hu : u.h ≤ u.unit := by unfold Arc.Cell.unit; omega
  have e1 : ((2:ℝ)^u.unit)/2^u.h = 2^(u.unit-u.h) := by
    rw [div_eq_iff (by positivity), ← pow_add]; congr 1; omega
  have e2 : ((2:ℝ)^u.unit)/2^88 = 2^(u.unit-88) := by
    rw [div_eq_iff (by positivity), ← pow_add]; congr 1; omega
  have ec : (((2^23*u.step + u.near : ℕ) : ℤ) : ℝ) = c*2^u.unit := by
    unfold Arc.Cell.step Arc.Cell.near
    push_cast
    rw [← e1, ← e2]; simp only [c]; ring
  have eP (i : ℕ) : ((Poly.eval (u.line T) i : ℤ) : ℝ) = P i*2^u.unit := by
    rw [← div_eq_iff U.ne']; exact line_eq len u i
  have eP0 := eP 0
  rw [Nat.cast_zero] at eP0
  have le {p q : ℤ} (h : p ≤ q) : (p:ℝ) ≤ q := by exact_mod_cast h
  rcases en with ⟨a, b⟩ | ⟨a, b⟩
  · left
    have a := le a
    have b := le b
    rw [ec, eP0] at a
    rw [ec, eP] at b
    exact ⟨le_of_mul_le_mul_right a U, le_of_mul_le_mul_right b U⟩
  · right
    have a := le a
    have b := le b
    rw [Int.cast_neg, ec, eP0, ← neg_mul] at a
    rw [Int.cast_neg, ec, eP, ← neg_mul] at b
    exact ⟨le_of_mul_le_mul_right a U, le_of_mul_le_mul_right b U⟩

noncomputable def lowE (x : ℝ) : ℝ := (201/100*x + 31/10*x^3)/2^48 + 13/10/2^30*x^13
noncomputable def highE (z : ℝ) : ℝ := 10/2^48 + 13/10/2^30*z^6

theorem poly_range : posCell odd.tail 2 1 0 = true ∧
    posCell (addL [19*2^60/100] (odd.tail.map (-1*·))) 2 1 0 = true := by decide +kernel

theorem poly_bound {z : ℝ} (z0 : 0 ≤ z) (z1 : z ≤ 1/4) : 0 ≤ polyP z ∧ polyP z ≤ 19/100 := by
  have e : ev odd.tail z = 2^60*polyP z := by
    simp only [odd, List.tail_cons, ev, polyP, lowP]; push_cast; ring
  have near : |2^2*z - ((0:ℕ):ℝ)| ≤ ((1:ℕ):ℝ) := by
    rw [Nat.cast_zero, _root_.sub_zero, abs_of_nonneg (by positivity)]; push_cast; linarith
  have a := posCell_sound poly_range.1 near
  have b := posCell_sound poly_range.2 near
  rw [ev_add, ev_smul, e] at b
  rw [e] at a
  simp only [ev] at b
  constructor
  · exact nonneg_of_mul_nonneg_right a (by positivity)
  · norm_num at b ⊢; linarith

/-- The tolerance of a cell near `arcsin X` covers the arithmetic error. -/
theorem tolerant_real {u : Arc.Cell} (ok : AsIf.Asin.tolerant u = true) (hg : u.g ≤ 36) {X t : ℝ}
    (x0 : 0 ≤ X) (x1 : X ≤ 1) (t0 : (u.m0 : ℝ)/2^u.g ≤ t)
    (t1 : t + 2/2^u.g ≤ ((u.m0+2*u.n : ℕ) : ℝ)/2^u.g) (near : |t - arcsin X| ≤ 1/2^40) :
    (X ≤ 1/2 → lowE X + 1/2^88 ≤ u.d/2^88 - 1/2^77) ∧
    (1/2 ≤ X → highE ((1-X)/2) + 1/2^88 ≤ u.d/2^88 - 1/2^77) := by
  have pi1 := Real.pi_gt_d4
  have pi2 := Real.pi_lt_d4
  have sixth : arcsin (1/2) = Real.pi/6 := by
    rw [← Real.sin_pi_div_six, Real.arcsin_sin (by linarith) (by linarith)]
  have near := abs_le.mp near
  have step : (1:ℝ)/2^40 ≤ 2/2^u.g := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc (2:ℝ)^u.g ≤ 2^36 := pow_le_pow_right₀ (by norm_num) hg
      _ ≤ _ := by norm_num
  have θ0 := self_le_arcsin x0 x1
  have θ1 := Real.arcsin_le_pi_div_two X
  simp only [AsIf.Asin.tolerant, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok
  have le {p q : ℚ} (h : p ≤ q) : (p:ℝ) ≤ q := by exact_mod_cast h
  obtain ⟨a, b⟩ := ok
  constructor
  · intro h
    have m : arcsin X ≤ arcsin (1/2) := Real.monotone_arcsin h
    rcases a with a | a
    · have a := le a
      push_cast at a
      norm_num at *; linarith
    · generalize hq : (if ((u.m0+2*u.n : ℕ) : ℚ)/2^u.g ≤ 1/2 then ((u.m0+2*u.n : ℕ) : ℚ)/2^u.g else 1/2) = q
        at a
      have hx : X ≤ q := by
        rw [← hq]
        split
        · push_cast at t1 ⊢; linarith
        · push_cast; exact h
      have a := le a
      unfold AsIf.Asin.lowError at a
      have key : lowE X ≤ lowE q := by unfold lowE; gcongr
      have e : lowE q = (201/100*q + 31/10*q^3)/2^48 + 13/10/2^30*q^13 := rfl
      push_cast at a; linarith
  · intro h
    have m : arcsin (1/2) ≤ arcsin X := Real.monotone_arcsin h
    rcases b with b | b
    · have b := le b
      push_cast at b t1
      norm_num at *; linarith
    · generalize hq : (if ((15708/10000 - ((u.m0 : ℚ)/2^u.g - 1/2^40))/2)^2 ≤ 1/4 then
        ((15708/10000 - ((u.m0 : ℚ)/2^u.g - 1/2^40))/2)^2 else 1/4) = q at b
      have z0 : 0 ≤ (1-X)/2 := by linarith
      have hx : (1-X)/2 ≤ q := by
        rw [← hq]
        split
        · have s0 := Real.sqrt_nonneg ((1-X)/2)
          have s1 := self_le_arcsin s0 (Real.sqrt_le_one.mpr (by linarith))
          have hh := arccos_half (by linarith) x1
          rw [Real.arccos] at hh
          push_cast
          rw [← Real.sq_sqrt z0]
          refine pow_le_pow_left₀ s0 ?_ 2
          linarith
        · push_cast; linarith
      have b := le b
      unfold AsIf.Asin.highError at b
      have key : highE ((1-X)/2) ≤ highE q := by unfold highE; gcongr
      have e : highE q = 10/2^48 + 13/10/2^30*q^6 := rfl
      push_cast at b; linarith

/-- The pair before the last rounding is close to the arcsine. -/
theorem core_real {a : W} (fa : finite a) (lo : 1/2^12 ≤ real a) (hi : real a < 1) :
    Ok (AsIf.Asin.core a) ∧ ∃ ε, 0 ≤ ε ∧ ε ≤ 1/2^41 ∧ ε ≤ 1/2^28*arcsin (real a) ∧
      |dv (AsIf.Asin.core a) - arcsin (real a)| ≤ ε ∧
      ((real a ≤ 1/2 ∧ ε = lowE (real a)) ∨ (1/2 ≤ real a ∧ ε = highE ((1 - real a)/2))) := by
  have A0 : 0 < real a := lt_of_lt_of_le (by positivity) lo
  have θ0 := self_le_arcsin A0.le hi.le
  have rc := real_code a
  have pos : a.toNat < 2^31 := by
    by_contra n
    have := rc.2 (not_lt.mp n)
    linarith [abs_nonneg (real a)]
  have ra := rc.1 pos
  unfold AsIf.Asin.core
  by_cases c : a.toNat ≤ 0x3f000000
  · have b := (abs_between (x := a) (i := 0) (j := 0x3f000000) (by omega) (by omega)).2
    rw [show value F.n 0x3f000000 = 2^148 by decide +kernel, ← ra] at b
    have b : real a ≤ 1/2 := b.trans (by push_cast; norm_num)
    rw [show BitVec.ule a 0x3f000000#32 = true by rw [BitVec.ule]; exact decide_eq_true c, cond_t]
    obtain ⟨o, e⟩ := small_real fa (le_trans (by norm_num) lo) b
    have p3 : real a^3 ≤ 1/4*real a := by
      rw [show real a^3 = real a^2*real a by ring]
      exact mul_le_mul_of_nonneg_right (by nlinarith) A0.le
    have p13 : real a^13 ≤ 1/2^12*real a := by
      rw [show real a^13 = real a^12*real a by ring]
      refine mul_le_mul_of_nonneg_right ?_ A0.le
      calc real a^12 ≤ (1/2)^12 := pow_le_pow_left₀ A0.le b 12
        _ = _ := by norm_num
    refine ⟨o, lowE (real a), by unfold lowE; positivity, ?_, ?_, e, .inl ⟨b, rfl⟩⟩ <;>
      unfold lowE <;> norm_num at * <;> linarith
  · have b := (abs_between (x := a) (i := 0x3f000000) (j := a.toNat % 2^31) (by omega) le_rfl).1
    rw [show value F.n 0x3f000000 = 2^148 by decide +kernel, ← ra] at b
    have b : 1/2 ≤ real a := le_trans (by push_cast; norm_num) b
    rw [show BitVec.ule a 0x3f000000#32 = false by rw [BitVec.ule]; exact decide_eq_false c, cond_f]
    obtain ⟨o, e⟩ := upper_real fa b hi
    have z0 : 0 ≤ (1 - real a)/2 := by linarith
    have p6 : ((1 - real a)/2)^6 ≤ 1/2^12 := by
      calc ((1 - real a)/2)^6 ≤ (1/4)^6 := pow_le_pow_left₀ z0 (by linarith) 6
        _ = _ := by norm_num
    refine ⟨o, highE ((1 - real a)/2), by unfold highE; positivity, ?_, ?_, e, .inr ⟨b, rfl⟩⟩ <;>
      unfold highE <;> norm_num at * <;> linarith

theorem positive_input {a : W} (lo : 0x39800000 ≤ a.toNat) (hi : a.toNat < 0x3f800000) :
    Nearest (arcsin (real a)) (as_if_asinf_cr a) := by
  have fa := finite_of (x := a) (by omega)
  have ra := (real_code a).1 (by omega)
  have size := abs_between (x := a) (i := 0x39800000) (j := 0x3f7fffff) (by omega) (by omega)
  rw [show value F.n 0x39800000 = 2^137 by decide +kernel,
    show value F.n 0x3f7fffff = (2^24-1)*2^125 by decide +kernel, ← ra] at size
  have x0 : 1/2^12 ≤ real a := le_trans (by push_cast; norm_num) size.1
  have x1 : real a ≤ 1 - 1/2^24 := size.2.trans (by norm_num)
  have X0 : 0 < real a := lt_of_lt_of_le (by positivity) x0
  have X1 : real a < 1 := by norm_num at *; linarith
  rw [← AsIf.Asin.fast_eq lo hi]
  by_cases hard : a ∈ AsIf.Asin.hardWords
  · exact good_real (List.all_eq_true.mp AsIf.Asin.entries_ok a hard) X0.le X1.le
  obtain ⟨o, ε, ε0, ε41, ε1, e, kind⟩ := core_real fa x0 X1
  have pi1 := Real.pi_gt_d20
  have pi2 := Real.pi_lt_d20
  have θ0 := self_le_arcsin X0.le X1.le
  have sin := Real.sin_arcsin (by linarith : -1 ≤ real a) X1.le
  -- The largest result.
  have θ1 : arcsin (real a) ≤ 157046/100000 := by
    have m := Real.monotone_arcsin x1
    have hh := arccos_half (X := 1-1/2^24) (by norm_num) (by norm_num)
    have s := self_le_arcsin (Real.sqrt_nonneg ((1-(1-1/2^24))/2)) (Real.sqrt_le_one.mpr (by norm_num))
    have r : 1/5793 ≤ √((1-(1-1/2^24))/2) := Real.le_sqrt_of_sq_le (by norm_num)
    rw [Real.arccos] at hh
    norm_num at *; linarith
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = arcsin (real a) := ⟨_, rfl⟩
  rw [← hθ] at θ0 θ1 ε1 e sin ⊢
  have T0 : 0 < θ := by linarith
  -- The binade.
  obtain ⟨j, hj, b0, b1⟩ := binade (y := θ) 12 (by linarith) (by linarith)
  obtain ⟨g, hg⟩ : ∃ g, g = 24 + j := ⟨_, rfl⟩
  have G0 : (0:ℝ) < 2^g := by positivity
  have G1 : (2:ℝ)^g = 2^24*2^j := by rw [hg, pow_add]
  have J0 : (0:ℝ) < 2^j := by positivity
  have s0 : 2^24 ≤ θ*2^g := by
    rw [div_le_iff₀ J0] at b0
    rw [G1]; linarith [mul_le_mul_of_nonneg_left b0 (by norm_num : (0:ℝ) ≤ 2^24)]
  have s1 : θ*2^g < 2^25 := by
    rw [lt_div_iff₀ J0] at b1
    rw [G1]; linarith [mul_lt_mul_of_pos_left b1 (by norm_num : (0:ℝ) < 2^24)]
  have G2 : (2:ℝ)^g ≤ 2^36 := pow_le_pow_right₀ (by norm_num) (by omega)
  have δ : (ε + 1/2^88)*2^g ≤ 1/4 := by
    have k1 := mul_le_mul_of_nonneg_right ε1 G0.le
    have k2 : 1/2^28*(θ*2^g) ≤ 1/2^28*2^25 := mul_le_mul_of_nonneg_left s1.le (by positivity)
    have k3 : (1:ℝ)/2^88*2^g ≤ 1/2^88*2^36 := mul_le_mul_of_nonneg_left G2 (by positivity)
    have k4 : (1:ℝ)/2^28*2^25 + 1/2^88*2^36 ≤ 1/4 := by norm_num
    linarith
  by_cases far : ∀ z : ℤ, z % 2 = 1 → (ε + 1/2^88)*2^g ≤ |θ*2^g - z|
  · -- Far from every midpoint.
    have f := far_all (by omega : g ≤ 150) s0 s1.le (by linarith) far
    have f (i : ℕ) : ε + 1/2^88 ≤ |θ - cut i| := le_of_mul_le_mul_right (f i) G0
    have m' : a &&& 0x7fffffff#32 = a := BitVec.eq_of_toNat_eq (by rw [mag_eq]; omega)
    have s' : a &&& 0x80000000#32 = 0#32 := by
      apply BitVec.eq_of_toNat_eq; rw [sign_eq]; simp; omega
    rw [AsIf.Asin.fast_eq lo hi, AsIf.Asin.ordinary (by omega) (by omega) (by rwa [m']), m', s',
      BitVec.zero_or]
    have near : |dv (AsIf.Asin.core a) - θ| < ε + 1/2^88 :=
      lt_of_le_of_lt e (by linarith [(by positivity : (0:ℝ) < 1/2^88)])
    have small : ε + 1/2^88 ≤ θ := by norm_num at *; linarith
    have ne : real (AsIf.Asin.core a).hi + real (AsIf.Asin.core a).lo ≠ 0 := by
      intro z
      have z : dv (AsIf.Asin.core a) = 0 := z
      rw [z, zero_sub, abs_neg, abs_of_pos T0] at near
      linarith
    rcases rounds_far (nearest_sum o.hi o.lo ne) near (by rw [abs_of_pos T0]; exact f)
      (by rw [abs_of_pos T0]; exact small) with r | r
    · exact r.2
    · linarith [r.1]
  · -- Near the midpoint `z/2^g`.
    push Not at far
    obtain ⟨z, zo, zn⟩ := far
    have zl := abs_lt.mp zn
    have z0 : 2^24 ≤ z := by
      by_contra n
      have : z ≤ 2^24-1 := by omega
      have : (z:ℝ) ≤ ((2^24-1 : ℤ) : ℝ) := by exact_mod_cast this
      push_cast at this; linarith
    have z1 : z ≤ 2^25 := by
      by_contra n
      have : 2^25+1 ≤ z := by omega
      have : ((2^25+1 : ℤ) : ℝ) ≤ z := by exact_mod_cast this
      push_cast at this; linarith
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, z = m := ⟨z.toNat, by omega⟩
    have hl : m < AsIf.Asin.last g := by
      unfold AsIf.Asin.last
      split
      · rename_i h24
        by_contra n
        have : 26350295 ≤ m := by omega
        have : (26350295 : ℝ) ≤ m := by exact_mod_cast this
        rw [h24, Int.cast_natCast] at zl
        rw [h24] at δ
        linarith
      · omega
    obtain ⟨u, mem, ug, i, hi', rfl⟩ := Arc.cover_sound
      (AsIf.Asin.cover_ok g (by omega) (by omega)) (fun u hu =>
        (ends_real taylor_len (List.all_eq_true.mp AsIf.Asin.ends_ok u (List.mem_of_mem_filter hu))).2.1)
      (z := m) (by omega) (by omega) hl
    have mem := List.mem_of_mem_filter mem
    have all {p : Arc.Cell → Bool} (h : AsIf.Asin.cells.all p = true) : p u = true :=
      List.all_eq_true.mp h u mem
    obtain ⟨n0, -, ends⟩ := ends_real taylor_len (all AsIf.Asin.ends_ok)
    subst ug
    have sin_cell : u.cos = false := by simpa using all AsIf.Asin.sines
    -- The midpoint as a real number.
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ((u.m0+2*i : ℕ) : ℝ)/2^u.g := ⟨_, rfl⟩
    have tn : |t - θ| < ε + 1/2^88 := by
      rw [Int.cast_natCast] at zn
      rw [ht, abs_sub_comm, show θ - ((u.m0+2*i : ℕ) : ℝ)/2^u.g =
        (θ*2^u.g - ((u.m0+2*i : ℕ) : ℝ))/2^u.g by field_simp, abs_div, abs_of_pos G0, div_lt_iff₀ G0]
      exact zn
    have small : ε + 1/2^88 ≤ 1/2^20 := by norm_num at *; linarith
    have tl := abs_lt.mp tn
    have fine : ε + 1/2^88 ≤ 1/2^40 := (add_le_add_left ε41 _).trans (by norm_num)
    have t0 : (u.m0 : ℝ)/2^u.g ≤ t := by
      rw [ht]; push_cast; gcongr; linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)]
    have t1 : t + 2/2^u.g ≤ ((u.m0+2*u.n : ℕ) : ℝ)/2^u.g := by
      rw [ht, ← add_div]
      gcongr
      exact_mod_cast (by omega : u.m0+2*i+2 ≤ u.m0+2*u.n)
    have tol := tolerant_real (all AsIf.Asin.tolerant_ok) (by omega) X0.le X1.le t0 t1
      (by rw [← hθ]; exact tn.le.trans fine)
    have tol : ε + 1/2^88 ≤ u.d/2^88 - 1/2^77 := by
      rcases kind with ⟨h, k⟩ | ⟨h, k⟩
      · rw [k]; exact tol.1 h
      · rw [k]; exact tol.2 h
    have near : |Real.sin t - real a| ≤ u.d/2^88 - 1/2^77 := by
      rw [← sin]; exact (Real.abs_sin_sub_sin_le t θ).trans (tn.le.trans tol)
    -- The input lies on the grid of the cell.
    have m0 : 0 ≤ (u.m0 : ℝ)/2^u.g := by positivity
    have low : 2^23/2^u.h ≤ |real a| := by
      have h := taylor_near false (x := (u.m0 : ℝ)/2^u.g) (by rw [abs_of_nonneg m0]; linarith)
      have s := Real.sin_le_sin_of_le_of_le_pi_div_two (x := (u.m0 : ℝ)/2^u.g) (y := t) (by linarith)
        (by linarith) t0
      have s' := Real.sin_nonneg_of_nonneg_of_le_pi (x := (u.m0 : ℝ)/2^u.g) m0 (by linarith)
      have h : |ev (Arc.taylor false) ((u.m0 : ℝ)/2^u.g)/2^160 - Real.sin ((u.m0 : ℝ)/2^u.g)| < _ := h
      have h := abs_lt.mp h
      have nr := abs_le.mp near
      rw [sin_cell] at ends
      simp only [Nat.mul_zero, Nat.add_zero] at ends
      have hp : (0:ℝ) < 2^23/2^u.h := by positivity
      rw [← ra]
      rcases ends with ⟨p, -⟩ | ⟨p, -⟩ <;> linarith
    have g := cell_real taylor_len (all AsIf.Asin.clear_ok) (all AsIf.Asin.hits_ok) (all AsIf.Asin.ends_ok)
      hi' (V := Real.sin t) (by
        rw [← ht, sin_cell]
        exact taylor_near false (by rw [abs_of_nonneg (m0.trans t0)]; linarith)) fa near low
      (by rw [← ra]; exact X1)
    have r := good_real g X0.le X1.le
    rwa [← hθ] at r

/-- **`as_if_asinf_cr` is correctly rounded.** For every finite input from -1 to 1 the result is the
binary32 number nearest to the arcsine, ties to even. A zero gives the same zero. -/
theorem _root_.AsIfReal.asinf_correct {x : W} (fx : finite x) (dom : |real x| ≤ 1) :
    (real x = 0 ∧ as_if_asinf_cr x = x) ∨ Rounds (arcsin (real x)) (as_if_asinf_cr x) := by
  have fin : x.toNat % 2^31 < 0x7f800000 := by unfold finite at fx; rwa [F_sign, F_inf] at fx
  have lx := x.isLt
  have a := abs_code x
  have pi1 := Real.pi_gt_d20
  have pi2 := Real.pi_lt_d20
  by_cases c : x.toNat % 2^31 < 0x39800000
  · -- The result is the input.
    rw [AsIf.Asin.of_tiny c]
    by_cases z : real x = 0
    · exact .inl ⟨z, rfl⟩
    right
    have b := (abs_between (x := x) (Nat.zero_le _) c.le).2
    rw [show value F.n 0x39800000 = 2^137 by decide +kernel] at b
    have b : |real x| ≤ 1/2^12 := b.trans (by push_cast; norm_num)
    have p : 0 < |real x| := abs_pos.mpr z
    refine rounds_close fx ?_
    -- The arcsine of a magnitude.
    have odd : |arcsin (real x) - real x| = arcsin |real x| - |real x| := by
      have u := self_le_arcsin p.le dom
      rcases le_total 0 (real x) with h | h
      · rw [abs_of_nonneg h] at u ⊢; exact abs_of_nonneg (by linarith)
      · rw [abs_of_nonpos h] at u ⊢
        rw [Real.arcsin_neg] at u ⊢
        rw [abs_of_nonpos (by linarith)]; ring
    rw [odd]
    generalize |real x| = X at *
    have q := abs_le.mp (arcsin_poly p.le (b.trans (by norm_num)))
    have r := poly_bound (sq_nonneg X) (by nlinarith : X^2 ≤ 1/4)
    have X2 : X^2 ≤ 1/2^24 := by
      calc X^2 ≤ (1/2^12)^2 := pow_le_pow_left₀ p.le b 2
        _ = _ := by norm_num
    have X3 : X^3 ≤ 1/2^24*X := by
      rw [show X^3 = X^2*X by ring]; exact mul_le_mul_of_nonneg_right X2 p.le
    have X13 : X^13 ≤ 1/2^24*X := by
      rw [show X^13 = X^2*(X^2)^5*X by ring]
      refine mul_le_mul_of_nonneg_right ?_ p.le
      calc X^2*(X^2)^5 ≤ 1/2^24*1 := mul_le_mul X2 (pow_le_one₀ (sq_nonneg X) (X2.trans (by norm_num)))
            (by positivity) (by positivity)
        _ = _ := by ring
    have cp : X^3*polyP (X^2) ≤ 1/2^24*X*(19/100) :=
      mul_le_mul X3 r.2 (by linarith [r.1]) (by positivity)
    norm_num at *; linarith
  right
  by_cases one : 0x3f800000 ≤ x.toNat % 2^31
  · -- The inputs 1 and -1.
    have v : x.toNat % 2^31 = 0x3f800000 := by
      by_contra n
      have := value_strict (show 0x3f800000 < x.toNat % 2^31 by omega)
      rw [show value F.n 0x3f800000 = 2^149 by decide +kernel] at this
      rw [a, div_le_one (by positivity)] at dom
      have : value F.n (x.toNat % 2^31) ≤ 2^149 := by exact_mod_cast dom
      omega
    have near : Nearest (Real.pi/2) 0x3fc90fdb#32 := by
      refine nearest_between (by decide) (by decide) ?_ ?_
      · unfold cut; rw [show mid ((0x3fc90fdb#32 : W).toNat-1) = 26353589*2^126 by decide +kernel]
        push_cast; norm_num at *; linarith
      · unfold cut; rw [show mid (0x3fc90fdb#32 : W).toNat = 26353591*2^126 by decide +kernel]
        push_cast; norm_num at *; linarith
    obtain ⟨-, r1⟩ := real_one
    by_cases s : 2^31 ≤ x.toNat
    · have e : x = 0xbf800000#32 := BitVec.eq_of_toNat_eq (by simp; omega)
      have r2 : real 0xbf800000#32 = -1 :=
        of_val (k := -2^149) (by decide +kernel) (by push_cast; norm_num)
      rw [e, AsIf.Asin.of_one.2, r2, Real.arcsin_neg, Real.arcsin_one]
      exact .inr ⟨by linarith, by decide, by rw [neg_neg]; exact near⟩
    · have e : x = 0x3f800000#32 := BitVec.eq_of_toNat_eq (by simp; omega)
      rw [e, AsIf.Asin.of_one.1, r1, Real.arcsin_one]
      exact .inl ⟨by linarith, near⟩
  · -- The magnitude and the sign.
    have m := mag_eq x
    have r := positive_input (a := x &&& 0x7fffffff#32) (by omega) (by omega)
    rw [real_mag] at r
    have top := r.1
    have x0 : real x ≠ 0 := by
      intro z
      rw [z, abs_zero, Real.arcsin_zero] at r
      have := (abs_between (x := x) (i := 0x39800000) (j := x.toNat % 2^31) (by omega) le_rfl).1
      rw [z, abs_zero, show value F.n 0x39800000 = 2^137 by decide +kernel] at this
      norm_num at this
    rw [AsIf.Asin.magnitude (by omega) (by omega)]
    generalize as_if_asinf_cr (x &&& 0x7fffffff#32) = y at *
    have sg := sign_eq x
    have or : ((x &&& 0x80000000#32) ||| y).toNat = 2^31*(x.toNat/2^31) + y.toNat := by
      rw [BitVec.toNat_or, sg, Nat.mul_comm]
      exact (Nat.two_pow_add_eq_or_of_lt (b := y.toNat) (by omega) (x.toNat/2^31)).symm
    refine rounds_of_abs (x := x) ?_ (by rw [or]; omega) ?_
    · rcases lt_or_gt_of_ne x0 with h | h
      · exact .inr ⟨h, Real.arcsin_lt_zero.mpr h⟩
      · exact .inl ⟨h, Real.arcsin_pos.mpr h⟩
    · rw [show ((x &&& 0x80000000#32) ||| y) &&& 0x7fffffff#32 = y from
        BitVec.eq_of_toNat_eq (by rw [mag_eq, or]; omega)]
      convert r using 1
      rcases le_total 0 (real x) with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (Real.arcsin_nonneg.mpr h)]
      · rw [abs_of_nonpos h, abs_of_nonpos (Real.arcsin_nonpos.mpr h), Real.arcsin_neg]

/-- The remaining inputs: outside [-1, 1], infinities included, the result is the default NaN. A NaN
gives a NaN. -/
theorem _root_.AsIfReal.asinf_special (x : W) :
    (0x3f800000 < x.toNat % 2^31 → x.toNat % 2^31 ≤ 0x7f800000 → as_if_asinf_cr x = 0x7fc00000#32) ∧
    (0x7f800000 < x.toNat % 2^31 → 0x7f800000 < (as_if_asinf_cr x).toNat % 2^31) :=
  ⟨AsIf.Asin.of_outside, fun h => by rw [AsIf.Asin.of_nan h]; exact nan_add h⟩


end AsIfReal.Asin
