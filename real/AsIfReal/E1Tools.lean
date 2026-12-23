import AsIfReal.Log2
import AsIfReal.Logf
import AsIfReal.LambertWOps
import AsIf.MathCore.E1Body
import AsIf.MathCore.SoftplusLog
import AsIfReal.Asin

/-! The reduced argument of `asif_lgamma_log_df_pos` in real numbers. -/

namespace AsIfReal.E1
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIf.LogTools AsIfReal.Softsign AsIfReal.Rsqrt1p Real
open AsIf.Model (Within)
open AsIf.Logcosh (reduced)

set_option maxRecDepth 10000

theorem within_real {a b : ℚ} (h : Within a b) : |(a:ℝ)| ≤ b := by
  rw [abs_le]
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

theorem unit_real : ((AsIf.Model.unit : ℚ) : ℝ) = 2^160 := by
  rw [show AsIf.Model.unit = 2^160 from rfl]; push_cast; rfl

theorem one_neg : finite (fneg 0x3f800000#32) ∧ real (fneg 0x3f800000#32) = -1 :=
  ⟨finite_neg Hypot1.real_one.1, by rw [real_neg, Hypot1.real_one.2]⟩

/-- **The reduced argument** is `m*c - 1`, up to `10.4/2^49`. -/
theorem reduced_real {s l c : W} {M C : ℝ} (o : Ok ⟨s, l⟩) (hs : real s = M) (fc : finite c) (hc : real c = C)
    (M1 : 1 ≤ M) (M2 : M ≤ 2) (C1 : 1/2 ≤ C) (_C2 : C ≤ 1) (near : |M*C - 1| ≤ 77/2^13 - 1/2^19) :
    finite (reduced ⟨s, l⟩ c).hi ∧ finite (reduced ⟨s, l⟩ c).lo ∧ |real (reduced ⟨s, l⟩ c).hi| ≤ 77/2^13 ∧
      |real (reduced ⟨s, l⟩ c).lo| ≤ 1/2^30 ∧ |dv (reduced ⟨s, l⟩ c) - ((M + real l)*C - 1)| ≤ 104/10/2^49 := by
  have sm := o.small
  dsimp only at sm
  have MC := abs_le.mp near
  have P0 : 0 < M*C := by positivity
  have small : |real l| ≤ 1/2^23 := by
    rw [hs, abs_of_nonneg (by linarith : 0 ≤ M)] at sm; norm_num at *; linarith
  obtain ⟨⟨x, pr⟩, e1, e2⟩ := mulf_real o fc (by rw [hs, hc, abs_of_pos P0]; norm_num at *; linarith)
    (by rw [hs, hc, abs_of_pos P0]; norm_num at *; linarith)
  have or := (ok_of_pair pr).1
  unfold reduced
  generalize asif_df_mul_f ⟨s, l⟩ c = r at *
  rw [show dv ⟨s, l⟩ = M + real l by unfold dv; dsimp only; rw [hs], hc] at e2
  dsimp only at e1 e2
  rw [hs, hc, abs_of_pos P0] at e1
  rw [hs, abs_of_pos P0] at e2
  obtain ⟨fo, eo⟩ := one_neg
  have e1' := abs_le.mp e1
  have rh : |real r.hi| ≤ 1011/1000 := by rw [abs_le]; norm_num at *; constructor <;> linarith
  have rl := or.small.trans (mul_le_mul_of_nonneg_left rh (by positivity))
  obtain ⟨o1, d1⟩ := two_real or.hi fo (by rw [eo, abs_neg, abs_one]; norm_num [-abs_nonneg] at *; linarith)
  have sz1 := ok_parts o1
  rw [d1, eo] at sz1
  have near1 : |real r.hi + -1| ≤ 77/2^13 - 1/2^20 := by
    rw [abs_le]; norm_num at *; constructor <;> linarith
  unfold asif_df_add_f
  dsimp only
  generalize asif_df_2sum r.hi (fneg 0x3f800000#32) = t at *
  have t1 := sz1.2.2.trans (mul_le_mul_of_nonneg_left near1 (by positivity))
  have t0 := sz1.1
  obtain ⟨f2, d2⟩ := add_real o1.lo or.lo (by
    have := abs_add_le (real t.lo) (real r.lo); norm_num [-abs_nonneg] at *; linarith)
  generalize fadd t.lo r.lo = w at *
  have wz : |real w| ≤ 103/100/2^24 := by
    have a := abs_near d2
    have b := abs_add_le (real t.lo) (real r.lo)
    norm_num [-abs_nonneg] at *; linarith
  have total : dv r + -1 = real t.hi + (real t.lo + real r.lo) := by
    have : dv t = real t.hi + real t.lo := rfl
    have : dv r = real r.hi + real r.lo := rfl
    linarith
  have fin {R : DF} (h : |dv R - (real t.hi + real w)| ≤ 1/2^23*|real w| + 1/2^45*|real w|) :
      |dv R - ((M + real l)*C - 1)| ≤ 104/10/2^49 := by
    have a := abs_add_le (dv R - (real t.hi + real w)) (real w - (real t.lo + real r.lo))
    have b := abs_add_le (dv R - (real t.hi + real w) + (real w - (real t.lo + real r.lo))) (dv r - (M + real l)*C)
    rw [show dv R - (real t.hi + real w) + (real w - (real t.lo + real r.lo)) + (dv r - (M + real l)*C) =
      dv R - ((M + real l)*C - 1) by linarith] at b
    have : M*C ≤ 1011/1000 := by norm_num at *; linarith
    norm_num [-abs_nonneg] at *; linarith
  have hiB : |real t.hi| ≤ 77/2^13 - 1/2^21 := by
    norm_num [-abs_nonneg] at *; linarith
  rcases le_total |real w| |real t.hi| with order | order
  · obtain ⟨o3, d3⟩ := fast_real o1.hi f2 (by
      have := abs_add_le (real t.hi) (real w); norm_num [-abs_nonneg] at *; linarith) order
    have p := ok_parts o3
    have sm3 := o3.small
    have sum := abs_add_le (real t.hi) (real w)
    refine ⟨o3.hi, o3.lo, ?_, ?_, fin ?_⟩
    · rw [d3] at p; norm_num [-abs_nonneg] at *; linarith
    · rw [d3] at p; norm_num [-abs_nonneg] at *; linarith
    · rw [d3, _root_.sub_self, abs_zero]; positivity
  · obtain ⟨g1, g2, g3, g4, g5⟩ := fast_crude o1.hi f2 (by norm_num [-abs_nonneg] at *; linarith)
    have sum := abs_add_le (real t.hi) (real w)
    refine ⟨g1, g2, ?_, ?_, fin (g3.trans ?_)⟩
    · norm_num [-abs_nonneg] at *; linarith
    · norm_num [-abs_nonneg] at *; linarith
    · gcongr

/-- A real pair in the units of the analysis. -/
theorem inside_small {z : DF} (f1 : finite z.hi) (f2 : finite z.lo) (h1 : |real z.hi| ≤ 77/2^13)
    (h2 : |real z.lo| ≤ 1/2^30) : LogTools.Inside [z.hi, z.lo] Logf.small := by
  have go {w : W} {r : ℕ} (h : |real w| ≤ r/2^160) : Within (Real32.rv w*AsIf.Model.unit - ((0:ℤ) : ℚ)) (r : ℚ) := by
    rw [Softsign.real_rv, le_div_iff₀ (by positivity)] at h
    have h' : |Real32.rv w| * 2^160 ≤ (r:ℚ) := by exact_mod_cast h
    rw [Int.cast_zero, _root_.sub_zero, show AsIf.Model.unit = 2^160 from rfl]
    rw [← abs_of_pos (show (0:ℚ) < 2^160 by positivity), ← abs_mul] at h'
    exact abs_le.mp h'
  refine ⟨⟨f1, go (h1.trans ?_)⟩, ⟨f2, go (h2.trans ?_)⟩, trivial⟩ <;> push_cast <;> norm_num

end AsIfReal.E1
