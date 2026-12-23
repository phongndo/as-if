import AsIfReal.Logcosh
import AsIf.MathCore.LogerfcLog

/-! `asif_lgamma_log1p_df` for arguments below 1/64 of both signs, relative to the result. The proofs are those of `Logerfc.lean`,
which needs all sweeps of `logerfcf`. -/

namespace AsIfReal.Lgamma
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real Softsign
open AsIf.Logerfc (slope_sharp)
open Softplus (Rel)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

variable {t : DF} {T δ : ℝ}

/-- The series of the logarithm for a small negative argument. -/
theorem slopes_minus {E : ℝ} (E0 : 0 ≤ E) (E1 : E ≤ 1/63) :
    |E*poly AsIf.Logcosh.slopes E - -log (1 - E)| ≤ 0.2/2^48*E := by
  have a : |E| ≤ 1/63 := by rw [abs_of_nonneg E0]; exact E1
  have s := abs_log_sub_add_sum_range_le (show |E| < 1 by linarith) 9
  have r : |E|^(9+1)/(1 - |E|) ≤ 0.03/2^48*E := by
    rw [abs_of_nonneg E0, div_le_iff₀ (by linarith)]
    calc E^(9+1) = E^9*E := by ring
      _ ≤ (1/63)^9*E := by gcongr
      _ ≤ 0.03/2^48*0.98*E := by gcongr; norm_num
      _ ≤ 0.03/2^48*E*(1 - E) := by
        have : 0.03/2^48*E*0.98 ≤ 0.03/2^48*E*(1 - E) := by gcongr; linarith
        linarith
  have s := abs_le.mp (s.trans r)
  have p (n : ℕ) : 0 ≤ E*E^n ∧ E*E^n ≤ E := ⟨by positivity, mul_le_of_le_one_right E0 (pow_le_one₀ E0 (by linarith))⟩
  have p2 := p 2
  have p4 := p 4
  have p5 := p 5
  have p6 := p 6
  have p8 : 0 ≤ E*E^8 ∧ E*E^8 ≤ 1.2/2^48*E := ⟨(p 8).1, by
    calc E*E^8 = E^8*E := by ring
      _ ≤ (1/63)^8*E := by gcongr
      _ ≤ _ := by gcongr; norm_num⟩
  have e : E*poly AsIf.Logcosh.slopes E - -log (1 - E) =
      (∑ i ∈ Finset.range 9, E^(i+1)/(i+1) + log (1 - E)) - 1/9*(E*E^8) + ((422550200076076467165567735125/2^100 - 1/3)*(E*E^2) +
      (253530120045645880299340641075/2^100 - 1/5)*(E*E^4) + (211275100038038233582783867563/2^100 - 1/6)*(E*E^5) +
      (181092942889747057356671886482/2^100 - 1/7)*(E*E^6)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, AsIf.Logcosh.slopes, poly]
    push_cast; ring
  rw [e, abs_le]
  norm_num at s ⊢
  constructor <;> linarith [s.1, s.2, p2.1, p2.2, p4.1, p4.2, p5.1, p5.2, p6.1, p6.2, p8.1, p8.2]

/-- Both signs. -/
theorem slopes_both (h : |T| ≤ 1/63) : |T*poly AsIf.Logcosh.slopes (-T) - log (1 + T)| ≤ 0.2/2^48*|T| := by
  rcases le_total 0 T with s | s
  · rw [abs_of_nonneg s] at h ⊢; exact Logcosh.slopes_near s h
  · rw [abs_of_nonpos s] at h ⊢
    have k := slopes_minus (E := -T) (by linarith) (h.trans (by norm_num))
    rw [show T*poly AsIf.Logcosh.slopes (-T) - log (1 + T) =
      -(-T*poly AsIf.Logcosh.slopes (-T) - -log (1 - -T)) by rw [sub_neg_eq_add 1 T]; ring, abs_neg]
    exact k

/-- The size of the logarithm next to 1. -/
theorem log_size (h : |T| ≤ 1/60) : |T| ≤ 1.017*|log (1 + T)| ∧ |log (1 + T)| ≤ 1.017*|T| := by
  have a := abs_le.mp h
  have P : 0 < 1 + T := by linarith [a.1]
  have u := log_le_sub_one_of_pos P
  have l := one_sub_inv_le_log_of_pos P
  have e : 1 - (1 + T)⁻¹ = T/(1 + T) := by field_simp; ring
  rw [e] at l
  rcases le_total 0 T with s | s
  · have b : T/1.017 ≤ T/(1 + T) := by gcongr; norm_num at a ⊢; linarith [a.2]
    have L0 : 0 ≤ log (1 + T) := le_trans (by positivity) l
    rw [abs_of_nonneg s, abs_of_nonneg L0]
    rw [div_le_iff₀ (by norm_num)] at b
    have b2 := mul_le_mul_of_nonneg_right l (show (0:ℝ) ≤ 1.017 by norm_num)
    constructor <;> linarith
  · have L0 : log (1 + T) ≤ 0 := by linarith
    rw [abs_of_nonpos s, abs_of_nonpos L0]
    have b : -T/(1 + T) ≤ -T*1.017 := by
      rw [div_le_iff₀ P]
      have : 1 ≤ 1.017*(1 + T) := by norm_num at a ⊢; linarith [a.1]
      calc -T = -T*1 := by ring
        _ ≤ -T*(1.017*(1 + T)) := mul_le_mul_of_nonneg_left this (by linarith)
        _ = _ := by ring
    rw [neg_div] at b
    constructor <;> linarith

/-- The error of the series, in units of `2^-48`. -/
noncomputable def slopeGap : ℝ := 700/64

/-- **Small arguments**: the series, with a relative error. -/
theorem log1p_small (R : Rel t T δ) (T0 : 1/2^55 ≤ |T|) (δ0 : 0 ≤ δ) (δ1 : δ ≤ 600) (c : |real t.hi| < 1/2^6) :
    Rel (asif_lgamma_log1p_df t) (log (1 + T)) (1.03*δ + slopeGap + 6.4) := by
  have Tp : 0 < |T| := lt_of_lt_of_le (by positivity) T0
  obtain ⟨H1, H2⟩ := R.hi (δ1.trans (by norm_num))
  have err := R.err
  rw [AsIf.Logcosh.log_part]
  unfold AsIf.Logcosh.logPart
  rw [Logcosh.mag_test R.ok.hi, decide_eq_true c, cond_t]
  have T2 : |T| ≤ 1/63 := by norm_num [-abs_nonneg] at H1 c ⊢; linarith
  have lb := R.ok.small
  have within {w : W} {q : ℚ} (h : |real w| ≤ q) : Model.Within (Real32.rv w) q := by
    rw [Softsign.real_rv] at h; exact abs_le.mp (by exact_mod_cast h)
  obtain ⟨pr, sl⟩ := slope_sharp R.ok.hi R.ok.lo (within (by push_cast; norm_num [-abs_nonneg] at c ⊢; linarith))
    (within (by push_cast; norm_num [-abs_nonneg] at c lb ⊢; linarith))
  have sl := Softplus.within_real sl
  push_cast at sl
  rw [poly_cast] at sl
  push_cast at sl
  simp only [← Softsign.real_rv] at sl
  change |dv (AsIf.Logcosh.slope t) - poly AsIf.Logcosh.slopes (-dv t)| ≤ _ at sl
  have err2 : |dv t - T| ≤ δ/2^48*(1/63) := err.trans (by gcongr)
  have tiny : δ/2^48*(1/63) ≤ 1/2^40 := by
    calc δ/2^48*(1/63) ≤ 600/2^48*(1/63) := by gcongr
      _ ≤ _ := by norm_num
  have err2' := abs_le.mp (err2.trans tiny)
  have T2' := abs_le.mp T2
  have ps := (Logcosh.poly_slope (l := AsIf.Logcosh.slopes) (by decide +kernel) (u := -dv t) (v := -T)
    (by rw [abs_le]; norm_num at err2' T2' ⊢; constructor <;> linarith [err2'.1, err2'.2, T2'.1, T2'.2])
    (by rw [abs_neg]; exact T2.trans (by norm_num))).2
  rw [show -dv t - -T = -(dv t - T) by ring, abs_neg] at ps
  have sn := slopes_both (T := T) T2
  obtain ⟨s1, s2⟩ := log_size (T := T) (T2.trans (by norm_num))
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = dv (AsIf.Logcosh.slope t) := ⟨_, rfl⟩
  rw [← hQ] at sl
  generalize log (1 + T) = L at *
  have near : |Q*T - L| ≤ (slopeGap + 0.02*δ + 0.2)/2^48*|T| := by
    have q : |Q - poly AsIf.Logcosh.slopes (-T)| ≤ (slopeGap + 0.02*δ)/2^48 := by
      have a := abs_add_le (Q - poly AsIf.Logcosh.slopes (-dv t))
        (poly AsIf.Logcosh.slopes (-dv t) - poly AsIf.Logcosh.slopes (-T))
      rw [sub_add_sub_cancel] at a
      have b : 1.2*(δ/2^48*(1/63)) ≤ 0.02*δ/2^48 := by
        rw [show 1.2*(δ/2^48*(1/63)) = 1.2/63*δ/2^48 by ring]; gcongr; norm_num
      unfold slopeGap
      norm_num [-abs_nonneg] at a sl ps err2 b ⊢; linarith
    have a := abs_add_le (T*(Q - poly AsIf.Logcosh.slopes (-T))) (T*poly AsIf.Logcosh.slopes (-T) - L)
    rw [show T*(Q - poly AsIf.Logcosh.slopes (-T)) + (T*poly AsIf.Logcosh.slopes (-T) - L) = Q*T - L by ring,
      abs_mul] at a
    have b := mul_le_mul_of_nonneg_left q Tp.le
    calc _ ≤ |T| * ((slopeGap + 0.02*δ)/2^48) + 0.2/2^48*|T| := by linarith
      _ = _ := by ring
  have G1 : slopeGap ≤ 10.94 := by unfold slopeGap; norm_num
  have G0 : 0 ≤ slopeGap := by unfold slopeGap; norm_num
  have small : (slopeGap + 0.02*δ + 0.2)/2^48 ≤ 1/2^42 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num; linarith
  have L0 : 0 < |L| := by linarith
  -- The sizes of the product.
  have nearL : |Q*T - L| ≤ 1.017*((slopeGap + 0.02*δ + 0.2)/2^48)*|L| := by
    refine near.trans ?_
    calc _ ≤ (slopeGap + 0.02*δ + 0.2)/2^48*(1.017*|L|) := by gcongr
      _ = _ := by ring
  have rough : |Q*T - L| ≤ 1/2^41*|L| := nearL.trans (by gcongr; norm_num at small ⊢; linarith)
  have g1 := abs_sub_abs_le_abs_sub L (Q*T)
  have g2 := abs_sub_abs_le_abs_sub (Q*T) L
  rw [abs_sub_comm L] at g1
  have R1 : Rel (AsIf.Logcosh.slope t) Q 0 :=
    ⟨⟨pr.hi, pr.lo, (Expm1.pair_ratio pr).trans (le_of_eq (by ring))⟩, by rw [← hQ]; simp⟩
  have m := R1.mul (τ := 0 + δ + 6.002) R (by norm_num) (δ1.trans (by norm_num)) (by rw [zero_mul]; positivity)
    (by norm_num [-abs_nonneg, -abs_mul] at *; linarith) (by norm_num [-abs_nonneg, -abs_mul] at *; linarith) le_rfl
  refine ⟨m.ok, ?_⟩
  have e := m.err
  have a := abs_add_le (dv (asif_df_mul (AsIf.Logcosh.slope t) t) - Q*T) (Q*T - L)
  rw [sub_add_sub_cancel] at a
  have q2 : |Q*T| ≤ (1 + 1/2^41)*|L| := by linarith
  calc _ ≤ (0 + δ + 6.002)/2^48*((1 + 1/2^41)*|L|) + 1.017*((slopeGap + 0.02*δ + 0.2)/2^48)*|L| := by
        refine a.trans (add_le_add (e.trans ?_) nearL); gcongr
    _ = ((0 + δ + 6.002)*(1 + 1/2^41) + 1.017*(slopeGap + 0.02*δ + 0.2))/2^48*|L| := by ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by positivity)) L0.le
        norm_num at G1 ⊢; linarith

end AsIfReal.Lgamma
