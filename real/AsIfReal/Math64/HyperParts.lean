import AsIf.Math64.Source.Cosh
import AsIf.Math64.Source.Sinh
import AsIf.Math64.Source.Tanh
import AsIfReal.Math64.HyperNear

/-!
**`sinh`, `cosh` and `tanh` from `e^x - 1` and `e^x`.** The pairs of the fast paths and their
relative errors (`sinh_pair`, `cosh_pair`, `tanh_pair`), the start of the series, and the largest
arguments with a finite result.

An error of `e^x - 1` does not grow in `(m + m/(1+m))/2` and in `m/(2+m)`, but this holds only for
one and the same `m`. So the steps are followed for the `m` that the program has, and then this `m`
is compared with `e^x - 1`.
-/

namespace AsIfReal.Math64.HyperParts
open AsIf AsIf.Grid AsIf.Math64 AsIf.Float64 Real HyperNear

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

variable {p : Sdd} {a : W64} {κ ε X : ℝ}

theorem mid {v : ℝ} (h1 : 1/2^100 ≤ v) (h2 : v ≤ 2^200) : Mid v := by
  have p : 0 < v := lt_of_lt_of_le (by positivity) h1
  unfold Mid
  rw [abs_of_pos p]
  exact ⟨(one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num)
    (by norm_num))).trans h1, h2.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))⟩

theorem wide {v : ℝ} (h1 : 0 ≤ v) (h2 : v ≤ 2^200) : |v| ≤ 2^900 := by
  rw [abs_of_nonneg h1]; exact h2.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))

/-- Half of a pair. -/
theorem half (h : Approx κ ε p X) (κ1 : κ ≤ 1/2^20) (ε1 : ε ≤ 1/2^20) (lo : 1/2^100 ≤ X)
    (hi : X ≤ 2^200) : Approx (κ + 1/2^100) (ε + 1/2^100)
      ⟨dmul p.hi 0x3fe0000000000000#64, dmul p.lo 0x3fe0000000000000#64⟩ (X/2) := by
  have X0 : 0 < X := lt_of_lt_of_le (by positivity) lo
  obtain ⟨fc, ec⟩ := real64_power (w := 0x3fe0000000000000#64) (b := 1022) (by decide)
    (by norm_num) (by norm_num)
  have ec : real64 0x3fe0000000000000#64 = 2^(-1:ℤ) := by rw [ec]; norm_num
  obtain ⟨h1, h2⟩ := h.hi κ1 ε1
  rw [abs_of_pos X0] at h1 h2
  have low := h.low.2
  have near := h.near
  rw [abs_of_pos X0] at near
  have two : (2:ℝ)^(-1:ℤ) = 1/2 := by norm_num
  have big : (2:ℝ)^201 ≤ 2^1023 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have H1 : |real64 p.hi| ≤ 2^201 := by norm_num at h2 hi ⊢; linarith
  have L0 : κ * |real64 p.hi| ≤ 1/2^20 * |real64 p.hi| := by gcongr
  have L1 : |real64 p.lo| ≤ 2^201 := by linarith [abs_nonneg (real64 p.hi)]
  obtain ⟨f1, e1⟩ := dmul_pow h.low.1.1 fc ec (by
      rw [abs_mul, two, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
      linarith [abs_nonneg (real64 p.hi)]) (.inl (by
      rw [abs_mul, two, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
      calc (2:ℝ)^(-1022:ℤ) ≤ 2^(-110:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        _ ≤ (1-1/2^18)*(1/2^100)*(1/2) := by norm_num
        _ ≤ _ := by gcongr; exact (mul_le_mul_of_nonneg_left lo (by norm_num)).trans h1))
  obtain ⟨f2, e2⟩ := dmul_pow_error h.low.1.2 fc ec (by
      rw [abs_mul, two, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
      linarith [abs_nonneg (real64 p.lo)])
  rw [two] at e1 e2
  have t := tiny_le (k := 310) (by norm_num)
  generalize dmul p.hi 0x3fe0000000000000#64 = u at *
  generalize dmul p.lo 0x3fe0000000000000#64 = v at *
  have T : tiny ≤ 1/2^100 * (X/2) * (1/2^100) := by
    refine t.trans ?_
    norm_num at lo ⊢; linarith
  refine ⟨⟨⟨f1, f2⟩, ?_⟩, ?_⟩
  · rw [e1, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    have : |real64 v| ≤ |real64 p.lo * (1/2)| + tiny := by
      calc |real64 v| = |real64 p.lo * (1/2) + (real64 v - real64 p.lo * (1/2))| := by
            congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add le_rfl e2)
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at this
    norm_num at this T h1 ⊢
    linarith
  · unfold realDD at near ⊢
    dsimp only
    rw [e1, abs_of_pos (by linarith : 0 < X/2),
      show real64 p.hi * (1/2) + real64 v - X/2 = (real64 p.hi + real64 p.lo - X)*(1/2) +
        (real64 v - real64 p.lo*(1/2)) by ring]
    refine (abs_add_le _ _).trans ((add_le_add ?_ e2).trans
      (?_ : ε*X*(1/2) + tiny ≤ _))
    · rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]; gcongr
    · norm_num at T ⊢; linarith

theorem one : Approx 0 0 ⟨0x3ff0000000000000#64, 0#64⟩ 1 := by
  obtain ⟨f, e⟩ := real64_power (w := 0x3ff0000000000000#64) (b := 1023) (by decide)
    (by norm_num) (by norm_num)
  have := Approx.word f
  rwa [e, show (2:ℝ)^(((1023:ℕ):ℤ) - 1023) = 1 by norm_num] at this

theorem two : Approx 0 0 ⟨0x4000000000000000#64, 0#64⟩ 2 := by
  obtain ⟨f, e⟩ := real64_power (w := 0x4000000000000000#64) (b := 1024) (by decide)
    (by norm_num) (by norm_num)
  have := Approx.word f
  rwa [e, show (2:ℝ)^(((1024:ℕ):ℤ) - 1023) = 2 by norm_num] at this

/-- A pair for `M` itself, and the sizes of `e^v - 1`. -/
theorem start {v : ℝ} {m : Sdd} (h : Approx (1/2^53) (17/20/2^65) m (exp v - 1))
    (lo : 1/2^27 ≤ v) (hi : v ≤ 64) : Approx (1/2^53) 0 m (realDD m) ∧
      |realDD m - (exp v - 1)| ≤ 17/20/2^65 * (exp v - 1) ∧ 1/2^27 ≤ exp v - 1 ∧
      1/2^28 ≤ realDD m ∧ realDD m ≤ 2^129 ∧ exp v - 1 ≤ 2^128 := by
  have a := add_one_le_exp v
  have b := exp_rough (v := v) 64 (by push_cast; exact hi)
  have n := h.near
  rw [abs_of_nonneg (show 0 ≤ exp v - 1 by linarith [show (0:ℝ) ≤ 1/2^27 by positivity])] at n
  have n' := abs_le.mp n
  refine ⟨Approx.of_low h.low, n, by linarith, ?_, ?_, ?_⟩ <;> norm_num at n' b lo ⊢ <;>
    linarith [n'.1, n'.2]

/-- **The pair of `sinh`.** -/
theorem sinh_pair (fa : finite a) (lo : 1/2^27 ≤ real64 a) (hi : real64 a ≤ 64) :
    Approx (6/2^53) (9/10/2^65) (asif_m64_sinh_dd a) (sinh (real64 a)) := by
  have a0 : 0 < real64 a := lt_of_lt_of_le (by positivity) lo
  have core := expm1_core_fine fa (by
    rw [abs_of_pos a0]; exact le_trans (by norm_num) lo) (by rwa [abs_of_pos a0])
  unfold asif_m64_sinh_dd
  dsimp only
  generalize asif_m64_expm1_core a = m at *
  obtain ⟨m0, near, l1, l2, l3, l4⟩ := start core lo hi
  obtain ⟨M, hM⟩ : ∃ M, M = realDD m := ⟨_, rfl⟩
  rw [← hM] at m0 near l2 l3
  have M0 : 0 < M := lt_of_lt_of_le (by positivity) l2
  have w : (2:ℝ)^129*2 + 1 ≤ 2^200 := by norm_num
  have n := Approx.add (C := 1) (μ := 2.1/2^53) (E := 4/2^106)
    (one.mono (μ := 1/2^53) (by norm_num) le_rfl) m0 (wide (by norm_num) (by norm_num))
    (wide M0.le (by linarith)) (by norm_num) (by norm_num) le_rfl (by norm_num) le_rfl (by norm_num)
    (by rw [abs_of_pos M0, abs_of_pos one_pos, abs_of_pos (by linarith), one_mul])
    (by norm_num) (by norm_num)
  generalize asif_m64_dd_add _ m = n' at *
  have q := Approx.div (μ := 4.2/2^53) (E := 24/2^106) m0 n (mid (by
      refine le_trans ?_ l2; norm_num) (by linarith)) (mid (by
      norm_num at l2 ⊢; linarith) (by linarith)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  generalize asif_m64_dd_div m n' = q' at *
  have Q0 : 0 < M/(1+M) := by positivity
  have Q1 : M/(1+M) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have p := Approx.add (C := 1) (μ := 5.3/2^53) (E := 36/2^106)
    (m0.mono (μ := 4.2/2^53) (E := 24/2^106) (by norm_num) (by norm_num)) q
    (wide M0.le (by linarith)) (wide Q0.le (Q1.trans (by norm_num)))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)
    (by rw [abs_of_pos M0, abs_of_pos Q0, abs_of_pos (by linarith), one_mul])
    (by norm_num) (by norm_num)
  generalize asif_m64_dd_add m q' = p' at *
  -- From `M` to `e^a - 1`.
  have E0 := exp_pos (real64 a)
  have value : sinh (real64 a) = ((exp (real64 a) - 1) + (exp (real64 a) - 1)/
      (1 + (exp (real64 a) - 1)))/2 := by
    rw [sinh_eq, exp_neg]; field_simp; ring
  rw [value]
  generalize exp (real64 a) - 1 = N at *
  have N0 : 0 < N := lt_of_lt_of_le (by positivity) l1
  have step : |M + M/(1+M) - (N + N/(1+N))| ≤ 17/20/2^65 * |N + N/(1+N)| := by
    have e : M + M/(1+M) - (N + N/(1+N)) = (M - N)*(1 + 1/((1+N)*(1+M))) := by
      field_simp; ring
    have s : N + N/(1+N) = N*(1 + 1/(1+N)) := by field_simp
    have g : 1/((1+N)*(1+M)) ≤ 1/(1+N) := by
      apply one_div_le_one_div_of_le (by linarith)
      exact le_mul_of_one_le_right (by linarith) (by linarith)
    have z : 0 < 1/((1+N)*(1+M)) := by positivity
    have p1 : 0 < 1 + 1/((1+N)*(1+M)) := by linarith
    have p2 : 0 < 1 + 1/(1+N) := by linarith
    rw [e, s, abs_mul, abs_mul, abs_of_pos N0, abs_of_pos p1, abs_of_pos p2, ← mul_assoc]
    exact mul_le_mul near (by linarith) p1.le (by positivity)
  have R0 : 0 < N/(1+N) := by positivity
  have R1 : N/(1+N) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have t := p.trans step (by norm_num) (E := 88/100/2^65) (by norm_num)
  exact (half t (by norm_num) (by norm_num) (by norm_num at l1 ⊢; linarith) (by linarith)).mono
    (by norm_num) (by norm_num)

/-- **The pair of `cosh`.** -/
theorem cosh_pair (fa : finite a) (lo : 0 ≤ real64 a) (hi : real64 a ≤ 64) :
    Approx (6/2^53) (9/10/2^69) (asif_m64_cosh_dd a) (cosh (real64 a)) := by
  have core := exp_dd_fine fa (by rwa [abs_of_nonneg lo])
  unfold asif_m64_cosh_dd
  dsimp only
  generalize asif_m64_exp_dd a = m at *
  have m0 : Approx (1/2^53) 0 m (realDD m) := Approx.of_low core.low
  have near := core.near
  obtain ⟨M, hM⟩ : ∃ M, M = realDD m := ⟨_, rfl⟩
  rw [← hM] at m0 near
  have l1 : 1 ≤ exp (real64 a) := one_le_exp lo
  have l2 := exp_rough (v := real64 a) 64 (by push_cast; exact hi)
  rw [show cosh (real64 a) = (exp (real64 a) + 1/exp (real64 a))/2 by
    rw [cosh_eq, exp_neg, one_div]]
  generalize exp (real64 a) = N at *
  have N0 : 0 < N := by linarith
  rw [abs_of_pos N0] at near
  have near' := abs_le.mp near
  have M1 : 0.999 ≤ M := by norm_num at near' ⊢; linarith [near'.1]
  have M2 : M ≤ 2^129 := by norm_num at near' l2 ⊢; linarith [near'.2]
  have M0 : 0 < M := by linarith
  have w : (2:ℝ)^129*2 + 1 ≤ 2^200 := by norm_num
  have q := Approx.div (μ := 2.1/2^53) (E := 8/2^106) one m0
    (mid (by norm_num) (by norm_num)) (mid (by norm_num at M1 ⊢; linarith) (by linarith))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  generalize asif_m64_dd_div _ m = q' at *
  have Q0 : 0 < 1/M := by positivity
  have Q1 : 1/M ≤ 1.01 := by rw [div_le_iff₀ M0]; norm_num at M1 ⊢; linarith
  have p := Approx.add (C := 1) (μ := 3.2/2^53) (E := 15/2^106)
    (m0.mono (μ := 2.1/2^53) (E := 8/2^106) (by norm_num) (by norm_num)) q
    (wide M0.le (by linarith)) (wide Q0.le (Q1.trans (by norm_num)))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)
    (by rw [abs_of_pos M0, abs_of_pos Q0, abs_of_pos (by linarith), one_mul])
    (by norm_num) (by norm_num)
  generalize asif_m64_dd_add m q' = p' at *
  have R0 : 0 < 1/N := by positivity
  have R1 : 1/N ≤ 1 := by rw [div_le_one N0]; exact l1
  have step : |M + 1/M - (N + 1/N)| ≤ 6/10/2^69 * |N + 1/N| := by
    have e : M + 1/M - (N + 1/N) = (M - N)*(1 - 1/N*(1/M)) := by field_simp; ring
    have g : 1/N*(1/M) ≤ 1*1.01 := by gcongr
    have z : 0 < 1/N*(1/M) := by positivity
    rw [e, abs_mul, abs_of_pos (show 0 < N + 1/N by linarith)]
    calc |M - N| * |1 - 1/N*(1/M)| ≤ 6/10/2^69*N * 1 := by
          gcongr
          generalize 1/N*(1/M) = c at *
          rw [abs_le]; constructor <;> norm_num at g ⊢ <;> linarith
      _ ≤ _ := by rw [mul_one]; gcongr; linarith
  have t := p.trans step (by norm_num) (E := 7/10/2^69) (by norm_num)
  exact (half t (by norm_num) (by norm_num)
    (by linarith [show (1:ℝ)/2^100 ≤ 1 by norm_num]) (by linarith)).mono (by norm_num) (by norm_num)

/-- Twice a number is exact. -/
theorem double (fa : finite a) (h : |real64 a| ≤ 64) :
    finite (dadd a a) ∧ real64 (dadd a a) = 2 * real64 a := by
  obtain ⟨m, k, ea, hm, hk, -, -⟩ := mantissa fa
  have e : real64 a + real64 a = m * 2^(k+1) := by
    rw [ea, zpow_add₀ (by norm_num), zpow_one]; ring
  obtain ⟨f, r⟩ := (dadd_rounded fa fa).exact_of e hm.le (by omega) (by
    refine le_trans ?_ (show (2:ℝ)^7 ≤ 2^1023 from pow_le_pow_right₀ (by norm_num) (by norm_num))
    rw [← two_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]; norm_num; linarith)
  exact ⟨f, by rw [r]; ring⟩

/-- **The pair of `tanh`.** -/
theorem tanh_pair (fa : finite a) (lo : 1/2^27 ≤ real64 a) (hi : real64 a ≤ 32) :
    Approx (5/2^53) (9/10/2^65) (asif_m64_tanh_dd a) (tanh (real64 a)) := by
  have a0 : 0 < real64 a := lt_of_lt_of_le (by positivity) lo
  obtain ⟨fd, ed⟩ := double fa (by rw [abs_of_pos a0]; linarith)
  have core := expm1_core_fine fd (by
    rw [ed, abs_of_pos (by linarith)]; norm_num at lo ⊢; linarith) (by
    rw [ed, abs_of_pos (by linarith)]; linarith)
  rw [ed] at core
  unfold asif_m64_tanh_dd
  dsimp only
  generalize asif_m64_expm1_core (dadd a a) = m at *
  obtain ⟨m0, near, l1, l2, l3, l4⟩ := start core (by linarith) (by linarith)
  obtain ⟨M, hM⟩ : ∃ M, M = realDD m := ⟨_, rfl⟩
  rw [← hM] at m0 near l2 l3
  have M0 : 0 < M := lt_of_lt_of_le (by positivity) l2
  have w : (2:ℝ)^129*2 + 2 ≤ 2^200 := by norm_num
  have n := Approx.add (C := 1) (μ := 2.1/2^53) (E := 4/2^106)
    (two.mono (μ := 1/2^53) (by norm_num) le_rfl) m0 (wide (by norm_num) (by norm_num))
    (wide M0.le (by linarith)) (by norm_num) (by norm_num) le_rfl (by norm_num) le_rfl (by norm_num)
    (by rw [abs_of_pos M0, abs_of_pos two_pos, abs_of_pos (by linarith), one_mul])
    (by norm_num) (by norm_num)
  generalize asif_m64_dd_add _ m = n' at *
  have q := Approx.div (μ := 4.2/2^53) (E := 24/2^106) m0 n (mid (by
      refine le_trans ?_ l2; norm_num) (by linarith)) (mid (by
      norm_num at l2 ⊢; linarith) (by linarith)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  generalize asif_m64_dd_div m n' = q' at *
  have E0 := exp_pos (real64 a)
  have value : tanh (real64 a) = (exp (2*real64 a) - 1)/(2 + (exp (2*real64 a) - 1)) := by
    rw [tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq, exp_neg,
      show exp (2*real64 a) = exp (real64 a) * exp (real64 a) by rw [← exp_add]; ring_nf]
    generalize exp (real64 a) = E at *
    have i : E*E⁻¹ = 1 := mul_inv_cancel₀ E0.ne'
    have i0 : 0 < E⁻¹ := by positivity
    rw [div_div_div_cancel_right₀ (by norm_num), div_eq_div_iff (by positivity)
      (by nlinarith [mul_pos E0 E0])]
    linear_combination (-2*E)*i
  rw [value]
  generalize exp (2*real64 a) - 1 = N at *
  have N0 : 0 < N := lt_of_lt_of_le (by positivity) l1
  have step : |M/(2+M) - N/(2+N)| ≤ 17/20/2^65 * |N/(2+N)| := by
    have e : M/(2+M) - N/(2+N) = (M - N)/(2+N)*(2/(2+M)) := by field_simp; ring
    have g : 2/(2+M) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have z : 0 < 2/(2+M) := by positivity
    have d : 0 < 2+N := by linarith
    rw [e, abs_mul, abs_of_pos z, abs_div (M - N), abs_of_pos d,
      abs_of_pos (show 0 < N/(2+N) by positivity)]
    calc |M - N|/(2+N)*(2/(2+M)) ≤ 17/20/2^65*N/(2+N)*1 := by gcongr
      _ = _ := by ring
  exact (q.trans step (by norm_num) (E := 88/100/2^65) (by norm_num)).mono
    (by norm_num) (by norm_num)

/-! The start of the series -/

/-- `e^t` up to the term `t^4`. -/
theorem exp_series {t : ℝ} (h : |t| ≤ 1) :
    |exp t - (1 + t + t^2/2 + t^3/6 + t^4/24)| ≤ |t|^5/100 := by
  have b := exp_bound (x := t) h (show 0 < 5 by norm_num)
  have e : ∑ m ∈ Finset.range 5, t^m/(m.factorial : ℝ) = 1 + t + t^2/2 + t^3/6 + t^4/24 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [e] at b
  refine b.trans (le_of_eq ?_)
  norm_num [Nat.factorial]
  ring

/-- `sinh` and `cosh` for a small `t`. -/
theorem series {t : ℝ} (h0 : 0 ≤ t) (h : t ≤ 1) :
    |sinh t - (t + t^3/6)| ≤ t^5/100 ∧ |cosh t - (1 + t^2/2 + t^4/24)| ≤ t^5/100 := by
  have a := abs_le.mp (exp_series (t := t) (by rwa [abs_of_nonneg h0]))
  have b := abs_le.mp (exp_series (t := -t) (by rwa [abs_neg, abs_of_nonneg h0]))
  rw [abs_of_nonneg h0] at a
  rw [abs_neg, abs_of_nonneg h0] at b
  rw [sinh_eq, cosh_eq, abs_le, abs_le]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> ring_nf at a b ⊢ <;> linarith [a.1, a.2, b.1, b.2]

/-- The powers of a small number. -/
theorem powers {t : ℝ} (h0 : 0 ≤ t) (h : t ≤ 1/2^26) : t^2 ≤ 1/2^52 ∧ t^3 ≤ 1/2^52*t ∧
    0 ≤ t^3 ∧ t^4 ≤ 1/2^52*t^2 ∧ 0 ≤ t^4 ∧ t^5 ≤ 1/2^100*t ∧ 0 ≤ t^5 := by
  have a : t^2 ≤ 1/2^52 := by
    calc t^2 ≤ (1/2^26)^2 := by gcongr
      _ = _ := by norm_num
  refine ⟨a, ?_, by positivity, ?_, by positivity, ?_, by positivity⟩
  · calc t^3 = t^2*t := by ring
      _ ≤ _ := by gcongr
  · calc t^4 = t^2*t^2 := by ring
      _ ≤ _ := by gcongr
  · calc t^5 = t^2*t^2*t := by ring
      _ ≤ 1/2^52*(1/2^52)*t := by gcongr
      _ ≤ _ := by gcongr; norm_num

theorem sinh_small {t : ℝ} (h0 : 0 ≤ t) (h : t ≤ 1/2^26) :
    (1 - 0.9/2^54)*t ≤ sinh t ∧ sinh t ≤ (1 + 0.9/2^54)*t := by
  have a := abs_le.mp (series h0 (h.trans (by norm_num))).1
  obtain ⟨-, b, c, -, -, d, e⟩ := powers h0 h
  constructor <;> norm_num at b d ⊢ <;> linarith [a.1, a.2]

theorem cosh_small {t : ℝ} (h0 : 0 ≤ t) (h : t ≤ 1/2^27) : cosh t ≤ 1 + 0.9/2^54 := by
  have a := abs_le.mp (series h0 (h.trans (by norm_num))).2
  obtain ⟨-, -, -, b, -, d, -⟩ := powers h0 (h.trans (by norm_num))
  have c : t^2 ≤ 1/2^54 := by
    calc t^2 ≤ (1/2^27)^2 := by gcongr
      _ = _ := by norm_num
  norm_num at b c d h ⊢
  linarith [a.2]

theorem tanh_small {t : ℝ} (h0 : 0 ≤ t) (h : t ≤ 1/2^27) :
    (1 - 0.9/2^54)*t ≤ tanh t ∧ tanh t ≤ (1 + 0.9/2^54)*t := by
  have a := abs_le.mp (series h0 (h.trans (by norm_num))).1
  have a' := abs_le.mp (series h0 (h.trans (by norm_num))).2
  obtain ⟨-, b, c, -, f, d, e⟩ := powers h0 (h.trans (by norm_num))
  have g := cosh_small h0 h
  have p := cosh_pos t
  rw [tanh_eq_sinh_div_cosh, le_div_iff₀ p, div_le_iff₀ p]
  constructor
  · calc (1 - 0.9/2^54)*t*cosh t ≤ (1 - 0.9/2^54)*t*(1 + 0.9/2^54) := by
          have : (0:ℝ) ≤ 1 - 0.9/2^54 := by norm_num
          gcongr
      _ = (1 - 0.9/2^54*(0.9/2^54))*t := by ring
      _ ≤ 1*t := by gcongr; norm_num
      _ ≤ sinh t := by norm_num at d ⊢; linarith [a.1]
  · have : sinh t ≤ (1 + 0.9/2^54)*t := by
      norm_num at b d ⊢; linarith [a.2]
    refine this.trans ?_
    have one := one_le_cosh t
    have := mul_le_mul_of_nonneg_left one (show 0 ≤ (1 + 0.9/2^54)*t by positivity)
    linarith

/-! Large arguments -/

/-- `1025 * log 2` is between two words that follow each other. -/
theorem top_bounds : (0x1633ce8fb9f87d/2^43 : ℝ) ≤ 1025 * log 2 - 1/2^46 ∧
    1025 * log 2 ≤ (0x1633ce8fb9f87e/2^43 : ℝ) := by
  have h := abs_le.mp ExpTable.ln2_near
  unfold ExpTable.ln2 at h
  norm_num at h ⊢
  constructor <;> linarith [h.1, h.2]

theorem exp_top : exp (1025 * log 2) = 2^1025 := by
  rw [mul_comm, ← rpow_def_of_pos (by norm_num)]; norm_cast

/-- `sinh` and `cosh` far from 0, up to the last number with a finite result. -/
theorem far {F : ℝ → ℝ} (hF : ∀ t, |F t * 2 - exp t| ≤ exp (-t)) (fa : finite a)
    (lo : 40 ≤ real64 a) (hi : real64 a ≤ 0x1633ce8fb9f87d/2^43) :
    DdRound.Right (F (real64 a)) (asif_m64_exp_far a 1#32) := by
  have f := hF (real64 a)
  have E0 := exp_pos (real64 a)
  have i : exp (-real64 a) * exp (real64 a) = 1 := by rw [← exp_add]; simp
  have big : 2^52 ≤ exp (real64 a) := by
    calc (2:ℝ)^52 ≤ 2.7182818283^40 := by norm_num
      _ ≤ exp 1^40 := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
      _ = exp ((40:ℕ)*1) := (exp_natCast_mul _ _).symm
      _ ≤ _ := exp_le_exp.mpr (by norm_num; exact lo)
  have small : exp (-real64 a) ≤ exp (real64 a)/2^80 := by
    rw [le_div_iff₀ (by positivity)]
    calc exp (-real64 a) * 2^80 ≤ exp (-real64 a) * (exp (real64 a) * exp (real64 a)) := by
          gcongr
          calc (2:ℝ)^80 ≤ 2^52*2^52 := by norm_num
            _ ≤ _ := by gcongr
      _ = _ := by rw [← mul_assoc, i, one_mul]
  have top : exp (real64 a) ≤ 2^1025 * (1 - 1/2^50) := by
    rw [← exp_top]; exact ExpStep.exp_below (hi.trans top_bounds.1)
  refine far_right fa lo (hi.trans (by norm_num)) (.inr (by decide)) ?_ ?_
  · rw [show (1#32 : W).toInt = 1 by decide, zpow_one]
    exact f.trans small
  · have f := (abs_le.mp f).2
    rw [pow_succ] at top
    generalize (2:ℝ)^1024 = T at *
    generalize exp (real64 a) = E at *
    generalize F (real64 a) = R at *
    have r : R ≤ T * (1 - 1/2^50) + E/2^81 := by linarith
    have E1 : E ≤ 2*T := by
      have : 0 ≤ T := by norm_num at top; linarith
      norm_num at top; linarith
    norm_num at r ⊢
    linarith

theorem far_sinh (t : ℝ) : |sinh t * 2 - exp t| ≤ exp (-t) := by
  rw [sinh_eq, show (exp t - exp (-t))/2*2 - exp t = -exp (-t) by ring, abs_neg,
    abs_of_pos (exp_pos _)]

theorem far_cosh (t : ℝ) : |cosh t * 2 - exp t| ≤ exp (-t) := by
  rw [cosh_eq, show (exp t + exp (-t))/2*2 - exp t = exp (-t) by ring, abs_of_pos (exp_pos _)]

/-- Overflow. -/
theorem overflow {t : ℝ} (h : 0x1633ce8fb9f87e/2^43 ≤ t) :
    2^1024 - 1 ≤ sinh t ∧ 2^1024 - 1 ≤ cosh t := by
  have a := exp_le_exp.mpr (top_bounds.2.trans h)
  rw [exp_top, pow_succ] at a
  have b : exp (-t) ≤ 1 := by
    rw [← exp_zero]; exact exp_le_exp.mpr (by
      have : (0:ℝ) ≤ 0x1633ce8fb9f87e/2^43 := by positivity
      linarith)
  have c := exp_pos (-t)
  rw [sinh_eq, cosh_eq]
  constructor <;> linarith

/-! The words -/

theorem c40 : finite 0x4044000000000000#64 ∧ real64 0x4044000000000000#64 = 40 := by
  refine ⟨by unfold finite; decide, ?_⟩
  rw [ExpCore.const (m := 40) (k := 1074) (n := 0) (by decide +kernel) (by norm_num)]
  norm_num

theorem threshold : real64 0x408633ce8fb9f87d#64 = 0x1633ce8fb9f87d/2^43 ∧
    real64 0x408633ce8fb9f87e#64 = 0x1633ce8fb9f87e/2^43 := by
  constructor
  · rw [ExpCore.const (m := 0x1633ce8fb9f87d) (k := 1031) (n := 43) (by decide +kernel)
      (by norm_num)]
    norm_num
  · rw [ExpCore.const (m := 0x1633ce8fb9f87e) (k := 1031) (n := 43) (by decide +kernel)
      (by norm_num)]
    norm_num

/-- The first number that is not small. -/
theorem least {x : W64} {b : ℕ} {c : W64} (hc : c.toNat = b * 2^52) (b1 : 1 ≤ b) (b2 : b ≤ 2046) :
    (x.toNat % 2^63 < c.toNat → |real64 x| ≤ 2^((b:ℤ) - 1023)) ∧
      (c.toNat ≤ x.toNat % 2^63 → 2^((b:ℤ) - 1023) ≤ |real64 x|) := by
  obtain ⟨-, e⟩ := real64_power hc b1 b2
  rw [← e, ← real64_dabs]
  have := SineSign.dabs_toNat x
  have := SineSign.dabs_small x
  exact ⟨fun h => real_le (by omega) (by omega), fun h => real_le (by omega) (by omega)⟩

theorem rough {t : ℝ} (h : t ≤ 64) : exp t ≤ 2^128 := exp_rough (v := t) 64 (by push_cast; exact h)

/-- The test for an argument above the largest one, and what is behind it. -/
theorem above_test {b x : W64} : BitVec.ult b (x &&& 0x7fffffffffffffff#64) = true ↔
    b.toNat < x.toNat % 2^63 := by
  rw [BitVec.ult_iff_lt, BitVec.lt_def, ← SineSign.dabs_toNat]; rfl

/-- Zeros, finite numbers, infinities and NaNs. -/
theorem kinds (x : W64) : x.toNat % 2^63 = 0 ∨ (finite x ∧ real64 x ≠ 0) ∨
    x = 0x7ff0000000000000#64 ∨ x = 0xfff0000000000000#64 ∨ isNaN x := by
  have xl := x.isLt
  by_cases z : x.toNat % 2^63 = 0
  · exact .inl z
  by_cases f : x.toNat % 2^63 < 0x7ff0000000000000
  · exact .inr (.inl ⟨f, zero_code z⟩)
  rcases Nat.eq_or_lt_of_le (not_lt.mp f) with i | nan
  · rcases (show x.toNat = 0x7ff0000000000000 ∨ x.toNat = 0xfff0000000000000 by omega) with h | h
    · exact .inr (.inr (.inl (BitVec.eq_of_toNat_eq h)))
    · exact .inr (.inr (.inr (.inl (BitVec.eq_of_toNat_eq h))))
  · exact .inr (.inr (.inr (.inr nan)))

theorem nan_sum {x : W64} (h : isNaN x) : dadd x x = 0x7ff8000000000000#64 :=
  (nan_result (.inl h) 0#64).1

end AsIfReal.Math64.HyperParts
