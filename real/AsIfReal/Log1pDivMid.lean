import AsIfReal.Log1pDivMakes
import AsIfReal.LogitLog
import AsIfReal.Atanh

/-! `as_if_log1p_div_xf_cr` from `2^-14` to 1/4: `log(1+x)/x = 2/(2+x)*artanh(U)/U` with `U = x/(2+x)`. -/

namespace AsIfReal.Log1pDiv
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid Real AsIfReal.Sigmoid1 AsIfReal.Softsign
open AsIfReal.Softplus (Rel rel_word)
open AsIf.Log1pDiv

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

variable {x : W}

/-- The polynomial of the C code, `q` for its single precision part. -/
noncomputable def inner (T q : ℝ) : ℝ := 1 + T*(1/3 + T*(1/5 + T*(1/7 + q)))

/-- The single precision part. -/
noncomputable def ending (T : ℝ) : ℝ := T*(1/9 + T/11 + T^2/13)

/-- The error of the polynomial, relative to the value. -/
noncomputable def lack (U : ℝ) : ℝ := U^14/14.5 + 3.6/10^8*U^8

theorem series_near {U q : ℝ} (h : |U| ≤ 1/7) (hq : |q - ending (U^2)| ≤ 3.6/10^8*U^2) :
    |U*inner (U^2) q - artanh U| ≤ |U| *lack U := by
  have b := abs_le.mp h
  have A := abs_nonneg U
  have s1 := abs_log_sub_add_sum_range_le (x := -U) (by rw [abs_neg]; linarith) 18
  have s2 := abs_log_sub_add_sum_range_le (x := U) (by linarith) 18
  rw [abs_neg, sub_neg_eq_add] at s1
  have e14 : U^14 = |U|^14 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
  have e8 : U^8 = |U|^8 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
  have e6 : U^6 = |U|^6 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
  have e2 : U^2 = |U|^2 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
  have r : |U|^(18+1)/(1 - |U|) ≤ 0.0006*(|U| *U^14) := by
    rw [div_le_iff₀ (by linarith), e14]
    have p : |U|^4 ≤ (1/7)^4 := by gcongr
    calc |U|^(18+1) = |U| *|U|^14*|U|^4 := by ring
      _ ≤ |U| *|U|^14*(1/7)^4 := by gcongr
      _ ≤ |U| *|U|^14*(0.0006*(1 - |U|)) := by gcongr; norm_num at h ⊢; linarith
      _ = _ := by ring
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = ∑ i ∈ Finset.range 18, (-U)^(i+1)/((i:ℝ)+1) + log (1 + U) := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = ∑ i ∈ Finset.range 18, U^(i+1)/((i:ℝ)+1) + log (1 - U) := ⟨_, rfl⟩
  rw [← hρ] at s1
  rw [← hσ] at s2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hρ hσ
  have e : U*inner (U^2) q - artanh U = U*U^6*(q - ending (U^2)) - U^14*U/15 - U^14*U*U^2/17 + (σ - ρ)/2 := by
    rw [Real.artanh_eq_half_log ⟨by linarith, by linarith⟩, log_div (by linarith) (by linarith), hρ, hσ]
    unfold inner ending; push_cast; ring
  have t1 : |U*U^6*(q - ending (U^2))| ≤ |U| *(3.6/10^8*U^8) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ U^6 by positivity)]
    calc |U| *U^6*|q - ending (U^2)| ≤ |U| *U^6*(3.6/10^8*U^2) := by gcongr
      _ = _ := by ring
  have t2 : |U^14*U/15| = |U| *U^14/15 := by
    rw [abs_div, abs_mul, abs_of_nonneg (show 0 ≤ U^14 by positivity), abs_of_pos (by norm_num : (0:ℝ) < 15)]; ring
  have t3 : |U^14*U*U^2/17| ≤ |U| *U^14*(1/49)/17 := by
    rw [abs_div, abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ U^14 by positivity), abs_of_pos (by norm_num : (0:ℝ) < 17),
      abs_of_nonneg (sq_nonneg U)]
    have : U^2 ≤ 1/49 := by rw [e2]; calc |U|^2 ≤ (1/7)^2 := by gcongr
                                     _ = _ := by norm_num
    calc U^14*|U| *U^2/17 ≤ U^14*|U| *(1/49)/17 := by gcongr
      _ = _ := by ring
  have s1 := abs_le.mp (s1.trans r)
  have s2 := abs_le.mp (s2.trans r)
  have t1 := abs_le.mp t1
  have t2 := abs_le.mp t2.le
  have t3 := abs_le.mp t3
  have P : 0 ≤ |U| *U^14 := by positivity
  rw [e]
  have L : |U| *lack U = |U| *U^14/14.5 + |U| *(3.6/10^8*U^8) := by unfold lack; ring
  rw [L]
  generalize |U| *(3.6/10^8*U^8) = Q at *
  generalize |U| *U^14 = P at *
  rw [abs_le]
  obtain ⟨a1, a2⟩ := t1; obtain ⟨b1, b2⟩ := t2; obtain ⟨c1, c2⟩ := t3; obtain ⟨d1, d2⟩ := s1; obtain ⟨f1, f2⟩ := s2
  constructor <;> norm_num at a1 a2 b1 b2 c1 c2 d1 d2 f1 f2 P ⊢ <;> linarith

/-- The function from the polynomial. -/
theorem quot_of {X q : ℝ} (X0 : X ≠ 0) (h : |X/(2+X)| ≤ 1/7) (X1 : -1 < X) (q0 : 0 ≤ q)
    (hq : |q - ending ((X/(2+X))^2)| ≤ 3.6/10^8*(X/(2+X))^2) :
    |2/(2+X)*inner ((X/(2+X))^2) q - quot X| ≤ 1.0001*lack (X/(2+X))*quot X := by
  have D : 0 < 2 + X := by linarith
  have s := series_near h hq
  have a : 2*artanh (X/(2+X)) = log (1 + X) := by
    have b := abs_le.mp h
    rw [Atanh.double_artanh (by linarith) (by linarith)]
    congr 1; field_simp; ring
  obtain ⟨U, hU⟩ : ∃ U, U = X/(2+X) := ⟨_, rfl⟩
  rw [← hU] at s a h hq ⊢
  have U0 : U ≠ 0 := by rw [hU]; exact div_ne_zero X0 D.ne'
  have XU : X = U*(2+X) := by rw [hU]; field_simp
  have A := abs_nonneg U
  have B : lack U ≤ 0.00001 := by
    have e14 : U^14 = |U|^14 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
    have e8 : U^8 = |U|^8 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
    have p : |U|^14 ≤ (1/7)^14 := by gcongr
    have p' : |U|^8 ≤ (1/7)^8 := by gcongr
    unfold lack; rw [e14, e8]; norm_num at p p' ⊢; linarith
  have B0 : 0 ≤ lack U := by unfold lack; positivity
  obtain ⟨S, hS⟩ : ∃ S, S = inner (U^2) q := ⟨_, rfl⟩
  have S1 : 1 ≤ S := by rw [hS]; unfold inner; have : 0 ≤ U^2*(1/3 + U^2*(1/5 + U^2*(1/7 + q))) := by positivity
                        linarith
  rw [← hS] at s ⊢
  -- Both sides without the factor `2/(2+X)`.
  obtain ⟨R, hR⟩ : ∃ R, R = artanh U/U := ⟨_, rfl⟩
  have near : |S - R| ≤ lack U := by
    rw [show S - R = (U*S - artanh U)/U by rw [hR]; field_simp, abs_div, div_le_iff₀ (abs_pos.mpr U0)]; linarith
  have Q : quot X = 2/(2+X)*R := by
    unfold quot; rw [← a, hR]
    rw [show 2*artanh U/X = 2*artanh U/(U*(2+X)) by rw [← XU]]
    field_simp
  have R1 : 0.99998 ≤ R := by have := (abs_le.mp near).2; norm_num at B ⊢; linarith
  rw [Q, ← mul_sub, abs_mul, abs_of_pos (by positivity)]
  have F : 0 < 2/(2+X) := by positivity
  calc 2/(2+X)*|S - R| ≤ 2/(2+X)*lack U := by gcongr
    _ ≤ 2/(2+X)*(lack U*(1.0001*R)) := by
      gcongr; exact le_mul_of_one_le_right B0 (by norm_num at R1 ⊢; linarith)
    _ = _ := by ring

/-- The single precision part of the C code. -/
theorem ending_near {t : W} {T : ℝ} (ft : finite t) (T0 : 1/2^31 ≤ T) (T1 : T ≤ 0.0205) (ht : |real t - T| ≤ 1.001/2^24*T) :
    finite (fmul t (tail t)) ∧ 0 ≤ real (fmul t (tail t)) ∧ real (fmul t (tail t)) ≤ 0.1141*T ∧
      |real (fmul t (tail t)) - ending T| ≤ 3.6/10^8*T := by
  have a : real 0x3d9d89d9#32 = 10324441/2^27 := (real_const (q := 10324441/2^27) (by decide +kernel)).trans (by push_cast; norm_num)
  have b : real 0x3dba2e8c#32 = 3050403/2^25 := (real_const (q := 3050403/2^25) (by decide +kernel)).trans (by push_cast; norm_num)
  have c : real 0x3de38e39#32 = 14913081/2^27 := (real_const (q := 14913081/2^27) (by decide +kernel)).trans (by push_cast; norm_num)
  have h := abs_le.mp ht
  have Tp : 0 < T := lt_of_lt_of_le (by positivity) T0
  obtain ⟨H, hH⟩ : ∃ H, H = real t := ⟨_, rfl⟩
  rw [← hH] at h ht
  have H0 : 0 < H := by have := h.1; norm_num at this; linarith
  have H1 : H ≤ 0.02051 := by have := h.2; norm_num at this T1 ⊢; linarith
  have H2 : H ≤ 1.0001*T := by have := h.2; norm_num at this ⊢; linarith
  have hA : |real t| ≤ 0.02051 := by rw [← hH, abs_of_pos H0]; exact H1
  obtain ⟨f1, e1⟩ := Invsoftplus.fma_wide (T := 1/13) (C := 1/11) (ε := 1/10^8) (κ := 1/10^8) (M := 0.0926) (η := 1.6/10^8) ft
    (by unfold finite; decide : finite 0x3d9d89d9#32) (by unfold finite; decide : finite 0x3dba2e8c#32) hA
    (by rw [a, abs_le]; constructor <;> norm_num) (by rw [b, abs_le]; constructor <;> norm_num)
    (by rw [← hH, abs_of_nonneg (by positivity)]; norm_num at H1 ⊢; linarith) (by norm_num) (by norm_num)
  rw [← hH] at e1 hA
  have m0 : 0 ≤ H*(1/11 + H*(1/13)) := by positivity
  have m1 : H*(1/11 + H*(1/13)) ≤ 0.02051*0.0926 := by
    refine mul_le_mul H1 ?_ (by positivity) (by norm_num)
    norm_num at H1 ⊢; linarith
  obtain ⟨f2, e2⟩ := Invsoftplus.fma_wide (A := 0.02051) (T := 1/11 + H*(1/13)) (C := 1/9) (κ := 1/10^9) (M := 0.1131) (η := 8.2/10^9) ft f1
    (by unfold finite; decide : finite 0x3de38e39#32) (by rw [← hH]; exact hA) e1 (by rw [c, abs_le]; constructor <;> norm_num)
    (by rw [← hH, abs_of_nonneg (by positivity)]; norm_num at m1 ⊢; linarith) (by norm_num) (by norm_num)
  change finite (tail t) at f2
  change |real (tail t) - _| ≤ _ at e2
  rw [← hH] at e2
  obtain ⟨G, hG⟩ : ∃ G, G = real (tail t) := ⟨_, rfl⟩
  rw [← hG] at e2
  have e2 := abs_le.mp e2
  have G0 : 0.11 ≤ G := by have := e2.1; norm_num at this ⊢; linarith
  have G1 : G ≤ 0.1132 := by have := e2.2; norm_num at this m1 ⊢; linarith
  have P : 0 < H*G := mul_pos H0 (by norm_num at G0; linarith)
  have P1 : H*G ≤ 1.0001*T*0.1132 := mul_le_mul H2 G1 (by norm_num at G0; linarith) (by positivity)
  have P2 : H*G ≤ 0.1133*T := P1.trans (by norm_num; linarith)
  obtain ⟨f3, e3⟩ := mul_real ft f2 (by rw [← hH, ← hG, abs_of_pos P]; norm_num at P2 T1 ⊢; linarith)
  rw [← hH, ← hG, abs_of_pos P] at e3
  have e3 := abs_le.mp e3
  have small : (1:ℝ)/2^149 ≤ 1/2^60*T := by
    calc (1:ℝ)/2^149 ≤ 1/2^60*(1/2^31) := by norm_num
      _ ≤ _ := by gcongr
  -- The step from `H` to `T`.
  have d1 : |H*(1/9 + H*(1/11 + H*(1/13))) - ending T| ≤ 1.001/2^24*T*0.1153 := by
    have id : H*(1/9 + H*(1/11 + H*(1/13))) - ending T = (H - T)*(1/9 + (H+T)/11 + (H*H+H*T+T*T)/13) := by unfold ending; ring
    rw [id, abs_mul]
    refine mul_le_mul ht ?_ (abs_nonneg _) (by positivity)
    have q1 : H*H ≤ 0.02051*0.02051 := by gcongr
    have q2 : H*T ≤ 0.02051*0.0205 := by gcongr
    have q3 : T*T ≤ 0.0205*0.0205 := by gcongr
    rw [abs_of_nonneg (by positivity)]; norm_num at q1 q2 q3 H1 T1 ⊢; linarith
  have d2 : |H*G - H*(1/9 + H*(1/11 + H*(1/13)))| ≤ 1.0001*T*(8.2/10^9) := by
    rw [← mul_sub, abs_mul, abs_of_pos H0]
    exact mul_le_mul H2 (abs_le.mpr e2) (abs_nonneg _) (by positivity)
  have d1 := abs_le.mp d1
  have d2 := abs_le.mp d2
  refine ⟨f3, ?_, ?_, ?_⟩
  · have := e3.1
    have : T*0.1 ≤ H*G := by
      have := h.1
      calc T*0.1 ≤ (0.95*T)*0.11 := by linarith
        _ ≤ H*G := mul_le_mul (by norm_num at this ⊢; linarith) G0 (by norm_num) H0.le
    norm_num at *; linarith
  · have := e3.2; norm_num at *; linarith
  · obtain ⟨p1, p2⟩ := e3; obtain ⟨q1, q2⟩ := d1; obtain ⟨r1, r2⟩ := d2
    rw [abs_le]; constructor <;> norm_num at p1 p2 q1 q2 r1 r2 small P2 ⊢ <;> linarith

set_option maxHeartbeats 1000000 in
/-- The sum of the C code for a pair near `T`. -/
theorem series_rel {t : DF} {T : ℝ} (R : Rel t T 20.3) (T0 : 1/2^31 ≤ T) (T1 : T ≤ 0.0205) :
    ∃ q, 0 ≤ q ∧ |q - ending T| ≤ 3.6/10^8*T ∧ Rel (AsIf.Log1pDiv.series t) (inner T q) 1.3 := by
  have Tp : 0 < T := lt_of_lt_of_le (by positivity) T0
  obtain ⟨fq, q0, q1, near⟩ := ending_near R.ok.hi T0 T1 (R.high_near Tp (by norm_num))
  refine ⟨_, q0, near, ?_⟩
  obtain ⟨q, hq⟩ : ∃ q, q = fmul t.hi (tail t.hi) := ⟨_, rfl⟩
  rw [← hq] at fq q0 q1 ⊢
  have one : finite 0x3f800000#32 ∧ real 0x3f800000#32 = 1 := Sigmoid1.one_word
  have c7 : Rel ⟨0x3e124925#32, 0xb1db6db7#32⟩ (1/7) 0.26 := by
    have a : real 0x3e124925#32 = 9586981/2^26 := (real_const (q := 9586981/2^26) (by decide +kernel)).trans (by push_cast; norm_num)
    have b : real 0xb1db6db7#32 = -(14380471/2^51) := (real_const (q := -(14380471/2^51)) (by decide +kernel)).trans (by push_cast; norm_num)
    refine ⟨⟨by unfold finite; decide, by unfold finite; decide, ?_⟩, ?_⟩
    · dsimp only; rw [a, b, abs_neg, abs_of_pos (by norm_num), abs_of_pos (by norm_num)]; norm_num
    · unfold dv; dsimp only; rw [a, b, abs_le]; constructor <;> norm_num
  have q2 : real q ≤ 0.00234 := q1.trans (by norm_num at T1 ⊢; linarith)
  -- 1/7 + q
  have a7 := c7.addf (τ := 2.3) fq (by norm_num)
    (by rw [abs_of_pos (show 0 < 1/7 + real q by linarith), abs_of_pos (by norm_num)]; linarith)
    (by rw [abs_of_nonneg q0, abs_of_pos (by norm_num)]; norm_num at q2 ⊢; linarith)
    (by rw [abs_of_pos (show 0 < 1/7 + real q by linarith), abs_of_pos (by norm_num)]; norm_num at q2 ⊢; linarith)
  obtain ⟨V7, h7⟩ : ∃ V, V = 1/7 + real q := ⟨_, rfl⟩
  rw [← h7] at a7
  have l7 : 0.142 ≤ V7 := by rw [h7]; norm_num at q0 ⊢; linarith
  have u7 : V7 ≤ 0.1453 := by rw [h7]; norm_num at q2 ⊢; linarith
  have p7 : 0 < V7*T := mul_pos (by norm_num at l7; linarith) Tp
  have t7 : V7*T ≤ 0.1453*0.0205 := by gcongr
  have m7 := a7.mul R (τ := 28.61) (by norm_num) (by norm_num) (by norm_num)
    (by rw [abs_of_pos p7]; calc (1:ℝ)/2^59 ≤ 0.142*(1/2^31) := by norm_num
                              _ ≤ _ := by gcongr)
    (by rw [abs_of_pos p7]; exact t7.trans (by norm_num)) (by norm_num)
  -- 1/5
  have a5 := Logit.fifth.1.add m7 (τ := 3.8) (by norm_num) (by norm_num)
    (by rw [abs_of_pos p7, abs_of_pos (show 0 < 1/5 + V7*T by linarith), abs_of_pos (by norm_num)]; linarith)
    (by rw [abs_of_pos p7, abs_of_pos (by norm_num)]; norm_num at t7 ⊢; linarith)
    (by rw [abs_of_pos p7, abs_of_pos (show 0 < 1/5 + V7*T by linarith), abs_of_pos (by norm_num)]; norm_num at t7 ⊢; linarith)
  obtain ⟨V5, h5⟩ : ∃ V, V = 1/5 + V7*T := ⟨_, rfl⟩
  rw [← h5] at a5
  have l5 : 0.2 ≤ V5 := by rw [h5]; norm_num at p7 ⊢; linarith
  have u5 : V5 ≤ 0.203 := by rw [h5]; norm_num at t7 ⊢; linarith
  have p5 : 0 < V5*T := mul_pos (by norm_num at l5; linarith) Tp
  have t5 : V5*T ≤ 0.203*0.0205 := by gcongr
  have m5 := a5.mul R (τ := 30.11) (by norm_num) (by norm_num) (by norm_num)
    (by rw [abs_of_pos p5]; calc (1:ℝ)/2^59 ≤ 0.2*(1/2^31) := by norm_num
                              _ ≤ _ := by gcongr)
    (by rw [abs_of_pos p5]; exact t5.trans (by norm_num)) (by norm_num)
  -- 1/3
  have a3 := Logit.fifth.2.add m5 (τ := 3.8) (by norm_num) (by norm_num)
    (by rw [abs_of_pos p5, abs_of_pos (show 0 < 1/3 + V5*T by linarith), abs_of_pos (by norm_num)]; linarith)
    (by rw [abs_of_pos p5, abs_of_pos (by norm_num)]; norm_num at t5 ⊢; linarith)
    (by rw [abs_of_pos p5, abs_of_pos (show 0 < 1/3 + V5*T by linarith), abs_of_pos (by norm_num)]; norm_num at t5 ⊢; linarith)
  obtain ⟨V3, h3⟩ : ∃ V, V = 1/3 + V5*T := ⟨_, rfl⟩
  rw [← h3] at a3
  have l3 : 0.33 ≤ V3 := by rw [h3]; norm_num at p5 ⊢; linarith
  have u3 : V3 ≤ 0.338 := by rw [h3]; norm_num at t5 ⊢; linarith
  have p3 : 0 < V3*T := mul_pos (by norm_num at l3; linarith) Tp
  have t3 : V3*T ≤ 0.338*0.0205 := by gcongr
  have m3 := a3.mul R (τ := 30.11) (by norm_num) (by norm_num) (by norm_num)
    (by rw [abs_of_pos p3]; calc (1:ℝ)/2^59 ≤ 0.33*(1/2^31) := by norm_num
                              _ ≤ _ := by gcongr)
    (by rw [abs_of_pos p3]; exact t3.trans (by norm_num)) (by norm_num)
  -- 1
  have a1 := m3.addf (τ := 1.3) one.1 (by norm_num)
    (by rw [one.2, abs_of_pos p3, abs_of_pos (by linarith)]; linarith)
    (by rw [one.2, abs_of_pos p3, abs_one]; norm_num at t3 ⊢; linarith)
    (by rw [one.2, abs_of_pos p3, abs_of_pos (show 0 < V3*T + 1 by linarith)]; norm_num at t3 ⊢; linarith)
  rw [one.2] at a1
  have shape : AsIf.Log1pDiv.series t = asif_df_add_f (asif_df_mul (asif_df_add ⟨0x3eaaaaab#32, 0xb22aaaab#32⟩ (asif_df_mul (asif_df_add ⟨0x3e4ccccd#32, 0xb14ccccd#32⟩
    (asif_df_mul (asif_df_add_f ⟨0x3e124925#32, 0xb1db6db7#32⟩ q) t)) t)) t) 0x3f800000#32 := by rw [hq]; rfl
  rw [shape]
  convert a1 using 1
  rw [h3, h5, h7]; unfold inner; ring

set_option maxHeartbeats 1000000 in
/-- **The pair before the last addition**, up to 1/4. -/
theorem mid_near (fx : finite x) (lo : 1/2^14 ≤ |real x|) (hi : |real x| ≤ 1/4) :
    ∃ U, U = real x/(2 + real x) ∧ Ok (mid x) ∧ 0 < dv (mid x) ∧ |dv (mid x) - quot (real x)| ≤ (14.43/2^48 + 1.001*lack U)*quot (real x) := by
  refine ⟨_, rfl, ?_⟩
  have two : finite 0x40000000#32 ∧ real 0x40000000#32 = 2 :=
    ⟨by unfold finite; decide +kernel, (real_const (q := 2) (by decide +kernel)).trans (by push_cast; norm_num)⟩
  have b := abs_le.mp hi
  have X0 : real x ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) lo)
  obtain ⟨od, ed⟩ := two_real two.1 fx (by rw [two.2, abs_of_pos (by norm_num : (0:ℝ) < 2)]; norm_num at hi ⊢; linarith)
  rw [two.2] at ed
  change Ok (twoPlus x) at od
  change dv (twoPlus x) = _ at ed
  have Q0 := quot_pos (x := real x) (by linarith [b.1]) X0
  generalize hX : real x = X at *

  have D1 : 1.75 ≤ 2 + X := by norm_num at b ⊢; linarith [b.1]
  have D2 : 2 + X ≤ 2.25 := by norm_num at b ⊢; linarith [b.2]
  have Dp : 0 < 2 + X := by norm_num at D1; linarith
  have rd : Rel (twoPlus x) (2 + X) 0 := ⟨od, by rw [ed]; simp⟩
  have ri := (rel_word two.1).div rd (τ := 7.1) (by norm_num) le_rfl (by norm_num) (by norm_num at D1 ⊢; linarith) (by norm_num at D2 ⊢; linarith)
    (by rw [two.2, abs_of_pos (by norm_num : (0:ℝ) < 2)]; norm_num) (by rw [two.2, abs_of_pos (by norm_num : (0:ℝ) < 2)]; norm_num) (by norm_num)
  have ru := (rel_word fx).div rd (τ := 7.1) (by norm_num) le_rfl (by norm_num) (by norm_num at D1 ⊢; linarith) (by norm_num at D2 ⊢; linarith)
    (by rw [hX]; exact le_trans (by norm_num) lo) (by rw [hX]; exact hi.trans (by norm_num)) (by norm_num)
  rw [two.2] at ri
  rw [hX] at ru
  have ri := ri.1
  have ru := ru.1
  change Rel (inverse x) _ _ at ri
  change Rel (ratio x) _ _ at ru
  -- The size of `U`.
  have u1 : |X/(2+X)| ≤ 1/7 := by
    rw [abs_le]; constructor
    · rw [le_div_iff₀ Dp]; linarith [b.1]
    · rw [div_le_iff₀ Dp]; linarith [b.2]
  have u0 : 1/2^14/2.25 ≤ |X/(2+X)| := by rw [abs_div, abs_of_pos Dp]; gcongr
  obtain ⟨U, hU⟩ : ∃ U, U = X/(2+X) := ⟨_, rfl⟩
  rw [← hU] at ru u0 u1
  have T1 : U^2 ≤ 0.0205 := by rw [← sq_abs]; calc |U|^2 ≤ (1/7)^2 := by gcongr
                                              _ ≤ _ := by norm_num
  have T0 : 1/2^31 ≤ U^2 := by rw [← sq_abs]; calc (1:ℝ)/2^31 ≤ (1/2^14/2.25)^2 := by norm_num
                                              _ ≤ _ := by gcongr
  have UU : U*U = U^2 := by ring
  have rt := ru.mul ru (τ := 20.3) (by norm_num) (by norm_num) (by norm_num)
    (by rw [UU, abs_of_nonneg (sq_nonneg U)]; exact le_trans (by norm_num) T0)
    (by rw [UU, abs_of_nonneg (sq_nonneg U)]; exact T1.trans (by norm_num)) (by norm_num)
  rw [UU] at rt
  obtain ⟨q, q0, near, rs⟩ := series_rel rt T0 T1
  have near' := quot_of X0 (by rw [← hU]; exact u1) (by linarith [b.1]) q0 (by rw [← hU]; exact near)
  rw [← hU] at near' ⊢
  have q1 : q ≤ 0.01 := by
    have := (abs_le.mp near).2
    have e : ending (U^2) ≤ 0.0205*0.2 := by
      unfold ending; refine mul_le_mul T1 ?_ (by positivity) (by norm_num)
      have : (U^2)^2 ≤ 0.0205^2 := by gcongr
      norm_num at this T1 ⊢; linarith
    norm_num at this e T1 ⊢; linarith
  have S0 : 1 ≤ inner (U^2) q := by
    unfold inner; have : 0 ≤ U^2*(1/3 + U^2*(1/5 + U^2*(1/7 + q))) := by positivity
    linarith
  have S1 : inner (U^2) q ≤ 2 := by
    unfold inner
    have c1 : U^2*(1/7 + q) ≤ 0.0205*1 := mul_le_mul T1 (by norm_num at q1 ⊢; linarith) (by positivity) (by norm_num)
    have c2 : U^2*(1/5 + U^2*(1/7 + q)) ≤ 0.0205*1 := mul_le_mul T1 (by norm_num at c1 ⊢; linarith) (by positivity) (by norm_num)
    have c3 : U^2*(1/3 + U^2*(1/5 + U^2*(1/7 + q))) ≤ 0.0205*1 := mul_le_mul T1 (by norm_num at c2 ⊢; linarith) (by positivity) (by norm_num)
    norm_num at c3 ⊢; linarith
  have F0 : 0.8 ≤ 2/(2+X) := by rw [le_div_iff₀ Dp]; norm_num at D2 ⊢; linarith
  have F1 : 2/(2+X) ≤ 2 := by rw [div_le_iff₀ Dp]; norm_num at D1 ⊢; linarith
  have V0 : 0.8 ≤ 2/(2+X)*inner (U^2) q := le_trans (by norm_num) (mul_le_mul F0 S0 (by norm_num) (by positivity))
  have V1 : 2/(2+X)*inner (U^2) q ≤ 2*2 := mul_le_mul F1 S1 (by linarith) (by norm_num)
  have m := ri.mul rs (τ := 14.42) (by norm_num) (by norm_num) (by norm_num)
    (by rw [abs_of_pos (by norm_num at V0; linarith)]; exact le_trans (by norm_num) V0)
    (by rw [abs_of_pos (by norm_num at V0; linarith)]; exact V1.trans (by norm_num)) (by norm_num)
  change Rel (mid x) _ _ at m
  obtain ⟨V, hV⟩ : ∃ V, V = 2/(2+X)*inner (U^2) q := ⟨_, rfl⟩
  rw [← hV] at m near' V0 V1
  have e := m.err
  rw [abs_of_pos (show 0 < V by norm_num at V0; linarith)] at e
  have B : lack U ≤ 0.00001 := by
    have e14 : U^14 = |U|^14 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
    have e8 : U^8 = |U|^8 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
    have p : |U|^14 ≤ (1/7)^14 := by gcongr
    have p' : |U|^8 ≤ (1/7)^8 := by gcongr
    unfold lack; rw [e14, e8]; norm_num at p p' ⊢; linarith
  have B0 : 0 ≤ lack U := by unfold lack; positivity
  have LQ : lack U*quot X ≤ 0.00001*quot X := by gcongr
  have LQ0 : 0 ≤ lack U*quot X := by positivity
  refine ⟨m.ok, ?_, ?_⟩
  · have := (abs_le.mp e).1; norm_num at this V0 ⊢; linarith
  · have n1 := abs_le.mp near'
    have e1 := abs_le.mp e
    rw [abs_le]
    constructor <;> norm_num at n1 e1 LQ ⊢ <;> linarith [n1.1, n1.2, e1.1, e1.2]

end AsIfReal.Log1pDiv
