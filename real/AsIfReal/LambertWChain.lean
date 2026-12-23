import AsIfReal.LambertWHalley

/-! The passes of `lambert_w0f` in a row: from a guess within an eighth to about `2^-43`. -/

namespace AsIfReal.LambertW
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIfReal.Softsign Real

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

/-- The values of `W` for the inputs that reach the loop. -/
structure Dom (W : ℝ) : Prop where
  low : 1.2/2^12 ≤ 1 + W
  up : W ≤ 97
  far : 1/2^29 ≤ |W|

/-- An iterate, with its error in units of `(1+w)/(2+w)` and relative to `w`. -/
structure Iter (W : ℝ) (w : DF) (K Q : ℝ) : Prop where
  ok : Ok w
  pos : 0 < 1 + dv w
  ka : (dv w+2)*|dv w - W| ≤ K*(1+dv w)
  qu : |dv w - W| ≤ Q*|dv w|

theorem Iter.near {W K Q : ℝ} {w : DF} (h : Iter W w K Q) : |dv w - W| ≤ K*(1+dv w) := by
  have := h.pos
  have : 1*|dv w - W| ≤ (dv w+2)*|dv w - W| := by gcongr; linarith
  linarith [h.ka]

theorem Iter.run {W K Q : ℝ} {w : DF} (h : Iter W w K Q) (dom : Dom W) (hK : K ≤ 0.2) (hQ : Q ≤ 1/8) :
    1/2^12 ≤ 1 + dv w ∧ 1/2^30 ≤ |dv w| ∧ ∃ e : ℕ, e ≤ 7 ∧ |real w.hi| ≤ 2^e ∧ (e = 0 ∨ 0 ≤ dv w) := by
  have pos := h.pos
  have near := h.near
  have a0 := abs_nonneg (dv w)
  have qu : |dv w - W| ≤ 1/8*|dv w| := h.qu.trans (by gcongr)
  have near : |dv w - W| ≤ 0.2*(1+dv w) := near.trans (by gcongr)
  have u0 : 1/2^12 ≤ 1 + dv w := by
    have := (abs_le.mp near).1
    have := dom.low
    norm_num [-abs_nonneg, -abs_pos] at *; linarith
  have big : 1/2^30 ≤ |dv w| := by
    have t := abs_sub (dv w) (dv w - W)
    rw [sub_sub_cancel] at t
    have := dom.far
    norm_num [-abs_nonneg, -abs_pos] at *; linarith
  refine ⟨u0, big, ?_⟩
  -- The high word.
  have sm := h.ok.small
  have hh : |real w.hi| ≤ (1 + 1/2^22)*|dv w| := by
    have t := abs_sub (dv w) (real w.lo)
    rw [show dv w - real w.lo = real w.hi by unfold dv; ring] at t
    have := abs_nonneg (real w.hi)
    norm_num [-abs_nonneg, -abs_pos] at *; linarith
  have qa := abs_le.mp qu
  rcases le_total 0 (dv w) with p | n
  · refine ⟨7, le_rfl, ?_, Or.inr p⟩
    rw [abs_of_nonneg p] at *
    have := dom.up
    norm_num [-abs_nonneg, -abs_pos] at *; linarith
  · refine ⟨0, by norm_num, ?_, Or.inl rfl⟩
    rw [abs_of_nonpos n] at hh
    have : (1 + 1/2^22)*(-dv w) ≤ (1 + 1/2^22)*(1 - 1/2^12) := by gcongr; linarith
    norm_num [-abs_nonneg, -abs_pos] at *; linarith

theorem noise_flat {ω u : ℝ} {e : ℕ} (he : e ≤ 7) (hu : u = 1+ω) (u0 : 1/2^12 ≤ u)
    (side : e = 0 ∨ 0 ≤ ω) : (23.1 + 5*2^e)/2^48*(|ω|/u) ≤ 1/2^31*|ω| := by
  have up : 0 < u := lt_of_lt_of_le (by positivity) u0
  rw [← mul_div_assoc, div_le_iff₀ up]
  rcases side with z | p
  · subst z
    calc _ ≤ 1/2^31*|ω| * (1/2^12) := by
          have := abs_nonneg ω
          norm_num; linarith
      _ ≤ _ := by gcongr
  · have b : (2:ℝ)^e ≤ 2^7 := pow_le_pow_right₀ (by norm_num) he
    calc _ ≤ (23.1 + 5*2^7)/2^48*|ω| := by gcongr
      _ ≤ 1/2^31*|ω| * 1 := by
          have := abs_nonneg ω
          norm_num; linarith
      _ ≤ _ := by gcongr; linarith

theorem ratio_step {u u' a m T : ℝ} (up : 0 < u) (m0 : 0 < m) (m1 : m ≤ 1) (hu : m*u ≤ u') (a0 : 0 ≤ a)
    (h : (u+1)/u*a ≤ T) : m*((u'+1)*a) ≤ T*u' := by
  have p : 0 < u' := lt_of_lt_of_le (by positivity) hu
  have q : m*(u'+1) ≤ (u+1)/u*u' := by
    have : (u+1)/u*u' = u' + u'/u := by field_simp
    rw [this]
    have : m ≤ u'/u := by rwa [le_div_iff₀ up]
    have : m*u' ≤ 1*u' := by gcongr
    linarith
  calc m*((u'+1)*a) = m*(u'+1)*a := by ring
    _ ≤ (u+1)/u*u'*a := by gcongr
    _ = (u+1)/u*a*u' := by ring
    _ ≤ _ := by gcongr

/-- The bounds of `pass`, in the two units. -/
theorem Iter.bounds {x : W} {w : DF} {W K Q : ℝ} (fx : finite x) (hW : W*exp W = real x) (dom : Dom W)
    (h : Iter W w K Q) (hK : K ≤ 0.2) (hQ : Q ≤ 1/8) :
    Ok (Lam.stepW x w) ∧
    (dv w+2)/(1+dv w)*|dv (Lam.stepW x w) - W| ≤ 0.6*K^3 + 2.1/10^5 ∧
    |dv (Lam.stepW x w) - W| ≤ (0.6*K^2*Q + 6.2/10^10 + 1/2^27*Q)*|dv w| := by
  obtain ⟨u0, least, e, he, top, side⟩ := h.run dom hK hQ
  have qu : |dv w - W| ≤ 1/8*|dv w| := h.qu.trans (by gcongr)
  obtain ⟨o, b⟩ := pass fx hW h.ok he top side u0 least hK h.ka qu
  refine ⟨o, ?_⟩
  obtain ⟨-, -, t3⟩ := top_of h.ok
  have wt : |dv w| ≤ 1.001*2^e := t3.trans (by
    calc _ ≤ (1 + 1/2^24)*(2:ℝ)^e := by gcongr
      _ ≤ _ := by gcongr; norm_num)
  have pe : (2:ℝ)^e ≤ 2^7 := pow_le_pow_right₀ (by norm_num) he
  have wt' : |dv w| ≤ 200 := wt.trans (by linarith [show 1.001*(2:ℝ)^7 ≤ 200 by norm_num])
  obtain ⟨u, hu⟩ : ∃ u, u = 1 + dv w := ⟨_, rfl⟩
  have n1 := noise he hu (by rw [hu]; exact u0) wt side
  have n2 := noise_flat he hu (by rw [hu]; exact u0) side
  have ka := h.ka
  have q2 := h.qu
  have up : 0 < u := by rw [hu]; exact h.pos
  have a0 := abs_nonneg (dv w)
  have d0 := abs_nonneg (dv w - W)
  rw [show dv w + 2 = u + 1 by rw [hu]; ring, ← hu] at b ka ⊢
  rw [← hu] at u0
  generalize |dv (Lam.stepW x w) - W| = z at *
  generalize |dv w - W| = d at *
  generalize |dv w| = a at *
  obtain ⟨N, hN⟩ : ∃ N, N = (23.1 + 5*2^e)/(2:ℝ)^48*(a/u) := ⟨_, rfl⟩
  have J : 4/(2-(1.2*K+1/2^16))^2 + 1/2^26 ≤ 1.3 := by
    have : 4/(2-(1.2*K+1/2^16))^2 ≤ 1.295 := by
      have p : (0:ℝ) < 2 - (1.2*K+1/2^16) := by norm_num [-abs_nonneg, -abs_pos] at *; linarith
      rw [div_le_iff₀ (by positivity)]
      have : (2-0.2401)^2 ≤ (2-(1.2*K+1/2^16))^2 := by gcongr; norm_num [-abs_nonneg, -abs_pos] at *; linarith
      norm_num [-abs_nonneg, -abs_pos] at *; linarith
    norm_num [-abs_nonneg, -abs_pos] at *; linarith
  have N0 : 0 ≤ N := by rw [hN]; positivity
  rw [← hN] at b n2
  have kap : (u+1)/u*d ≤ K := by rw [div_mul_eq_mul_div, div_le_iff₀ up]; exact ka
  have R0 : 0 ≤ (u+1)/u := by positivity
  have b : z ≤ 0.6*((u+1)/u)^2*d^3 + 1.3*N + 3.01/2^48*a + 1/2^27*d := b.trans (by gcongr)
  have R1 : (u+1)/u ≤ 1 + 2^12 := by
    rw [div_le_iff₀ up]
    have : 1 ≤ 2^12*u := by
      calc (1:ℝ) = 2^12*(1/2^12) := by norm_num
        _ ≤ _ := by gcongr
    linarith
  constructor
  · have m1 : (u+1)/u*N ≤ 1/2^16 := by
      have : (u+1)/u*N = (u+1)*((23.1 + 5*2^e)/2^48*a)/u^2 := by rw [hN]; field_simp
      rw [this, div_le_iff₀ (by positivity)]
      exact n1
    have m2 : (u+1)/u*a ≤ (1+2^12)*200 := by gcongr
    have m3 : ((u+1)/u*d)^3 ≤ K^3 := by gcongr
    calc (u+1)/u*z ≤ (u+1)/u*(0.6*((u+1)/u)^2*d^3 + 1.3*N + 3.01/2^48*a + 1/2^27*d) := by gcongr
      _ = 0.6*((u+1)/u*d)^3 + 1.3*((u+1)/u*N) + 3.01/2^48*((u+1)/u*a) + 1/2^27*((u+1)/u*d) := by ring
      _ ≤ 0.6*K^3 + 1.3*(1/2^16) + 3.01/2^48*((1+2^12)*200) + 1/2^27*0.2 := by
          gcongr; exact kap.trans hK
      _ ≤ _ := by norm_num; linarith
  · have m3 : ((u+1)/u*d)^2 ≤ K^2 := by gcongr
    calc z ≤ 0.6*((u+1)/u)^2*d^3 + 1.3*N + 3.01/2^48*a + 1/2^27*d := b
      _ = 0.6*((u+1)/u*d)^2*d + 1.3*N + 3.01/2^48*a + 1/2^27*d := by ring
      _ ≤ 0.6*K^2*(Q*a) + 1.3*(1/2^31*a) + 3.01/2^48*a + 1/2^27*(Q*a) := by gcongr
      _ ≤ _ := by norm_num; linarith

/-- The next iterate. -/
theorem Iter.next {x : W} {w : DF} {W K Q K' Q' : ℝ} (fx : finite x) (hW : W*exp W = real x) (dom : Dom W)
    (h : Iter W w K Q) (hK : K ≤ 0.2) (hQ : Q ≤ 1/8) (K0 : 0 ≤ K) (Q0 : 0 ≤ Q)
    (hK' : 0.6*K^3 + 2.1/10^5 ≤ K'*(1 - K - (0.6*K^3 + 2.1/10^5)))
    (hQ' : 0.6*K^2*Q + 6.2/10^10 + 1/2^27*Q ≤ Q'*(1 - Q - (0.6*K^2*Q + 6.2/10^10 + 1/2^27*Q))) :
    Iter W (Lam.stepW x w) K' Q' := by
  obtain ⟨o, b1, b2⟩ := h.bounds fx hW dom hK hQ
  have near := h.near
  have qu := h.qu
  have up := h.pos
  generalize Lam.stepW x w = v at *
  obtain ⟨T, hT⟩ : ∃ T, T = 0.6*K^3 + 2.1/10^5 := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = 0.6*K^2*Q + 6.2/10^10 + 1/2^27*Q := ⟨_, rfl⟩
  rw [← hT] at b1 hK'
  rw [← hR] at b2 hQ'
  have T0 : 0 < T := by rw [hT]; positivity
  have R0 : 0 < R := by rw [hR]; positivity
  have T1 : T ≤ 0.01 := by
    have : K^3 ≤ 0.2^3 := by gcongr
    rw [hT]; norm_num [-abs_nonneg, -abs_pos] at *; linarith
  have R1 : R ≤ 0.01 := by
    have : 0.6*K^2*Q ≤ 0.6*0.2^2*(1/8) := by gcongr
    rw [hR]; norm_num [-abs_nonneg, -abs_pos] at *; linarith
  have z0 := abs_nonneg (dv v - W)
  -- The new `1+w`.
  have small : |dv v - W| ≤ T*(1+dv w) := by
    have : 1*|dv v - W| ≤ (dv w+2)*|dv v - W| := by gcongr; linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ up] at b1
    linarith
  have n := abs_le.mp near
  have s := abs_le.mp small
  have stay : (1-K-T)*(1+dv w) ≤ 1 + dv v := by linarith [n.2, s.1]
  have m0 : 0 < 1-K-T := by norm_num [-abs_nonneg, -abs_pos] at *; linarith
  have pos : 0 < 1 + dv v := lt_of_lt_of_le (by positivity) stay
  refine ⟨o, pos, ?_, ?_⟩
  · have := ratio_step up m0 (by linarith) stay z0 (T := T) (by
      rw [show 1 + dv w + 1 = dv w + 2 by ring]; exact b1)
    rw [show 1 + dv v + 1 = dv v + 2 by ring] at this
    have key : (1-K-T)*((dv v+2)*|dv v - W|) ≤ (1-K-T)*(K'*(1+dv v)) := by
      calc _ ≤ T*(1+dv v) := this
        _ ≤ K'*(1-K-T)*(1+dv v) := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_left key m0
  · have a : (1-Q-R)*|dv w| ≤ |dv v| := by
      have t1 := abs_sub (dv v + (dv w - W)) (dv v - W)
      rw [show dv v + (dv w - W) - (dv v - W) = dv w by ring] at t1
      have t2 := abs_add_le (dv v) (dv w - W)
      linarith
    have m0 : 0 < 1-Q-R := by norm_num [-abs_nonneg, -abs_pos] at *; linarith
    have Q1 : 0 < Q' := by
      by_contra c
      push Not at c
      have := mul_nonpos_of_nonpos_of_nonneg c m0.le
      linarith
    calc _ ≤ R*|dv w| := b2
      _ ≤ Q'*(1-Q-R)*|dv w| := by gcongr
      _ = Q'*((1-Q-R)*|dv w|) := by ring
      _ ≤ _ := by gcongr

/-- An iterate after two or more passes. -/
abbrev Late (W : ℝ) (w : DF) : Prop := Iter W w (2.2/10^5) (9/10^8)

theorem Iter.twice {x : W} {w : DF} {W : ℝ} (fx : finite x) (hW : W*exp W = real x) (dom : Dom W)
    (h : Iter W w 0.2 (1/8)) : Late W (Lam.stepW x (Lam.stepW x w)) := by
  have a := h.next (K' := 0.0062) (Q' := 0.0035) fx hW dom le_rfl le_rfl (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  exact a.next fx hW dom (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem Late.next {x : W} {w : DF} {W : ℝ} (fx : finite x) (hW : W*exp W = real x) (dom : Dom W)
    (h : Late W w) : Late W (Lam.stepW x w) :=
  Iter.next (K := 2.2/10^5) (Q := 9/10^8) fx hW dom h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- **The last pass.** -/
theorem Late.last {x : W} {w : DF} {W : ℝ} {e : ℕ} (fx : finite x) (hW : W*exp W = real x) (dom : Dom W)
    (h : Late W w) (he : e ≤ 7) (top : |W| ≤ (1 - 1/2^20)*2^e) (side : e = 0 ∨ 0 ≤ W) :
    Ok (Lam.stepW x w) ∧
    |dv (Lam.stepW x w) - W| ≤ (1.0001*(23.1 + 5*2^e)/(1+W) + 3.21)/2^48*|W| := by
  obtain ⟨u0, least, -⟩ := h.run dom (by norm_num) (by norm_num)
  have qu := h.qu
  have a0 := abs_nonneg (dv w)
  have pe : (0:ℝ) < 2^e := by positivity
  have wW : |dv w| ≤ (1 + 1/10^7)*|W| := by
    have t := abs_add_le (dv w - W) W
    rw [sub_add_cancel] at t
    have := abs_nonneg W
    norm_num [-abs_nonneg, -abs_pos] at *; linarith
  have sm := h.ok.small
  have hh : |real w.hi| ≤ 2^e := by
    have t := abs_sub (dv w) (real w.lo)
    rw [show dv w - real w.lo = real w.hi by unfold dv; ring] at t
    have := abs_nonneg (real w.hi)
    norm_num [-abs_nonneg, -abs_pos] at *; linarith
  have side' : e = 0 ∨ 0 ≤ dv w := by
    rcases side with z | p
    · exact Or.inl z
    · right
      by_contra c
      push Not at c
      rw [abs_of_neg c] at qu
      have := (abs_le.mp qu).1
      norm_num [-abs_nonneg, -abs_pos] at *; linarith
  obtain ⟨o, b⟩ := pass fx hW h.ok he hh side' u0 least (by norm_num) h.ka
    (qu.trans (mul_le_mul_of_nonneg_right (by norm_num) a0))
  refine ⟨o, b.trans ?_⟩
  have near := h.near
  have ka := h.ka
  have up := h.pos
  have U0 : 0 < 1 + W := lt_of_lt_of_le (by positivity) dom.low
  have uU : 1 + W ≤ (1 + 2.2/10^5)*(1 + dv w) := by linarith [(abs_le.mp near).1]
  have kap : (dv w+2)/(1+dv w)*|dv w - W| ≤ 2.2/10^5 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ up]; exact ka
  have c1 : 0.6*((dv w+2)/(1+dv w))^2*|dv w - W|^3 ≤ 0.6*(2.2/10^5)^2*(9/10^8*|dv w|) := by
    have p : 0 ≤ (dv w+2)/(1+dv w)*|dv w - W| := by
      have : 0 < dv w + 2 := by linarith
      positivity
    calc _ = 0.6*((dv w+2)/(1+dv w)*|dv w - W|)^2*|dv w - W| := by ring
      _ ≤ _ := by gcongr
  have c2 : |dv w|/(1+dv w) ≤ (1 + 2.3/10^5)*(|W|/(1+W)) := by
    rw [← mul_div_assoc, div_le_div_iff₀ up U0]
    calc |dv w| * (1+W) ≤ ((1 + 1/10^7)*|W|)*((1 + 2.2/10^5)*(1 + dv w)) := by gcongr
      _ = (1 + 1/10^7)*(1 + 2.2/10^5)*(|W| * (1+dv w)) := by ring
      _ ≤ (1 + 2.3/10^5)*(|W| * (1+dv w)) := by gcongr; norm_num
      _ = _ := by ring
  have J : 4/(2-(1.2*(2.2/10^5)+1/2^16))^2 + 1/2^26 ≤ (1:ℝ) + 5/10^5 := by norm_num
  have c3 : (4/(2-(1.2*(2.2/10^5)+1/2^16))^2 + 1/2^26)*((23.1 + 5*2^e)/2^48*(|dv w|/(1+dv w))) ≤
      1.0001*(23.1 + 5*2^e)/(1+W)/2^48*|W| := by
    calc _ ≤ (1 + 5/10^5)*((23.1 + 5*2^e)/2^48*((1 + 2.3/10^5)*(|W|/(1+W)))) := by gcongr
      _ = (1 + 5/10^5)*(1 + 2.3/10^5)*((23.1 + 5*2^e)/2^48*(|W|/(1+W))) := by ring
      _ ≤ 1.0001*((23.1 + 5*2^e)/2^48*(|W|/(1+W))) := by gcongr; norm_num
      _ = _ := by ring
  have W0 := abs_nonneg W
  have split : (1.0001*(23.1 + 5*2^e)/(1+W) + 3.21)/2^48*|W| =
      1.0001*(23.1 + 5*2^e)/(1+W)/2^48*|W| + 3.21/2^48*|W| := by ring
  rw [split]
  refine (add_le_add (add_le_add (add_le_add c1 c3) le_rfl) le_rfl).trans ?_
  clear split c1 c2 c3 J kap
  generalize 1.0001*(23.1 + 5*2^e)/(1+W)/2^48*|W| = Z at *
  norm_num [-abs_mul, -abs_nonneg, -abs_pos] at *
  linarith

end AsIfReal.LambertW
