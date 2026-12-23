import AsIfReal.TrigSincSmallErr
import AsIf.MathCore.TrigSincSmallRunA
import AsIf.MathCore.TrigSincSmallRunB
import AsIf.MathCore.TrigSincSmallRunC
import AsIf.MathCore.TrigSincSmallRunD

/-!
The small branch of `sincf`, `2^-13 ≤ x < 2^-5`, `x = M/2^t`, `t = 29..36`: every input outside the table of the C code
rounds `sin(πx)/(πx)` correctly (`small_rounds`), and so do the six table words of the branch (`hard_small_rounds`).
An input of the walk that is spaced from the midpoints gets the right word from the error bound `small_near`; the
other inputs were run exactly in the kernel (`smallOk`).
-/

namespace AsIfReal.TrigSinc
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Alg AsIf.TrigSinc AsIfReal.Softsign
open AsIf.Trig (taylor tscale pi330)
open AsIfReal.Trig (tscale_pos)
open Real

set_option maxRecDepth 10000

/-! ### Inputs run exactly -/

theorem smallF_eq (fx : W) (k : W → Bool) : smallF fx k = k (smallBody fx) := by
  simp only [smallF, dfMulWordF_eq, dfMulF_eq, dfAddWordF_eq, dfAddF_eq, addF_eq]
  rw [small_unfold]
  rfl

/-- `inside` with the series of `sin(πM/2^t)` gives the correct rounding of `sin(πx)/(πx)`. -/
theorem small_exact {t M : ℕ} (t1 : 29 ≤ t) (t2 : t ≤ 36) (m1 : 2^23 ≤ M) (m2 : M < 2^24) {w : W}
    (k : inside t M (taylor ((pi330 * M) >>> t) false 44 false 44).toNat false w = true) :
    Rounds (Real.sin (π*(M/2^t))/(π*(M/2^t))) w := by
  have hr : 2*M ≤ 2^t := by
    have : 2^25 ≤ 2^t := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have st := sine_taylor hr
  generalize taylor ((pi330 * M) >>> t) false 44 false 44 = S at k st
  have E : (0:ℝ) < 2^t := by positivity
  have big : 1/2^148 < Real.sin (π*M/2^t) := by
    have x0 : 0 ≤ π*M/2^t := by positivity
    have x1 : π*M/2^t ≤ π/2 := by
      rw [div_le_div_iff₀ E (by norm_num)]
      have : (M:ℝ)*2 ≤ 2^t := by exact_mod_cast (by omega : M*2 ≤ 2^t)
      nlinarith [pi_pos]
    have sl := mul_le_sin x0 x1
    have e : 2/π*(π*M/2^t) = 2*M/2^t := by field_simp
    rw [e] at sl
    have q : (1:ℝ)/2^148 < 2*M/2^t := by
      rw [div_lt_div_iff₀ (by positivity) E]
      have : (2:ℝ)^t ≤ 2^36 := pow_le_pow_right₀ (by norm_num) t2
      have : (2:ℝ)^23 ≤ M := by exact_mod_cast m1
      nlinarith
    linarith
  have S0 : 0 ≤ S := by
    have := pos_of_near (Nat.cast_pos.mpr (tscale_pos 44)) big st
    exact_mod_cast this.le
  have Sc : ((S.toNat : ℕ) : ℝ) = (S : ℝ) := by
    rw [show ((S.toNat : ℕ) : ℝ) = ((S.toNat : ℤ) : ℝ) from rfl, Int.toNat_of_nonneg S0]
  have I := inside_sound (t := t) (by omega : 0 < M) (s := Real.sin (π*M/2^t)) (by rw [Sc]; exact st) k
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at I
  have M0 : (M:ℝ) ≠ 0 := by have : (0:ℝ) < M := by exact_mod_cast (by omega : 0 < M)
                            exact this.ne'
  have e : Real.sin (π*M/2^t)*2^t/(π*M) = Real.sin (π*(M/2^t))/(π*(M/2^t)) := by
    rw [show π*(M:ℝ)/2^t = π*(M/2^t) by ring]
    field_simp
  rwa [e] at I

theorem smallOk_sound {t M : ℕ} (t1 : 29 ≤ t) (t2 : t ≤ 36) (m1 : 2^23 ≤ M) (m2 : M < 2^24) (h : smallOk t M = true) :
    Rounds (Real.sin (π*(M/2^t))/(π*(M/2^t))) (smallBody (word t M)) := by
  unfold smallOk smallExact at h
  rw [forceInt_eq] at h
  simp only [smallF_eq] at h
  exact small_exact t1 t2 m1 m2 h

theorem hardSmall_sound {t M : ℕ} (t1 : 29 ≤ t) (t2 : t ≤ 36) (m1 : 2^23 ≤ M) (m2 : M < 2^24) {w : W}
    (h : hardSmallOk t M w = true) : Rounds (Real.sin (π*(M/2^t))/(π*(M/2^t))) w := by
  unfold hardSmallOk smallExact at h
  rw [forceInt_eq] at h
  exact small_exact t1 t2 m1 m2 h

/-! ### Inputs spaced from the midpoints -/

/-- A number `s` in `[3/4, 1]` with `2^25*(1-s)` at least `D` away from the odd numbers is at least `D/2^25` away from
every midpoint. -/
theorem cut_far {s D : ℝ} {k : ℕ} (s1 : 3/4 ≤ s) (s2 : s ≤ 1) (D0 : 0 ≤ D) (D1 : D ≤ 1/2^10)
    (h1 : 2*(k:ℝ) - 1 + D ≤ 2^25*(1-s)) (h2 : 2^25*(1-s) ≤ 2*k + 1 - D) (i : ℕ) : D/2^25 ≤ |s - cut i| := by
  have small : D/2^25 ≤ 1/2^35 := by
    rw [div_le_iff₀ (by positivity)]; norm_num at D1 ⊢; linarith
  rcases Stirling.cut_form i with ⟨z, j, z0, z1, odd, e⟩ | h
  · rw [e]
    have z0' : (2:ℝ)^24 + 1 ≤ z := by exact_mod_cast z0
    have z1' : (z:ℝ) ≤ 2^25 := by exact_mod_cast z1.le
    rcases lt_trichotomy j (-25) with c | c | c
    · have g : (2:ℝ)^j ≤ 2^(-26:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have m : (z:ℝ)*2^j ≤ 2^25*2^(-26:ℤ) := mul_le_mul z1' g (by positivity) (by positivity)
      have m' : (z:ℝ)*2^j ≤ 1/2 := m.trans_eq (by norm_num)
      rw [abs_of_pos (by linarith)]
      linarith
    · subst c
      have e2 : s - z*(2:ℝ)^(-25:ℤ) = ((2^25 - z : ℕ) - 2^25*(1-s))/2^25 := by
        rw [Nat.cast_sub z1.le]; push_cast; field_simp; ring
      rw [e2, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^25)]
      gcongr
      have o : (2^25 - z) % 2 = 1 := by omega
      rcases (by omega : 2^25 - z + 1 ≤ 2*k ∨ 2*k + 1 ≤ 2^25 - z) with c | c
      · have c' : ((2^25 - z : ℕ) : ℝ) + 1 ≤ 2*k := by exact_mod_cast c
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
      · have c' : 2*(k:ℝ) + 1 ≤ ((2^25 - z : ℕ) : ℝ) := by exact_mod_cast c
        rw [abs_of_nonneg (by linarith)]; linarith
    · have g : (2:ℝ)^(-24:ℤ) ≤ 2^j := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have m : ((2:ℝ)^24 + 1)*2^(-24:ℤ) ≤ z*2^j := mul_le_mul z0' g (by positivity) (by positivity)
      have m' : 1 + 1/2^24 ≤ (z:ℝ)*2^j := le_trans (le_of_eq (by norm_num)) m
      rw [abs_sub_comm, abs_of_pos (by linarith)]
      have : (1:ℝ)/2^35 ≤ 1/2^24 := by norm_num
      linarith
  · have : (1 - 1/2^24 : ℝ)/2^126 ≤ 1/4 := by norm_num
    rw [abs_of_pos (by linarith)]
    have : (1:ℝ)/2^35 ≤ 1/2 := by norm_num
    linarith

/-- An input spaced from the midpoints: the C result rounds correctly. -/
theorem spaced_rounds {t M : ℕ} (t1 : 29 ≤ t) (t2 : t ≤ 36) (m1 : 2^23 ≤ M) (m2 : M < 2^24) (sp : Spaced t M) :
    Rounds (Real.sin (π*(M/2^t))/(π*(M/2^t))) (smallBody (word t M)) := by
  obtain ⟨fw, vw⟩ := word_real (t := t) (M := M) (by omega) (by omega) m1 m2
  have T : (0:ℝ) < 2^t := by positivity
  have Mr : (2:ℝ)^23 ≤ M := by exact_mod_cast m1
  have Mr' : (M:ℝ) < 2^24 := by exact_mod_cast m2
  have x1 := angle_small t1 m2
  have x1' : (M:ℝ)/2^t < 1/2^5 := by
    rw [div_lt_iff₀ T]
    have : (2:ℝ)^29 ≤ 2^t := pow_le_pow_right₀ (by norm_num) t1
    nlinarith
  have x0 : 1/2^13 ≤ (M:ℝ)/2^t := by
    rw [le_div_iff₀ T]
    have : (2:ℝ)^t ≤ 2^36 := pow_le_pow_right₀ (by norm_num) t2
    nlinarith
  obtain ⟨q, eq, ok, e43, e46⟩ := small_near fw (by rw [vw]; exact x0) (by rw [vw]; exact x1')
  rw [vw] at e43 e46
  rw [eq]
  obtain ⟨k, h1, h2⟩ := sp
  unfold Ysm at h1 h2
  generalize hs : Real.sin (π*(M/2^t))/(π*(M/2^t)) = s at e43 e46 h1 h2 ⊢
  -- `s` is near 1
  have u0 : 0 < π*((M:ℝ)/2^t) := by positivity
  have u1 : π*((M:ℝ)/2^t) ≤ 1/8 := by nlinarith [pi_lt_four]
  have S := sinc_series u0 (by linarith)
  rw [hs] at S
  have g1 : gS ((π*((M:ℝ)/2^t))^2) ≤ 1/64 := by
    unfold gS
    have p : (π*((M:ℝ)/2^t))^2 ≤ 1/64 := by nlinarith
    have p0 : 0 ≤ (π*((M:ℝ)/2^t))^2 := by positivity
    nlinarith
  have g2 : 2*((π*((M:ℝ)/2^t))^2)^5/39916800 ≤ 1/64 := by
    have p : (π*((M:ℝ)/2^t))^2 ≤ 1 := by nlinarith
    have p0 : 0 ≤ (π*((M:ℝ)/2^t))^2 := by positivity
    have : ((π*((M:ℝ)/2^t))^2)^5 ≤ 1 := pow_le_one₀ p0 p
    linarith
  have s1 : 3/4 ≤ s := by have := (abs_le.mp S).2; linarith
  have s2 : s ≤ 1 := by
    rw [← hs, div_le_one u0]; exact Real.sin_le u0.le
  -- the margin covers the error
  have err : |dv q - s| < margin t/2^40/2^25 := by
    unfold margin
    rcases Nat.lt_or_ge t 30 with c | c
    · have : t = 29 := by omega
      subst this
      refine lt_of_le_of_lt e43 ?_
      norm_num
    · have : Nat.beq t 29 = false := Bool.eq_false_iff.mpr fun h => by have := Nat.eq_of_beq_eq_true h; omega
      rw [this, Bool.cond_false]
      have x6 : (M:ℝ)/2^t < 1/2^6 := by
        rw [div_lt_iff₀ T]
        have : (2:ℝ)^30 ≤ 2^t := pow_le_pow_right₀ (by norm_num) c
        nlinarith
      refine lt_of_le_of_lt (e46 x6) ?_
      norm_num
  have mg : (margin t : ℝ) ≤ 2^22 := by exact_mod_cast margin_le t
  have far := cut_far (D := margin t/2^40) s1 s2 (by positivity) (by
    rw [div_le_iff₀ (by positivity)]; norm_num at mg ⊢; linarith) h1 h2
  have half : (margin t : ℝ)/2^40/2^25 ≤ 1/2 := by
    rw [div_div, div_le_iff₀ (by positivity)]; norm_num at mg ⊢; linarith
  have v0 : 0 < dv q := by have := (abs_lt.mp err).1; linarith
  have N := nearest_sum ok.hi ok.lo v0.ne'
  rcases N with ⟨-, N⟩ | ⟨n, -⟩
  · exact .inl ⟨by linarith, Stirling.nearest_same N fun i => lt_of_lt_of_le err (far i)⟩
  · exact absurd n (not_lt.mpr v0.le)

/-! ### The binades -/

theorem cover29 {M : ℕ} (m1 : 2^23 ≤ M) (m2 : M < 2^24) : Spaced 29 M ∨ smallDeep 29 M = true := by
  rcases lt_or_ge M 9822574 with c | c
  · exact piece_sound (by norm_num) small_29_0 (by norm_num) m1 c m2
  rcases lt_or_ge M 11072625 with d | d
  · exact piece_sound (by norm_num) small_29_1 (by norm_num) c d m2
  rcases lt_or_ge M 12195303 with c | c
  · exact piece_sound (by norm_num) small_29_2 (by norm_num) d c m2
  rcases lt_or_ge M 13223092 with d | d
  · exact piece_sound (by norm_num) small_29_3 (by norm_num) c d m2
  rcases lt_or_ge M 14176644 with c | c
  · exact piece_sound (by norm_num) small_29_4 (by norm_num) d c m2
  rcases lt_or_ge M 15070058 with d | d
  · exact piece_sound (by norm_num) small_29_5 (by norm_num) c d m2
  rcases lt_or_ge M 15913466 with c | c
  · exact piece_sound (by norm_num) small_29_6 (by norm_num) d c m2
  rcases lt_or_ge M 16714440 with d | d
  · exact piece_sound (by norm_num) small_29_7 (by norm_num) c d m2
  exact piece_sound (by norm_num) small_29_8 (by norm_num) d m2 m2

theorem cover30 {M : ℕ} (m1 : 2^23 ≤ M) (m2 : M < 2^24) : Spaced 30 M ∨ smallDeep 30 M = true := by
  rcases lt_or_ge M 13220620 with c | c
  · exact piece_sound (by norm_num) small_30_0 (by norm_num) m1 c m2
  rcases lt_or_ge M 16710661 with d | d
  · exact piece_sound (by norm_num) small_30_1 (by norm_num) c d m2
  exact piece_sound (by norm_num) small_30_2 (by norm_num) d m2 m2

/-- **The walk covers the small branch.** -/
theorem small_cover {t M : ℕ} (t1 : 29 ≤ t) (t2 : t ≤ 36) (m1 : 2^23 ≤ M) (m2 : M < 2^24) :
    Spaced t M ∨ smallDeep t M = true := by
  interval_cases t
  · exact cover29 m1 m2
  · exact cover30 m1 m2
  · exact piece_sound (by norm_num) small_31 (by norm_num) m1 m2 m2
  · exact piece_sound (by norm_num) small_32 (by norm_num) m1 m2 m2
  · exact piece_sound (by norm_num) small_33 (by norm_num) m1 m2 m2
  · exact piece_sound (by norm_num) small_34 (by norm_num) m1 m2 m2
  · exact piece_sound (by norm_num) small_35 (by norm_num) m1 m2 m2
  · exact piece_sound (by norm_num) small_36 (by norm_num) m1 m2 m2

/-- **The small branch.** Every input `M/2^t` of `2^-13 ≤ x < 2^-5` outside the table rounds correctly. -/
theorem small_rounds {t M : ℕ} (t1 : 29 ≤ t) (t2 : t ≤ 36) (m1 : 2^23 ≤ M) (m2 : M < 2^24)
    (hH : (hardSmallList t).contains M = false) :
    Rounds (Real.sin (π*(M/2^t))/(π*(M/2^t))) (smallBody (word t M)) := by
  rcases small_cover t1 t2 m1 m2 with s | d
  · exact spaced_rounds t1 t2 m1 m2 s
  · unfold smallDeep at d
    rw [hH, Bool.false_or] at d
    exact smallOk_sound t1 t2 m1 m2 d

/-- **The table words of the small branch** round correctly. -/
theorem hard_small_rounds {e : ℕ × ℕ × ℕ} (he : e ∈ hardSmall) :
    Rounds (Real.sin (π*(e.2.1/2^e.1))/(π*(e.2.1/2^e.1))) (BitVec.ofNat 32 e.2.2) := by
  have r : 29 ≤ e.1 ∧ e.1 ≤ 36 ∧ 2^23 ≤ e.2.1 ∧ e.2.1 < 2^24 := by
    have k : hardSmall.all (fun e => decide (29 ≤ e.1 ∧ e.1 ≤ 36 ∧ 2^23 ≤ e.2.1 ∧ e.2.1 < 2^24)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp k e he)
  exact hardSmall_sound r.1 r.2.1 r.2.2.1 r.2.2.2 (List.all_eq_true.mp hard_small_ok e he)

end AsIfReal.TrigSinc
