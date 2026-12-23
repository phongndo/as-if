import AsIfReal.Log1pDivMakes
import AsIfReal.Erfcf


/-! `as_if_log1p_div_xf_cr` below `2^-14`: the cubic Taylor polynomial, with three words that are rounded once. -/

namespace AsIfReal.Log1pDiv
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid Real AsIfReal.Sigmoid1 AsIfReal.Softsign
open AsIfReal.Softplus (Rel rel_word)
open AsIf.Log1pDiv

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

variable {x : W}

/-- A product by `-2^-j` is exact if the input is a multiple of `2^j` units. -/
theorem shrink {q : W} {j : ℕ} (fx : finite x) (fq : finite q) (hq : val q = -2^(149-j)) (j0 : 1 ≤ j) (j1 : j ≤ 2) (d : (2^j : ℤ) ∣ val x) :
    finite (fmul q x) ∧ real (fmul q x) = -(real x/2^j) := by
  obtain ⟨c, hc⟩ := d
  obtain ⟨m, s, e, m1, m2, s1⟩ := mantissa fx
  have J : (0:ℤ) < 2^j := by positivity
  have na : (val x).natAbs = 2^j*c.natAbs := by rw [hc, Int.natAbs_mul, Int.natAbs_pow]; rfl
  have fit : Fits F (-c) := by
    rw [na] at e
    rcases Nat.lt_or_ge s j with g | g
    · refine fits_of c.natAbs 0 (by simp) ?_ (by decide)
      have : 2^s*(2^(j-s)*c.natAbs) = 2^s*m := by rw [← Nat.mul_assoc, ← pow_add, show s + (j-s) = j by omega, e, Nat.mul_comm]
      have := Nat.eq_of_mul_eq_mul_left (by positivity) this
      have : c.natAbs ≤ 2^(j-s)*c.natAbs := Nat.le_mul_of_pos_left _ (by positivity)
      omega
    · refine fits_of m (s-j) ?_ (by omega) (by omega)
      have : 2^j*(m*2^(s-j)) = 2^j*c.natAbs := by rw [e, ← Nat.mul_left_comm, ← pow_add, show j + (s-j) = s by omega]
      have := Nat.eq_of_mul_eq_mul_left (by positivity) this
      rw [Int.natAbs_neg]; omega
  have T : (2:ℤ)^149 = 2^(149-j)*2^j := by rw [← pow_add]; congr 1; omega
  obtain ⟨f, v⟩ := mul_exact (y := -c) fq fx (by rw [hc, hq, T]; ring) fit
  refine ⟨f, ?_⟩
  change real (mul _ x) = _
  unfold real
  rw [v, hc]; push_cast; field_simp

theorem quarter_word : finite (fneg 0x3e800000#32) ∧ val (fneg 0x3e800000#32) = -2^(149-2) :=
  ⟨by unfold finite; decide +kernel, by decide +kernel⟩
theorem half_word : finite (fneg 0x3f000000#32) ∧ val (fneg 0x3f000000#32) = -2^(149-1) :=
  ⟨by unfold finite; decide +kernel, by decide +kernel⟩

/-- The polynomial of the C code. -/
noncomputable def taylor (X : ℝ) : ℝ := X^2*(1/3 - X/4)

/-- The Taylor polynomial is close to the function. -/
theorem taylor_near {X : ℝ} (X0 : X ≠ 0) (h : |X| ≤ 1/2^14) : |1 - X/2 + taylor X - quot X| ≤ 0.2001*X^4 := by
  refine quot_near X0 ?_
  have A := abs_nonneg X
  have s := abs_log_sub_add_sum_range_le (x := -X) (by rw [abs_neg]; linarith) 5
  rw [abs_neg, sub_neg_eq_add] at s
  have x4 : X^4 = |X|^4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
  have t : |X|^(5+1)/(1 - |X|) ≤ 0.0001*X^4*|X| := by
    rw [div_le_iff₀ (by linarith), x4, pow_succ, pow_succ]
    calc |X|^4*|X| *|X| ≤ |X|^4*|X| *(1/2^14) := by gcongr
      _ ≤ |X|^4*|X| *(0.0001*(1 - |X|)) := by gcongr; norm_num at h ⊢; linarith
      _ = _ := by ring
  have f : |X^5/5| = 0.2*X^4*|X| := by rw [abs_div, abs_pow, x4, abs_of_pos (by norm_num : (0:ℝ) < 5)]; ring
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = ∑ i ∈ Finset.range 5, (-X)^(i+1)/((i:ℝ)+1) + log (1 + X) := ⟨_, rfl⟩
  rw [← hρ] at s
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hρ
  have e : X*(1 - X/2 + taylor X) - log (1 + X) = -(X^5/5 + ρ) := by rw [hρ]; unfold taylor; push_cast; ring
  rw [e, abs_neg]
  refine (abs_add_le _ _).trans ?_
  have := s.trans t
  rw [f]; linarith

/-- **The result before the last rounding**, for the smallest inputs. -/
theorem low_near (fx : finite x) (lo : 1/2^25 ≤ |real x|) (hi : |real x| ≤ 1/2^14) (d : (2^2 : ℤ) ∣ val x) :
    ∃ V, Nearest V (low x) ∧ |V - quot (real x)| ≤ 1/2^69 + 0.2001*real x^4 := by
  obtain ⟨fq, rq⟩ := shrink fx quarter_word.1 quarter_word.2 (by norm_num) (by norm_num) d
  obtain ⟨fh, rh⟩ := shrink fx half_word.1 half_word.2 (by norm_num) (by norm_num) (dvd_trans (by norm_num) d)
  have one : finite 0x3f800000#32 ∧ real 0x3f800000#32 = 1 := Sigmoid1.one_word
  have T := taylor_near (abs_pos.mp (lt_of_lt_of_le (by positivity) lo)) hi
  obtain ⟨os, es⟩ := Logit.square_ok fx (le_trans (by norm_num) lo) (hi.trans (by norm_num))
  generalize hX : real x = X at *
  have b := abs_le.mp hi
  have X2 : X^2 ≤ 1/2^28 := by rw [← sq_abs]; calc |X|^2 ≤ (1/2^14)^2 := by gcongr
                                              _ = _ := by norm_num
  have X2' : 1/2^50 ≤ X^2 := by rw [← sq_abs]; calc (1:ℝ)/2^50 = (1/2^25)^2 := by norm_num
                                                _ ≤ _ := by gcongr
  -- The first two terms.
  have ol := two_real one.1 fh (by
    rw [one.2, rh, abs_one, abs_neg, pow_one, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]; norm_num at hi ⊢; linarith)
  rw [one.2, rh, pow_one] at ol
  change Ok (line x) ∧ dv (line x) = _ at ol
  obtain ⟨ol, el⟩ := ol
  -- The others.
  have W0 : (0.333:ℝ) ≤ 1/3 + -(X/2^2) := by norm_num at b ⊢; linarith [b.2]
  have W1 : 1/3 + -(X/2^2) ≤ (0.334:ℝ) := by norm_num at b ⊢; linarith [b.1]
  have a1 := Logit.fifth.2.addf (τ := 2.4) fq (by norm_num)
    (by rw [rq, abs_of_pos (show 0 < 1/3 + -(X/2^2) by linarith), abs_of_pos (by norm_num : (0:ℝ) < 1/3)]; norm_num at W0 ⊢; linarith)
    (by rw [rq, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 1/3), abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2^2)]; norm_num at hi ⊢; linarith)
    (by rw [rq, abs_of_pos (show 0 < 1/3 + -(X/2^2) by linarith), abs_of_pos (by norm_num : (0:ℝ) < 1/3)]; norm_num at W0 W1 ⊢; linarith)
  rw [rq] at a1
  have r1 : Rel (asif_df_2prod x x) (X^2) 0 := ⟨os, by rw [es]; simp⟩
  have P : 0 < X^2*(1/3 + -(X/2^2)) := mul_pos (lt_of_lt_of_le (by positivity) X2') (by linarith)
  have P1 : X^2*(1/3 + -(X/2^2)) ≤ 1/2^28*0.334 := by gcongr
  have m := r1.mul a1 (τ := 8.5) (by norm_num) (by norm_num) (by norm_num)
    (by rw [abs_of_pos P]
        calc (1:ℝ)/2^59 ≤ 1/2^50*0.333 := by norm_num
          _ ≤ _ := by gcongr)
    (by rw [abs_of_pos P]; exact P1.trans (by norm_num)) (by norm_num)
  change Rel (cubic x) _ _ at m
  have tay : X^2*(1/3 + -(X/2^2)) = taylor X := by unfold taylor; ring
  have m1 := (m.hi (by norm_num)).2
  have m2 := m.lo (by norm_num)
  have m3 := m.err
  rw [abs_of_pos P] at m1 m2 m3
  rw [tay] at m1 m2 m3 P1
  -- The words.
  obtain ⟨-, l2, l3⟩ := Rsqrt1p.ok_parts ol
  have dl : |dv (line x)| ≤ 1.0001 ∧ 0.9999 ≤ |dv (line x)| := by
    rw [el, abs_of_pos (by norm_num at b ⊢; linarith [b.2])]; constructor <;> norm_num at b ⊢ <;> linarith [b.1, b.2]
  have lp : 0 < real (line x).hi := by
    have := (abs_le.mp l3).2
    have e : dv (line x) = real (line x).hi + real (line x).lo := rfl
    rw [abs_of_pos (show 0 < dv (line x) by rw [el]; norm_num at b ⊢; linarith [b.2])] at this dl
    norm_num at this dl ⊢; linarith [dl.2]
  have t1 := abs_add_le (real (line x).lo) (real (cubic x).hi)
  have l4 : |real (line x).lo| ≤ 1.0001/2^23 := l3.trans (by calc 1/2^23*|dv (line x)| ≤ 1/2^23*1.0001 := by gcongr; exact dl.1
                                                            _ = _ := by ring)
  have m4 : |real (cubic x).hi| ≤ 0.02/2^23 := m1.trans (by norm_num at P1 ⊢; linarith)
  have m5 : |real (cubic x).lo| ≤ 0.02/2^46 := m2.trans (by norm_num at P1 ⊢; linarith)
  obtain ⟨oj, ej⟩ := two_real ol.lo m.ok.hi (by
    refine (add_le_add l4 m4).trans (by norm_num))
  change Ok (join x) at oj
  change dv (join x) = _ at ej
  obtain ⟨j1, -, j3⟩ := Rsqrt1p.ok_parts oj
  rw [ej] at j1 j3
  have s1 : |real (line x).lo + real (cubic x).hi| ≤ 1.0301/2^23 := t1.trans ((add_le_add l4 m4).trans (by norm_num))
  have j1 : |real (join x).hi| ≤ 1.04/2^23 := j1.trans (by norm_num [-abs_nonneg] at s1 ⊢; linarith)
  have j3 : |real (join x).lo| ≤ 1.04/2^46 := j3.trans (by norm_num [-abs_nonneg] at s1 ⊢; linarith)
  have t2 := abs_add_le (real (join x).lo) (real (cubic x).lo)
  obtain ⟨fr, er⟩ := add_real oj.lo m.ok.lo (by refine t2.trans ((add_le_add j3 m5).trans (by norm_num)))
  have nr := AsIfReal.Softsign.abs_near er
  have r0 : |real (fadd (join x).lo (cubic x).lo)| ≤ 1.1/2^46 := by norm_num [-abs_nonneg] at nr t2 j3 m5 ⊢; linarith
  have hh : 0.99 ≤ |real (line x).hi| := by have := dl.2; norm_num [-abs_nonneg] at l2 this ⊢; linarith
  have hh' : |real (line x).hi| ≤ 1.01 := by
    have := (Rsqrt1p.ok_parts ol).1; have := dl.1; norm_num [-abs_nonneg] at *; linarith
  have N := Erf.rto_nearest ol.hi oj.hi fr (by norm_num [-abs_nonneg] at j1 r0 hh ⊢; linarith) (hh'.trans (by norm_num)) (by
    rw [abs_of_pos lp] at hh
    have := (abs_le.mp j1).1; have := (abs_le.mp r0).1
    norm_num at *; linarith)
  refine ⟨_, N, ?_⟩
  have split : real (line x).hi + real (join x).hi + real (fadd (join x).lo (cubic x).lo) - quot X =
      (real (fadd (join x).lo (cubic x).lo) - (real (join x).lo + real (cubic x).lo)) + (dv (cubic x) - taylor X) +
        (1 - X/2 + taylor X - quot X) := by
    have e1 : dv (line x) = real (line x).hi + real (line x).lo := rfl
    have e2 : dv (join x) = real (join x).hi + real (join x).lo := rfl
    have e3 : dv (cubic x) = real (cubic x).hi + real (cubic x).lo := rfl
    linarith
  rw [split]
  have u1 := abs_add_le (real (fadd (join x).lo (cubic x).lo) - (real (join x).lo + real (cubic x).lo) + (dv (cubic x) - taylor X))
    (1 - X/2 + taylor X - quot X)
  have u2 := abs_add_le (real (fadd (join x).lo (cubic x).lo) - (real (join x).lo + real (cubic x).lo)) (dv (cubic x) - taylor X)
  have u3 : |dv (cubic x) - taylor X| ≤ 1/2^74 := m3.trans (by norm_num at P1 ⊢; linarith)
  have u4 : 1/2^24*|real (fadd (join x).lo (cubic x).lo)| ≤ 1.1/2^70 := by norm_num [-abs_nonneg] at r0 ⊢; linarith
  have u5 : (1.1:ℝ)/2^70 + 1/2^74 ≤ 1/2^69 := by norm_num
  linarith

end AsIfReal.Log1pDiv
