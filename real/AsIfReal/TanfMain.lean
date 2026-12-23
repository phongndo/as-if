import AsIf.MathCore.TanfBin
import AsIfReal.TanfRound
import AsIfReal.TanfCode
import AsIfReal.TrigPi

/-!
A swept binade gives the correctly rounded result for all inputs that are not on its list.
-/

namespace AsIfReal.Tanf
open Real AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIf.Tanf AsIf.Trig Softsign AsIfReal.Trig.Reduce

set_option maxRecDepth 10000
set_option exponentiation.threshold 6000

/-! ### The angle -/

theorem half_pi : |π/2 - (P:ℝ)/2^331| ≤ 1/2^321 := by
  have h := Trig.pi_near
  have e : ((Trig.piT : ℚ):ℝ) = 2*((P:ℝ)/2^331) := by unfold Trig.piT P; push_cast; ring
  rw [e] at h
  have a := abs_le.mp h
  rw [abs_le]; constructor <;> linarith

theorem ang_near (flip : Bool) {z K : ℤ} {t : ℕ} (hK : |(K:ℝ)| ≤ 2^129) :
    |ang flip (z*2^(296+t) - K*(2*P)) - (z*(2^t/2^35) - K*π)| ≤ 1/2^190 := by
  have h := half_pi
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = π/2 - (P:ℝ)/2^331 := ⟨_, rfl⟩
  rw [← hδ] at h
  have e : ang false (z*2^(296+t) - K*(2*P)) - (z*(2^t/2^35) - K*π) = 2*K*δ := by
    unfold ang; rw [Bool.cond_false, hδ, pow_add]; push_cast; ring
  have b : |2*K*δ| ≤ 2^130*(1/2^321) := by
    rw [abs_mul, abs_mul, abs_two]
    calc 2*|(K:ℝ)| * |δ| ≤ 2*2^129*(1/2^321) := by gcongr
      _ = _ := by norm_num
  cases flip with
  | false => rw [e]; exact b.trans (by norm_num)
  | true =>
    have e2 : ang true (z*2^(296+t) - K*(2*P)) = ang false (z*2^(296+t) - K*(2*P)) + δ := by
      unfold ang; rw [Bool.cond_false, Bool.cond_true, hδ]; ring
    rw [e2, add_sub_right_comm, e]
    exact (abs_add_le _ _).trans ((add_le_add b h).trans (by norm_num))

theorem cos_low {y : ℝ} (y0 : 0 ≤ y) (y1 : y ≤ π/2 - 1/2^32) : 1/2^33 ≤ cos y := by
  have h := mul_le_sin (x := π/2 - y) (by linarith) (by linarith)
  rw [sin_pi_div_two_sub] at h
  have p : 1/2 ≤ 2/π := by rw [div_le_div_iff₀ (by norm_num) pi_pos]; linarith [pi_lt_four]
  have : 1/2*(1/2^32) ≤ 2/π*(π/2-y) := mul_le_mul p (by linarith) (by positivity) (by positivity)
  linarith

theorem tan_shift {y e : ℝ} (y0 : 0 ≤ y) (y1 : y ≤ π/2 - 1/2^32) (h : |e - y| ≤ 1/2^190) : |tan e - tan y| ≤ 1/2^123 := by
  have c1 := cos_low y0 y1
  have a := abs_le.mp h
  have c2 : 1/2^34 ≤ cos e := by
    have := abs_le.mp ((abs_cos_sub_cos_le e y).trans h)
    linarith
  have p1 : 0 < cos y := by linarith
  have p2 : 0 < cos e := by linarith
  have d : tan e - tan y = sin (e-y)/(cos e*cos y) := by
    rw [tan_eq_sin_div_cos, tan_eq_sin_div_cos, sin_sub, div_sub_div _ _ p2.ne' p1.ne']
  rw [d, abs_div, abs_of_pos (mul_pos p2 p1), div_le_iff₀ (mul_pos p2 p1)]
  have s : |sin (e-y)| ≤ 1/2^190 := abs_sin_le_abs.trans h
  have : 1/2^34*(1/2^33) ≤ cos e*cos y := mul_le_mul c2 c1 (by positivity) p2.le
  linarith

/-- Every angle lies in one of the arcs or in a tail. -/
theorem arc_of {φ : ℤ} (lo : 2^300 ≤ φ) (hi : φ ≤ P - 2^300) : ∃ (flip : Bool) (s d : ℕ), s ≤ 14 ∧ (d:ℤ) = cond flip (P-φ) φ ∧
    (s < 14 → P/2^(s+2) ≤ d ∧ d ≤ P/2^(s+1)) ∧ (s = 14 → d ≤ P/2^14 ∧ 2^300 ≤ d) := by
  have find : ∀ (n d : ℕ), d ≤ P/2 → d ≤ P/2^(n+1) ∨ ∃ s < n, P/2^(s+2) ≤ d ∧ d ≤ P/2^(s+1) := by
    intro n d h
    induction n with
    | zero => left; simpa using h
    | succ n ih =>
      rcases ih with h | ⟨s, a, b⟩
      · rcases le_total d (P/2^(n+2)) with c | c
        · exact .inl c
        · exact .inr ⟨n, by omega, c, h⟩
      · exact .inr ⟨s, by omega, b⟩
  have go : ∀ (flip : Bool) (d : ℕ), (d:ℤ) = cond flip (P-φ) φ → 2^300 ≤ d → d ≤ P/2 → ∃ (flip : Bool) (s d : ℕ), s ≤ 14 ∧ (d:ℤ) = cond flip (P-φ) φ ∧
      (s < 14 → P/2^(s+2) ≤ d ∧ d ≤ P/2^(s+1)) ∧ (s = 14 → d ≤ P/2^14 ∧ 2^300 ≤ d) := by
    intro flip d e l u
    rcases find 13 d u with h | ⟨s, a, b⟩
    · exact ⟨flip, 14, d, le_rfl, e, fun h => absurd h (lt_irrefl _), fun _ => ⟨h, l⟩⟩
    · exact ⟨flip, s, d, by omega, e, fun _ => b, fun h => absurd h (by omega)⟩
  by_cases c : φ ≤ (P/2 : ℕ)
  · exact go false φ.toNat (by rw [Bool.cond_false]; omega) (by omega) (by omega)
  · exact go true (P-φ).toNat (by rw [Bool.cond_true]; omega) (by omega) (by omega)

/-- The magnitude of the input and the number of half turns: `σ*x - K*π` lies between 0 and `π/2`. -/
theorem quadrants {x τ : ℝ} {k : ℤ} (h : x = k*(π/2) + τ) : ∃ (neg : Bool) (K : ℤ), |K| ≤ |k| + 1 ∧
    cond neg (-x) x - K*π = cond (decide (k%2 = 1)) (π/2 - |τ|) |τ| ∧ cond neg (-tan x) (tan x) = tan (cond neg (-x) x - K*π) := by
  have T (neg : Bool) (K : ℤ) : cond neg (-tan x) (tan x) = tan (cond neg (-x) x - K*π) := by
    rw [tan_sub_int_mul_pi]; cases neg <;> simp
  by_cases o : k%2 = 1
  · obtain ⟨m, hm⟩ : ∃ m, k = 2*m+1 := ⟨k/2, by omega⟩
    rw [decide_eq_true o, Bool.cond_true]
    rcases le_total 0 τ with s | s
    · refine ⟨true, -(m+1), ?_, ?_, T _ _⟩
      · rw [abs_neg]; have := abs_cases k; have := abs_cases (m+1); omega
      · rw [Bool.cond_true, h, hm, abs_of_nonneg s]; push_cast; ring
    · refine ⟨false, m, ?_, ?_, T _ _⟩
      · have := abs_cases k; have := abs_cases m; omega
      · rw [Bool.cond_false, h, hm, abs_of_nonpos s]; push_cast; ring
  · obtain ⟨m, hm⟩ : ∃ m, k = 2*m := ⟨k/2, by omega⟩
    rw [decide_eq_false o, Bool.cond_false]
    rcases le_total 0 τ with s | s
    · refine ⟨false, m, ?_, ?_, T _ _⟩
      · have := abs_cases k; have := abs_cases m; omega
      · rw [Bool.cond_false, h, hm, abs_of_nonneg s]; push_cast; ring
    · refine ⟨true, -m, ?_, ?_, T _ _⟩
      · rw [abs_neg]; have := abs_cases k; have := abs_cases m; omega
      · rw [Bool.cond_true, h, hm, abs_of_nonpos s]; push_cast; ring

/-! ### The constants -/

def lowQ (g b : ℚ) : ℚ := (80.01+g)/(1-b^2/6) + (29.01+g*b^2)/(1-b^2/2) + 16
def highQ (g a b w : ℚ) : ℚ := 27.01/(1-b^2/6) + 3.38/(a*(1-a^2/6)) + g/((1-b^2/6)*w) + 29.01/w + 16
def gQ (i : ℕ) : ℚ := [0, 2.1, 10.4].getD i 0
/-- The ends of arc `s`. -/
def endA (s : ℕ) : ℚ := if s < 14 then 3.1415/2^(s+3) else 0
def endB (s : ℕ) : ℚ := if s = 0 then 0.79 else if s < 14 then 3.1416/2^(s+2) else 3.1416/2^15
def cosQ (s : ℕ) : ℚ := if s = 0 then 0.702 else 1 - endB s^2/2

/-- The constants of the sweep are larger than the bounds. -/
theorem consts : ∀ i < 3, ∀ s < 15, (endA s ≤ 2/83 → lowQ (gQ i) (min (endB s) (2/83)) + 1/8 ≤ ((errs.getD i []).getD s 0 : ℕ)) ∧
    (2/83 ≤ endB s → highQ (gQ i) (max (endA s) (2/83)) (endB s) (cosQ s) + 1/8 ≤ ((errs.getD i []).getD s 0 : ℕ)) ∧
    0 ≤ gQ i ∧ 0 < cosQ s ∧ endB s ≤ 0.79 ∧ 93 ≤ (errs.getD i []).getD s 0 ∧ (errs.getD i []).getD s 0 ≤ 2^10 := by decide +kernel

theorem sin_low {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 0.79) : θ*(1-θ^2/6) ≤ sin θ := by
  have := sin_big (t := θ) (by rw [abs_of_nonneg h0]; exact h1)
  rwa [abs_of_nonneg h0, abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_gt_three]))] at this

theorem relErr_low {g θ b : ℝ} (g0 : 0 ≤ g) (h0 : 0 < θ) (h1 : θ ≤ b) (b1 : b ≤ 2/83) :
    relErr g θ ≤ (80.01+g)/(1-b^2/6) + (29.01+g*b^2)/(1-b^2/2) + 16 := by
  have s := sin_low h0.le (by linarith)
  have b2 : b^2 ≤ (2/83)^2 := by gcongr; linarith
  have t2 : θ^2 ≤ b^2 := by gcongr
  have u : 0 < 1-b^2/6 := by linarith [show ((2:ℝ)/83)^2 ≤ 1 by norm_num]
  have w : 0 < 1-b^2/2 := by linarith [show ((2:ℝ)/83)^2 ≤ 1 by norm_num]
  have c : 1-b^2/2 ≤ cos θ := by linarith [one_sub_sq_div_two_le_cos (x := θ)]
  have sp : 0 < sin θ := lt_of_lt_of_le (mul_pos h0 (by linarith)) s
  have sθ : sin θ ≤ θ := sin_le h0.le
  unfold relErr
  rw [ite_eq_left (h1.trans b1)]
  have e1 : (80.01+g)*θ/sin θ ≤ (80.01+g)/(1-b^2/6) := by
    rw [div_le_div_iff₀ sp u, mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ s) (by linarith)
    gcongr
  have e2 : (29.01+g*θ*sin θ)/cos θ ≤ (29.01+g*b^2)/(1-b^2/2) := by
    have : g*θ*sin θ ≤ g*b^2 := by
      rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ g0
      calc θ*sin θ ≤ θ*θ := by gcongr
        _ = θ^2 := by ring
        _ ≤ _ := t2
    gcongr
  linarith

theorem relErr_high {g θ a b w : ℝ} (g0 : 0 ≤ g) (big : ¬ θ ≤ 2/83) (a0 : 2/83 ≤ a) (h0 : a ≤ θ) (h1 : θ ≤ b) (b1 : b ≤ 0.79) (w0 : 0 < w) (hw : w ≤ cos θ) :
    relErr g θ ≤ 27.01/(1-b^2/6) + 3.38/(a*(1-a^2/6)) + g/((1-b^2/6)*w) + 29.01/w + 16 := by
  have θ0 : 0 < θ := by linarith
  have s := sin_low θ0.le (h1.trans b1)
  have b2 : b^2 ≤ 0.79^2 := by gcongr; linarith
  have t2 : θ^2 ≤ b^2 := by gcongr
  have a2 : a^2 ≤ 0.79^2 := by gcongr; linarith
  have u : 0 < 1-b^2/6 := by linarith [show (0.79:ℝ)^2 ≤ 1 by norm_num]
  have ua : 0 < a*(1-a^2/6) := mul_pos (by linarith) (by linarith [show (0.79:ℝ)^2 ≤ 1 by norm_num])
  have sp : 0 < sin θ := lt_of_lt_of_le (mul_pos θ0 (by linarith)) s
  have cp : 0 < cos θ := lt_of_lt_of_le w0 hw
  have sa : a*(1-a^2/6) ≤ sin θ := (sin_low (by linarith) (by linarith)).trans
    (sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_gt_three]) (by linarith [pi_gt_three]) h0)
  have one := sin_sq_add_cos_sq θ
  have e1 : θ/sin θ ≤ 1/(1-b^2/6) := by
    rw [div_le_div_iff₀ sp u, one_mul]; refine le_trans ?_ s; gcongr
  have e2 : 3.38/sin θ ≤ 3.38/(a*(1-a^2/6)) := by gcongr
  have e3 : 29.01/cos θ ≤ 29.01/w := by gcongr
  have e4 : g*(θ/sin θ)*(1/cos θ) ≤ g/((1-b^2/6)*w) := by
    calc g*(θ/sin θ)*(1/cos θ) ≤ g*(1/(1-b^2/6))*(1/w) := by gcongr
      _ = _ := by field_simp
  have e : ∀ A : ℝ, (27.01*θ + 3.38 + g*θ*cos θ)/sin θ + (29.01 + g*θ*sin θ)/cos θ + A = 27.01*(θ/sin θ) + 3.38/sin θ + 29.01/cos θ + g*(θ/sin θ)*(1/cos θ) + A := by
    intro A
    have : g*(θ/sin θ)*(1/cos θ) = g*θ*cos θ/sin θ + g*θ*sin θ/cos θ := by
      field_simp; rw [add_comm, one, mul_one]
    rw [this]; ring
  unfold relErr
  rw [ite_eq_right big, e]
  have e1 := mul_le_mul_of_nonneg_left e1 (show (0:ℝ) ≤ 27.01 by norm_num)
  rw [mul_one_div] at e1
  linarith

theorem relErr_mono {g G θ : ℝ} (h : g ≤ G) (h0 : 0 < θ) (h1 : θ ≤ 0.79) : relErr g θ ≤ relErr G θ := by
  have sp : 0 < sin θ := lt_of_lt_of_le (mul_pos h0 (by nlinarith)) (sin_low h0.le h1)
  have cp : 0 < cos θ := by linarith [cos_big (t := θ) (by rw [abs_of_pos h0]; exact h1)]
  unfold relErr
  split <;> gcongr

/-- **The error of the C code in each arc.** -/
theorem relErr_le {i s : ℕ} (hi : i < 3) (hs : s < 15) {g θ : ℝ} (g1 : g ≤ gQ i) (θ0 : 0 < θ) (hA : (endA s : ℝ) ≤ θ) (hB : θ ≤ endB s) :
    relErr g θ + 1/8 ≤ ((errs.getD i []).getD s 0 : ℕ) := by
  obtain ⟨low, high, gp, cp, b1, -, -⟩ := consts i hi s hs
  have gp : (0:ℝ) ≤ gQ i := by exact_mod_cast gp
  have cp : (0:ℝ) < cosQ s := by exact_mod_cast cp
  have b1' : (endB s:ℝ) ≤ 0.79 := by have := (Rat.cast_le (K := ℝ)).mpr b1; push_cast at this; exact this
  refine le_trans (add_le_add (relErr_mono g1 θ0 (hB.trans b1')) le_rfl) ?_
  by_cases c : θ ≤ 2/83
  · have l := low (by have : (endA s:ℝ) ≤ ((2/83 : ℚ):ℝ) := by push_cast; linarith
                      exact_mod_cast this)
    have m : θ ≤ ((min (endB s) (2/83) : ℚ):ℝ) := by rw [Rat.cast_min]; exact le_min hB (by push_cast; exact c)
    have m2 : ((min (endB s) (2/83) : ℚ):ℝ) ≤ 2/83 := by rw [Rat.cast_min]; exact (min_le_right _ _).trans (by push_cast; exact le_rfl)
    have l := (Rat.cast_le (K := ℝ)).mpr l
    refine le_trans (add_le_add (relErr_low gp θ0 m m2) le_rfl) ?_
    unfold lowQ at l
    generalize min (endB s) (2/83) = b at *
    push_cast at l ⊢
    exact l
  · have h := high (by have : ((2/83 : ℚ):ℝ) ≤ endB s := by push_cast; linarith
                       exact_mod_cast this)
    have a0 : (2:ℝ)/83 ≤ ((max (endA s) (2/83) : ℚ):ℝ) := by rw [Rat.cast_max]; exact le_trans (by push_cast; exact le_rfl) (le_max_right _ _)
    have a1 : ((max (endA s) (2/83) : ℚ):ℝ) ≤ θ := by rw [Rat.cast_max]; exact max_le hA (by push_cast; linarith)
    have w : (cosQ s:ℝ) ≤ cos θ := by
      unfold cosQ
      split
      · have := cos_big (t := θ) (by rw [abs_of_pos θ0]; exact hB.trans b1')
        push_cast; exact this
      · have := one_sub_sq_div_two_le_cos (x := θ)
        have : θ^2 ≤ (endB s:ℝ)^2 := by gcongr
        push_cast; linarith
    have h := (Rat.cast_le (K := ℝ)).mpr h
    refine le_trans (add_le_add (relErr_high gp c a0 a1 hB b1' cp w) le_rfl) ?_
    unfold highQ at h
    generalize max (endA s) (2/83) = a at *
    push_cast at h ⊢
    exact h

/-! ### One input -/

/-- The class of a binade. -/
theorem class_of {x : W} {t s : ℕ} (hi : x.toNat < 0x7f800000) (ht : x.toNat/2^23 = 115+t) (xt : real x ≤ 2^t/2^11) :
    ∃ i < 3, errOf t s = (errs.getD i []).getD s 0 ∧ argRel x ≤ gQ i ∧ argAbs x*2^111 ≤ extOf t ∧ extOf t ≤ 2^54 := by
  unfold errOf extOf
  by_cases c1 : t < 11
  · have l : x.toNat < 0x3f490fdb := by omega
    refine ⟨0, by decide, by rw [show Nat.blt t 11 = true from Nat.blt_eq.mpr c1]; rfl, ?_, ?_, by rw [show Nat.blt t 11 = true from Nat.blt_eq.mpr c1, Bool.cond_true]; decide⟩
    · unfold argRel; rw [ite_eq_left l]; norm_num [gQ]
    · unfold argAbs; rw [ite_eq_left l, zero_mul]; exact Nat.cast_nonneg _
  have b1 : Nat.blt t 11 = false := Bool.eq_false_iff.mpr fun h => c1 (Nat.blt_eq.mp h)
  by_cases c2 : t < 27
  · have l : x.toNat < 0x47000000 := by omega
    have b2 : Nat.blt t 27 = true := Nat.blt_eq.mpr c2
    refine ⟨1, by decide, by rw [b1, b2]; rfl, ?_, ?_, ?_⟩
    · unfold argRel; rw [ite_eq_left l]; split <;> norm_num [gQ]
    · rw [b1, b2, Bool.cond_false, Bool.cond_true]
      unfold argAbs; rw [ite_eq_left l]
      split
      · rw [zero_mul]; exact Nat.cast_nonneg _
      · push_cast
        rw [show (2:ℝ)^(t+28) = 2^t/2^11/2^72*2^111 by rw [pow_add]; ring]
        gcongr
    · rw [b1, b2, Bool.cond_false, Bool.cond_true]
      exact Nat.pow_le_pow_right (by decide) (by omega)
  · have l : ¬ x.toNat < 0x47000000 := by omega
    have l' : ¬ x.toNat < 0x3f490fdb := by omega
    have b2 : Nat.blt t 27 = false := Bool.eq_false_iff.mpr fun h => c2 (Nat.blt_eq.mp h)
    refine ⟨2, by decide, by rw [b1, b2]; rfl, ?_, ?_, by rw [b1, b2, Bool.cond_false, Bool.cond_false]; decide⟩
    · unfold argRel; rw [ite_eq_right l', ite_eq_right l]; norm_num [gQ]
    · unfold argAbs; rw [ite_eq_right l', ite_eq_right l, b1, b2]; norm_num

/-- The input is `X*2^(t-35)` with `t` and `X` from its word. -/
theorem input_real {x : W} {t : ℕ} (ht : x.toNat/2^23 = 115+t) (hi : x.toNat < 0x7f800000) : real x = ((2^23 + x.toNat%2^23 : ℕ):ℝ)*(2^t/2^35) := by
  have c := val_code x
  rw [Nat.mod_eq_of_lt (by omega)] at c
  have e : val x = (value F.n x.toNat : ℤ) := by have := c.2.1 (by omega); omega
  have v : value F.n x.toNat = (2^23 + x.toNat%2^23)*2^(114+t) := by
    rw [value_fields (by omega), ht, show 115+t-1 = 114+t by omega]
  unfold real
  rw [e, v]
  generalize 2^23 + x.toNat%2^23 = X
  push_cast
  rw [show (2:ℝ)^149 = 2^35*2^114 by norm_num, pow_add]
  field_simp

set_option maxHeartbeats 2000000 in
theorem swept_rounds {t : ℕ} {skip : List ℕ} {x : W} (S : Swept t skip) (lo : 0x39800000 ≤ x.toNat) (hi : x.toNat < 0x7f800000)
    (ht : x.toNat/2^23 = 115+t) (out : 2^23 + x.toNat%2^23 ∉ skip) : Rounds (tan (real x)) (tanBody x) := by
  obtain ⟨k, τ, hx, t0, t1, ok, near⟩ := pair_near lo hi
  have rx := input_real ht hi
  have t139 : t < 140 := by omega
  obtain ⟨X, hX⟩ : ∃ X, X = 2^23 + x.toNat%2^23 := ⟨_, rfl⟩
  have X0 : 2^23 ≤ X := by omega
  have X1 : X < 2^24 := by omega
  rw [← hX] at rx out
  have two : (1:ℝ) ≤ 2 := by norm_num
  have x0 : 0 ≤ real x := by rw [rx]; positivity
  have xt : real x ≤ 2^t/2^11 := by
    have : (X:ℝ) ≤ 2^24 := by exact_mod_cast X1.le
    rw [rx]
    calc (X:ℝ)*(2^t/2^35) ≤ 2^24*(2^t/2^35) := by gcongr
      _ = _ := by ring
  have x1 : real x ≤ 2^128 := by
    refine xt.trans ?_
    have : (2:ℝ)^t ≤ 2^139 := pow_le_pow_right₀ two (by omega)
    rw [div_le_iff₀ (by positivity)]; linarith
  have p3 := pi_gt_d4
  have p4 := pi_lt_d4
  -- the angle
  obtain ⟨neg, K, hK, hy, hT⟩ := quadrants hx
  obtain ⟨y, ey⟩ : ∃ y, y = cond neg (-real x) (real x) - K*π := ⟨_, rfl⟩
  rw [← ey] at hy hT
  obtain ⟨θ, eθ⟩ : ∃ θ, θ = |τ| := ⟨_, rfl⟩
  rw [← eθ] at hy near t0 t1
  have K1 : |(K:ℝ)| ≤ 2^129 := by
    have k1 : |(k:ℝ)| ≤ 2^128 := by
      have : |(k:ℝ)*(π/2)| ≤ 2^128 + 1 := by
        rw [show (k:ℝ)*(π/2) = real x - τ by rw [hx]; ring]
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg x0, ← eθ]; linarith
      rw [abs_mul, abs_of_pos (by linarith : 0 < π/2)] at this
      nlinarith [abs_nonneg (k:ℝ)]
    have : (|K| : ℝ) ≤ |(k:ℝ)| + 1 := by exact_mod_cast hK
    linarith
  have y0 : 1/2^30 ≤ y := by rw [hy]; cases decide (k%2 = 1) <;> simp only [Bool.cond_true, Bool.cond_false] <;> linarith
  have y1 : y ≤ π/2 - 1/2^30 := by rw [hy]; cases decide (k%2 = 1) <;> simp only [Bool.cond_true, Bool.cond_false] <;> linarith
  obtain ⟨z, hz⟩ : ∃ z : ℤ, z = cond neg (-(X:ℤ)) X := ⟨_, rfl⟩
  have zX : z.natAbs = X := by rw [hz]; cases neg <;> simp
  have zx : cond neg (-real x) (real x) = z*(2^t/2^35) := by
    rw [hz, rx]; cases neg <;> simp only [Bool.cond_true, Bool.cond_false] <;> push_cast <;> ring
  rw [zx] at ey
  obtain ⟨φ, hφ⟩ : ∃ φ : ℤ, φ = z*2^(296+t) - K*(2*P) := ⟨_, rfl⟩
  have an : ∀ f, |ang f φ - y| ≤ 1/2^190 := fun f => by rw [hφ, ey]; exact ang_near f K1
  have hp := abs_le.mp half_pi
  have a0 := abs_le.mp (an false)
  have af : ang false φ = (φ:ℝ)/2^331 := by unfold ang; rw [Bool.cond_false]
  rw [af] at a0
  have φ0 : 2^300 ≤ φ := by
    have : ((2^300 : ℤ):ℝ) ≤ φ := by
      have : (1:ℝ)/2^31 ≤ φ/2^331 := by linarith
      rw [le_div_iff₀ (by positivity)] at this
      push_cast; linarith
    exact_mod_cast this
  have φ1 : φ ≤ P - 2^300 := by
    have : (φ:ℝ) ≤ ((P - 2^300 : ℤ):ℝ) := by
      have : (φ:ℝ)/2^331 ≤ P/2^331 - 1/2^31 := by linarith
      rw [← sub_nonneg] at this
      have e : (P:ℝ)/2^331 - 1/2^31 - φ/2^331 = (P - 2^300 - φ)/2^331 := by ring
      rw [e] at this
      have := mul_nonneg this (by positivity : (0:ℝ) ≤ 2^331)
      rw [div_mul_cancel₀ _ (by positivity)] at this
      push_cast; linarith
    exact_mod_cast this
  obtain ⟨fl, s, d, s14, hd, arc, last⟩ := arc_of φ0 φ1
  -- the arc in terms of the distance `θ`
  have dφ : (d:ℝ)/2^331 = (cond fl ((P:ℝ)/2^331 - (φ:ℝ)/2^331) ((φ:ℝ)/2^331) : ℝ) := by
    have : ((d:ℤ):ℝ) = ((cond fl (P-φ) φ : ℤ):ℝ) := by rw [hd]
    rw [Int.cast_natCast] at this
    rw [this]
    cases fl
    · simp only [Bool.cond_false]
    · simp only [Bool.cond_true]; push_cast; ring
  have dq (n : ℕ) : (π/2 - 1/2^321)/2^n - 1/2^331 ≤ ((P/2^n : ℕ):ℝ)/2^331 ∧ ((P/2^n : ℕ):ℝ)/2^331 ≤ (π/2 + 1/2^321)/2^n := by
    have f := floor_two P n
    have pn : (1:ℝ) ≤ 2^n := one_le_pow₀ two
    constructor
    · rw [sub_le_iff_le_add, ← add_div]
      have : (P:ℝ)/2^n/2^331 ≤ (((P/2^n : ℕ):ℝ) + 1)/2^331 := by gcongr; exact f.2
      refine le_trans ?_ this
      rw [div_right_comm]; gcongr; linarith
    · have : ((P/2^n : ℕ):ℝ)/2^331 ≤ (P:ℝ)/2^n/2^331 := by gcongr; exact f.1
      refine this.trans ?_
      rw [div_right_comm]; gcongr; linarith
  have dhalf : (d:ℝ)/2^331 ≤ 0.7855 := by
    have h : d ≤ P/2^1 := by
      by_cases c : s < 14
      · exact (arc c).2.trans (Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) (by omega)) (by positivity))
      · exact (last (by omega)).1.trans (Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) (by omega)) (by positivity))
    have : (d:ℝ)/2^331 ≤ ((P/2^1 : ℕ):ℝ)/2^331 := by gcongr
    have := (dq 1).2
    linarith
  have a0' := abs_le.mp (an false)
  rw [af] at a0'
  have θd : |θ - (d:ℝ)/2^331| ≤ 1/2^188 ∨ (s = 0 ∧ 0.785 ≤ θ) := by
    have far : 0.78 ≤ (d:ℝ)/2^331 → s = 0 := by
      intro h
      by_contra c
      have b : d ≤ P/2^2 := by
        by_cases c' : s < 14
        · exact (arc c').2.trans (Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) (by omega)) (by positivity))
        · exact (last (by omega)).1.trans (Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) (by omega)) (by positivity))
      have : (d:ℝ)/2^331 ≤ ((P/2^2 : ℕ):ℝ)/2^331 := by gcongr
      have := (dq 2).2
      linarith
    generalize decide (k%2 = 1) = o at hy
    cases o <;> cases fl <;> simp only [Bool.cond_true, Bool.cond_false] at hy dφ
    · left; rw [dφ, abs_le]; constructor <;> linarith
    · right; have : 0.78 ≤ (d:ℝ)/2^331 := by linarith
      exact ⟨far this, by linarith⟩
    · right; have : 0.78 ≤ (d:ℝ)/2^331 := by linarith
      exact ⟨far this, by linarith⟩
    · left; rw [dφ, abs_le]; constructor <;> linarith
  have p6 := pi_lt_d6
  have p7 := pi_gt_d6
  have hA : (endA s:ℝ) ≤ θ := by
    unfold endA
    split
    · rename_i c
      rcases θd with h | ⟨rfl, h⟩
      · have a := (dq (s+2)).1
        have b : ((P/2^(s+2) : ℕ):ℝ)/2^331 ≤ (d:ℝ)/2^331 := by gcongr; exact (arc c).1
        have u : (1:ℝ)/2^15 ≤ 1/2^(s+2) := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ two (by omega))
        have e1 : (π/2 - 1/2^321)/2^(s+2) = (π/2 - 1/2^321)*(1/2^(s+2)) := by ring
        have e2 : ((3.1415/2^(s+3) : ℚ):ℝ) = 1.57075*(1/2^(s+2)) := by push_cast; rw [pow_succ (2:ℝ) (s+2)]; ring
        have e3 : 0.00001*(1/2^15) ≤ (π/2 - 1/2^321 - 1.57075)*(1/2^(s+2)) := mul_le_mul (by linarith) u (by positivity) (by linarith)
        have := (abs_le.mp h).1
        rw [e1] at a
        rw [e2]; linarith
      · refine le_trans ?_ h; push_cast; norm_num
    · push_cast; linarith
  have hB : θ ≤ endB s := by
    unfold endB
    split
    · push_cast; exact t1
    · rename_i c0
      have h : |θ - (d:ℝ)/2^331| ≤ 1/2^188 := by rcases θd with h | h; exact h; exact absurd h.1 c0
      have h := (abs_le.mp h).2
      have go : ∀ n : ℕ, n ≤ 14 → d ≤ P/2^n → θ ≤ 1.5708*(1/2^n) := by
        intro n hn hd
        have a := (dq n).2
        have b : (d:ℝ)/2^331 ≤ ((P/2^n : ℕ):ℝ)/2^331 := by gcongr
        have u : (1:ℝ)/2^14 ≤ 1/2^n := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ two hn)
        have e1 : (π/2 + 1/2^321)/2^n = (π/2 + 1/2^321)*(1/2^n) := by ring
        have e3 : 0.000001*(1/2^14) ≤ (1.5708 - (π/2 + 1/2^321))*(1/2^n) := mul_le_mul (by linarith) u (by positivity) (by linarith)
        rw [e1] at a
        linarith
      split
      · rename_i c
        have := go (s+1) (by omega) (arc c).2
        push_cast
        rw [pow_succ (2:ℝ) (s+1)]
        refine this.trans (le_of_eq ?_); field_simp; norm_num
      · have := go 14 le_rfl (last (by omega)).1
        push_cast
        refine this.trans (le_of_eq ?_); norm_num
  obtain ⟨i, i3, hc, hg, hab, he⟩ := class_of (s := s) hi ht xt
  have θ0 : 0 < θ := by linarith
  have rel := relErr_le i3 (show s < 15 by omega) hg θ0 hA hB
  have cs := consts i i3 s (by omega)
  rw [← hc] at rel cs
  obtain ⟨-, -, -, -, -, c93, c10⟩ := cs
  -- the sweep
  have F : FarT ⟨fl, 0, 0, errOf t s, extOf t, 0⟩ φ := by
    have go : ∀ {A B : ℕ}, Clear t fl (errOf t s) (extOf t) A B skip → (A:ℤ) ≤ φ → φ ≤ B → FarT ⟨fl, 0, 0, errOf t s, extOf t, 0⟩ φ := by
      intro A B C l u
      rw [hφ] at l u ⊢
      rcases C z K (by rw [zX]; exact X0) (by rw [zX]; exact X1) l u with h | h
      · rw [zX] at h; exact absurd h out
      · exact h
    have c40 : errOf t s ≤ 2^16 := c10.trans (by decide)
    by_cases c : s < 14
    · obtain ⟨l, A, l14⟩ := S.arcs
      obtain ⟨p, ok⟩ := A.get s (by omega) fl
      rw [Nat.zero_add] at ok
      have C := arcF_spec ok c40 he (by unfold topOf; cases fl <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega)
      obtain ⟨b1, b2⟩ := arc c
      generalize P/2^(s+1) = B1 at *
      generalize P/2^(s+2) = B2 at *
      refine go C ?_ ?_ <;> cases fl <;> simp only [Bool.cond_true, Bool.cond_false] at hd ⊢ <;> omega
    · obtain rfl : s = 14 := by omega
      obtain ⟨b1, b2⟩ := last rfl
      have : ∃ d1 d2, tailOk t skip fl d1 d2 = true := by cases fl; exact S.low; exact S.high
      obtain ⟨d1, d2, ok⟩ := this
      have C := tailF_spec ok c40 he (by cases fl <;> simp)
      generalize P/2^14 = B1 at *
      refine go C ?_ ?_ <;> cases fl <;> simp only [Bool.cond_true, Bool.cond_false] at hd ⊢ <;> omega
  -- the tangents
  obtain ⟨T, eT⟩ : ∃ T, T = tan y := ⟨_, rfl⟩
  have T0 : 1/2^30 ≤ T := by rw [eT]; exact y0.trans (le_tan (by linarith) (by linarith))
  have T1 : T ≤ 2^33 := by
    have c := cos_low (by linarith : 0 ≤ y) (by linarith)
    rw [eT, tan_eq_sin_div_cos, div_le_iff₀ (by linarith)]
    linarith [sin_le_one y]
  have TS : tanS' (decide (k%2 = 1)) θ = T := by
    rw [eT, hy]; unfold tanS'
    cases decide (k%2 = 1) <;> simp only [Bool.cond_true, Bool.cond_false]
    · rw [tan_eq_sin_div_cos]
    · rw [tan_eq_sin_div_cos, sin_pi_div_two_sub, cos_pi_div_two_sub]
  rw [TS] at near
  obtain ⟨v, ev⟩ : ∃ v, v = tanV fl φ := ⟨_, rfl⟩
  have vT : |v - 2^110*T| ≤ 1/2^13 := by
    have : v - 2^110*T = 2^110*(tan (ang fl φ) - tan y) := by rw [ev, eT]; unfold tanV; ring
    rw [this, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^110)]
    calc 2^110*|tan (ang fl φ) - tan y| ≤ 2^110*(1/2^123) := by gcongr; exact tan_shift (by linarith) (by linarith) (an fl)
      _ = _ := by norm_num
  have vT := abs_le.mp vT
  have F' : ∀ h q : ℕ, 2^(h+24) ≤ v → v < 2^(h+25) →
      allow (errOf t s) (extOf t) v ≤ |v - (2*q+1)*2^h| ∧ 2*allow (errOf t s) (extOf t) v ≤ 2^h := by rw [ev]; exact F
  have v0 : 2^78 ≤ v := by linarith
  -- the errors
  have cR : (93:ℝ) ≤ errOf t s := by exact_mod_cast c93
  have cR' : (errOf t s:ℝ) ≤ 2^10 := by exact_mod_cast c10
  have ab0 := (argAbs_range lo).1
  have e0 : (0:ℝ) ≤ extOf t := Nat.cast_nonneg _
  have sq0 := sq_nonneg (v/2^110)
  have err : (1+1/2^18)*(T*relErr (argRel x) θ/2^48 + 1.42*argAbs x*(1+T^2))*2^110 + 1/2^13 < allow (errOf t s) (extOf t) v := by
    unfold allow
    generalize (errOf t s:ℝ) = c at *
    generalize (extOf t:ℝ) = e at *
    generalize relErr (argRel x) θ = R at *
    generalize argAbs x = A at *
    have h1 : (1+1/2^18)*(T*R/2^48)*2^110 ≤ (c-1/16)*v/2^48 + 1/2 := by
      have a1 : T*R ≤ T*(c-1/8) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have a2 : (1+1/2^18)*(c-1/8) ≤ c-1/16 := by linarith
      have a3 : (1+1/2^18)*(T*(c-1/8)) ≤ T*(c-1/16) := by
        have := mul_le_mul_of_nonneg_left a2 (show 0 ≤ T by linarith); linarith
      have a4 : (2^110*T)*(c-1/16) ≤ (v+1/2^13)*(c-1/16) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      linarith
    have h2 : (1+1/2^18)*(1.42*A*(1+T^2))*2^110 ≤ e*(1+(v/2^110)^2) := by
      have a1 : T ≤ 1.001*(v/2^110) := by linarith
      have a2 : T^2 ≤ (1.001*(v/2^110))^2 := by gcongr
      have a3 : 1+T^2 ≤ 1.01*(1+(v/2^110)^2) := by rw [mul_pow] at a2; linarith
      have a4 : A*2^110 ≤ e/2 := by linarith
      calc (1+1/2^18)*(1.42*A*(1+T^2))*2^110 = (1+1/2^18)*1.42*((A*2^110)*(1+T^2)) := by ring
        _ ≤ (1+1/2^18)*1.42*((e/2)*(1.01*(1+(v/2^110)^2))) := by gcongr
        _ ≤ _ := by have : 0 ≤ e*(1+(v/2^110)^2) := by positivity
                    linarith
    linarith
  have nb : |cond neg (-tan (real x)) (tan (real x))*2^110 - v| < allow (errOf t s) (extOf t) v := by
    rw [hT, ← eT]
    have : 0 ≤ (1+1/2^18)*(T*relErr (argRel x) θ/2^48 + 1.42*argAbs x*(1+T^2))*2^110 := mul_nonneg ((abs_nonneg _).trans near) (by positivity)
    refine lt_of_le_of_lt ?_ err
    rw [abs_le]; constructor <;> linarith
  have na : |cond neg (-dv (tanPair x)) (dv (tanPair x))*2^110 - v| < allow (errOf t s) (extOf t) v := by
    refine lt_of_le_of_lt ?_ err
    have e : cond neg (-dv (tanPair x)) (dv (tanPair x))*2^110 - v =
        cond neg (-(dv (tanPair x) - tan (real x))) (dv (tanPair x) - tan (real x))*2^110 + (cond neg (-tan (real x)) (tan (real x))*2^110 - v) := by
      cases neg <;> simp only [Bool.cond_true, Bool.cond_false] <;> ring
    rw [e, hT, ← eT]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^110)]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      refine le_trans (le_of_eq ?_) near
      cases neg <;> simp only [Bool.cond_true, Bool.cond_false, abs_neg]
    · rw [abs_le]; constructor <;> linarith
  have ne : real (tanPair x).hi + real (tanPair x).lo ≠ 0 := by
    change dv (tanPair x) ≠ 0
    intro h
    rw [h] at na
    have sm := (far_clear F' v0).1
    have : |cond neg (-(0:ℝ)) 0*2^110 - v| = v := by
      cases neg <;> simp only [Bool.cond_true, Bool.cond_false, neg_zero, zero_mul, zero_sub, abs_neg] <;> exact abs_of_nonneg (by linarith)
    rw [this] at na
    linarith
  have sum := nearest_sum ok.hi ok.lo ne
  exact same_rounds F' v0 neg na nb sum

end AsIfReal.Tanf
