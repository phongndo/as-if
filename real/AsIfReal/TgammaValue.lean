import AsIfReal.TgammaModel
import AsIf.MathCore.TgammaEval

/-!
The reference value of a single input, a quotient of integers, against the gamma function, and its sign.
-/

namespace AsIfReal.Tgamma
open Real
open AsIf AsIf.Tgamma AsIf.Poly AsIfReal.Erf

set_option maxRecDepth 10000

theorem homo_ev (t : ℤ) (g : ℕ) (l : List ℤ) : (homo t g l : ℝ)*2^g = ev l (t/2^g)*2^(g*l.length) := by
  induction l with
  | nil => simp [homo, ev]
  | cons c l ih =>
    simp only [homo, ev, List.length_cons]
    push_cast
    rw [add_mul, mul_assoc (t:ℝ), ih, Nat.mul_succ, pow_add]
    field_simp

/-- The value of the reference polynomial as an integer. -/
theorem homo_ref {neg : Bool} {t : ℤ} {g : ℕ} {u : ℝ} (hu : cond neg (-u) u = (t:ℝ)/2^g) (h0 : -1/2 ≤ u) (h1 : u ≤ 1/2) :
    (((homo t g AsIf.GammaPoly.refR).toNat : ℕ) : ℝ) = refl neg u*2^(100+24*g) := by
  have p := (refl_near (neg := neg) h0 h1).1
  have e := homo_ev t g AsIf.GammaPoly.refR
  have len : AsIf.GammaPoly.refR.length = 25 := by decide +kernel
  have r : refl neg u = ev AsIf.GammaPoly.refR (t/2^g)/2^100 := by unfold refl GammaPoly.R; rw [hu, ev_same]
  rw [len] at e
  have G : (0:ℝ) < 2^g := by positivity
  have h : (homo t g AsIf.GammaPoly.refR : ℝ) = refl neg u*2^(100+24*g) := by
    refine mul_right_cancel₀ G.ne' ?_
    rw [e, r, pow_add, show g*25 = 24*g + g by omega, pow_add]
    field_simp
  have h0 : (0:ℝ) ≤ (homo t g AsIf.GammaPoly.refR : ℤ) := by rw [h]; positivity
  rw [← h]
  exact_mod_cast Int.toNat_of_nonneg (by exact_mod_cast h0)

theorem pole_prod {neg : Bool} {g M : ℕ} (hM : M < 2^g) {d : ℝ} (d0 : 0 < d) (hd : (M:ℝ) = d*2^g) (k : ℕ) :
    refl neg (d-1/2)*2^(g*(k + cond neg 3 2)) = amp neg k d/d*(poleProd neg g M k : ℕ) ∧ 0 < poleProd neg g M k := by
  have G : (0:ℝ) < 2^g := by positivity
  have M0 : 0 < M := by
    have : (0:ℝ) < M := by rw [hd]; positivity
    exact_mod_cast this
  have hM' : (M:ℝ) < 2^g := by exact_mod_cast hM
  have d1 : d < 1 := by rw [hd] at hM'; exact lt_of_mul_lt_mul_right (by linarith) G.le
  induction k with
  | zero =>
    cases neg with
    | false =>
      simp only [amp, amp0, poleProd, Bool.cond_false, Nat.zero_add]
      refine ⟨?_, by positivity⟩
      push_cast
      rw [hd, pow_mul]
      have : 1 + d ≠ 0 := by linarith
      field_simp
    | true =>
      simp only [amp, amp0, poleProd, Bool.cond_true, Nat.zero_add]
      have a : ((2^g - M : ℕ) : ℝ) = (1-d)*2^g := by rw [Nat.cast_sub hM.le]; push_cast; rw [hd]; ring
      have b : ((2^(g+1) - M : ℕ) : ℝ) = (2-d)*2^g := by rw [Nat.cast_sub (by rw [pow_succ]; omega)]; push_cast; rw [hd, pow_succ]; ring
      refine ⟨?_, Nat.mul_pos M0 (Nat.mul_pos (by omega) (by rw [pow_succ]; omega))⟩
      push_cast [a, b]
      rw [hd, pow_mul]
      have : 1 - d ≠ 0 := by linarith
      have : 2 - d ≠ 0 := by linarith
      field_simp
  | succ k ih =>
    obtain ⟨ih, pos⟩ := ih
    have top : 2^g ≤ (k+1)*2^g := Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
    have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
    have f : ((cond neg ((k+1)*2^g + M) ((k+1)*2^g - M) : ℕ) : ℝ) = ((k+1) + cond neg d (-d))*2^g := by
      cases neg
      · simp only [Bool.cond_false]; rw [Nat.cast_sub (by omega)]; push_cast; rw [hd]; ring
      · simp only [Bool.cond_true]; push_cast; rw [hd]; ring
    have fp : (0:ℝ) < (k+1) + cond neg d (-d) := by cases neg <;> simp only [Bool.cond_true, Bool.cond_false] <;> linarith
    refine ⟨?_, Nat.mul_pos pos (by cases neg <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega)⟩
    rw [show g*(k+1 + cond neg 3 2) = g*(k + cond neg 3 2) + g by ring, pow_add, ← mul_assoc, ih]
    simp only [amp, poleProd]
    rw [Nat.cast_mul, f]
    generalize (k+1 : ℝ) + cond neg d (-d) = c at *
    field_simp

theorem up_prod {g M : ℕ} {d : ℝ} (hd : (M:ℝ) = d*2^g) (k : ℕ) : up k d*2^(g*k) = refl false (d-1/2)*(upProd g M k : ℕ) := by
  induction k with
  | zero => simp [up, upProd]
  | succ k ih =>
    simp only [up, upProd]
    rw [Nat.mul_succ, pow_add]
    push_cast
    rw [hd]
    linear_combination ((k:ℝ) + 2 + d)*2^g*ih

/-- The sign of the gamma function next to the pole `-k`. -/
theorem pole_sign {neg : Bool} {d : ℝ} (d0 : 0 < d) (d1 : d < 1) (k : ℕ) :
    cond (neg ^^ (k % 2 == 1)) (Gamma (-(k:ℝ) + cond neg (-d) d) < 0) (0 < Gamma (-(k:ℝ) + cond neg (-d) d)) := by
  induction k with
  | zero =>
    have h := Gamma_pos_of_pos (s := 1 + cond neg (-d) d) (by cases neg <;> simp only [Bool.cond_true, Bool.cond_false] <;> linarith)
    cases neg with
    | false => simpa using Gamma_pos_of_pos d0
    | true =>
      simp only [Bool.cond_true] at h
      rw [add_comm, Gamma_add_one (by linarith)] at h
      have : Gamma (-d) < 0 := by by_contra c; nlinarith [mul_nonneg d0.le (not_lt.mp c)]
      simpa using this
  | succ k ih =>
    have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
    obtain ⟨y, hy⟩ : ∃ y, y = -((k+1 : ℕ) : ℝ) + cond neg (-d) d := ⟨_, rfl⟩
    have y0 : y < 0 := by rw [hy]; push_cast; cases neg <;> simp only [Bool.cond_true, Bool.cond_false] <;> linarith
    have e : -(k:ℝ) + cond neg (-d) d = y + 1 := by rw [hy]; push_cast; ring
    rw [e, Gamma_add_one y0.ne] at ih
    rw [← hy]
    have flip : (neg ^^ ((k+1) % 2 == 1)) = !(neg ^^ (k % 2 == 1)) := by
      rcases Nat.mod_two_eq_zero_or_one k with h | h
      · rw [show (k+1) % 2 = 1 by omega, h]; cases neg <;> rfl
      · rw [show (k+1) % 2 = 0 by omega, h]; cases neg <;> rfl
    rw [flip]
    cases hb : (neg ^^ (k % 2 == 1)) <;> rw [hb] at ih <;> simp only [Bool.cond_true, Bool.cond_false, Bool.not_true, Bool.not_false] at ih ⊢
    · by_contra c; nlinarith [mul_nonneg (neg_nonneg.mpr y0.le) (not_lt.mp c)]
    · by_contra c; nlinarith [mul_nonneg (neg_nonneg.mpr y0.le) (neg_nonneg.mpr (not_lt.mp c))]

/-- **The reference value.** -/
theorem spot_value {s : Spot} (fits : s.fits = true) : 0 < s.bottom ∧ Model |Gamma ((s.num:ℝ)/2^s.g)| ((s.top:ℝ)/s.bottom) ∧
    cond s.minus (Gamma ((s.num:ℝ)/2^s.g) < 0) (0 < Gamma ((s.num:ℝ)/2^s.g)) := by
  obtain ⟨kind, neg, k, g, M⟩ := s
  simp only [Spot.fits, Bool.and_eq_true, Nat.ble_eq] at fits
  obtain ⟨⟨g1, -⟩, fits⟩ := fits
  have G : (0:ℝ) < 2^g := by positivity
  have half : (2:ℝ)^(g-1) = 2^g/2 := by
    rw [eq_div_iff two_ne_zero, ← pow_succ, Nat.sub_add_cancel g1]
  obtain ⟨d, hd'⟩ : ∃ d : ℝ, d = M/2^g := ⟨_, rfl⟩
  have hd : (M:ℝ) = d*2^g := by rw [hd']; field_simp
  match kind with
  | 0 =>
    simp only [show Nat.beq 0 0 = true from rfl, Bool.cond_true, Bool.and_eq_true, Nat.blt_eq] at fits
    obtain ⟨M0, M1⟩ := fits
    have d0 : 0 < d := by rw [hd']; positivity
    have d1 : d < 1 := by rw [hd', div_lt_one G]; exact_mod_cast M1
    have num : ((Spot.num ⟨0, neg, k, g, M⟩ : ℤ) : ℝ)/2^g = -(k:ℝ) + cond neg (-d) d := by
      cases neg <;> simp only [Spot.num, show Nat.beq 0 0 = true from rfl, Bool.cond_true, Bool.cond_false] <;> push_cast <;> rw [hd] <;> field_simp
      ring
    have arg : cond neg (-(d-1/2)) (d-1/2) = ((Spot.arg ⟨0, neg, k, g, M⟩ : ℤ) : ℝ)/2^g := by
      cases neg <;> simp only [Spot.arg, show Nat.beq 0 0 = true from rfl, Bool.cond_true, Bool.cond_false] <;> push_cast <;> rw [hd, half] <;> field_simp
      ring
    have r := homo_ref arg (by linarith) (by linarith)
    obtain ⟨e, pos⟩ := pole_prod (neg := neg) M1 d0 hd k
    have b0 : 0 < Spot.bottom ⟨0, neg, k, g, M⟩ := Nat.mul_pos (by positivity) pos
    refine ⟨b0, ?_, ?_⟩
    · have m := pole_near (neg := neg) d0 d1 k
      rw [num]
      convert m using 1
      simp only [Spot.top, Spot.bottom, show Nat.beq 0 0 = true from rfl, Bool.cond_true]
      have pos : ((poleProd neg g M k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast pos.ne'
      push_cast
      rw [r, mul_right_comm, e]
      field_simp
    · rw [num]; exact pole_sign d0 d1 k
  | 1 =>
    simp only [show Nat.beq 1 0 = false from rfl, show Nat.beq 1 1 = true from rfl, Bool.cond_true, Bool.cond_false, Nat.ble_eq] at fits
    have d0 : 0 ≤ d := by rw [hd']; positivity
    have d1 : d ≤ 1 := by rw [hd', div_le_one G]; exact_mod_cast fits
    have num : ((Spot.num ⟨1, neg, k, g, M⟩ : ℤ) : ℝ)/2^g = k + 2 + d := by
      simp only [Spot.num, show Nat.beq 1 0 = false from rfl, show Nat.beq 1 1 = true from rfl, Bool.cond_true, Bool.cond_false]
      push_cast; rw [hd]; field_simp
    have arg : cond false (-(d-1/2)) (d-1/2) = ((Spot.arg ⟨1, neg, k, g, M⟩ : ℤ) : ℝ)/2^g := by
      simp only [Spot.arg, show Nat.beq 1 0 = false from rfl, show Nat.beq 1 1 = true from rfl, Bool.cond_true, Bool.cond_false]
      push_cast; rw [hd, half]; field_simp
    have r := homo_ref arg (by linarith) (by linarith)
    have e := up_prod hd k
    have pos : 0 < Gamma ((k:ℝ) + 2 + d) := Gamma_pos_of_pos (by positivity)
    refine ⟨by simp only [Spot.bottom, show Nat.beq 1 0 = false from rfl, show Nat.beq 1 1 = true from rfl, Bool.cond_true, Bool.cond_false]; positivity, ?_, ?_⟩
    · have m := up_near d0 d1 k
      rw [num, abs_of_pos pos]
      convert m using 1
      simp only [Spot.top, Spot.bottom, show Nat.beq 1 0 = false from rfl, show Nat.beq 1 1 = true from rfl, Bool.cond_true, Bool.cond_false]
      push_cast
      rw [r, mul_right_comm, ← e]
      field_simp
    · rw [num]; exact pos
  | 2 =>
    simp only [show Nat.beq 2 0 = false from rfl, show Nat.beq 2 1 = false from rfl, show Nat.beq 2 2 = true from rfl, Bool.cond_false, Bool.true_and,
      Bool.and_eq_true, Nat.ble_eq] at fits
    obtain ⟨M0, M1⟩ := fits
    have d1 : 1 ≤ d := by rw [hd', one_le_div G]; exact_mod_cast M0
    have d2 : d ≤ 2 := by rw [hd', div_le_iff₀ G]; exact_mod_cast M1
    have num : ((Spot.num ⟨2, neg, k, g, M⟩ : ℤ) : ℝ)/2^g = d := by
      simp only [Spot.num, show Nat.beq 2 0 = false from rfl, show Nat.beq 2 1 = false from rfl, Bool.cond_false]
      rw [hd']; push_cast; rfl
    have arg : cond false (-(d-3/2)) (d-3/2) = ((Spot.arg ⟨2, neg, k, g, M⟩ : ℤ) : ℝ)/2^g := by
      simp only [Spot.arg, show Nat.beq 2 0 = false from rfl, show Nat.beq 2 1 = false from rfl, Bool.cond_false]
      push_cast; rw [hd, half]; field_simp
    have r := homo_ref arg (by linarith) (by linarith)
    have pos : 0 < Gamma d := Gamma_pos_of_pos (by linarith)
    have M0' : 0 < M := lt_of_lt_of_le (by positivity) M0
    refine ⟨by simp only [Spot.bottom, show Nat.beq 2 0 = false from rfl, show Nat.beq 2 1 = false from rfl, Bool.cond_false]; positivity, ?_, ?_⟩
    · have m := first_near d1 d2
      rw [num, abs_of_pos pos]
      convert m using 1
      simp only [Spot.top, Spot.bottom, show Nat.beq 2 0 = false from rfl, show Nat.beq 2 1 = false from rfl, Bool.cond_false]
      push_cast
      rw [r, hd]
      have : d ≠ 0 := by linarith
      field_simp
    · rw [num]; exact pos
  | n+3 => exact absurd fits (by simp [Nat.beq])

end AsIfReal.Tgamma
