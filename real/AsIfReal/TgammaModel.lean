import AsIfReal.TgammaRings
import AsIfReal.TgammaRight

/-!
The functions of the sweeps against the gamma function, and the last step from a computed value to its rounding.
-/

namespace AsIfReal.Tgamma
open Real
open AsIf AsIf.Tgamma AsIf.MathCore

set_option maxRecDepth 10000

/-- `V` is positive and within `2^-59` of `G`, relatively. -/
def Model (G V : ℝ) : Prop := 0 < V ∧ |G - V| ≤ V/2^59

theorem Model.mul {G V c : ℝ} (h : Model G V) (c0 : 0 < c) : Model (c*G) (c*V) := by
  refine ⟨mul_pos c0 h.1, ?_⟩
  rw [← mul_sub, abs_mul, abs_of_pos c0, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left h.2 c0.le

theorem Model.div {G V c : ℝ} (h : Model G V) (c0 : 0 < c) : Model (G/c) (V/c) := by
  have := h.mul (inv_pos.mpr c0)
  rwa [inv_mul_eq_div, inv_mul_eq_div] at this

theorem refl_near {neg : Bool} {t : ℝ} (h0 : -1/2 ≤ t) (h1 : t ≤ 1/2) : Model (Gamma (5/2 + cond neg (-t) t)) (refl neg t) := by
  have := GammaRef.R_near (t := cond neg (-t) t) (by cases neg <;> simp only [Bool.cond_true, Bool.cond_false] <;> constructor <;> linarith)
  exact this

/-- `Γ(1 + d)` and `Γ(1 - d)`. -/
theorem amp0_near {neg : Bool} {d : ℝ} (d0 : 0 < d) (d1 : d < 1) : Model (Gamma (1 + cond neg (-d) d)) (amp0 neg d) := by
  unfold amp0
  cases neg
  · have h := (refl_near (neg := false) (t := d-1/2) (by linarith) (by linarith)).div (c := 1+d) (by linarith)
    simp only [Bool.cond_false] at h ⊢
    rwa [show 5/2 + (d-1/2) = 1 + d + 1 by ring, Gamma_add_one (by linarith), mul_div_cancel_left₀ _ (by linarith : 1 + d ≠ 0)] at h
  · have p1 : 0 < 1 - d := by linarith
    have p2 : 0 < 2 - d := by linarith
    have h := (refl_near (neg := true) (t := d-1/2) (by linarith) (by linarith)).div (c := (1-d)*(2-d)) (mul_pos p1 p2)
    simp only [Bool.cond_true] at h ⊢
    rwa [show 5/2 + -(d-1/2) = 1 + -d + 1 + 1 by ring, Gamma_add_one (by linarith), Gamma_add_one (by linarith), show 1 + -d + 1 = 2 - d by ring,
      show 1 + -d = 1 - d by ring, ← mul_assoc, mul_comm (2-d), mul_div_cancel_left₀ _ (mul_pos p1 p2).ne'] at h

/-- The size of the gamma function at the distance `d` from the pole `-k`. -/
theorem pole_near {neg : Bool} {d : ℝ} (d0 : 0 < d) (d1 : d < 1) (k : ℕ) : Model |Gamma (-(k:ℝ) + cond neg (-d) d)| (amp neg k d/d) := by
  induction k with
  | zero =>
    have h := (amp0_near (neg := neg) d0 d1).div d0
    have ne : cond neg (-d) d ≠ 0 := by cases neg <;> simp only [Bool.cond_true, Bool.cond_false] <;> linarith
    have pos : 0 < Gamma (1 + cond neg (-d) d) := Gamma_pos_of_pos (by cases neg <;> simp only [Bool.cond_true, Bool.cond_false] <;> linarith)
    have a : |cond neg (-d) d| = d := by cases neg <;> simp only [Bool.cond_true, Bool.cond_false, abs_neg] <;> exact abs_of_pos d0
    have e : |Gamma (-((0:ℕ):ℝ) + cond neg (-d) d)| = Gamma (1 + cond neg (-d) d)/d := by
      rw [Nat.cast_zero, neg_zero, zero_add]
      rw [add_comm, Gamma_add_one ne] at pos ⊢
      rw [← abs_of_pos pos, abs_mul, a]; field_simp
    rw [e]; exact h
  | succ k ih =>
    have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
    have c0 : 0 < (k:ℝ) + 1 + cond neg d (-d) := by cases neg <;> simp only [Bool.cond_true, Bool.cond_false] <;> linarith
    have h := ih.div c0
    have e : -((k+1 : ℕ):ℝ) + cond neg (-d) d + 1 = -(k:ℝ) + cond neg (-d) d := by push_cast; ring
    have n : -((k+1 : ℕ):ℝ) + cond neg (-d) d = -((k:ℝ) + 1 + cond neg d (-d)) := by
      push_cast; cases neg <;> simp only [Bool.cond_true, Bool.cond_false] <;> ring
    have g := Gamma_add_one (s := -((k+1 : ℕ):ℝ) + cond neg (-d) d) (by rw [n]; linarith)
    rw [e] at g
    rw [g, abs_mul, show |-((k+1 : ℕ):ℝ) + cond neg (-d) d| = (k:ℝ) + 1 + cond neg d (-d) by rw [n, abs_neg, abs_of_pos c0], mul_div_cancel_left₀ _ c0.ne'] at h
    unfold amp
    rwa [show amp neg k d/((k:ℝ) + 1 + cond neg d (-d))/d = amp neg k d/d/((k:ℝ) + 1 + cond neg d (-d)) by ring]

/-- `Γ(2 + n + d)`. -/
theorem up_near {d : ℝ} (d0 : 0 ≤ d) (d1 : d ≤ 1) (n : ℕ) : Model (Gamma (n + 2 + d)) (up n d) := by
  induction n with
  | zero =>
    have h := refl_near (neg := false) (t := d-1/2) (by linarith) (by linarith)
    simp only [Bool.cond_false] at h
    rw [show ((0:ℕ):ℝ) + 2 + d = 5/2 + (d-1/2) by push_cast; ring]
    exact h
  | succ n ih =>
    have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have h := ih.mul (c := (n:ℝ) + 2 + d) (by linarith)
    rw [← Gamma_add_one (by linarith)] at h
    rw [show ((n+1 : ℕ):ℝ) + 2 + d = (n:ℝ) + 2 + d + 1 by push_cast; ring]
    unfold up; exact h

/-- On `[1, 2)`. -/
theorem first_near {x : ℝ} (x1 : 1 ≤ x) (x2 : x ≤ 2) : Model (Gamma x) (refl false (x-3/2)/x) := by
  have h := (refl_near (neg := false) (t := x-3/2) (by linarith) (by linarith)).div (c := x) (by linarith)
  simp only [Bool.cond_false] at h
  rwa [show 5/2 + (x-3/2) = x + 1 by ring, Gamma_add_one (by linarith), mul_div_cancel_left₀ _ (by linarith : x ≠ 0)] at h

/-! ### The rounding -/

/-- **From a computed value to the rounding of the gamma function.** -/
theorem Computed.rounds {G V E : ℝ} {need : ℕ} {y : BitVec 32} (h : Computed G y E) (m : Model |G| V) (c : Clear need V) (small : need ≤ 2^30)
    (E0 : 0 ≤ E) (room : 4096*E + 3 ≤ need) : Rounds G y := by
  obtain ⟨U, R, near⟩ := h
  obtain ⟨Q, far⟩ := c
  obtain ⟨V0, m⟩ := m
  have small' : (need:ℝ) ≤ 2^30 := by exact_mod_cast small
  have E1 : E ≤ 2^20 := by linarith [show (2:ℝ)^30 = 1024*2^20 by norm_num, show (0:ℝ) < 2^20 by norm_num]
  have k := abs_le.mp m
  -- both are within `need` of `V`
  have err : E/2^48*|G| ≤ (need/2^60 - 1/2^59)*V := by
    calc E/2^48*|G| ≤ E/2^48*(V + V/2^59) := by gcongr; linarith
      _ = (4096*E + 4096*E/2^59)/2^60*V := by ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ V0.le
        have : 4096*E/2^59 ≤ 1 := by rw [div_le_one (by positivity)]; norm_num at *; linarith
        rw [show (need:ℝ)/2^60 - 1/2^59 = (need - 2)/2^60 by ring]
        gcongr; linarith
  have n1 : |(|G|) - V| ≤ need/2^60*V := by
    refine m.trans ?_
    rw [show V/2^59 = 2/2^60*V by ring]
    refine mul_le_mul_of_nonneg_right ?_ V0.le
    gcongr; linarith
  have half : (need:ℝ)/2^60*V ≤ 1/2^30*V := by
    refine mul_le_mul_of_nonneg_right ?_ V0.le
    rw [div_le_iff₀ (by positivity)]; norm_num at *; linarith
  have G0 : 0 < |G| := by norm_num at half; linarith [(abs_le.mp n1).1]
  have ug : |U - G| ≤ 1/2*|G| := by
    refine near.trans (mul_le_mul_of_nonneg_right ?_ G0.le)
    rw [div_le_iff₀ (by positivity)]; norm_num at *; linarith
  have finish {u g : ℝ} (hg : g = |G|) (hu : |u - g| ≤ E/2^48*|G|) {z : BitVec 32} (N : Nearest u z) : Nearest g z := by
    refine nearest_across small far ?_ (by rw [hg]; exact n1) N
    have t := abs_sub_le u g V
    rw [hg] at t hu
    rw [sub_mul] at err
    linarith [show 1/2^59*V = V/2^59 by ring]
  rcases R with ⟨U0, N⟩ | ⟨U0, s, N⟩
  · have g0 : 0 < G := by
      by_contra h
      have a := abs_of_nonpos (not_lt.mp h)
      rw [a] at ug G0
      linarith [(abs_le.mp ug).2]
    exact .inl ⟨g0, finish (abs_of_pos g0).symm near N⟩
  · have g0 : G < 0 := by
      by_contra h
      have a := abs_of_nonneg (not_lt.mp h)
      rw [a] at ug G0
      linarith [(abs_le.mp ug).1]
    exact .inr ⟨g0, s, finish (abs_of_neg g0).symm (by rw [show -U - -G = -(U - G) by ring, abs_neg]; exact near) N⟩

end AsIfReal.Tgamma
