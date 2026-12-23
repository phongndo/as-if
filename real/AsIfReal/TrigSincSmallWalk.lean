import AsIfReal.TrigSincDeep
import AsIfReal.Pi
import AsIf.MathCore.TrigSincSmall
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

/-!
What a passed `piece` of the walk of `sincf`'s small branch proves: every input `M/2^t` of the piece has
`Y = 2^25*(1 - sin(πx)/(πx))` at least `D` away from the odd numbers, or `smallDeep` accepts it.
`1 - sin u/u` is decreasing in `u` on `(0, π]` (the sine is concave), so the bounds that `lowOk` and `highOk` check at
one input hold for all inputs above or below it. The bounds come from 11 terms of the series (`AsIfReal.trig_near`).
-/

namespace AsIfReal.TrigSinc
open AsIf AsIf.TrigSinc
open AsIf.Trig (pi330)
open Real

set_option maxRecDepth 10000
set_option exponentiation.threshold 1000

/-- `1 - sin u/u` to four terms, in `v = u^2`. -/
noncomputable def gS (v : ℝ) : ℝ := v/6 - v^2/120 + v^3/5040 - v^4/362880

theorem sin_series (u : ℝ) : AsIfReal.series false 11 u = u - u^3/6 + u^5/120 - u^7/5040 + u^9/362880 := by
  simp only [AsIfReal.series, Finset.sum_range_succ, Finset.sum_range_zero, AsIfReal.coeff]
  norm_num [Nat.factorial]
  ring

/-- `1 - sin u/u` is within `2v^5/11!` of `gS v`. -/
theorem sinc_series {u : ℝ} (u0 : 0 < u) (u1 : u ≤ 1) :
    |(1 - Real.sin u/u) - gS (u^2)| ≤ 2*(u^2)^5/39916800 := by
  have b := AsIfReal.trig_near false (x := u) (n := 11) (by rw [abs_of_pos u0]; push_cast; linarith)
  simp only [AsIfReal.trig, Bool.false_eq_true, ↓reduceIte] at b
  rw [sin_series, abs_of_pos u0] at b
  have e : (1 - Real.sin u/u) - gS (u^2) = ((u - u^3/6 + u^5/120 - u^7/5040 + u^9/362880) - Real.sin u)/u := by
    unfold gS; field_simp; ring
  rw [e, abs_div, abs_of_pos u0, abs_sub_comm, div_le_iff₀ u0]
  refine b.trans (le_of_eq ?_)
  norm_num [Nat.factorial]
  ring

/-- `sin u/u` decreases on `(0, π]`. -/
theorem sinc_anti {x y : ℝ} (x0 : 0 < x) (xy : x ≤ y) (yp : y ≤ π) : Real.sin y/y ≤ Real.sin x/x := by
  rcases eq_or_lt_of_le xy with rfl | h
  · exact le_rfl
  have k := strictConcaveOn_sin_Icc.secant_strict_mono (a := 0) (x := x) (y := y) ⟨le_rfl, pi_pos.le⟩
    ⟨x0.le, by linarith⟩ ⟨by linarith, yp⟩ (ne_of_gt x0) (by linarith) h
  simp only [Real.sin_zero, sub_zero] at k
  exact k.le

/-- `Y = 2^25*(1 - sin(πx)/(πx))` at `x = M/2^t`; the midpoints next to the results lie at odd `Y`. -/
noncomputable def Ysm (t M : ℕ) : ℝ := 2^25*(1 - Real.sin (π*(M/2^t))/(π*(M/2^t)))

/-- `Y` stays `D` away from the odd numbers. -/
def Spaced (t M : ℕ) : Prop :=
  ∃ k : ℕ, 2*(k:ℝ) - 1 + margin t/2^40 ≤ Ysm t M ∧ Ysm t M ≤ 2*k + 1 - margin t/2^40

theorem angle_small {t M : ℕ} (t1 : 29 ≤ t) (m2 : M < 2^24) : (M:ℝ)/2^t ≤ 1/32 := by
  have T : (2:ℝ)^29 ≤ 2^t := pow_le_pow_right₀ (by norm_num) t1
  have : (M:ℝ) ≤ 2^24 := by exact_mod_cast m2.le
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem ysm_mono {t M N : ℕ} (t1 : 29 ≤ t) (m0 : 1 ≤ M) (mn : M ≤ N) (n2 : N < 2^24) : Ysm t M ≤ Ysm t N := by
  unfold Ysm
  have a := angle_small t1 n2
  have M0 : (0:ℝ) < M := by exact_mod_cast m0
  have mn' : (M:ℝ) ≤ N := by exact_mod_cast mn
  have T : (0:ℝ) < 2^t := by positivity
  have s := sinc_anti (x := π*(M/2^t)) (y := π*(N/2^t)) (by positivity)
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right mn' T.le) pi_pos.le) (by
      have : π*((N:ℝ)/2^t) ≤ π*(1/32) := mul_le_mul_of_nonneg_left a pi_pos.le
      linarith [pi_pos])
  linarith

theorem ysm_nonneg (t M : ℕ) : 0 ≤ Ysm t M := by
  unfold Ysm
  rcases Nat.eq_zero_or_pos M with h | h
  · rw [h]; simp
  · have M0 : (0:ℝ) < M := by exact_mod_cast h
    have u0 : 0 < π*((M:ℝ)/2^t) := by positivity
    have s := Real.sin_le u0.le
    have : Real.sin (π*(M/2^t))/(π*(M/2^t)) ≤ 1 := by rw [div_le_one u0]; exact s
    linarith

/-! ### `π*2^64` -/

theorem piL_le : (piL : ℝ) ≤ π*2^64 ∧ π*2^64 ≤ piH := by
  obtain ⟨p1, p2⟩ := pi_bounds
  have h1 : piL * 2^266 + 2^10 ≤ pi330 := by unfold piL; decide
  have h2 : pi330 + 2^10 ≤ piH * 2^266 := by unfold piH; decide
  have h1' : (piL:ℝ) * 2^266 + 2^10 ≤ pi330 := by exact_mod_cast h1
  have h2' : (pi330:ℝ) + 2^10 ≤ piH * 2^266 := by exact_mod_cast h2
  have e : (2:ℝ)^330 = 2^64*2^266 := by rw [← pow_add]
  rw [e] at p1 p2
  have P : (0:ℝ) < 2^266 := by positivity
  constructor
  · have : (piL:ℝ)*2^266 ≤ π*2^64*2^266 := by nlinarith
    exact le_of_mul_le_mul_right this P
  · have : π*2^64*2^266 ≤ (piH:ℝ)*2^266 := by nlinarith
    exact le_of_mul_le_mul_right this P

/-! ### The two checks in real numbers -/

theorem low_alg {j m E z : ℕ}
    (h : ((2*j+1)*2^40 + m)*39916800*2^(5*E) + 2^65*(negP E z + 2*z^5) ≤ 2^65*posP E z) :
    2*((j+1:ℕ):ℝ) - 1 + m/2^40 ≤ 2^25*(gS ((z:ℝ)/2^E) - 2*((z:ℝ)/2^E)^5/39916800) := by
  have h' := (Nat.cast_le (α := ℝ)).mpr h
  unfold posP negP at h'
  push_cast at h' ⊢
  simp only [pow_mul'] at h'
  have P0 : (0:ℝ) < 2^E := by positivity
  generalize (2:ℝ)^E = P at h' P0 ⊢
  generalize (z:ℝ) = Z at h' ⊢
  have K : (0:ℝ) < 2^40*39916800*P^5 := by positivity
  have e1 : (2*((j:ℝ)+1) - 1 + m/2^40)*(2^40*39916800*P^5) = ((2*j+1)*2^40 + m)*39916800*P^5 := by
    field_simp; ring
  have e2 : 2^25*(gS (Z/P) - 2*(Z/P)^5/39916800)*(2^40*39916800*P^5) =
      2^65*(6652800*Z*P^4 + 7920*Z^3*P^2) - 2^65*(332640*Z^2*P^3 + 110*Z^4*P + 2*Z^5) := by
    unfold gS; field_simp; ring
  refine le_of_mul_le_mul_right ?_ K
  rw [e1, e2]
  linarith

theorem high_alg {k m E z : ℕ} (hm : m ≤ 2^40)
    (h : 2^65*(posP E z + 2*z^5) ≤ ((2*k+1)*2^40 - m)*39916800*2^(5*E) + 2^65*negP E z) :
    2^25*(gS ((z:ℝ)/2^E) + 2*((z:ℝ)/2^E)^5/39916800) ≤ 2*(k:ℝ) + 1 - m/2^40 := by
  have h' := (Nat.cast_le (α := ℝ)).mpr h
  unfold posP negP at h'
  have hs : (((2*k+1)*2^40 - m : ℕ) : ℝ) = (2*k+1)*2^40 - m := by
    rw [Nat.cast_sub (by nlinarith)]; push_cast; ring
  simp only [Nat.cast_add, Nat.cast_mul, hs] at h'
  push_cast at h'
  simp only [pow_mul'] at h'
  have P0 : (0:ℝ) < 2^E := by positivity
  generalize (2:ℝ)^E = P at h' P0 ⊢
  generalize (z:ℝ) = Z at h' ⊢
  have K : (0:ℝ) < 2^40*39916800*P^5 := by positivity
  have e1 : (2*(k:ℝ) + 1 - m/2^40)*(2^40*39916800*P^5) = ((2*k+1)*2^40 - m)*39916800*P^5 := by
    field_simp
  have e2 : 2^25*(gS (Z/P) + 2*(Z/P)^5/39916800)*(2^40*39916800*P^5) =
      2^65*(6652800*Z*P^4 + 7920*Z^3*P^2 + 2*Z^5) - 2^65*(332640*Z^2*P^3 + 110*Z^4*P) := by
    unfold gS; field_simp; ring
  refine le_of_mul_le_mul_right ?_ K
  rw [e1, e2]
  linarith

theorem z_eq (p M t : ℕ) : (((p*M)^2 : ℕ) : ℝ)/2^(128+2*t) = ((p:ℝ)/2^64*(M/2^t))^2 := by
  push_cast
  rw [pow_add, pow_mul']
  field_simp

theorem margin_le (t : ℕ) : margin t ≤ 2^22 := by
  unfold margin; cases Nat.beq t 29 <;> decide

/-- `lowOk` at `a`: every input from `a` on in the binade has `Y ≥ 2k-1+D`. -/
theorem low_mono {t k a : ℕ} (t1 : 29 ≤ t) (h : lowOk t k a = true) (a1 : 1 ≤ a) {M : ℕ} (am : a ≤ M)
    (m2 : M < 2^24) : 2*(k:ℝ) - 1 + margin t/2^40 ≤ Ysm t M := by
  have mg : (margin t : ℝ) ≤ 2^22 := by exact_mod_cast margin_le t
  rcases Nat.eq_zero_or_pos k with rfl | k1
  · have := ysm_nonneg t M
    push_cast
    have : (margin t : ℝ)/2^40 ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  obtain ⟨j, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
  unfold lowOk at h
  rw [show Nat.beq (j+1) 0 = false from rfl, Bool.false_or, Program.forceNat_eq, Nat.ble_eq] at h
  rw [show 2*(j+1)-1 = 2*j+1 by omega] at h
  have L := low_alg h
  rw [z_eq] at L
  -- the series at the smaller angle, and the decrease of `sinc`
  obtain ⟨p1, -⟩ := piL_le
  have a0 : (0:ℝ) < a := by exact_mod_cast a1
  have T : (0:ℝ) < 2^t := by positivity
  have pL0 : (0:ℝ) < piL := by
    have : 1 ≤ piL := by unfold piL; decide
    exact_mod_cast this
  set uL := (piL:ℝ)/2^64*(a/2^t)
  have u0 : 0 < uL := by positivity
  have uu : uL ≤ π*(a/2^t) := by
    have : (piL:ℝ)/2^64 ≤ π := by rw [div_le_iff₀ (by positivity)]; exact p1
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have ab := angle_small t1 (show a < 2^24 by omega)
  have ua : π*((a:ℝ)/2^t) ≤ π/32 := by nlinarith [pi_pos]
  have u1 : uL ≤ 1 := by linarith [pi_lt_four]
  have S := sinc_series u0 u1
  have dec := sinc_anti u0 uu (by linarith [pi_pos])
  have Y := ysm_mono t1 a1 am m2
  unfold Ysm at Y ⊢
  have := (abs_le.mp S).1
  linarith

/-- `highOk` at `b`: every input up to `b` has `Y ≤ 2k+1-D`. -/
theorem high_mono {t k b : ℕ} (t1 : 29 ≤ t) (h : highOk t k b = true) (b2 : b < 2^24) {M : ℕ} (m1 : 1 ≤ M)
    (mb : M ≤ b) : Ysm t M ≤ 2*(k:ℝ) + 1 - margin t/2^40 := by
  unfold highOk at h
  rw [Program.forceNat_eq, Nat.ble_eq] at h
  have H := high_alg (le_trans (margin_le t) (by norm_num)) h
  rw [z_eq] at H
  obtain ⟨-, p2⟩ := piL_le
  have b1 : 1 ≤ b := le_trans m1 mb
  have b0 : (0:ℝ) < b := by exact_mod_cast b1
  have T : (0:ℝ) < 2^t := by positivity
  set uH := (piH:ℝ)/2^64*(b/2^t)
  have uu : π*(b/2^t) ≤ uH := by
    have : π ≤ (piH:ℝ)/2^64 := by rw [le_div_iff₀ (by positivity)]; exact p2
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have ub0 : 0 < π*((b:ℝ)/2^t) := by positivity
  have u0 : 0 < uH := lt_of_lt_of_le ub0 uu
  have ab := angle_small t1 b2
  have pH : (piH:ℝ)/2^64 ≤ 4 := by
    have : piH ≤ 4*2^64 := by unfold piH; decide
    have : (piH:ℝ) ≤ 4*2^64 := by exact_mod_cast this
    rw [div_le_iff₀ (by positivity)]; linarith
  have u1 : uH ≤ 1 := by
    have : uH ≤ 4*(1/32) := mul_le_mul pH ab (by positivity) (by norm_num)
    linarith
  have S := sinc_series u0 u1
  have dec := sinc_anti ub0 uu (by linarith [pi_gt_three])
  have Y := ysm_mono t1 m1 mb b2
  unfold Ysm at Y ⊢
  have := (abs_le.mp S).2
  linarith

/-! ### The walk -/

theorem downFrom_sound {t k : ℕ} {deep cont : ℕ → Bool} : ∀ (f m : ℕ), downFrom t k deep cont f m = true →
    ∃ b ≤ m, highOk t k b = true ∧ cont b = true ∧ ∀ M, b < M → M ≤ m → deep M = true
  | 0, m, h => by simp [downFrom] at h
  | f+1, m, h => by
    simp only [downFrom] at h
    cases hh : highOk t k m
    · rw [hh, Bool.cond_false, Bool.and_eq_true] at h
      obtain ⟨b, bm, h1, h2, h3⟩ := downFrom_sound f (m-1) h.2
      refine ⟨b, by omega, h1, h2, fun M c1 c2 => ?_⟩
      by_cases e : M = m
      · rw [e]; exact h.1
      · exact h3 M c1 (by omega)
    · rw [hh, Bool.cond_true] at h
      exact ⟨m, le_rfl, hh, h, fun M c1 c2 => absurd c2 (by omega)⟩

theorem upFrom_sound {t k : ℕ} {deep cont : ℕ → Bool} : ∀ (f m : ℕ), upFrom t k deep cont f m = true →
    ∃ a ≥ m, (2^24 ≤ a ∨ lowOk t k a = true) ∧ cont a = true ∧ ∀ M, m ≤ M → M < a → deep M = true
  | 0, m, h => by simp [upFrom] at h
  | f+1, m, h => by
    simp only [upFrom] at h
    cases hh : (Nat.ble (2^24) m || lowOk t k m)
    · rw [hh, Bool.cond_false, Bool.and_eq_true] at h
      obtain ⟨a, am, h1, h2, h3⟩ := upFrom_sound f (m+1) h.2
      refine ⟨a, by omega, h1, h2, fun M c1 c2 => ?_⟩
      by_cases e : M = m
      · rw [e]; exact h.1
      · exact h3 M (by omega) c2
    · rw [hh, Bool.cond_true] at h
      rw [Bool.or_eq_true, Nat.ble_eq] at hh
      exact ⟨m, le_rfl, hh, h, fun M c1 c2 => absurd c2 (by omega)⟩

theorem walk_sound {t : ℕ} {deep : ℕ → Bool} {stop : ℕ} (t1 : 29 ≤ t) : ∀ (f k a : ℕ),
    walk t deep stop f k a = true → lowOk t k a = true → 1 ≤ a →
      ∀ M, a ≤ M → M < stop → M < 2^24 → Spaced t M ∨ deep M = true
  | 0, k, a, h, _, _ => by simp [walk] at h
  | f+1, k, a, h, hl, a1 => by
    intro M am ms m2
    simp only [walk, Bool.or_eq_true, Nat.ble_eq] at h
    rcases h with (h | h) | h
    · omega
    · exact .inl ⟨k, low_mono t1 hl a1 am m2, high_mono t1 h (by norm_num) (by omega) (by omega)⟩
    · rw [Program.forceNat_eq] at h
      generalize cand t k 40 a = c at h
      obtain ⟨b, bc, hb, hc, hd⟩ := downFrom_sound _ _ h
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hc
      obtain ⟨⟨ab, b2⟩, hu⟩ := hc
      obtain ⟨a', ca, ha', hw, hd'⟩ := upFrom_sound _ _ hu
      by_cases c1 : M ≤ b
      · exact .inl ⟨k, low_mono t1 hl a1 am m2, high_mono t1 hb b2 (by omega) c1⟩
      by_cases c2 : M ≤ c
      · exact .inr (hd M (by omega) c2)
      by_cases c3 : M < a'
      · exact .inr (hd' M (by omega) c3)
      rcases ha' with ha' | ha'
      · omega
      · exact walk_sound t1 f (k+1) a' hw ha' (by omega) M (by omega) ms m2

/-- **A passed piece**: from `a` up to `stop`, each input of the binade is spaced from the midpoints or deep. -/
theorem piece_sound {t k a stop fuel : ℕ} (t1 : 29 ≤ t) (h : piece t k a stop fuel = true) (a1 : 1 ≤ a) {M : ℕ}
    (am : a ≤ M) (ms : M < stop) (m2 : M < 2^24) : Spaced t M ∨ smallDeep t M = true := by
  unfold piece at h
  rw [Bool.and_eq_true] at h
  exact walk_sound t1 fuel k a h.2 h.1 a1 M am ms m2

end AsIfReal.TrigSinc
