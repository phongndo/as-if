import AsIfReal.TgammaPoint
import AsIfReal.TgammaRings

/-!
The families of inputs: which number of which sweep an input is, and what `Lists` means for it.
-/

namespace AsIfReal.Tgamma
open Real
open AsIf AsIf.Tgamma AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Sweep AsIf.Grid AsIf.Alg Softsign AsIfReal.Erf

set_option maxRecDepth 10000

/-! ### Listed inputs -/

theorem lists_hits {h : Plain} {N : ℕ} (c : h.Covers N) (l : h.Lists N) : N ∈ h.hits := by
  obtain ⟨l, m, r⟩ := l
  refine mem_walk (0, []) (j := N/2^(h.γ₂+1+h.k) - h.a₀) (by have := c.1; have := c.2; omega) ?_
  rw [show h.a₀ + (N/2^(h.γ₂+1+h.k) - h.a₀) = N/2^(h.γ₂+1+h.k) from Nat.add_sub_cancel' c.1]
  exact List.mem_map.mpr ⟨_, mem_skipHits m r, by rw [Nat.mul_comm, Nat.div_add_mod]⟩

/-- The part of a covered number is one of the list. -/
theorem part_mem {h : Plain} {N : ℕ} (c : h.Covers N) : h.part N ∈ h.S := by
  have b : N/2^(h.γ₂+1+h.k) - h.a₀ < h.S.length := by have := c.1; have := c.2; omega
  unfold Plain.part
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem b]
  exact List.getElem_mem b

theorem enough_sound {milli need : ℕ} (h : enough milli need = true) {E : ℝ} (e : E ≤ milli/1000) : need ≤ 2^30 ∧ 4096*E + 3 ≤ need := by
  simp only [enough, Bool.and_eq_true, Nat.ble_eq] at h
  refine ⟨h.2, ?_⟩
  have : (4096*milli + 3000 : ℝ) ≤ 1000*need := by exact_mod_cast h.1
  linarith

theorem left_milli (n : ℕ) : leftError n = (leftMilli n : ℝ)/1000 := by
  match n with
  | 0 => norm_num [leftError, leftMilli]
  | 1 => norm_num [leftError, leftMilli]
  | n+2 => simp only [leftError, leftMilli]; push_cast; ring

/-! ### Words -/

/-- A normal number is `m*2^c` for its significand `m`. -/
theorem word_parts {x : W} (big : 2^23 ≤ (val x).natAbs) : ∃ c m : ℕ, 2^23 ≤ m ∧ m < 2^24 ∧ (val x).natAbs = m*2^c := by
  rw [val_mag] at big ⊢
  obtain ⟨q, hq⟩ : ∃ q, q = x.toNat % F.sign := ⟨_, rfl⟩
  rw [← hq] at big ⊢
  have q1 : 2^23 ≤ q := by
    by_contra h
    have := value_strict (Nat.not_le.mp h)
    rw [show value F.n (2^23) = 2^23 by decide +kernel] at this
    omega
  refine ⟨q/2^23 - 1, 2^23 + q%2^23, by omega, by omega, ?_⟩
  have := AsIf.MathCore.value_at (k := q/2^23 - 1) (m := 2^23 + q%2^23) (by omega) (by omega)
  rwa [show (q/2^23-1)*2^23 + (2^23 + q%2^23) = q by omega] at this

/-- The exponent follows from the binade. -/
theorem word_binade {x : W} {c : ℕ} (lo : 2^(23+c) ≤ (val x).natAbs) (hi : (val x).natAbs < 2^(24+c)) :
    ∃ m : ℕ, 2^23 ≤ m ∧ m < 2^24 ∧ (val x).natAbs = m*2^c := by
  obtain ⟨c', m, m1, m2, e⟩ := word_parts (le_trans (Nat.pow_le_pow_right (by decide) (by omega)) lo)
  have : c' = c := by
    rw [e] at lo hi
    rcases Nat.lt_trichotomy c' c with h | h | h
    · have a : m*2^c' < 2^(24+c') := by rw [pow_add]; exact Nat.mul_lt_mul_of_pos_right m2 (by positivity)
      have b : 2^(24+c') ≤ 2^(23+c) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · exact h
    · have a : 2^(23+c') ≤ m*2^c' := by rw [pow_add]; exact Nat.mul_le_mul_right _ m1
      have b : 2^(24+c) ≤ 2^(23+c') := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  exact ⟨m, m1, m2, this ▸ e⟩

theorem real_mag (x : W) : |real x| = ((val x).natAbs : ℝ)/2^149 := by
  unfold real; rw [abs_div, abs_int, abs_of_pos (show (0:ℝ) < 2^149 by positivity)]

/-- `|x| = m/2^g` in the binade from `2^(23-g)` to `2^(24-g)`. -/
theorem word_grid {x : W} {g : ℕ} (g149 : g ≤ 149) (lo : 2^23/2^g ≤ |real x|) (hi : |real x| < 2^24/2^g) :
    ∃ m : ℕ, 2^23 ≤ m ∧ m < 2^24 ∧ |real x| = (m:ℝ)/2^g ∧ (val x).natAbs = m*2^(149-g) := by
  have T : (0:ℝ) < 2^149 := by positivity
  have G : (0:ℝ) < 2^g := by positivity
  have s : (2:ℝ)^149 = 2^(149-g)*2^g := by rw [← pow_add, Nat.sub_add_cancel g149]
  rw [real_mag] at lo hi ⊢
  rw [div_le_div_iff₀ G T, s, ← mul_assoc] at lo
  rw [div_lt_div_iff₀ T G, s, ← mul_assoc] at hi
  have lo := le_of_mul_le_mul_right lo G
  have hi := lt_of_mul_lt_mul_right hi G.le
  obtain ⟨m, m1, m2, e⟩ := word_binade (x := x) (c := 149-g) (by rw [pow_add]; exact_mod_cast lo) (by rw [pow_add]; exact_mod_cast hi)
  refine ⟨m, m1, m2, ?_, e⟩
  rw [e, s]; push_cast; field_simp

/-! ### Listed and table inputs -/

/-- The inputs of the table. -/
theorem table_rounds {l : List Spot} (words : hardInputs = l.map Spot.word) (ok : l.all AsIf.Tgamma.pointOk = true) {x : W} (h : x ∈ hardInputs) :
    Rounds (Gamma (real x)) (as_if_tgammaf_cr x) := by
  rw [words] at h
  obtain ⟨s, m, rfl⟩ := List.mem_map.mp h
  have p := List.all_eq_true.mp ok s m
  have q := p
  unfold AsIf.Tgamma.pointOk at q
  rw [Bool.and_eq_true, forceWord_eq] at q
  obtain ⟨fits, q⟩ := q
  obtain ⟨ve, i, q⟩ := AsIf.BesselJ.Run.wordK_sound q
  rw [Bool.and_eq_true, decide_eq_true_eq] at q
  have g149 : s.g ≤ 149 := by simp only [Spot.fits, Bool.and_eq_true, Nat.ble_eq] at fits; exact fits.1.2
  refine point_rounds p i.fin ?_
  have T : (2:ℝ)^149 = 2^(149-s.g)*2^s.g := by rw [← pow_add, Nat.sub_add_cancel g149]
  unfold real
  rw [q.1.1, T]; push_cast
  rw [mul_comm (2^(149-s.g) : ℝ), mul_div_mul_right _ _ (by positivity)]

end AsIfReal.Tgamma
