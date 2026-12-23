import AsIfReal.StirlingModel
import AsIfReal.StirlingPairs
import AsIfReal.Cospi

/-! From a pair that is close to a number, and a number that is clear of the midpoints, to the rounded word. -/

namespace AsIfReal.Stirling
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Alg Real
open AsIfReal.Softsign

set_option exponentiation.threshold 600
set_option maxRecDepth 10000

variable {r : DF} {x y ε E : ℝ}

/-- A midpoint is an odd number of 25 bits times a power of two, or lies below the normal numbers. -/
theorem cut_form (i : ℕ) : (∃ (z : ℕ) (j : ℤ), 2^24 < z ∧ z < 2^25 ∧ z % 2 = 1 ∧ cut i = z*2^j) ∨
    cut i ≤ (1 - 1/2^24)/2^126 := by
  obtain ⟨M, e, h, ub, -, lb⟩ := mid_spec i
  unfold cut
  rw [h]
  by_cases c : 2^23 ≤ M
  · refine .inl ⟨2*M+1, (e:ℤ) - 150, by omega, by omega, by omega, ?_⟩
    rw [zpow_sub₀ two_ne_zero, zpow_natCast, show (150:ℤ) = ((150:ℕ):ℤ) from rfl, zpow_natCast]
    push_cast; ring
  · obtain rfl : e = 0 := by omega
    right
    have : ((2*M+1 : ℕ) : ℝ) ≤ (2^24 - 1 : ℕ) := by exact_mod_cast (show 2*M+1 ≤ 2^24-1 by omega)
    rw [div_le_iff₀ (by positivity)]
    push_cast [show (2^24 - 1 : ℕ) = 16777215 from rfl] at this ⊢
    norm_num at *; linarith

theorem Clear.cut (c : Clear ε y) (hε : ε ≤ 1/2^30) (lo : 1/2^126 ≤ y) (i : ℕ) : ε*y < |y - AsIfReal.cut i| := by
  have y0 : 0 < y := lt_of_lt_of_le (by positivity) lo
  rcases cut_form i with ⟨z, j, a, b, o, e⟩ | h
  · rw [e]; exact c z j a b o
  · have e : ε*y ≤ 1/2^30*y := by gcongr
    have k : (1 - 1/2^24)/2^126 ≤ (1 - 1/2^24)*y := by
      rw [div_eq_mul_one_div]; gcongr
    have : ε*y < y - AsIfReal.cut i := by linarith
    exact this.trans_le (le_abs_self _)

/-- Two numbers with no midpoint between them have the same rounding. -/
theorem nearest_same {v : ℝ} {w : W} (h : Nearest v w) (far : ∀ i, |v - y| < |y - cut i|) : Nearest y w := by
  refine ⟨h.1, fun i hi => ?_⟩
  rw [h.2 i hi]
  have f := far i
  rcases lt_or_ge (y - cut i) 0 with s | s
  · rw [abs_of_neg s, abs_lt] at f
    constructor <;> rintro (c | c) <;> linarith
  · rw [abs_of_nonneg s, abs_lt] at f
    exact ⟨fun _ => .inl (by linarith), fun _ => .inl (by linarith)⟩

/-- **The last addition gives the correct result.** -/
theorem nearest_pair (h : Is r y E) (c : Clear ε y) (hε : ε ≤ 1/2^30) (lo : 1/2^126 ≤ y) (e : E ≤ ε*y) :
    Nearest y (fadd r.hi r.lo) := by
  have y0 : 0 < y := lt_of_lt_of_le (by positivity) lo
  have near := h.2.trans e
  have s : ε*y ≤ 1/2^30*y := by gcongr
  have v0 : 0 < dv r := by have := (abs_le.mp near).1; linarith
  rcases nearest_sum h.1.hi h.1.lo v0.ne' with n | n
  · exact nearest_same n.2 fun i => near.trans_lt (c.cut hε lo i)
  · exact absurd v0 (not_lt.mpr n.1.le)

/-- The rounding function of the proofs gives the word nearest to `N/d` units. -/
theorem nearest_round {d : ℕ} (hd : 0 < d) (N : ℕ) {w : W} (hw : w.toNat = round F d N) :
    Nearest ((N:ℝ)/d/2^149) w := by
  have c := round_correct F hd N
  rw [F_inf, ← hw] at c
  refine ⟨c.1, fun i hi => ?_⟩
  rw [c.2 i hi]
  have D : (0:ℝ) < d := by exact_mod_cast hd
  have two : (2:ℝ)^150 = 2*2^149 := by norm_num
  have key : cut i = ((mid i : ℕ) : ℝ)/2/2^149 := by unfold cut; rw [two]; field_simp
  have m : mid i*d = d*value F.n i + d*value F.n (i+1) := by unfold mid; ring
  have p : (2:ℝ)^149 ≠ 0 := by positivity
  rw [key, div_lt_div_iff_of_pos_right (by positivity), div_left_inj₀ p, div_lt_div_iff₀ two_pos D,
    div_eq_div_iff two_ne_zero D.ne']
  have a : ((mid i : ℕ) : ℝ)*d < N*2 ↔ mid i*d < 2*N := by rw [mul_comm (2:ℕ)]; exact_mod_cast Iff.rfl
  have b : ((mid i : ℕ) : ℝ)*d = N*2 ↔ mid i*d = 2*N := by rw [mul_comm (2:ℕ)]; exact_mod_cast Iff.rfl
  rw [a, b, m]
  exact Iff.rfl

/-- A word and zero. -/
theorem is_word {w : W} (f : finite w) : Is ⟨w, 0#32⟩ (real w) 0 := by
  have z : real 0#32 = 0 := by unfold real; rw [show val 0#32 = 0 by decide +kernel]; simp
  refine ⟨⟨f, by show finite (0#32 : W); unfold finite; decide +kernel, ?_⟩, ?_⟩
  · dsimp only; rw [z, abs_zero]; positivity
  · unfold dv; dsimp only; rw [z, add_zero, _root_.sub_self, abs_zero]

end AsIfReal.Stirling
