import AsIf.Math64.Source.Log
import AsIfReal.Math64.Irrational
import AsIfReal.Math64.LogRound

/-!
**`as_if_log_cr` is the natural logarithm, correctly rounded**, for every binary64 word.
-/

namespace AsIfReal.Math64
open AsIf AsIf.Math64 AsIf.Float64 LogCore LogRound

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

theorem log_close (fuel : ℕ) {x : W64} (h0 : 0 < x.toNat) (h : x.toNat < 0x7ff0000000000000)
    (ne : x ≠ 0x3ff0000000000000#64) : as_if_log_cr fuel x =
      close fuel (asif_m64_ln (asif_m64_normalize x)).hi (asif_m64_ln (asif_m64_normalize x)).lo
        0x3b80000000000000#64 (asif_m64_normalize x) 0#64 0#32 := by
  unfold as_if_log_cr
  dsimp only
  rw [range, decide_eq_true ⟨h0, h⟩, beq_eq_false_iff_ne.mpr ne, Bool.not_true, Bool.cond_false,
    Bool.cond_false]
  unfold close
  dsimp only

/-- **`as_if_log_cr` is correctly rounded.** For every positive finite input other than 1, normal or
subnormal, the program ends, and the result is the real number `log x` rounded to nearest, ties to
even. -/
theorem log_correct {x : W64} (fx : finite x) (pos : 0 < real64 x) (ne : real64 x ≠ 1) :
    ∃ y, Rounds64 (Real.log (real64 x)) y ∧ ∃ n, ∀ fuel ≥ n, as_if_log_cr fuel x = some y := by
  obtain ⟨h0, h⟩ := positive fx pos
  obtain ⟨m1, m2, e1, -⟩ := normalize_eq h0 h
  obtain ⟨⟨fh, fl⟩, l, a, r⟩ := ln_correct h0 h ne
  have X := normalize_real h0 h
  have ne' : x ≠ 0x3ff0000000000000#64 := by rintro rfl; exact ne real64_one
  simp only [log_close _ h0 h ne']
  generalize asif_m64_normalize x = n at *
  obtain ⟨-, v1, v2⟩ := log_size m1 m2 (by omega) (by omega) X ne
  obtain ⟨z1, z2⟩ := argument m1 m2 e1
  rw [← X] at z2
  generalize asif_m64_ln n = y at *
  unfold realDD at l a r
  obtain ⟨c0, c1⟩ := real64_power (w := 0x3b80000000000000#64) (b := 952) rfl (by decide)
    (by decide)
  have c1 : real64 0x3b80000000000000#64 = 1/2^71 := by
    rw [c1, show ((952:ℕ):ℤ) - 1023 = -((71:ℕ):ℤ) by norm_num, zpow_neg, zpow_natCast, one_div]
  have s := abs_sum (le_refl |real64 y.hi|) (le_refl |real64 y.lo|)
  have hi0 := abs_nonneg (real64 y.hi)
  refine close_rounds fh fl c0 c1.ge (by rw [c1]; norm_num) (by linarith) (by linarith)
    (by linarith) (by rw [c1]; linarith) (by linarith [abs_nonneg (Real.log (real64 x))]) ?_ ?_
  · intro m k
    rw [X]
    have := AsIfReal.Math64.log_ne_dyadic (m := n.m.toNat) (e := (n.e.toNat : ℤ) - 1126)
        (n := m) (k := k)
      (by omega) (by rw [X] at ne; exact_mod_cast ne)
    exact_mod_cast this
  · intro minus y s hy
    obtain ⟨N, hN⟩ := ln_side_exp_ends (minus := minus) (s := s) (eb := 0#32) z1 (.inl hy)
    refine ⟨N, fun fuel le => ?_⟩
    rw [hN fuel le, z2]
    simp only [Real.log_lt_iff_lt_exp pos]

/-- **Every input.** Both zeros give `-inf`, 1 gives `+0` and `+inf` gives `+inf`. Negative numbers,
`-inf` and NaNs give the NaN of the model. All other inputs are correctly rounded. -/
theorem log_every (x : W64) :
    (x.toNat % 2^63 = 0 ∧ ∀ fuel, as_if_log_cr fuel x = some 0xfff0000000000000#64) ∨
    (x = 0x3ff0000000000000#64 ∧ ∀ fuel, as_if_log_cr fuel x = some 0#64) ∨
    (finite x ∧ 0 < real64 x ∧ real64 x ≠ 1 ∧ ∃ y, Rounds64 (Real.log (real64 x)) y ∧
      ∃ n, ∀ fuel ≥ n, as_if_log_cr fuel x = some y) ∨
    (x = 0x7ff0000000000000#64 ∧ ∀ fuel, as_if_log_cr fuel x = some x) ∨
    ((0x7ff0000000000000 < x.toNat % 2^63 ∨ 2^63 < x.toNat) ∧
      ∀ fuel, as_if_log_cr fuel x = some 0x7ff8000000000000#64) := by
  rcases cases x with ⟨h, c⟩ | ⟨rfl, -⟩ | h | ⟨h, c⟩ | ⟨h, c⟩
  · exact .inl ⟨h, fun fuel => by unfold as_if_log_cr; dsimp only; rw [c.1, c.2, Bool.cond_true]⟩
  · exact .inr (.inl ⟨rfl, fun fuel => by
      unfold as_if_log_cr
      dsimp only
      rw [range, decide_eq_true (by decide), beq_self_eq_true, Bool.not_true, Bool.cond_false,
        Bool.cond_true]⟩)
  · exact .inr (.inr (.inl ⟨h.1, h.2.1, h.2.2, log_correct h.1 h.2.1 h.2.2⟩))
  · exact .inr (.inr (.inr (.inl ⟨h, fun fuel => by
      unfold as_if_log_cr; dsimp only; rw [c.1, c.2, Bool.cond_true]⟩)))
  · exact .inr (.inr (.inr (.inr ⟨h, fun fuel => by
      unfold as_if_log_cr; dsimp only; rw [c.1, c.2, Bool.cond_true]⟩)))

end AsIfReal.Math64
