import AsIfReal.LambertWGrid
import AsIfReal.Logf
import AsIfReal.Rsqrt

/-!
The words that the points of `lambert_w0f` take from the library. A comparison with the midpoints
around a word determines the logarithm or the reciprocal square root, because `logf_correct` and
`rsqrtf_correct` say how those functions round.
-/

namespace AsIfReal.LambertW
open AsIf AsIf.Lam AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real

set_option maxRecDepth 10000
set_option exponentiation.threshold 2000

/-- A value strictly between the midpoints around the word `a` rounds to it. -/
theorem word_between {v : ℝ} {y : W} {a : ℕ} (h : Nearest v y) (a0 : 0 < a) (a1 : a < 0x7f800000)
    (lo : cut (a-1) < v) (hi : v < cut a) : y = BitVec.ofNat 32 a := by
  have e : (BitVec.ofNat 32 a).toNat = a := by rw [BitVec.toNat_ofNat]; omega
  exact h.unique (nearest_between (by rw [e]; omega) (by rw [e]; exact a0) (by rw [e]; exact lo) (by rw [e]; exact hi))

/-- The comparisons of an exponential with a word. -/
theorem exp_side {s : ℤ} {x : W} :
    (expBelow s (val x) = true → exp (s/2^60) < real x) ∧ (expAbove s (val x) = true → real x < exp (s/2^60)) := by
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 2^1700 := ⟨_, rfl⟩
  have Q0 : 0 < Q := by rw [hQ]; positivity
  have U : (0:ℝ) < 3628800*Q := by positivity
  have core (c : ℤ) (cell : Exp.inCell (Exp.offset (2^100) 60 s c) = true) (hs : s.natAbs ≤ 2^67) :
      |(Exp.precise (2^100) 60 s c : ℝ)/(3628800*Q) - fraction c (s/2^60)| ≤ 1/2^86 := by
    have P : (0:ℝ) < 2^60 := by positivity
    have small : |(s:ℝ)/2^60| ≤ 128 := by
      have : |(s:ℝ)| ≤ 2^67 := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast hs
      rw [abs_div, abs_of_pos P, div_le_iff₀ P]; norm_num at *; linarith
    rw [hQ]
    refine (point_near small ?_ cell).2.2
    have : (s:ℝ)/2^60 - s*((2^100*2^(60-60) : ℕ) : ℝ)/2^160 = 0 := by
      rw [show (2:ℝ)^160 = 2^100*2^60 by rw [← pow_add]]
      push_cast; norm_num; field_simp; ring
    rw [this, abs_zero]; positivity
  have v (c : ℤ) (hK : 0 ≤ 1551 - c/32) : (val x:ℝ)*((Exp.units (1551 - c/32).toNat : ℤ) : ℝ) =
      real x/(2:ℝ)^(c/32)*(3628800*Q) := by
    rw [hQ, show (1551:ℤ) = ((1551:ℕ):ℤ) from rfl, units_split hK]
    unfold real
    rw [pow_split (a := 149) (b := 1551) (c := 1700) rfl]
    generalize (2:ℝ)^1551 = R
    field_simp
  have mg : ((Exp.units 1615 : ℤ) : ℝ) = 1/2^85*(3628800*Q) := by rw [hQ]; exact margin_real
  clear hQ
  have n : (1:ℝ)/2^86 ≤ 1/2^85 := by norm_num
  constructor
  · intro h
    simp only [expBelow, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨cell, hK⟩, hs⟩, h⟩ := h
    generalize Exp.cellOf (2^100) 60 s = c at *
    have b := abs_le.mp (core c cell hs)
    have h : (Exp.precise (2^100) 60 s c : ℝ) + ((Exp.units 1615 : ℤ) : ℝ) <
        (val x:ℝ)*((Exp.units (1551 - c/32).toNat : ℤ) : ℝ) := by exact_mod_cast h
    rw [v c hK, mg, show (Exp.precise (2^100) 60 s c : ℝ) =
      (Exp.precise (2^100) 60 s c : ℝ)/(3628800*Q)*(3628800*Q) by rw [div_mul_cancel₀ _ U.ne'],
      ← add_mul] at h
    have h := lt_of_mul_lt_mul_right h U.le
    rw [lt_div_iff₀ (by positivity)] at h
    rw [exp_split c, mul_comm]
    refine lt_of_le_of_lt ?_ h
    gcongr
    linarith [b.1]
  · intro h
    simp only [expAbove, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨cell, hK⟩, hs⟩, h⟩ := h
    generalize Exp.cellOf (2^100) 60 s = c at *
    have b := abs_le.mp (core c cell hs)
    have h : (val x:ℝ)*((Exp.units (1551 - c/32).toNat : ℤ) : ℝ) + ((Exp.units 1615 : ℤ) : ℝ) <
        (Exp.precise (2^100) 60 s c : ℝ) := by exact_mod_cast h
    rw [v c hK, mg, show (Exp.precise (2^100) 60 s c : ℝ) =
      (Exp.precise (2^100) 60 s c : ℝ)/(3628800*Q)*(3628800*Q) by rw [div_mul_cancel₀ _ U.ne'],
      ← add_mul] at h
    have h := lt_of_mul_lt_mul_right h U.le
    have h : real x/(2:ℝ)^(c/32) < fraction c (s/2^60) := by linarith [b.2]
    rw [div_lt_iff₀ (by positivity)] at h
    rw [exp_split c, mul_comm]
    exact h

/-- A midpoint in units of `2^-60`. -/
theorem cut_units {k : ℕ} (h : mid k % 2^90 = 0) : (((mid k/2^90 : ℕ) : ℤ) : ℝ)/2^60 = cut k := by
  have e : mid k = mid k/2^90*2^90 := (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)).symm
  have e : (mid k : ℝ) = ((mid k/2^90 : ℕ) : ℝ)*2^90 := by exact_mod_cast e
  unfold cut
  rw [e, show (2:ℝ)^150 = 2^90*2^60 by rw [← pow_add], Int.cast_natCast]
  field_simp

theorem log_word {x : W} {a : ℕ} (fx : finite x) (h : logOk x a = true) :
    as_if_logf_cr x = BitVec.ofNat 32 a := by
  simp only [logOk, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨a0, a1⟩, d1⟩, d2⟩, lo⟩, hi⟩ := h
  have lo := exp_side.1 lo
  have hi := exp_side.2 hi
  rw [cut_units d1] at lo
  rw [cut_units d2] at hi
  have c0 : 0 ≤ cut (a-1) := by unfold cut; positivity
  have one : 1 < real x := lt_of_le_of_lt (one_le_exp c0) lo
  have pos : 0 < real x := by linarith
  have lo := (lt_log_iff_exp_lt pos).mpr lo
  have hi := (log_lt_iff_lt_exp pos).mpr hi
  rcases logf_correct fx pos one.ne' with ⟨-, r⟩ | ⟨neg, -⟩
  · exact word_between r a0 a1 lo hi
  · linarith

theorem root_word {p : W} {v a : ℕ} (fp : finite p) (hv : val p = v) (v0 : 0 < v) (h : rootOk v a = true) :
    as_if_rsqrtf_cr p = BitVec.ofNat 32 a := by
  simp only [rootOk, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨⟨a0, a1⟩, lo⟩, hi⟩ := h
  have r : real p = (v:ℝ)/2^149 := by unfold real; rw [hv, Int.cast_natCast]
  have pos : 0 < real p := by
    have : (0:ℝ) < v := by exact_mod_cast v0
    rw [r]; positivity
  have s0 : 0 < √(real p) := sqrt_pos.mpr pos
  have sq : √(real p)^2 = real p := sq_sqrt pos.le
  -- The square of a midpoint times `p`.
  have e (k : ℕ) : (cut k*√(real p))^2 = (v:ℝ)*(mid k:ℝ)^2/2^449 := by
    rw [mul_pow, sq, r]; unfold cut
    rw [show (2:ℝ)^449 = 2^149*(2^150)^2 by rw [← pow_mul, ← pow_add]]
    field_simp
  have c0 (k : ℕ) : 0 ≤ cut k*√(real p) := by unfold cut; positivity
  have lo : (v:ℝ)*(mid (a-1):ℝ)^2 < 2^449 := by exact_mod_cast lo
  have hi : (2:ℝ)^449 < v*(mid a:ℝ)^2 := by exact_mod_cast hi
  have P : (0:ℝ) < 2^449 := by positivity
  refine word_between (rsqrtf_correct fp pos) a0 a1 ?_ ?_
  · rw [lt_div_iff₀ s0]
    refine lt_of_pow_lt_pow_left₀ 2 zero_le_one ?_
    rw [e, one_pow, div_lt_one P]; exact lo
  · rw [div_lt_iff₀ s0]
    refine lt_of_pow_lt_pow_left₀ 2 (c0 a) ?_
    rw [e, one_pow, one_lt_div P]; exact hi

/-- **The library has the values that the points use.** -/
theorem library {x : W} (fx : finite x) (a b : ℕ) : Library x a b where
  root fp _ hv v0 h := root_word fp hv v0 h
  log h := log_word fx h
  loglog fa h := log_word fa h

end AsIfReal.LambertW
