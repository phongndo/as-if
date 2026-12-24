import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.NumberTheory.Niven
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Transcendental.Lindemann.Basic

/-!
Where the elementary functions take rational values. A slow path doubles its precision until it can
tell the side of a midpoint. It stops because the value is never a midpoint, which is a number
`m * 2^e`. So every result comes twice: as `Irrational` for a rational argument, and as `≠` for
arguments and values of the form `m * 2^e` with integers `m` and `e`.

The source of most of this is the theorem of Lindemann: `exp a` is transcendental for every
algebraic `a ≠ 0`.
-/

namespace AsIfReal.Math64
open Real

/-! Numbers `m * 2^e`. -/

theorem dyadic_cast (m e : ℤ) : ((m * 2^e : ℚ) : ℝ) = (m:ℝ) * 2^e := by push_cast; rfl

/-- An irrational number is not a midpoint. -/
theorem _root_.Irrational.ne_dyadic {v : ℝ} (h : Irrational v) (m e : ℤ) : v ≠ m * 2^e := by
  rw [← dyadic_cast]; exact h.ne_rat _

theorem two_zpow_cast (e : ℤ) : ((2^e : ℚ) : ℝ) = 2^e := by push_cast; rfl

theorem dyadic_ne_zero {m : ℤ} (e : ℤ) (h : m ≠ 0) : (m * 2^e : ℚ) ≠ 0 := by positivity

/-- Every `m * 2^e` is a quotient `n / 2^k`. -/
theorem dyadic_div (m e : ℤ) : ∃ (n : ℤ) (k : ℕ), (m * 2^e : ℚ) = n / 2^k := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg e
  · exact ⟨m * 2^k, 0, by push_cast; simp⟩
  · exact ⟨m, k, by rw [zpow_neg, zpow_natCast, div_eq_mul_inv]⟩

/-! Algebraic numbers. -/

theorem algebraic_rat (q : ℚ) : IsAlgebraic ℤ (q:ℝ) :=
  (IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mpr (isAlgebraic_ratCast ℚ q)

theorem algebraic_complex {v : ℝ} : IsAlgebraic ℤ (v:ℂ) ↔ IsAlgebraic ℤ v := by
  rw [← isAlgebraic_algebraMap_iff (R := ℤ) (S := ℝ) (A := ℂ) (algebraMap ℝ ℂ).injective,
    Complex.coe_algebraMap]

theorem irrational_of_transcendental {v : ℝ} (h : Transcendental ℤ v) : Irrational v := by
  rintro ⟨q, rfl⟩
  exact h (algebraic_rat q)

/-! Exponential and logarithm. -/

theorem transcendental_exp {v : ℝ} (v0 : v ≠ 0) (hv : IsAlgebraic ℤ v) :
    Transcendental ℤ (exp v) := by
  intro h
  refine Complex.transcendental_exp (a := v) (by exact_mod_cast v0) (algebraic_complex.mpr hv) ?_
  rw [← Complex.ofReal_exp]
  exact algebraic_complex.mpr h

theorem irrational_exp {q : ℚ} (h : q ≠ 0) : Irrational (exp q) :=
  irrational_of_transcendental (transcendental_exp (by exact_mod_cast h) (algebraic_rat q))

theorem irrational_log {q : ℚ} (h : 0 < q) (h1 : q ≠ 1) : Irrational (log q) := by
  rintro ⟨r, hr⟩
  have p : (0:ℝ) < q := by exact_mod_cast h
  have r0 : r ≠ 0 := by
    rintro rfl
    have := exp_log p
    rw [← hr, Rat.cast_zero, exp_zero] at this
    exact h1 (by exact_mod_cast this.symm)
  refine irrational_exp r0 ⟨q, ?_⟩
  rw [hr, exp_log p]

/-! The circular functions. If one of them is algebraic at `v`, then so is `exp (i v)`. -/

theorem algebraic_exp_I {v : ℝ} (hc : IsAlgebraic ℤ (cos v)) (hs : IsAlgebraic ℤ (sin v)) :
    IsAlgebraic ℤ (Complex.exp (v * Complex.I)) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  exact (algebraic_complex.mpr hc).add
    ((algebraic_complex.mpr hs).mul (Complex.isIntegral_I ℤ).isAlgebraic)

theorem algebraic_sin_of_cos {v : ℝ} (h : IsAlgebraic ℤ (cos v)) : IsAlgebraic ℤ (sin v) := by
  refine .of_pow (n := 2) (by norm_num) ?_
  rw [sin_sq]
  exact isAlgebraic_one.sub (h.pow 2)

theorem algebraic_cos_of_sin {v : ℝ} (h : IsAlgebraic ℤ (sin v)) : IsAlgebraic ℤ (cos v) := by
  refine .of_pow (n := 2) (by norm_num) ?_
  rw [cos_sq']
  exact isAlgebraic_one.sub (h.pow 2)

theorem algebraic_cos_of_tan {v : ℝ} (h : IsAlgebraic ℤ (tan v)) : IsAlgebraic ℤ (cos v) := by
  by_cases c : cos v = 0
  · rw [c]; exact isAlgebraic_zero
  · refine .of_pow (n := 2) (by norm_num) ?_
    rw [← inv_one_add_tan_sq c]
    exact (isAlgebraic_one.add (h.pow 2)).inv

theorem transcendental_cos {v : ℝ} (v0 : v ≠ 0) (hv : IsAlgebraic ℤ v) :
    Transcendental ℤ (cos v) := by
  intro h
  refine Complex.transcendental_exp (a := v * Complex.I) ?_ ?_
    (algebraic_exp_I h (algebraic_sin_of_cos h))
  · exact mul_ne_zero (by exact_mod_cast v0) Complex.I_ne_zero
  · exact (algebraic_complex.mpr hv).mul (Complex.isIntegral_I ℤ).isAlgebraic

theorem transcendental_sin {v : ℝ} (v0 : v ≠ 0) (hv : IsAlgebraic ℤ v) :
    Transcendental ℤ (sin v) :=
  fun h => transcendental_cos v0 hv (algebraic_cos_of_sin h)

theorem transcendental_tan {v : ℝ} (v0 : v ≠ 0) (hv : IsAlgebraic ℤ v) :
    Transcendental ℤ (tan v) :=
  fun h => transcendental_cos v0 hv (algebraic_cos_of_tan h)

theorem irrational_cos {q : ℚ} (h : q ≠ 0) : Irrational (cos q) :=
  irrational_of_transcendental (transcendental_cos (by exact_mod_cast h) (algebraic_rat q))

theorem irrational_sin {q : ℚ} (h : q ≠ 0) : Irrational (sin q) :=
  irrational_of_transcendental (transcendental_sin (by exact_mod_cast h) (algebraic_rat q))

theorem irrational_tan {q : ℚ} (h : q ≠ 0) : Irrational (tan q) :=
  irrational_of_transcendental (transcendental_tan (by exact_mod_cast h) (algebraic_rat q))

/-! The arctangent, with any rational part of a turn added. -/

/-- A rational multiple of `π` plus an arctangent of a rational number is zero or irrational. -/
theorem irrational_pi_add_arctan (s q : ℚ) (h : s * π + arctan q ≠ 0) :
    Irrational (s * π + arctan q) := by
  rintro ⟨r, hr⟩
  have a : IsAlgebraic ℤ (s * π + arctan q) := hr ▸ algebraic_rat r
  have t : IsAlgebraic ℤ (cos (arctan q)) :=
    algebraic_cos_of_tan (by rw [tan_arctan]; exact algebraic_rat q)
  refine Complex.transcendental_exp (a := ((s * π + arctan q : ℝ) : ℂ) * Complex.I) ?_ ?_ ?_
  · exact mul_ne_zero (by exact_mod_cast h) Complex.I_ne_zero
  · exact (algebraic_complex.mpr a).mul (Complex.isIntegral_I ℤ).isAlgebraic
  · rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    refine .mul ?_ (algebraic_exp_I t (algebraic_sin_of_cos t))
    have := (Complex.isIntegral_exp_rat_mul_pi_mul_I s).isAlgebraic
    push_cast
    exact this

theorem irrational_arctan {q : ℚ} (h : q ≠ 0) : Irrational (arctan q) := by
  have := irrational_pi_add_arctan 0 q (by
    rw [Rat.cast_zero, zero_mul, zero_add, Ne, arctan_eq_zero_iff]; exact_mod_cast h)
  rwa [Rat.cast_zero, zero_mul, zero_add] at this

theorem irrational_pi_mul {s : ℚ} (h : s ≠ 0) : Irrational (s * π) := by
  have := irrational_pi_add_arctan s 0 (by
    rw [Rat.cast_zero, arctan_zero, add_zero]
    exact mul_ne_zero (by exact_mod_cast h) pi_ne_zero)
  rwa [Rat.cast_zero, arctan_zero, add_zero] at this

theorem irrational_pi_sub_arctan (q : ℚ) : Irrational (π - arctan q) := by
  have e : π - arctan q = ((1:ℚ):ℝ) * π + arctan ((-q : ℚ) : ℝ) := by
    push_cast; rw [arctan_neg]; ring
  rw [e]
  refine irrational_pi_add_arctan _ _ ?_
  rw [← e]
  linarith [arctan_lt_pi_div_two q, pi_pos]

theorem irrational_pi_div_two_sub_arctan (q : ℚ) : Irrational (π/2 - arctan q) := by
  have e : π/2 - arctan q = ((1/2:ℚ):ℝ) * π + arctan ((-q : ℚ) : ℝ) := by
    push_cast; rw [arctan_neg]; ring
  rw [e]
  refine irrational_pi_add_arctan _ _ ?_
  rw [← e]
  linarith [arctan_lt_pi_div_two q]

theorem irrational_pi_div_two_add_arctan (q : ℚ) : Irrational (π/2 + arctan q) := by
  have := irrational_pi_div_two_sub_arctan (-q)
  push_cast at this
  rwa [arctan_neg, sub_neg_eq_add] at this

/-! Powers of two. -/

/-- `2^r` is rational for integers `r` only. -/
theorem irrational_two_rpow {r : ℚ} (h : r.den ≠ 1) : Irrational ((2:ℝ)^(r:ℝ)) := by
  rintro ⟨z, hz⟩
  have e : (z:ℝ)^r.den = 2^r.num := by
    rw [hz, ← rpow_natCast, ← rpow_mul (by norm_num), ← rpow_intCast]
    congr 1
    exact_mod_cast Rat.mul_den_eq_num r
  have e : z^r.den = 2^r.num := by
    rw [← two_zpow_cast, ← Rat.cast_pow] at e
    exact Rat.cast_injective e
  have v := congrArg (padicValRat 2) e
  rw [padicValRat.pow, padicValRat.zpow,
    show padicValRat 2 2 = 1 from padicValRat.self (p := 2) (by norm_num), mul_one] at v
  have dv : r.den ∣ r.num.natAbs := Int.natCast_dvd.mp ⟨_, v.symm⟩
  exact h (r.reduced.symm.eq_one_of_dvd dv)

/-- `log₂ q` is rational for powers of two only. -/
theorem irrational_logb_two {q : ℚ} (h : 0 < q) (p : ∀ k : ℤ, q ≠ 2^k) :
    Irrational (logb 2 q) := by
  rintro ⟨r, hr⟩
  have q0 : (0:ℝ) < q := by exact_mod_cast h
  have e : (2:ℝ)^(r:ℝ) = q := by rw [hr, rpow_logb (by norm_num) (by norm_num) q0]
  by_cases d : r.den = 1
  · refine p r.num ?_
    have : (r:ℝ) = ((r.num : ℤ) : ℝ) := by exact_mod_cast (Rat.den_eq_one_iff r).mp d |>.symm
    rw [this, rpow_intCast, ← two_zpow_cast] at e
    exact (Rat.cast_injective e).symm
  · exact irrational_two_rpow d ⟨q, e.symm⟩

/-! `sin (π r)` and `cos (π r)` for `r = m * 2^e`. -/

/-- `cos (π r)` is irrational unless `2 r` is an integer. -/
theorem irrational_cos_pi_mul {m e : ℤ} (h : ∀ k : ℤ, (2:ℝ) * (m * 2^e) ≠ k) :
    Irrational (cos (π * (m * 2^e))) := by
  intro ⟨z, hz⟩
  obtain ⟨n, k, hk⟩ := dyadic_div m e
  have hr := dyadic_cast m e
  rw [mul_comm π, ← hr] at hz
  have f := niven_fract_angle_div_pi_eq ⟨z, hz.symm⟩
  set r : ℚ := m * 2^e with rdef
  have two (j : ℤ) : (2:ℚ) * r ≠ j := by
    intro c
    refine h j ?_
    rw [← hr]
    exact_mod_cast c
  have three : ¬ ∃ j : ℤ, 3 * r = j ∧ ¬ (3 ∣ j) := by
    rintro ⟨j, c, d⟩
    rw [hk] at c
    have c : 3 * n = j * 2^k := by
      have : (2:ℚ)^k ≠ 0 := by positivity
      rw [← mul_div_assoc, div_eq_iff this] at c
      exact_mod_cast c
    have : (3:ℤ) ∣ j * 2^k := ⟨n, c.symm⟩
    rcases Int.prime_three.dvd_or_dvd this with a | a
    · exact d a
    · have := Int.prime_three.dvd_of_dvd_pow a
      norm_num at this
  have s : r = ⌊r⌋ + Int.fract r := (Int.floor_add_fract r).symm
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at f
  rcases f with f | f | f | f <;> rw [f] at s
  · exact two (2*⌊r⌋) (by push_cast; linarith)
  · exact three ⟨3*⌊r⌋+1, by push_cast; linarith, by omega⟩
  · exact two (2*⌊r⌋+1) (by push_cast; linarith)
  · exact three ⟨3*⌊r⌋+2, by push_cast; linarith, by omega⟩

/-- `sin (π r)` is irrational unless `2 r` is an integer. -/
theorem irrational_sin_pi_mul {m e : ℤ} (h : ∀ k : ℤ, (2:ℝ) * (m * 2^e) ≠ k) :
    Irrational (sin (π * (m * 2^e))) := by
  -- `1/2 - m * 2^e` as a number of the same form.
  obtain ⟨n, k, hk⟩ := dyadic_div m e
  have hk : (m:ℝ) * 2^e = n / 2^k := by rw [← dyadic_cast, hk]; push_cast; rfl
  have e1 : ((2^k - 2*n : ℤ) : ℝ) * 2^(-(k+1:ℕ):ℤ) = 1/2 - m * 2^e := by
    rw [hk, zpow_neg, zpow_natCast, pow_succ]
    push_cast
    field_simp
  have := irrational_cos_pi_mul (m := 2^k - 2*n) (e := (-(k+1:ℕ):ℤ)) fun j c => by
    rw [e1] at c
    exact h (1-j) (by push_cast; linarith)
  rwa [e1, show π * (1/2 - m * 2^e) = π/2 - π * (m * 2^e) by ring, cos_pi_div_two_sub] at this

theorem cos_pi_half (k : ℤ) :
    cos (π * (k/2)) = if k % 2 = 0 then (if k % 4 = 0 then 1 else -1) else 0 := by
  have step (j : ℤ) (a : ℝ) : cos (π * ((4*j + a : ℝ)/2)) = cos (π * (a/2)) := by
    rw [show π * ((4*j + a)/2) = π * (a/2) + j * (2*π) by ring, cos_add_int_mul_two_pi]
  have r : k = 4*(k/4) + k%4 := (Int.mul_ediv_add_emod k 4).symm
  have lt := Int.emod_lt_of_pos k (by norm_num : (0:ℤ) < 4)
  have nn := Int.emod_nonneg k (by norm_num : (4:ℤ) ≠ 0)
  have c : (k:ℝ) = 4*((k/4 : ℤ) : ℝ) + ((k%4 : ℤ) : ℝ) := by exact_mod_cast r
  rw [c, step]
  obtain h | h | h | h : k%4 = 0 ∨ k%4 = 1 ∨ k%4 = 2 ∨ k%4 = 3 := by omega
  · rw [h, ite_eq_left (by omega), ite_eq_left rfl]; simp
  · rw [h, ite_eq_right (by omega), Int.cast_one, show π * (1/2) = π/2 by ring, cos_pi_div_two]
  · rw [h, ite_eq_left (by omega), ite_eq_right (by norm_num), Int.cast_ofNat,
      show π * (2/2) = π by ring, cos_pi]
  · rw [h, ite_eq_right (by omega), Int.cast_ofNat, show π * (3/2) = π/2 + π by ring, cos_add_pi,
      cos_pi_div_two, neg_zero]

theorem sin_pi_half (k : ℤ) :
    sin (π * (k/2)) = if k % 2 = 0 then 0 else (if k % 4 = 1 then 1 else -1) := by
  have := cos_pi_half (k-1)
  rw [show π * (((k-1 : ℤ) : ℝ)/2) = π * (k/2) - π/2 by push_cast; ring, cos_sub_pi_div_two] at this
  rw [this]
  obtain h | h | h | h : k%4 = 0 ∨ k%4 = 1 ∨ k%4 = 2 ∨ k%4 = 3 := by omega
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left h]
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]

/-! The same facts for arguments `m * 2^e` and values `n * 2^k`. -/

section Dyadic
variable {m e : ℤ} (n k : ℤ)

theorem exp_ne_dyadic (h : m ≠ 0) : exp (m * 2^e) ≠ n * 2^k := by
  rw [← dyadic_cast m e]; exact (irrational_exp (dyadic_ne_zero e h)).ne_dyadic n k

theorem log_ne_dyadic (h : 0 < m) (h1 : (m:ℝ) * 2^e ≠ 1) : log (m * 2^e) ≠ n * 2^k := by
  rw [← dyadic_cast m e] at h1 ⊢
  exact (irrational_log (by positivity) (by exact_mod_cast h1)).ne_dyadic n k

theorem sin_ne_dyadic (h : m ≠ 0) : sin (m * 2^e) ≠ n * 2^k := by
  rw [← dyadic_cast m e]; exact (irrational_sin (dyadic_ne_zero e h)).ne_dyadic n k

theorem cos_ne_dyadic (h : m ≠ 0) : cos (m * 2^e) ≠ n * 2^k := by
  rw [← dyadic_cast m e]; exact (irrational_cos (dyadic_ne_zero e h)).ne_dyadic n k

theorem tan_ne_dyadic (h : m ≠ 0) : tan (m * 2^e) ≠ n * 2^k := by
  rw [← dyadic_cast m e]; exact (irrational_tan (dyadic_ne_zero e h)).ne_dyadic n k

/-- `2^r` for a fraction `r`. -/
theorem two_rpow_ne_dyadic (h : ∀ j : ℤ, (m:ℝ) * 2^e ≠ j) : (2:ℝ)^((m:ℝ) * 2^e) ≠ n * 2^k := by
  rw [← dyadic_cast m e] at h ⊢
  refine (irrational_two_rpow fun d => ?_).ne_dyadic n k
  exact h _ (by exact_mod_cast ((Rat.den_eq_one_iff _).mp d).symm)

theorem logb_two_ne_dyadic (h : 0 < m) (h1 : ∀ j : ℤ, (m:ℝ) * 2^e ≠ 2^j) :
    logb 2 (m * 2^e) ≠ n * 2^k := by
  rw [← dyadic_cast m e] at h1 ⊢
  refine (irrational_logb_two (by positivity) fun j c => h1 j ?_).ne_dyadic n k
  rw [c, two_zpow_cast]

theorem sin_pi_mul_ne_dyadic (h : ∀ j : ℤ, (2:ℝ) * (m * 2^e) ≠ j) :
    sin (π * (m * 2^e)) ≠ n * 2^k := (irrational_sin_pi_mul h).ne_dyadic n k

theorem cos_pi_mul_ne_dyadic (h : ∀ j : ℤ, (2:ℝ) * (m * 2^e) ≠ j) :
    cos (π * (m * 2^e)) ≠ n * 2^k := (irrational_cos_pi_mul h).ne_dyadic n k

/-- The remainder of an argument by any multiple of `π/2` is not zero. -/
theorem dyadic_ne_pi_mul (h : m ≠ 0) (j : ℤ) : (m:ℝ) * 2^e ≠ j * (π/2) := by
  by_cases j0 : j = 0
  · subst j0
    have : (m:ℝ) * 2^e ≠ 0 := by positivity
    simpa using this
  · have := irrational_pi_mul (s := j/2) (by positivity)
    push_cast at this
    intro c
    exact this.ne_dyadic m e (by rw [c]; ring)

end Dyadic

/-! `atan2 b a` for rational arguments, in particular for `b = m * 2^e` and `a = m' * 2^e'`. -/

section Atan2
variable {b a : ℚ} (n k : ℤ)

theorem arctan_div_ne_dyadic (hb : b ≠ 0) (ha : a ≠ 0) : arctan (b/a) ≠ n * 2^k := by
  have := (irrational_arctan (div_ne_zero hb ha)).ne_dyadic n k
  push_cast at this
  exact this

theorem pi_sub_arctan_div_ne_dyadic : π - arctan (b/a) ≠ n * 2^k := by
  have := (irrational_pi_sub_arctan (b/a)).ne_dyadic n k
  push_cast at this
  exact this

theorem pi_div_two_sub_arctan_div_ne_dyadic : π/2 - arctan (b/a) ≠ n * 2^k := by
  have := (irrational_pi_div_two_sub_arctan (b/a)).ne_dyadic n k
  push_cast at this
  exact this

theorem pi_div_two_add_arctan_div_ne_dyadic : π/2 + arctan (b/a) ≠ n * 2^k := by
  have := (irrational_pi_div_two_add_arctan (b/a)).ne_dyadic n k
  push_cast at this
  exact this

/-- `π`, `π/2`, `π/4` and `3π/4`, which `atan2` gives for zeros, infinities and `|b| = |a|`. -/
theorem pi_mul_ne_dyadic {s : ℚ} (h : s ≠ 0) : s * π ≠ n * 2^k :=
  (irrational_pi_mul h).ne_dyadic n k

end Atan2

/-! `x^y` for `x = a * 2^b` with an odd `a` and `y = n / 2^k`. For `powf` a midpoint and an exact
result are numbers `c * 2^d` with `c < 2^26`, and `x^y` is one of them in few cases: see
`rpow_short`, `rpow_of_short` and `rpow_ne_short`. -/

/-- An equation of integer powers. -/
theorem rpow_eq_iff {x y z : ℝ} {n : ℤ} {k : ℕ} (hx : 0 < x) (hz : 0 < z) (hy : y * 2^k = n) :
    x^y = z ↔ x^n = z^(2^k) := by
  have p : 0 < x^y := rpow_pos_of_pos hx y
  rw [← rpow_intCast, ← hy, rpow_mul hx.le, show ((2:ℝ)^k) = ((2^k : ℕ) : ℝ) by push_cast; rfl,
    rpow_natCast]
  exact (pow_left_inj₀ p.le hz.le (by positivity)).symm

theorem odd_part_aux {a c : ℕ} {b d : ℤ} (ha : a % 2 = 1) (le : b ≤ d)
    (h : (a:ℝ) * 2^b = c * 2^d) : a = c ∧ b = d := by
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ d - b by omega)
  have hj : d = b + j := by omega
  have p : (0:ℝ) < 2^b := by positivity
  rw [hj, zpow_add₀ (by norm_num), zpow_natCast, ← mul_assoc, mul_right_comm] at h
  have h := mul_right_cancel₀ p.ne' h
  have h : a = c * 2^j := by exact_mod_cast h
  cases j with
  | zero => exact ⟨by simpa using h, by simpa using hj.symm⟩
  | succ j => rw [pow_succ, ← mul_assoc] at h; omega

/-- A number has one odd part. -/
theorem odd_part_unique {a c : ℕ} {b d : ℤ} (ha : a % 2 = 1) (hc : c % 2 = 1)
    (h : (a:ℝ) * 2^b = c * 2^d) : a = c ∧ b = d := by
  rcases le_total b d with le | le
  · exact odd_part_aux ha le h
  · obtain ⟨p, q⟩ := odd_part_aux hc le h.symm
    exact ⟨p.symm, q.symm⟩

theorem odd_pow {a : ℕ} (h : a % 2 = 1) (n : ℕ) : a^n % 2 = 1 := by
  rw [Nat.pow_mod, h]; simp

/-- **When a power is dyadic.** Either `x` is a power of two, or `y` is not negative and `x` is a
power with the exponent `2^k`. The equation `b * n = d * 2^k` puts the exponent `b` of `x` in a
multiple of `2^k`. -/
theorem rpow_dyadic {x y : ℝ} {a c : ℕ} {b d n : ℤ} {k : ℕ} (ha : a % 2 = 1) (hc : c % 2 = 1)
    (hx : x = a * 2^b) (hy : y * 2^k = n) (hn : k = 0 ∨ n % 2 = 1) (h : x^y = c * 2^d) :
    b * n = d * 2^k ∧ ((a = 1 ∧ c = 1) ∨ (0 ≤ n ∧ ∃ g : ℕ, a = g^(2^k) ∧ c = g^n.toNat)) := by
  have a0 : (0:ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have c0 : (0:ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have x0 : 0 < x := by rw [hx]; positivity
  have e := (rpow_eq_iff x0 (by positivity) hy).mp h
  have r : ((c:ℝ) * 2^d)^(2^k) = ((c^(2^k) : ℕ) : ℝ) * 2^(d * 2^k) := by
    rw [mul_pow, ← zpow_natCast ((2:ℝ)^d), ← zpow_mul]; push_cast; rfl
  rw [hx, mul_zpow, ← zpow_mul, r] at e
  obtain ⟨N, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [zpow_natCast] at e
    obtain ⟨p, q⟩ := odd_part_unique (odd_pow ha N) (odd_pow hc (2^k)) (by exact_mod_cast e)
    refine ⟨q, .inr ⟨by positivity, ?_⟩⟩
    have cop : N.Coprime (2^k) := by
      rcases hn with rfl | hn
      · simp
      · exact Nat.Coprime.pow_right k (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega)))
    exact Nat.exists_eq_pow_of_exponent_coprime_of_pow_eq_pow cop p
  · have e : ((1:ℕ):ℝ) * 2^(b * -(N:ℤ)) = ((c^(2^k) * a^N : ℕ) : ℝ) * 2^(d * 2^k) := by
      rw [zpow_neg, zpow_natCast] at e
      have : (a:ℝ)^N ≠ 0 := by positivity
      field_simp at e
      push_cast at e ⊢
      rw [one_mul, e]
      ring
    obtain ⟨p, q⟩ := odd_part_unique (by norm_num)
      (by rw [Nat.mul_mod, odd_pow hc, odd_pow ha]) e
    refine ⟨q, ?_⟩
    obtain ⟨c1, a1⟩ := mul_eq_one.mp p.symm
    have c1 : c = 1 := (Nat.pow_eq_one.mp c1).resolve_right (by positivity)
    rcases Nat.pow_eq_one.mp a1 with a1 | N0
    · exact .inl ⟨a1, c1⟩
    · subst N0
      have k0 : k = 0 := by rcases hn with hn | hn; exacts [hn, by simp at hn]
      subst k0
      exact .inr ⟨by simp, a, by simp, by simpa using c1⟩

/-- The value in these cases, for `x = (g * 2^b)^(2^k)`. -/
theorem rpow_root {x y : ℝ} {g : ℕ} {b n : ℤ} {k : ℕ} (hg : 0 < g)
    (hx : x = (g^(2^k) : ℕ) * 2^(b * 2^k)) (hy : y * 2^k = n) : x^y = (g:ℝ)^n * 2^(b * n) := by
  have g0 : (0:ℝ) < g := by exact_mod_cast hg
  rw [rpow_eq_iff (by rw [hx]; positivity) (by positivity) hy, hx, zpow_mul (2:ℝ) b, zpow_mul,
    show ((2:ℤ)^k) = ((2^k : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
  push_cast
  rw [← mul_pow, ← mul_zpow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul,
    mul_comm n]

/-- **Powers with few bits.** For `x = a * 2^b` with `a < A` and `y = n / 2^k`, where `k = 0` or `n`
is odd, let `x^y` have an odd part below `C`. Then `a` is a power of an odd `g` with the exponent
`2^k`. If `a` is not 1, then `g` is at least 3, which bounds `n` and `k`. -/
theorem rpow_few_bits {x y : ℝ} {a A C N K : ℕ} {b c d n : ℤ} {k : ℕ} (ha : a % 2 = 1) (aA : a < A)
    (hx : x = a * 2^b) (hy : y * 2^k = n) (hn : k = 0 ∨ n % 2 = 1) (hc : c < C)
    (hN : C ≤ 3^(N+1)) (hK : A ≤ 3^2^(K+1)) (h : x^y = c * 2^d) :
    2^k ∣ b ∧ (a = 1 ∨ 0 ≤ n ∧ n ≤ N ∧ k ≤ K ∧ ∃ g : ℕ, a = g^(2^k) ∧ g^n.toNat < C) := by
  have a0 : (0:ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have x0 : 0 < x := by rw [hx]; positivity
  have c0 : 0 < c := by
    have p := rpow_pos_of_pos x0 y
    rw [h] at p
    exact_mod_cast pos_of_mul_pos_left p (by positivity)
  obtain ⟨c, rfl⟩ := Int.eq_ofNat_of_zero_le c0.le
  obtain ⟨j, o, ho, hj⟩ := Nat.exists_eq_two_pow_mul_odd (show c ≠ 0 by omega)
  have ho := Nat.odd_iff.mp ho
  have oc : o ≤ c := by rw [hj]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have h : x^y = o * 2^(d + j) := by
    rw [h, hj, zpow_add₀ (by norm_num), zpow_natCast]; push_cast; ring
  obtain ⟨e, r⟩ := rpow_dyadic ha ho hx hy hn h
  have dv : (2:ℤ)^k ∣ b := by
    rcases hn with rfl | hn
    · simp
    · have cop : IsCoprime ((2:ℤ)^k) n :=
        (Int.prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_left
      exact cop.dvd_of_dvd_mul_right ⟨d + j, by rw [e]; ring⟩
  refine ⟨dv, ?_⟩
  rcases r with ⟨a1, _⟩ | ⟨n0, g, hg, hog⟩
  · exact .inl a1
  by_cases g1 : g = 1
  · exact .inl (by rw [hg, g1, one_pow])
  have g3 : 3 ≤ g := by
    have : g % 2 = 1 := by
      by_contra c
      have : a % 2 = 0 := by
        rw [hg, Nat.pow_mod, show g % 2 = 0 by omega, zero_pow (by positivity),
          Nat.zero_mod]
      omega
    omega
  have small : g^n.toNat < C := by omega
  refine .inr ⟨n0, ?_, ?_, g, hg, small⟩
  · by_contra lt
    have p : 3^(N+1) ≤ g^n.toNat :=
      (Nat.pow_le_pow_left g3 (N+1)).trans (Nat.pow_le_pow_right (by omega) (by omega))
    omega
  · by_contra lt
    have q : 2^(K+1) ≤ 2^k := Nat.pow_le_pow_right (by norm_num) (by omega)
    have p : 3^2^(K+1) ≤ g^(2^k) :=
      (Nat.pow_le_pow_left g3 _).trans (Nat.pow_le_pow_right (by omega) q)
    omega

/-- The cases in which `x^y` has few bits, for `x = a * 2^b` with `a < 2^24` and `y = n / 2^k`.
Here `k = 0`, or `n` is odd. A program tests this with at most 3 square roots of `a` and at most
16 multiplications. -/
def PowShort (a : ℕ) (b n : ℤ) (k : ℕ) : Prop :=
  2^k ∣ b ∧ (a = 1 ∨ 0 ≤ n ∧ n ≤ 16 ∧ k ≤ 3 ∧ ∃ g : ℕ, a = g^(2^k) ∧ g^n.toNat < 2^26)

/-- **Exact and midpoint cases of `powf`.** A power with an odd part below `2^26` is in the list. -/
theorem rpow_short {x y : ℝ} {a : ℕ} {b c d n : ℤ} {k : ℕ} (ha : a % 2 = 1) (a24 : a < 2^24)
    (hx : x = a * 2^b) (hy : y * 2^k = n) (hn : k = 0 ∨ n % 2 = 1) (hc : c < 2^26)
    (h : x^y = c * 2^d) : PowShort a b n k :=
  rpow_few_bits (N := 16) (K := 3) ha a24 hx hy hn (by exact_mod_cast hc) (by norm_num)
    (by norm_num) h

/-- The same as an inequality, which makes a slow path end. -/
theorem rpow_ne_short {x y : ℝ} {a : ℕ} {b n : ℤ} {k : ℕ} (ha : a % 2 = 1) (a24 : a < 2^24)
    (hx : x = a * 2^b) (hy : y * 2^k = n) (hn : k = 0 ∨ n % 2 = 1) (no : ¬ PowShort a b n k)
    (c d : ℤ) (hc : c < 2^26) : x^y ≠ c * 2^d :=
  fun h => no (rpow_short ha a24 hx hy hn hc h)

/-- In the cases of the list the value is `g^n * 2^(b/2^k*n)`, with `g = 1` if `a = 1`. -/
theorem rpow_of_short {x y : ℝ} {g : ℕ} {b n : ℤ} {k : ℕ} (hg : 0 < g) (dv : 2^k ∣ b)
    (hx : x = (g^(2^k) : ℕ) * 2^b) (hy : y * 2^k = n) : x^y = (g:ℝ)^n * 2^(b / 2^k * n) := by
  refine rpow_root hg ?_ hy
  rw [Int.ediv_mul_cancel dv]
  exact hx

end AsIfReal.Math64
