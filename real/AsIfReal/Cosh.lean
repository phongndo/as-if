import AsIfReal.Sinh
import AsIf.MathCore.CoshNear
import AsIf.MathCore.CoshBranch
import AsIf.MathCore.CoshTable

/-! **The C function `as_if_coshf_cr` rounds `cosh x` correctly for every binary32 input.** -/

namespace AsIfReal.Cosh
open AsIf AsIf.Hyp AsIf.Cosh AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real AsIfReal.Expm1 AsIfReal.Hyp
open AsIf.Exp (wordOf)

set_option maxRecDepth 10000
set_option linter.constructorNameAsVariable false

theorem one_le (X : ℝ) : 1 ≤ cosh X := by
  rw [cosh_eq]; linarith [add_one_le_exp X, add_one_le_exp (-X)]

/-! The polynomial near 0. -/

/-- The first term that the polynomial lacks is `x^14/14!`. -/
theorem series_near {X : ℝ} (h0 : 0 < X) (h : X ≤ 1/2) :
    |1 + X*X*poly coeffs (X*X) - cosh X| ≤ (0.02 + 3300*X^12)/2^48*(X*X) := by
  have ax : |X| ≤ 1 := by rw [abs_of_pos h0]; linarith
  have b1 := exp_bound ax (show 0 < 16 by norm_num)
  have b2 := exp_bound (x := -X) (by rwa [abs_neg]) (show 0 < 16 by norm_num)
  rw [abs_neg] at b2
  have t : |X|^16*((Nat.succ 16 : ℕ)/((Nat.factorial 16 : ℕ)*(16:ℕ)) : ℝ) ≤ X*X*(0.01/2^48) := by
    rw [abs_of_pos h0]
    calc _ = X*X*(X^14*((Nat.succ 16 : ℕ)/((Nat.factorial 16 : ℕ)*(16:ℕ)) : ℝ)) := by ring
      _ ≤ X*X*((1/2)^14*((Nat.succ 16 : ℕ)/((Nat.factorial 16 : ℕ)*(16:ℕ)) : ℝ)) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left (by norm_num [Nat.factorial]) (by positivity)
  have b1 := abs_le.mp (b1.trans t)
  have b2 := abs_le.mp (b2.trans t)
  have term {a b : ℝ} (i : ℕ) (n : |a - b| ≤ 1/2^100) :
      -(1/2^100*(X*X)) ≤ (a - b)*X^(i+2) ∧ (a - b)*X^(i+2) ≤ 1/2^100*(X*X) := by
    rw [← abs_le, abs_mul, abs_of_nonneg (show 0 ≤ X^(i+2) by positivity)]
    have : X^(i+2) ≤ X*X := by
      rw [pow_add, pow_two]; exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ h0.le (by linarith))
    gcongr
  have t4 := term 2 (a := 52818775009509558395695966891/2^100) (b := 1/24) (by norm_num [abs_le])
  have t6 := term 4 (a := 1760625833650318613189865563/2^100) (b := 1/720) (by norm_num [abs_le])
  have t8 := term 6 (a := 31439747029469975235533314/2^100) (b := 1/40320) (by norm_num [abs_le])
  have t10 := term 8 (a := 349330522549666391505926/2^100) (b := 1/3628800) (by norm_num [abs_le])
  have t12 := term 10 (a := 2646443352648987814439/2^100) (b := 1/479001600) (by norm_num [abs_le])
  have t14 : 0 ≤ X^14 := by positivity
  have e : 1 + X*X*poly coeffs (X*X) = (∑ m ∈ Finset.range 16, X^m/(m.factorial : ℝ) +
      ∑ m ∈ Finset.range 16, (-X)^m/(m.factorial : ℝ))/2 - X^14/87178291200 + (
      (52818775009509558395695966891/2^100 - 1/24)*X^(2+2) +
      (1760625833650318613189865563/2^100 - 1/720)*X^(4+2) +
      (31439747029469975235533314/2^100 - 1/40320)*X^(6+2) +
      (349330522549666391505926/2^100 - 1/3628800)*X^(8+2) +
      (2646443352648987814439/2^100 - 1/479001600)*X^(10+2)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, coeffs, poly]
    push_cast; ring
  have n : 5*(1/2^100*(X*X)) + X*X*(0.01/2^48) ≤ 0.02/2^48*(X*X) := by
    calc _ = X*X*(5*(1/2^100) + 0.01/2^48) := by ring
      _ ≤ X*X*(0.02/2^48) := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      _ = _ := by ring
  have m : X^14/87178291200 ≤ 3300/2^48*X^14 := by
    rw [div_eq_mul_inv, mul_comm]; exact mul_le_mul_of_nonneg_right (by norm_num) t14
  have m0 : 0 ≤ X^14/87178291200 := by positivity
  rw [show (0.02 + 3300*X^12)/2^48*(X*X) = 0.02/2^48*(X*X) + 3300/2^48*X^14 by ring, e, cosh_eq, abs_le]
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, t4.1, t4.2, t6.1, t6.2, t8.1, t8.2, t10.1, t10.2, t12.1, t12.2]

/-- The computed value for `2^-13 ≤ x ≤ 1/2`. -/
theorem near_value {a : W} (fa : finite a) (lo : 2^136 ≤ (val a).natAbs) (hi : (val a).natAbs ≤ 2^148)
    (pos : 0 < real a) (half : real a ≤ 1/2) :
    ∃ V : ℝ, Nearest V (near a) ∧
      |V - cosh (real a)| ≤ (7.42 + ((tailError a : ℚ) : ℝ) + 3300*real a^12)/2^48*(real a*real a) := by
  have ra : ((Real32.rv a : ℚ) : ℝ) = real a := real_rv a
  obtain ⟨S, S0, code, near⟩ := near_sum fa lo hi
  have near := cast_within near
  push_cast at near
  rw [poly_cast] at near
  push_cast at near
  rw [ra] at near
  have s := series_near pos half
  have E0 : (0:ℝ) ≤ ((tailError a : ℚ) : ℝ) := by
    have : 0 ≤ tailError a := by unfold tailError; split <;> norm_num
    exact_mod_cast this
  have E : ((tailError a : ℚ) : ℝ) ≤ 32 := by
    have : tailError a ≤ 32 := by unfold tailError; split <;> norm_num
    exact_mod_cast this
  have total : |(S:ℝ)/2^149 - cosh (real a)| ≤
      (7.42 + ((tailError a : ℚ) : ℝ) + 3300*real a^12)/2^48*(real a*real a) := by
    have a1 := abs_le.mp near
    have a2 := abs_le.mp s
    rw [show (7.42 + ((tailError a : ℚ) : ℝ) + 3300*real a^12)/2^48*(real a*real a) =
      (74/10 + ((tailError a : ℚ) : ℝ))/2^48*(real a*real a) + (0.02 + 3300*real a^12)/2^48*(real a*real a) by ring]
    rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  refine ⟨_, ?_, total⟩
  have V0 : 0 < (S:ℝ)/2^149 := by
    have b : (7.42 + ((tailError a : ℚ) : ℝ) + 3300*real a^12)/2^48*(real a*real a) ≤ 1/2 := by
      have p12 : real a^12 ≤ 1 := pow_le_one₀ pos.le (by linarith)
      have sq : real a*real a ≤ 1 := by nlinarith
      calc _ ≤ ((7.42:ℝ) + 32 + 3300*1)/2^48*1 := by gcongr
        _ ≤ _ := by norm_num
    linarith [(abs_le.mp total).1, one_le (real a)]
  have r := rounds_code (p := 0) (q := 0) S0 (by rw [pow_zero, Nat.mul_one]; exact code)
  rw [pow_zero, div_one, mul_one] at r
  exact plain V0 r

/-- `cosh x - 1` for a small `x`. -/
theorem cosh_small {X : ℝ} (h : |X| ≤ 1/2^12) : cosh X - 1 ≤ 0.51*X^2 := by
  have small : |X| ≤ 1 := h.trans (by norm_num)
  have b1 := exp_bound small (show 0 < 4 by norm_num)
  have b2 := exp_bound (x := -X) (by rwa [abs_neg]) (show 0 < 4 by norm_num)
  rw [abs_neg] at b2
  norm_num [Finset.sum_range_succ, Nat.factorial] at b1 b2
  have sq : |X|^2 = X^2 := sq_abs X
  have t : |X|^4*(5/96) ≤ X^2*0.01 := by
    calc _ = |X|^2*(|X|^2*(5/96)) := by ring
      _ ≤ |X|^2*((1/2^12)^2*(5/96)) := by gcongr
      _ ≤ |X|^2*0.01 := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      _ = _ := by rw [sq]
  have a1 := abs_le.mp (b1.trans t)
  have a2 := abs_le.mp (b2.trans t)
  rw [cosh_eq]; ring_nf at a1 a2 ⊢; linarith [a1.2, a2.2]

/-! The branches for magnitudes. -/

/-- `2^-13 ≤ a < 2^-12`: both the exact and the computed value round to 1. -/
theorem flat_rounds {a : W} (fa : finite a) (lo : 2^136 ≤ (val a).natAbs) (hi : (val a).natAbs ≤ 2^137)
    (pos : 0 < real a) (up : real a ≤ 1/2^12) : Nearest (cosh (real a)) (near a) := by
  obtain ⟨V, N, err⟩ := near_value fa lo (hi.trans (by norm_num)) pos (up.trans (by norm_num))
  have E : ((tailError a : ℚ) : ℝ) = 2.97 := by
    unfold tailError; rw [ite_eq_left (hi.trans (by norm_num))]; norm_num
  rw [E] at err
  have c := cosh_small (X := real a) (by rwa [abs_of_pos pos])
  have c1 := one_le (real a)
  have sq : real a^2 ≤ (1/2^12)^2 := by gcongr
  have e2 : |V - cosh (real a)| ≤ 1/2^60 := by
    refine err.trans ?_
    have p12 : real a^12 ≤ 1 := pow_le_one₀ pos.le (up.trans (by norm_num))
    calc _ ≤ ((7.42:ℝ) + 2.97 + 3300*1)/2^48*(1/2^12*(1/2^12)) := by gcongr
      _ ≤ _ := by norm_num
  have := transfer (K := 1) (j := 1) (F := 2*cosh (real a)) (W := 2*V) (P := 2) (D := 1/2^23) (e1 := 1/2^24*1.03)
    (e2 := 1/2^59) (y := near a) le_rfl (by norm_num) (by norm_num; linarith) (by norm_num at sq ⊢; linarith)
    (by rw [abs_le]; norm_num at sq ⊢; constructor <;> linarith)
    (by rw [← mul_sub, abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num)]; norm_num at e2 ⊢; linarith)
    (fun z odd => by
      have n : (1:ℝ) ≤ |((2^24 - z : ℤ) : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (by omega)
      have e : (2:ℝ) - z*(2^(1:ℤ)/2^24) = ((2^24 - z : ℤ) : ℝ)*(1/2^23) := by push_cast; norm_num; ring
      rw [e, abs_mul, abs_of_pos (show (0:ℝ) < 1/2^23 by norm_num)]
      exact le_mul_of_one_le_left (by norm_num) n)
    (by norm_num) (by norm_num) (by rwa [pow_one, mul_div_cancel_left₀ _ (by norm_num)])
  rwa [pow_one, mul_div_cancel_left₀ _ (by norm_num)] at this

/-- `2^-12 ≤ a < 1/4`. -/
theorem patch_rounds {a : W} (fa : finite a) {g : ℕ} {s : ℤ} (g1 : 26 ≤ g) (g2 : g ≤ 35) (s1 : 2^23 ≤ s)
    (s2 : s < 2^24) (e : val a = s*2^(149-g)) (w : wordOf g s = a) (soft : a ∉ hardWords)
    (o : outcome a = near a) : Nearest (cosh (real a)) (near a) := by
  have hX := word_real (by omega) e
  obtain ⟨Z1, Z2⟩ := scale_bounds hX (by omega) (by omega)
  have G : (0:ℝ) < 2^g := by positivity
  have pos : 0 < real a := by
    by_contra m
    have : real a*2^g ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp m) G.le
    rw [hX] at this
    have : s ≤ 0 := by exact_mod_cast this
    omega
  rw [abs_of_pos pos] at Z1 Z2
  have quarter : (2:ℝ)^24/2^g ≤ 1/4 := by
    rw [div_le_iff₀ G]
    calc (2:ℝ)^24 = 1/4*2^26 := by norm_num
      _ ≤ _ := by gcongr; norm_num
  have size : (val a).natAbs = s.natAbs*2^(149-g) := by rw [e, Int.natAbs_mul, Int.natAbs_pow]; rfl
  have lo : 2^136 ≤ (val a).natAbs := by
    rw [size]
    calc 2^136 ≤ 2^23*2^(149-g) := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have hi := size_bound (n := 147) e (by omega) (by omega)
  obtain ⟨V, N, err⟩ := near_value fa lo (hi.trans (by norm_num)) pos (by linarith)
  have E : ((tailError a : ℚ) : ℝ) = 2.97 := by unfold tailError; rw [ite_eq_left hi]; norm_num
  rw [E] at err
  have x4' : real a ≤ 1/4 := Z2.trans quarter
  have err : |V - cosh (real a)| ≤ 10.4/2^48*(real a*real a) := by
    refine err.trans ?_
    have p12 : real a^12 ≤ (1/4)^12 := by gcongr
    have : 7.42 + 2.97 + 3300*real a^12 ≤ 10.4 := by norm_num at p12 ⊢; linarith
    gcongr
  have one := one_le (real a)
  have sq1 : real a*real a ≤ 1 := by nlinarith
  have tiny : 10.4/2^48*(real a*real a) ≤ 1/2^44 := by
    calc _ ≤ (10.4:ℝ)/2^48*1 := by gcongr
      _ ≤ _ := by norm_num
  have V0 : 0 < V := by
    have := (abs_le.mp (err.trans tiny)).1
    norm_num at this; linarith
  have x4 : |real a| ≤ 1/4 := by rw [abs_of_pos pos]; exact Z2.trans quarter
  obtain ⟨r, mem, rg, rlo, rhi⟩ := find_patch g1 g2 s1 s2
  obtain ⟨swept, points⟩ := all_patches r mem
  have fit := List.all_eq_true.mp patches_fit r mem
  unfold patchFits Patch.ok AsIf.Expm1.small at fit
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at fit
  obtain ⟨⟨⟨⟨⟨rd, rrel⟩, rpos⟩, rmix⟩, ⟨⟨ok, -⟩, endA⟩, endB⟩, sz1, sz2, sz3⟩ := fit
  have rmix : r.mix = pairMix false := rmix
  rw [← cosh_mix, ← rmix]
  have hX' := hX
  rw [← rg] at hX'
  by_cases sk : (s - r.lo).toNat ∈ r.skip
  · have p := point_sound (by rw [rg]; exact w) soft (of_pointRange points sk rlo rhi)
    rw [o] at p
    exact point_nearest hX' (x4.trans (by norm_num)) V0 (Or.inl ⟨V0, N⟩) p
  have G' : (0:ℝ) < 2^r.g := by positivity
  obtain ⟨K0, b1, b2⟩ := range_of_ends hX' rlo rhi endA endB (end_bound sz1 sz3) (end_bound sz2 sz3)
    (by rw [rmix]; exact climb false (by have : (0:ℝ) ≤ r.lo := by exact_mod_cast rpos.le
                                         positivity))
  have K1 : (0:ℝ) < 2^r.K := by positivity
  have two : mixAt r.mix (real a) = 2*cosh (real a) := by rw [← cosh_mix, rmix]; ring
  have := patch_nearest (j := 1) (W := 2*V) (e2 := 2*(10.4/2^48*(real a*real a))) x4 hX' ok (by omega) swept rlo rhi sk
    le_rfl K0 b1 b2
    (by rw [two, ← mul_sub, abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num)]; gcongr)
    (by
      rw [rmix, (weights false).1, (weights false).2, rd, rrel, rg, abs_of_pos pos]
      have cube : real a^3 ≤ real a*real a := by
        rw [show real a^3 = real a*(real a*real a) by ring]
        exact mul_le_of_le_one_left (by positivity) (by linarith)
      have sq : real a*real a ≤ (2^24/2^g)^2 := by rw [← pow_two]; gcongr
      have sq0 : 0 < real a*real a := by positivity
      generalize ((2:ℝ)^24/2^g)^2 = Z at *
      calc (1 + 1)*(real a^3/2^63) + 2*(10.4/2^48*(real a*real a)) ≤
            (1 + 1)*(Z/2^63) + 2*(10.4/2^48*Z) := by gcongr; exact cube.trans sq
        _ = Z*((1 + 1)/2^63 + 2*(10.4/2^48)) := by ring
        _ < Z*(84/2^50) := mul_lt_mul_of_pos_left (by norm_num) (lt_of_lt_of_le sq0 sq)
        _ = _ := by push_cast; ring)
    (by
      calc _ ≤ (2:ℝ)*(1/2^44) := by gcongr
        _ ≤ 2^r.K*4/2^40 := by
          have : (2:ℝ) ≤ 2^r.K*4 := by
            calc 2 ≤ mixAt r.mix (real a) := by rw [two]; linarith
              _ ≤ _ := b2.trans (by gcongr; norm_num)
          norm_num at this ⊢; linarith
        _ = 2^r.K*(4/2^40) := by ring
        _ ≤ 2^r.K*(1/2^28) := mul_le_mul_of_nonneg_left (by norm_num) K1.le
        _ = _ := by ring)
    (by rw [pow_one, mul_div_cancel_left₀ _ (by norm_num)]; exact N)
  rwa [pow_one] at this

/-- `1/4 ≤ a ≤ 1/2`: the polynomial, and a span. -/
theorem span_rounds {a : W} (fa : finite a) {s : ℤ} (s1 : 2^23 ≤ s) (s2 : s ≤ 2^24) (e : val a = s*2^124)
    (w : wordOf 25 s = a) (soft : a ∉ hardWords) (o : outcome a = near a) :
    Nearest (cosh (real a)) (near a) := by
  have hX := word_real (g := 25) (by omega) e
  obtain ⟨Z1, Z2⟩ := scale_bounds hX (by omega) (by omega)
  have pos : 0 < real a := by
    by_contra m
    have : real a*2^25 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp m) (by positivity)
    rw [hX] at this
    have : s ≤ 0 := by exact_mod_cast this
    omega
  rw [abs_of_pos pos] at Z1 Z2
  norm_num at Z1 Z2
  have size : (val a).natAbs = s.natAbs*2^124 := by rw [e, Int.natAbs_mul, Int.natAbs_pow]; rfl
  obtain ⟨V, N, err⟩ := near_value fa (by omega) (by omega) pos (by linarith)
  have E : ((tailError a : ℚ) : ℝ) ≤ 31.25 := by
    have : tailError a ≤ 3125/100 := by unfold tailError; split <;> norm_num
    have : ((tailError a : ℚ) : ℝ) ≤ ((3125/100 : ℚ) : ℝ) := by exact_mod_cast this
    push_cast at this; linarith
  have half : real a ≤ 1/2 := by linarith
  have err : |V - cosh (real a)| ≤ 39.48/2^48*(real a*real a) := by
    refine err.trans ?_
    have p12 : real a^12 ≤ (1/2)^12 := by gcongr
    have : 7.42 + ((tailError a : ℚ) : ℝ) + 3300*real a^12 ≤ 39.48 := by norm_num at p12 ⊢; linarith
    gcongr
  have one := one_le (real a)
  have sq1 : real a*real a ≤ 1 := by nlinarith
  have tiny : 39.48/2^48*(real a*real a) ≤ 1/2^42 := by
    calc _ ≤ (39.48:ℝ)/2^48*1 := by gcongr
      _ ≤ _ := by norm_num
  have V0 : 0 < V := by
    have := (abs_le.mp (err.trans tiny)).1
    norm_num at this; linarith
  have x40 : |real a| ≤ 40 := by rw [abs_of_pos pos]; linarith
  obtain ⟨r, mem, rg, rlo, rhi⟩ := find_span (g := 25) (s := s) (by omega) le_rfl (by unfold first; simpa using s1)
    (by unfold last; simp; omega)
  obtain ⟨swept, points⟩ := all_spans r mem
  have fit := List.all_eq_true.mp spans_fit r mem
  unfold spanFits Span.ok AsIf.Expm1.small at fit
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at fit
  obtain ⟨⟨⟨⟨⟨r1, r2⟩, rpos⟩, rmix⟩, ⟨ok, endA⟩, endB⟩, sz1, sz2, sz3⟩ := fit
  have rmix : r.mix = pairMix false := rmix
  rw [← cosh_mix, ← rmix]
  have hX' := hX
  rw [← rg] at hX'
  by_cases sk : (s - r.lo).toNat ∈ r.skip
  · have p := point_sound (by rw [rg]; exact w) soft (of_pointRange points sk rlo rhi)
    rw [o] at p
    exact point_nearest hX' (x40.trans (by norm_num)) V0 (Or.inl ⟨V0, N⟩) p
  have G' : (0:ℝ) < 2^r.g := by positivity
  obtain ⟨K0, b1, b2⟩ := range_of_ends hX' rlo rhi endA endB (end_bound sz1 sz3) (end_bound sz2 sz3)
    (by rw [rmix]; exact climb false (by have : (0:ℝ) ≤ r.lo := by exact_mod_cast rpos.le
                                         positivity))
  have K1 : (0:ℝ) < 2^r.K := by positivity
  have two : mixAt r.mix (real a) = 2*cosh (real a) := by rw [← cosh_mix, rmix]; ring
  have := span_nearest (j := 1) (W := 2*V) (e2 := 2*(39.48/2^48*(real a*real a))) x40 ok swept rlo rhi sk
    (by
      unfold Span.step
      rw [← hX, rg]; push_cast; norm_num; ring)
    le_rfl K0 b1 b2
    (by rw [two, ← mul_sub, abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num)]; gcongr)
    (by
      have c1 : (r.r1 : ℝ) = 56 := by rw [r1, rg]; norm_num [rate]
      have c2 : (r.r2 : ℝ) = 0 := by rw [r2]; norm_num
      rw [rmix, (weights false).1, (weights false).2, c1, c2]
      have a1 := quadratic_le_exp_of_nonneg pos.le
      have a2 : exp (-real a) ≤ 1 := exp_le_one_iff.mpr (by linarith)
      rw [show 0.9/2^48*(1*exp (real a) + 1*exp (-real a)) + 2*(39.48/2^48*(real a*real a)) =
        (3.6*exp (real a) + 3.6*exp (-real a) + 315.84*(real a*real a))/2^50 by norm_num; ring]
      refine div_lt_div_of_pos_right ?_ (by positivity)
      have a3 := mul_nonneg (show 0 ≤ 1/2 - real a by linarith) (show 0 ≤ 290*real a + 94 by linarith)
      nlinarith)
    (by
      calc _ ≤ (2:ℝ)*(1/2^42) := by gcongr
        _ ≤ 2^r.K*4/2^40 := by
          have : (2:ℝ) ≤ 2^r.K*4 := by
            calc 2 ≤ mixAt r.mix (real a) := by rw [two]; linarith
              _ ≤ _ := b2.trans (by gcongr; norm_num)
          norm_num at this ⊢; linarith
        _ = 2^r.K*(4/2^40) := by ring
        _ ≤ 2^r.K*(1/2^28) := mul_le_mul_of_nonneg_left (by norm_num) K1.le
        _ = _ := by ring)
    (by rw [pow_one, mul_div_cancel_left₀ _ (by norm_num)]; exact N)
  rwa [pow_one] at this

/-- `1/2 < a < 18`: the core and its reciprocal. -/
theorem middle_rounds {a : W} (fa : finite a) {g : ℕ} {s : ℤ} (g1 : 19 ≤ g) (g2 : g ≤ 24) (s1 : first g ≤ s)
    (s2 : s < last g) (e : val a = s*2^(149-g)) (w : wordOf g s = a) (soft : a ∉ hardWords)
    (o : outcome a = both false a) : Nearest (cosh (real a)) (both false a) := by
  have hX := word_real (by omega) e
  have t1 : 2^23 ≤ s := by unfold first at s1; split at s1 <;> omega
  have t2 : s < 2^24 := by unfold last at s2; split at s2 <;> [omega; split at s2 <;> omega]
  obtain ⟨Z1, Z2⟩ := scale_bounds hX (by omega) (by omega)
  have G : (0:ℝ) < 2^g := by positivity
  have pos : 0 < real a := by
    by_contra m
    have : real a*2^g ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp m) G.le
    rw [hX] at this
    have : s ≤ 0 := by exact_mod_cast this
    omega
  rw [abs_of_pos pos] at Z1 Z2
  obtain ⟨r, mem, rg, rlo, rhi⟩ := find_span g1 (by omega) s1 s2
  obtain ⟨swept, points⟩ := all_spans r mem
  have fit := List.all_eq_true.mp spans_fit r mem
  unfold spanFits at fit
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at fit
  obtain ⟨⟨⟨⟨⟨r1, -⟩, rpos⟩, rmix⟩, ok⟩, sz⟩ := fit
  have rmix' : r.mix = pairMix false := rmix
  have size := size_bound (n := 149 + (24-g)) e (by omega) (by omega)
  have E0 := exp_pos (real a)
  have M0 := exp_pos (-real a)
  -- `e^-2x` in each binade.
  have go {c : ℝ} (lo : 1/2 ≤ real a) (hi : real a ≤ 18.1) (hc : exp (-real a) ≤ c*exp (real a))
      (wide : 3.6*(1 + c) + 4*((20.2 + 5*2^(24-g)) + (43.5 + 5*2^(24-g))*c) < 0.988*r.r1) :
      Nearest (cosh (real a)) (both false a) := by
    rw [← cosh_mix]
    refine both_nearest false fa g1 g2 rg hX size lo hi rlo rhi ok sz swept rmix' rpos.le hc wide fun sk => ?_
    have p := point_sound (by rw [rg]; exact w) soft (of_pointRange points sk rlo rhi)
    rwa [o] at p
  have power {c : ℝ} (h : 1/c ≤ exp (2*real a)) (c0 : 0 < c) : exp (-real a) ≤ c*exp (real a) := by
    have : exp (real a) = exp (2*real a)*exp (-real a) := by rw [← exp_add]; congr 1; ring
    rw [this, ← mul_assoc]
    refine le_mul_of_one_le_left M0.le ?_
    calc (1:ℝ) = c*(1/c) := by field_simp
      _ ≤ _ := by gcongr
  have e1 : (2.707:ℝ) ≤ exp 1 := by
    have l := ln2_bounds
    have q := quadratic_le_exp_of_nonneg (show 0 ≤ 1 - log 2 by linarith [l.2])
    have sq : (0.306:ℝ)^2 ≤ (1 - log 2)^2 := by gcongr; linarith [l.2]
    have e : exp 1 = 2*exp (1 - log 2) := by rw [exp_sub, exp_log (by norm_num)]; ring
    rw [e]; norm_num at sq ⊢; linarith [l.2]
  have grow (n : ℕ) (h : (n:ℝ) ≤ 2*real a) : (2.707:ℝ)^n ≤ exp (2*real a) := by
    calc (2.707:ℝ)^n ≤ (exp 1)^n := by gcongr
      _ = exp (1*n) := by rw [exp_mul, rpow_natCast]
      _ ≤ _ := exp_le_exp.mpr (by linarith)
  rw [rg] at r1
  rcases (by omega : g = 24 ∨ g = 23 ∨ g = 22 ∨ g = 21 ∨ g = 20 ∨ g = 19) with c | c | c | c | c | c <;> subst c <;>
    norm_num [rate] at r1 Z1 Z2
  · have p := grow 1 (by push_cast; linarith)
    exact go (c := 1/2.7) (by linarith) (by norm_num; linarith) (power (by norm_num at p ⊢; linarith) (by norm_num))
      (by rw [r1]; norm_num)
  · have p := grow 2 (by push_cast; linarith)
    exact go (c := 1/7.2) (by linarith) (by norm_num; linarith) (power (by norm_num at p ⊢; linarith) (by norm_num))
      (by rw [r1]; norm_num)
  · have p := grow 4 (by push_cast; linarith)
    exact go (c := 1/50) (by linarith) (by norm_num; linarith) (power (by norm_num at p ⊢; linarith) (by norm_num))
      (by rw [r1]; norm_num)
  · have p := grow 8 (by push_cast; linarith)
    exact go (c := 1/2800) (by linarith) (by norm_num; linarith) (power (by norm_num at p ⊢; linarith) (by norm_num))
      (by rw [r1]; norm_num)
  · have p := grow 8 (by push_cast; linarith)
    exact go (c := 1/2800) (by linarith) (by norm_num; linarith) (power (by norm_num at p ⊢; linarith) (by norm_num))
      (by rw [r1]; norm_num)
  · have p := grow 8 (by push_cast; linarith)
    refine go (c := 1/2800) (by linarith) ?_ (power (by norm_num at p ⊢; linarith) (by norm_num)) (by rw [r1]; norm_num)
    have : (s:ℝ) ≤ ((18*2^19 : ℤ) : ℝ) := by exact_mod_cast (show s ≤ 18*2^19 by simpa [last] using s2.le)
    rw [← hX] at this
    norm_num at this ⊢; linarith

/-- `18 ≤ a` below the overflow. -/
theorem large_rounds {a : W} (fa : finite a) (low : a.toNat < 2^31) (h1 : 0x41900000 ≤ a.toNat)
    (h2 : a.toNat < 0x42b2d4fd) (soft : a ∉ hardWords) : Nearest (cosh (real a)) (top a) := by
  obtain ⟨g, s, hg, hs, sg, s1, s2, e, w⟩ := Exp.word_at (x := a) (by omega) (by omega)
  rw [Nat.mod_eq_of_lt low] at hg hs
  have spos : 0 ≤ s := by omega
  have hX := word_real (by omega) e
  have not_top : a ∉ topHard := fun m =>
    soft (List.contains_iff_mem.mp (List.all_eq_true.mp top_hard a m))
  have x18 : 18 ≤ real a := by
    have G : (0:ℝ) < 2^g := by positivity
    have : (18*2^g : ℤ) ≤ s := by
      rcases (by omega : g = 19 ∨ g = 18 ∨ g = 17) with c | c | c <;> subst c <;> omega
    have : ((18*2^g : ℤ) : ℝ) ≤ s := by exact_mod_cast this
    push_cast at this
    rw [← hX] at this
    exact le_of_mul_le_mul_right this G
  obtain ⟨-, Z2⟩ := scale_bounds hX (by omega) (by omega)
  rw [abs_of_nonneg (by linarith)] at Z2
  have x128 : real a ≤ 128 := by
    refine Z2.trans ?_
    rw [div_le_iff₀ (by positivity)]
    calc (2:ℝ)^24 = 128*2^17 := by norm_num
      _ ≤ _ := by gcongr <;> [norm_num; omega]
  rw [← cosh_mix]
  rcases (by omega : g = 19 ∨ g = 18 ∨ (g = 17 ∧ s < 11629080) ∨ (g = 17 ∧ 11629080 ≤ s)) with c | c | ⟨c, t⟩ | ⟨c, t⟩ <;>
    subst c
  · exact top_nearest false fa (g := 19) (r := Exp.p4) (e := 5) rfl (by omega) (by decide +kernel) (by omega) (by decide +kernel)
      (by decide +kernel) Exp.p4_clear (show (8388608:ℤ) ≤ s by omega) (show s < 16777216 by omega) hX
      (size_bound e (by omega) (by omega)) x18 x128 fun sk =>
        of_topRange top4_points sk (show (8388608:ℤ) ≤ s by omega) (show s < 16777216 by omega) (by omega) w not_top
  · exact top_nearest false fa (g := 18) (r := Exp.p5) (e := 6) rfl (by omega) (by decide +kernel) (by omega) (by decide +kernel)
      (by decide +kernel) Exp.p5_clear (show (8388608:ℤ) ≤ s by omega) (show s < 16777216 by omega) hX
      (size_bound e (by omega) (by omega)) x18 x128 fun sk =>
        of_topRange top5_points sk (show (8388608:ℤ) ≤ s by omega) (show s < 16777216 by omega) (by omega) w not_top
  · exact top_nearest false fa (g := 17) (r := Exp.p6) (e := 7) rfl (by omega) (by decide +kernel) (by omega) (by decide +kernel)
      (by decide +kernel) Exp.p6_clear (show (8388608:ℤ) ≤ s by omega) (show s < 11629080 by omega) hX
      (size_bound e (by omega) (by omega)) x18 x128 fun sk =>
        of_topRange top6_points sk (show (8388608:ℤ) ≤ s by omega) (show s < 11629080 by omega) (by omega) w not_top
  · exact top_nearest false fa (g := 17) (r := topRun) (e := 7) rfl (by omega) (by decide +kernel) (by omega) (by decide +kernel)
      (by decide +kernel) topRun_clear (show (11629080:ℤ) ≤ s by omega) (show s < 11719933 by omega) hX
      (size_bound e (by omega) (by omega)) x18 x128 fun sk =>
        of_topRange topRun_points sk (show (11629080:ℤ) ≤ s by omega) (show s < 11719933 by omega) (by omega) w not_top

/-- **Every magnitude with an ordinary result.** -/
theorem ordinary_rounds {a : W} (fa : finite a) (low : a.toNat < 2^31) (h1 : 0x39000000 ≤ a.toNat)
    (h2 : a.toNat < 0x42b2d4fd) (soft : a ∉ hardWords) : Nearest (cosh (real a)) (outcome a) := by
  by_cases n : a.toNat ≤ 0x3f000000
  · have o : outcome a = near a := by
      unfold outcome; rw [BitVec.ule, decide_eq_true (by exact n), cond_t]
    obtain ⟨g, s, hg, hs, sg, s1, s2, e, w⟩ := Exp.word_at (x := a) (by omega) (by omega)
    rw [Nat.mod_eq_of_lt low] at hg hs
    by_cases q : a.toNat = 0x3f000000
    · -- `1/2` is the end of the last span.
      have g24 : g = 24 := by omega
      have se : s = 2^23 := by omega
      subst g24 se
      rw [o]; exact span_rounds fa (s := 2^24) (by omega) (by omega) (by rw [e]; norm_num) (by rw [← w]; decide) soft o
    by_cases g25 : g = 25
    · subst g25; rw [o]; exact span_rounds fa (by omega) (by omega) e w soft o
    by_cases g36 : g = 36
    · subst g36
      have hX := word_real (by omega) e
      obtain ⟨Z1, Z2⟩ := scale_bounds hX (by omega) (by omega)
      have pos : 0 ≤ real a := by
        have : (0:ℝ) ≤ real a*2^36 := by rw [hX]; exact_mod_cast (show 0 ≤ s by omega)
        exact nonneg_of_mul_nonneg_left this (by positivity)
      rw [abs_of_nonneg pos] at Z1 Z2
      have size : (val a).natAbs = s.natAbs*2^113 := by rw [e, Int.natAbs_mul, Int.natAbs_pow]; rfl
      rw [o]
      exact flat_rounds fa (by omega) (by omega) (lt_of_lt_of_le (by positivity) Z1) (Z2.trans (by norm_num))
    · rw [o]; exact patch_rounds fa (by omega) (by omega) (by omega) (by omega) e w soft o
  have o1 : outcome a = cond (BitVec.ule 0x41900000#32 a) (top a) (both false a) := by
    unfold outcome; rw [BitVec.ule, decide_eq_false (by exact n), cond_f]
  by_cases m : 0x41900000 ≤ a.toNat
  · rw [o1, BitVec.ule, decide_eq_true (by exact m), cond_t]
    exact large_rounds fa low m h2 soft
  · rw [BitVec.ule, decide_eq_false (by exact m), cond_f] at o1
    rw [o1]
    obtain ⟨g, s, hg, hs, sg, s1, s2, e, w⟩ := Exp.word_at (x := a) (by omega) (by omega)
    rw [Nat.mod_eq_of_lt low] at hg hs
    exact middle_rounds fa (by omega) (by omega) (by unfold first; split <;> omega)
      (by unfold last; split <;> [omega; split <;> omega]) e w soft o1

/-- `|x| < 2^-13`: the result is 1. -/
theorem tiny_rounds {x : W} (h : x.toNat % 2^31 < 0x39000000) : Nearest (cosh (real x)) 0x3f800000#32 := by
  have T : (0:ℝ) < 2^149 := by positivity
  have up : (val x).natAbs < 2^136 := by
    rw [(val_code x).1, show 2^136 = value F.n 0x39000000 by decide +kernel]
    by_contra m
    have := value_le.mp (not_lt.mp m); omega
  have x1 : |real x| ≤ 1/2^13 := by
    unfold real
    rw [abs_div, abs_of_pos T, div_le_iff₀ T, ← Int.cast_abs, ← Nat.cast_natAbs]
    have : ((val x).natAbs : ℝ) ≤ ((2^136 : ℕ) : ℝ) := by exact_mod_cast up.le
    refine this.trans ?_
    norm_num
  have c := cosh_small (x1.trans (by norm_num))
  have sq : real x^2 ≤ (1/2^13)^2 := by rw [← sq_abs]; gcongr
  have o := one_le (real x)
  exact nearest_one (by norm_num; linarith) (by norm_num at sq ⊢; linarith)

/-- `a ≥ 89.416`: overflow. -/
theorem high_rounds {a : W} (h : 0x42b2d4fd ≤ a.toNat) (h' : a.toNat < 2^31) :
    Nearest (cosh (real a)) 0x7f800000#32 := by
  have T : (0:ℝ) < 2^149 := by positivity
  have v : 0xb2d4fd*2^132 ≤ val a := by
    have c := (val_code a).1
    have d := (val_code a).2.1 h'
    have : value F.n 0x42b2d4fd ≤ value F.n (a.toNat % 2^31) := value_le.mpr (by omega)
    rw [show value F.n 0x42b2d4fd = 0xb2d4fd*2^132 by decide +kernel, ← c] at this
    omega
  have X : (0xb2d4fd/2^17 : ℝ) ≤ real a := by
    unfold real
    rw [le_div_iff₀ T]
    have : ((0xb2d4fd*2^132 : ℤ) : ℝ) ≤ (val a : ℝ) := by exact_mod_cast v
    refine le_trans (le_of_eq ?_) this
    push_cast; norm_num
  have l := abs_le.mp ln2_near
  have n : 129*(ln2 + 1/2^99) + 1/2^18 ≤ 0xb2d4fd/2^17 := by unfold ln2; norm_num
  have e : (2:ℝ)^129*(1 + 1/2^18) ≤ exp (real a) := by
    have p : (2:ℝ)^129 = exp (log 2*(129:ℕ)) := by rw [exp_mul, exp_log (by norm_num), rpow_natCast]
    have b := add_one_le_exp ((1:ℝ)/2^18)
    calc _ ≤ exp (log 2*(129:ℕ))*exp (1/2^18) := by rw [← p]; gcongr; linarith
      _ = exp (log 2*(129:ℕ) + 1/2^18) := (exp_add _ _).symm
      _ ≤ _ := exp_le_exp.mpr (by push_cast; linarith [l.2])
  have m := exp_pos (-real a)
  refine nearest_top ?_
  rw [cosh_eq]
  norm_num at e ⊢; linarith

/-- The inputs of the table. -/
theorem hard_rounds {a : W} (h : a ∈ hardWords) : Nearest (cosh (real a)) (as_if_coshf_cr a) := by
  have ok := List.all_eq_true.mp entries_ok a h
  unfold hardOk at ok
  extract_lets g s at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨e, g17, hg⟩, b⟩ := ok
  have hX := word_real hg e
  obtain ⟨-, Z2⟩ := scale_bounds hX (by omega) (by omega)
  have x128 : |real a| ≤ 128 := by
    refine Z2.trans ?_
    rw [div_le_iff₀ (by positivity)]
    calc (2:ℝ)^24 = 128*2^17 := by norm_num
      _ ≤ _ := by gcongr; norm_num
  have := nearest_of_between (den := 2) (by norm_num) hX x128 b
  rw [← cosh_mix]
  exact_mod_cast this

end AsIfReal.Cosh

namespace AsIfReal
open AsIf AsIf.Hyp AsIf.Cosh AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real AsIfReal.Expm1 AsIfReal.Hyp AsIfReal.Cosh

set_option maxRecDepth 10000
set_option linter.constructorNameAsVariable false

/-- **`as_if_coshf_cr` is correctly rounded.** For every finite input, zeros and subnormals included, the
result is the binary32 number nearest to `cosh x`, ties to even, with overflow to infinity. -/
theorem coshf_correct {x : BitVec 32} (fx : finite x) : Nearest (cosh (real x)) (as_if_coshf_cr x) := by
  have f := Exp.fields fx
  have fa := mag_finite fx
  have ra := mag_real x
  have ma : (x &&& 0x7fffffff#32).toNat = x.toNat % 2^31 := mag_eq x
  by_cases tiny : x.toNat % 2^31 < 0x39000000
  · rw [of_mag (by omega), of_tiny (by omega)]; exact tiny_rounds tiny
  rw [← cosh_abs, ← ra]
  by_cases high : 0x42b2d4fd ≤ x.toNat % 2^31
  · rw [of_mag (by omega), of_high (by omega)]; exact high_rounds (by omega) (by omega)
  by_cases hard : (x &&& 0x7fffffff#32) ∈ hardWords
  · rw [even (by omega)]; exact hard_rounds hard
  · rw [of_mag (by omega), ordinary (by omega) (by omega) hard]
    exact ordinary_rounds fa (by omega) (by omega) (by omega) hard

/-- The remaining inputs: both infinities give `+inf`, and a NaN gives a NaN. -/
theorem coshf_special : as_if_coshf_cr 0x7f800000#32 = 0x7f800000#32 ∧
    as_if_coshf_cr 0xff800000#32 = 0x7f800000#32 ∧
    ∀ x : BitVec 32, 0x7f800000 < x.toNat % 2^31 → 0x7f800000 < (as_if_coshf_cr x).toNat % 2^31 := by
  refine ⟨by rw [of_mag (by decide), of_high (by decide)], by rw [of_mag (by decide), of_high (by decide)], fun x h => ?_⟩
  rw [Cosh.of_nan h]
  change 0x7f800000 < (add x x).toNat % 2^31
  have nan : Fused.read F x.toNat = .nan := by
    unfold Fused.read
    rw [F_sign, F_inf]
    exact ite_eq_left h
  unfold add
  rw [nan]
  decide +kernel

end AsIfReal
