import Mathlib.Analysis.Complex.ExponentialBounds
import AsIfReal.Silu
import AsIfReal.LogTools
import AsIfReal.Log2
import AsIfReal.Asin
import AsIf.MathCore.SoftplusMain
import AsIf.MathCore.SoftplusPoint

/-! The logarithm of a model, the relative errors of the pair operations, and the binary logarithm, for `softplusf`. -/

namespace AsIfReal.Softplus
open AsIf AsIf.Sigmoid1 AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real AsIfReal.Sigmoid1 AsIfReal.Expm1
open AsIf.Softplus (logSeries pick softplusAt)
open AsIf.Exp2 (entry)
open AsIf.Sweep (forceNat_eq)

set_option maxRecDepth 10000
set_option exponentiation.threshold 1000

/-! ### Logarithms of polynomials with a bound for the error -/

section Logarithm
variable {R n : ℕ} {y v w : ℝ} {t u : Near} {f : Near → Bool}

/-- The series of the C-like recursion. -/
noncomputable def series (v : ℝ) (k i : ℕ) : ℝ := ∑ j ∈ Finset.range k, (-v)^j/((i+j : ℕ) : ℝ)

theorem poly_turns (v : ℝ) {D : ℕ} (k : ℕ) (h : ∀ j < k, j+1 ∣ D) (w : ℝ) :
    AsIfReal.Sigmoid1.poly v (AsIf.Softplus.turns D k) w = D*series v k 1 + v^k*w := by
  induction k generalizing w with
  | zero => simp [AsIf.Softplus.turns, AsIfReal.Sigmoid1.poly, series]
  | succ k ih =>
    obtain ⟨q, hq⟩ := h k (by omega)
    have d : D/(k+1) = q := by rw [hq, Nat.mul_div_cancel_left _ (Nat.succ_pos k)]
    rw [AsIf.Softplus.turns, AsIfReal.Sigmoid1.poly, ih (fun j hj => h j (by omega)), d]
    unfold series
    rw [Finset.sum_range_succ]
    have D' : (D:ℝ) = (k+1)*q := by rw [hq]; push_cast; ring
    have k0 : (1:ℝ) + k ≠ 0 := by positivity
    have e : (D:ℝ)*((-v)^k/((1+k : ℕ) : ℝ)) = (-1)^k*q*v^k := by
      rw [D', neg_pow]; push_cast; field_simp; ring
    rw [mul_add (D:ℝ), e]; push_cast; ring

theorem logSeries_is (h : |y| ≤ R/2^80) (hR : R ≤ 2^79) (ht : Is y t v) (k : ℕ)
    (ok : logSeries R n t k f = true) : ∃ m, Is y m (series v k 1) ∧ f m = true := by
  obtain ⟨m, hm, ok⟩ := packed_is h hR ht ok
  refine ⟨m, ?_, ok⟩
  have F0 : ((fact k : ℕ) : ℝ) ≠ 0 := by rw [fact_eq]; exact_mod_cast k.factorial_ne_zero
  rwa [poly_turns v k (fun j hj => by rw [fact_eq]; exact Nat.dvd_factorial (by omega) (by omega)), mul_zero, add_zero,
    mul_div_cancel_left₀ _ F0] at hm

/-- The series of the logarithm. -/
theorem log_series_near {v : ℝ} (h : |v| ≤ 1/2) (d : ℕ) : |log (1 + v) - v*series v d 1| ≤ 2*|v|^(d+1) := by
  have b := abs_log_sub_add_sum_range_le (x := -v) (by rw [abs_neg]; linarith) d
  rw [abs_neg, sub_neg_eq_add] at b
  have e : ∑ i ∈ Finset.range d, (-v)^(i+1)/((i:ℝ)+1) = -(v*series v d 1) := by
    unfold series
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_succ]; push_cast; ring
  rw [e, add_comm, ← sub_eq_add_neg] at b
  refine b.trans ?_
  rw [div_le_iff₀ (by linarith)]
  have p : 0 ≤ |v|^(d+1) := by positivity
  have := mul_le_mul_of_nonneg_left (show 1/2 ≤ 1 - |v| by linarith) p
  linarith

theorem size_of {m : Near} {s : ℕ} (h : |y| ≤ R/2^80) (hm : Is y m v) (hs : s = norm R m.p + m.e) : |v| ≤ s/2^100 := by
  have a := is_norm h hm
  rw [abs_mul, abs_of_pos (show (0:ℝ) < 2^100 by positivity)] at a
  rw [le_div_iff₀ (by positivity), hs]; push_cast; exact a

/-- **The logarithm of a model.** -/
theorem log_is (h : |y| ≤ R/2^80) (hR : R ≤ 2^79) (ht : Is y t v) {d c : ℕ}
    (ok : AsIf.Softplus.log R n d c t f = true) : 0 < v ∧ ∃ m, Is y m (Real.log v) ∧ f m = true := by
  simp only [AsIf.Softplus.log, forceNat_eq, hold_eq, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at ok
  generalize pick ((t.p.headD 0).toNat*2^c) 6 0 = J at ok
  obtain ⟨J64, small, ok⟩ := ok
  have T := AsIfReal.entry_near J64
  obtain ⟨N, hN⟩ : ∃ N, N = entry J := ⟨_, rfl⟩
  rw [← hN] at T small ok
  -- The table entry is near a power of 2.
  have low : (1:ℝ) ≤ 2^((J:ℝ)/64) := one_le_rpow (by norm_num) (by positivity)
  have T' := abs_le.mp T
  have N0 : 1/2 ≤ (N:ℝ)/2^100 := by norm_num at T' ⊢; linarith [T'.2]
  have logN : |log ((N:ℝ)/2^100) - J/64*log 2| ≤ 2/2^100 := by
    have a := Log.log_close (a := (N:ℝ)/2^100) (b := 2^((J:ℝ)/64)) (d := 1/2^100) (show (0:ℝ) < 1/2 by norm_num) N0
      (by linarith) (by rwa [abs_sub_comm])
    rw [log_rpow (by norm_num)] at a
    refine a.trans (le_of_eq (by ring))
  -- The reduced argument.
  obtain ⟨M, hM⟩ : ∃ M, M = N*2^c := ⟨_, rfl⟩
  rw [← hM] at small ok
  have M0 : (0:ℝ) < (M:ℝ)/2^101 := by
    have : (0:ℝ) < N := by
      by_contra n
      have : (N:ℝ)/2^100 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (not_lt.mp n) (by positivity)
      linarith
    rw [hM]; push_cast; positivity
  have red : Is y ⟨addP [-((2^100 : ℕ) : ℤ)] (divP (2^101) (scaleP M t.p)), t.e*M/2^101 + 1 + t.p.length⟩
      (v*(M/2^101) - 1) := by
    have a := line_div (c := 2^101) (Nat.pow_pos (by decide)) ((small_of h hR).trans (by norm_num)) (scaleP M t.p)
    have g := floor_div (a := t.e*M) (b := 2^101) (Nat.pow_pos (by decide))
    rw [line_scale, show (scaleP M t.p).length = t.p.length by simp [scaleP]] at a
    unfold Is at ht ⊢
    dsimp only
    rw [line_add]
    simp only [line, mul_zero, add_zero]
    have b : |(v*2^100 - line t.p y)*((M:ℝ)/2^101)| ≤ (t.e:ℝ)*((M:ℝ)/2^101) := by
      rw [abs_mul, abs_of_pos M0]; gcongr
    have a := abs_le.mp a
    have b := abs_le.mp b
    push_cast at a g b ⊢
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨p, hp⟩ : ∃ p, p = addP [-((2^100 : ℕ) : ℤ)] (divP (2^101) (scaleP M t.p)) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = t.e*M/2^101 + 1 + t.p.length := ⟨_, rfl⟩
  rw [← hp, ← hu] at red small ok
  obtain ⟨s, hs⟩ : ∃ s, s = AsIf.Sigmoid1.norm R p + u := ⟨_, rfl⟩
  rw [← hs] at small ok
  have size := size_of h red hs
  have half : |v*(M/2^101) - 1| ≤ 1/2 := by
    refine size.trans ?_
    have : (s:ℝ) ≤ ((2^99 : ℕ) : ℝ) := by exact_mod_cast small
    rw [div_le_iff₀ (by positivity)]
    refine this.trans (le_of_eq (by norm_num))
  have vM : 0 < v*(M/2^101) := by linarith [(abs_le.mp half).1]
  have v0 : 0 < v := by
    by_contra n
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp n) M0.le
    linarith
  obtain ⟨S, hS, ok⟩ := logSeries_is h hR red d ok
  obtain ⟨F, hF, ok⟩ := mul_is h hR red hS ok
  refine ⟨v0, _, ?_, ok⟩
  -- Collect.
  have near := log_series_near half d
  rw [add_sub_cancel, log_mul v0.ne' M0.ne'] at near
  generalize v*(M/2^101) - 1 = W at *
  have split : log ((M:ℝ)/2^101) = log ((N:ℝ)/2^100) + (c - 1)*log 2 := by
    have P : (0:ℝ) < (N:ℝ)/2^100 := by linarith
    have two : log ((2:ℝ)^c/2) = c*log 2 - log 2 := by rw [log_div (pow_ne_zero _ two_ne_zero) two_ne_zero, log_pow]
    rw [show (M:ℝ)/2^101 = N/2^100*(2^c/2) by rw [hM]; push_cast; ring, log_mul P.ne' (by positivity), two]
    ring
  rw [split] at near
  have rem : 2*|W|^(d+1)*2^100 ≤ (s^(d+1)*2/2^(100*d) : ℕ) + 1 := by
    have g := floor_div (a := s^(d+1)*2) (b := 2^(100*d)) (Nat.pow_pos (by decide))
    refine le_trans ?_ g
    calc 2*|W|^(d+1)*2^100 ≤ 2*(s/2^100)^(d+1)*2^100 := by gcongr
      _ = ((s^(d+1)*2 : ℕ) : ℝ)/((2^(100*d) : ℕ) : ℝ) := by
        push_cast
        rw [div_pow, ← pow_mul, show 100*(d+1) = 100*d+100 by ring, pow_add 2]
        field_simp
  -- The multiple of `ln 2`.
  have l := ln2N_near
  have K : |((64*(1 - (c:ℤ)) - J : ℤ) : ℝ)/64| ≤ c + 1 := by
    have j1 : (J:ℝ) ≤ 64 := by exact_mod_cast J64.le
    have j0 : (0:ℝ) ≤ J := Nat.cast_nonneg J
    have c0 : (0:ℝ) ≤ c := Nat.cast_nonneg c
    push_cast
    rw [abs_le]; constructor <;> linarith
  have b1 : |((64*(1 - (c:ℤ)) - J : ℤ) : ℝ)/64*(log 2*2^100 - (ln2N : ℝ))| ≤ ((c:ℝ) + 1)*2 := by
    rw [abs_mul]; gcongr
  have r1 : (((64*(1 - (c:ℤ)) - J)*ln2N/64 : ℤ) : ℝ) ≤ ((64*(1 - (c:ℤ)) - J : ℤ) : ℝ)*ln2N/64 := by
    rw [le_div_iff₀ (by norm_num)]
    have := Int.ediv_mul_le ((64*(1 - (c:ℤ)) - J)*(ln2N:ℤ)) (by decide : (64:ℤ) ≠ 0)
    exact_mod_cast this
  have r2 : ((64*(1 - (c:ℤ)) - J : ℤ) : ℝ)*ln2N/64 ≤ ((64*(1 - (c:ℤ)) - J)*ln2N/64 : ℤ) + 1 := by
    rw [div_le_iff₀ (by norm_num)]
    have := (Int.lt_ediv_add_one_mul_self ((64*(1 - (c:ℤ)) - J)*(ln2N:ℤ)) (by decide : (0:ℤ) < 64)).le
    exact_mod_cast this
  have q : (c - 1 + J/64 : ℝ) = -(((64*(1 - (c:ℤ)) - J : ℤ) : ℝ)/64) := by push_cast; ring
  generalize (64*(1 - (c:ℤ)) - J)*(ln2N:ℤ)/64 = e at *
  generalize ((64*(1 - (c:ℤ)) - J : ℤ) : ℝ) = k at *
  unfold Is at hF ⊢
  dsimp only
  rw [line_add]
  simp only [line, mul_zero, add_zero]
  have main : log v*2^100 - (line F.p y + e) = (log v + (log ((N:ℝ)/2^100) + (c - 1)*log 2) - W*series W d 1)*2^100 +
      (W*series W d 1*2^100 - line F.p y) - (log ((N:ℝ)/2^100) - J/64*log 2)*2^100 + k/64*(log 2*2^100 - ln2N) +
      (k*ln2N/64 - e) := by
    linear_combination (-(log 2*2^100))*q
  rw [main]
  have a1 : |(log v + (log ((N:ℝ)/2^100) + (c - 1)*log 2) - W*series W d 1)*2^100| ≤ ((s^(d+1)*2/2^(100*d) : ℕ) : ℝ) + 1 := by
    rw [abs_mul, abs_of_pos (show (0:ℝ) < 2^100 by positivity)]
    refine le_trans ?_ rem
    gcongr
  have a3 : |(log ((N:ℝ)/2^100) - J/64*log 2)*2^100| ≤ 2 := by
    rw [abs_mul, abs_of_pos (show (0:ℝ) < 2^100 by positivity)]
    calc _ ≤ (2:ℝ)/2^100*2^100 := by gcongr
      _ = 2 := by field_simp
  have a1 := abs_le.mp a1
  have hF := abs_le.mp hF
  have a3 := abs_le.mp a3
  have b1 := abs_le.mp b1
  clear main near rem split
  push_cast at a1 ⊢
  rw [abs_le]
  constructor <;> linarith

end Logarithm

/-! ### The softplus -/

theorem negative_argument (z : ℤ) (y : ℝ) : Is y ⟨[-(z*((2^20 : ℕ) : ℤ)), -((2^100 : ℕ) : ℤ)], 0⟩ (-(z/2^80 + y)) := by
  unfold Is
  simp only [line]
  push_cast
  exact le_of_eq (abs_eq_zero.mpr (by ring))

/-- `log(1 + e^x)`. -/
noncomputable def softplus (x : ℝ) : ℝ := log (1 + exp x)

theorem softplus_flip (x : ℝ) : softplus x = x + softplus (-x) := by
  unfold softplus
  have P : 0 < 1 + exp (-x) := by positivity
  rw [show 1 + exp x = exp x*(1 + exp (-x)) by rw [mul_add, ← exp_add]; simp [add_comm], log_mul (exp_pos x).ne' P.ne', log_exp]

/-- **The maker describes the softplus.** -/
theorem softplus_makes (n d l : ℕ) : Makes (softplusAt n d l) (fun _ => True) softplus := by
  intro R z f hR h y hy _
  have y1 : |y| ≤ 1 := (small_of hy hR).trans (by norm_num)
  unfold softplusAt at h
  cases c : decide (z < 0)
  · rw [c, cond_f] at h
    obtain ⟨U, k, hU, h⟩ := exp_is hy hR (negative_argument z y) h
    rw [Bool.and_eq_true, decide_eq_true_eq, hold_eq] at h
    obtain ⟨k0, h⟩ := h
    have sh := shift_is k0 y1 hU
    rw [show exp (-(z/2^80 + y))/2^k*2^k = exp (-(z/2^80 + y)) by field_simp] at sh
    obtain ⟨u, hu, h⟩ := add_is (one_is y) sh h
    obtain ⟨-, L, hL, h⟩ := log_is hy hR hu h
    obtain ⟨F, hF, h⟩ := add_is (argument_is z y) hL h
    refine ⟨F, 0, ?_, h⟩
    rw [zpow_zero, div_one, softplus_flip]; exact hF
  · rw [c, cond_t] at h
    obtain ⟨U, k, hU, h⟩ := exp_is hy hR (argument_is z y) h
    rw [Bool.and_eq_true, decide_eq_true_eq, hold_eq] at h
    obtain ⟨k0, h⟩ := h
    have sh := shift_is k0 y1 hU
    rw [show exp (z/2^80 + y)/2^k*2^k = exp (z/2^80 + y) by field_simp] at sh
    generalize (z:ℝ)/2^80 + y = X at *
    cases c : decide (-12 ≤ k)
    · rw [c, cond_f, forceNat_eq, Bool.and_eq_true, Nat.ble_eq] at h
      change Is y (AsIf.Softplus.shift k U) (exp X) at sh
      obtain ⟨small, h⟩ := h
      obtain ⟨s, hs⟩ : ∃ s, s = norm R (AsIf.Softplus.shift k U).p + (AsIf.Softplus.shift k U).e := ⟨_, rfl⟩
      rw [← hs] at small h
      have size := size_of hy sh hs
      have sizeU := size_of hy hU rfl
      obtain ⟨S, hS, h⟩ := logSeries_is hy hR sh 9 h
      obtain ⟨r, hr, h⟩ := mul_is hy hR hU hS h
      rw [hold_eq] at h
      refine ⟨_, k, ?_, h⟩
      have half : |exp X| ≤ 1/2 := by
        refine size.trans ?_
        have : (s:ℝ) ≤ ((2^99 : ℕ) : ℝ) := by exact_mod_cast small
        rw [div_le_iff₀ (by positivity)]
        exact this.trans (le_of_eq (by norm_num))
      have near := log_series_near half 9
      have P : (0:ℝ) < 2^k := by positivity
      have E0 := exp_pos X
      rw [abs_of_pos E0] at near size
      rw [abs_of_pos (by positivity : 0 < exp X/2^k)] at sizeU
      have g := floor_div (a := s^9*(norm R U.p + U.e)*2) (b := 2^900) (Nat.pow_pos (by decide))
      have rem : 2*exp X^(9+1)/2^k*2^100 ≤ (s^9*(norm R U.p + U.e)*2/2^900 : ℕ) + 1 := by
        refine le_trans ?_ g
        calc 2*exp X^(9+1)/2^k*2^100 = 2*exp X^9*(exp X/2^k)*2^100 := by ring
          _ ≤ 2*((s:ℝ)/2^100)^9*(((norm R U.p + U.e : ℕ) : ℝ)/2^100)*2^100 := by gcongr
          _ = _ := by
            push_cast
            rw [div_pow, ← pow_mul]
            ring
      unfold Is at hr ⊢
      dsimp only
      have a : |(softplus X/2^k - exp X/2^k*series (exp X) 9 1)*2^100| ≤ 2*exp X^(9+1)/2^k*2^100 := by
        rw [abs_mul, abs_of_pos (show (0:ℝ) < 2^100 by positivity),
          show softplus X/2^k - exp X/2^k*series (exp X) 9 1 = (softplus X - exp X*series (exp X) 9 1)/2^k by ring,
          abs_div, abs_of_pos P]
        unfold softplus
        gcongr
      have a := abs_le.mp (a.trans rem)
      have hr := abs_le.mp hr
      push_cast at a ⊢
      rw [abs_le]
      constructor <;> linarith
    · rw [c, cond_t] at h
      obtain ⟨u, hu, h⟩ := add_is (one_is y) sh h
      obtain ⟨-, L, hL, h⟩ := log_is hy hR hu h
      exact ⟨L, 0, by rw [zpow_zero, div_one]; exact hL, h⟩

theorem one_makes : Makes AsIf.Softplus.softplusOne (fun _ => True) softplus := by
  intro R z f hR h y hy d
  obtain ⟨m, k, hm, ok⟩ := softplus_makes 1 12 14 R z _ hR h y hy d
  have a : |softplus (z/2^80 + y)/2^k*2^200 - line (scaleP ((2^100 : ℕ) : ℤ) m.p) y| ≤ (m.e:ℝ)*2^100 := by
    rw [line_scale, show softplus (z/2^80 + y)/2^k*2^200 - (((2^100 : ℕ) : ℤ) : ℝ)*line m.p y =
      (softplus (z/2^80 + y)/2^k*2^100 - line m.p y)*2^100 by push_cast; ring, abs_mul, abs_of_pos (show (0:ℝ) < 2^100 by positivity)]
    exact mul_le_mul_of_nonneg_right hm (by positivity)
  obtain ⟨m', hm', ok⟩ := trim_is hy hR a ok
  exact ⟨m', k, hm', ok⟩

/-! ### Relative errors of the pair operations -/

section Relative
open AsIf.EFT AsIf.Alg AsIfReal.Softsign AsIfReal.Hypot1

variable {r s d : DF} {q : W} {V U D Q δ ε τ : ℝ}

/-- `r` is within `δ*2^-48*|V|` of `V`. -/
structure Rel (r : DF) (V δ : ℝ) : Prop where
  ok : Ok r
  err : |dv r - V| ≤ δ/2^48*|V|

theorem Rel.mono (h : Rel r V δ) (le : δ ≤ ε) : Rel r V ε := ⟨h.ok, h.err.trans (by gcongr)⟩

theorem Rel.hi (h : Rel r V δ) (d1 : δ ≤ 2^24) :
    (1 - 1/2^22)*|V| ≤ |real r.hi| ∧ |real r.hi| ≤ (1 + 1/2^22)*|V| := by
  have V0 := abs_nonneg V
  have e : |dv r - V| ≤ 1/2^24*|V| := h.err.trans (by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity); rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num at d1 ⊢; linarith)
  have s := h.ok.small
  have a := abs_near e
  have b := abs_near (x := V) (y := dv r) (le_of_eq_of_le (abs_sub_comm _ _) e)
  have c := abs_add_le (real r.hi) (real r.lo)
  have d := abs_add_le (dv r) (-real r.lo)
  rw [abs_neg, show dv r + -real r.lo = real r.hi by unfold dv; ring] at d
  change |dv r| ≤ _ at c
  constructor <;> norm_num [-abs_nonneg] at * <;> linarith

theorem Rel.lo (h : Rel r V δ) (d1 : δ ≤ 2^24) : |real r.lo| ≤ 1/2^24*(1 + 1/2^22)*|V| := by
  have := h.ok.small
  have := (h.hi d1).2
  norm_num [-abs_nonneg] at *; linarith

/-- The error of a product of two approximations. -/
theorem product_near {a b : ℝ} (ha : |a - V| ≤ δ/2^48*|V|) (hb : |b - U| ≤ ε/2^48*|U|) (cross : δ*ε ≤ 2^38) :
    |a*b - V*U| ≤ (δ + ε + 1/2^10)/2^48*|V*U| := by
  have e : a*b - V*U = (a - V)*U + V*(b - U) + (a - V)*(b - U) := by ring
  have t1 := abs_add_le ((a - V)*U + V*(b - U)) ((a - V)*(b - U))
  have t2 := abs_add_le ((a - V)*U) (V*(b - U))
  rw [e]
  have b1 : |(a - V)*U| ≤ δ/2^48*|V*U| := by
    rw [abs_mul, abs_mul, ← mul_assoc]; gcongr
  have b2 : |V*(b - U)| ≤ ε/2^48*|V*U| := by
    rw [abs_mul, abs_mul, mul_left_comm]; gcongr
  have b3 : |(a - V)*(b - U)| ≤ 1/2^10/2^48*|V*U| := by
    rw [abs_mul, abs_mul]
    have P := mul_nonneg (abs_nonneg V) (abs_nonneg U)
    calc |a - V| * |b - U| ≤ (δ/2^48*|V|)*(ε/2^48*|U|) := by
          exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
      _ = δ*ε/2^96*(|V| * |U|) := by ring
      _ ≤ 2^38/2^96*(|V| * |U|) := by gcongr
      _ = _ := by ring
  rw [show (δ + ε + 1/2^10)/2^48*|V*U| = δ/2^48*|V*U| + ε/2^48*|V*U| + 1/2^10/2^48*|V*U| by ring]
  linarith

theorem Rel.mul (hr : Rel r V δ) (hs : Rel s U ε) (d1 : δ ≤ 2^24) (e1 : ε ≤ 2^24) (cross : δ*ε ≤ 2^38)
    (lo : 1/2^59 ≤ |V*U|) (hi : |V*U| ≤ 2^89) (hτ : δ + ε + 6.002 ≤ τ) : Rel (asif_df_mul r s) (V*U) τ := by
  have P : 0 ≤ |V*U| := abs_nonneg _
  obtain ⟨r1, r2⟩ := hr.hi d1
  obtain ⟨s1, s2⟩ := hs.hi e1
  have M1 : |real r.hi * real s.hi| ≤ (1 + 1/2^20)*|V*U| := by
    rw [abs_mul, abs_mul]
    calc |real r.hi| * |real s.hi| ≤ ((1 + 1/2^22)*|V|)*((1 + 1/2^22)*|U|) := by gcongr
      _ = (1 + 1/2^22)^2*(|V| * |U|) := by ring
      _ ≤ _ := by gcongr; norm_num
  have M0 : (1 - 1/2^20)*|V*U| ≤ |real r.hi * real s.hi| := by
    rw [abs_mul, abs_mul]
    calc (1 - 1/2^20)*(|V| * |U|) ≤ (1 - 1/2^22)^2*(|V| * |U|) := by gcongr; norm_num
      _ = ((1 - 1/2^22)*|V|)*((1 - 1/2^22)*|U|) := by ring
      _ ≤ _ := by
        refine mul_le_mul r1 s1 (mul_nonneg (by norm_num) (abs_nonneg _)) (abs_nonneg _)
  have sm {t : DF} (o : Ok t) : |real t.lo| ≤ 1/2^24*(1 + 1/2^20)*|real t.hi| := by
    have := o.small
    have := abs_nonneg (real t.hi)
    norm_num [-abs_nonneg] at *; linarith
  obtain ⟨o, e⟩ := df_mul_real hr.ok.hi hr.ok.lo hs.ok.hi hs.ok.lo (sm hr.ok) (sm hs.ok)
    (by norm_num [-abs_nonneg] at *; linarith) (by norm_num [-abs_nonneg] at *; linarith)
  refine ⟨o, ?_⟩
  have p := product_near hr.err hs.err cross
  have t := abs_sub_le (dv (asif_df_mul r s)) (dv r*dv s) (V*U)
  have : (δ + ε + 6.002)/2^48*|V*U| ≤ τ/2^48*|V*U| := by gcongr
  refine le_trans ?_ this
  rw [show (δ + ε + 6.002)/2^48*|V*U| = (δ + ε + 1/2^10)/2^48*|V*U| + (6.002 - 1/2^10)/2^48*|V*U| by ring]
  norm_num [-abs_nonneg] at *; linarith

theorem Rel.mulf (hr : Rel r V δ) (fq : finite q) (hq : |real q - Q| ≤ ε/2^48*|Q|) (e1 : ε ≤ 2^24) (d1 : δ ≤ 2^24)
    (cross : δ*ε ≤ 2^38) (lo : 1/2^59 ≤ |V*Q|) (hi : |V*Q| ≤ 2^89) (hτ : δ + ε + 2.002 ≤ τ) :
    Rel (asif_df_mul_f r q) (V*Q) τ := by
  have P : 0 ≤ |V*Q| := abs_nonneg _
  obtain ⟨r1, r2⟩ := hr.hi d1
  have hq' : |real q - Q| ≤ 1/2^24*|Q| := hq.trans (by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity); rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num at e1 ⊢; linarith)
  have q2 := abs_near hq'
  have q1 := abs_near (x := Q) (y := real q) (le_of_eq_of_le (abs_sub_comm _ _) hq')
  have q1 : (1 - 1/2^22)*|Q| ≤ |real q| := by linarith [abs_nonneg Q]
  have q2 : |real q| ≤ (1 + 1/2^22)*|Q| := by linarith [abs_nonneg Q]
  have M1 : |real r.hi * real q| ≤ (1 + 1/2^20)*|V*Q| := by
    rw [abs_mul, abs_mul]
    calc |real r.hi| * |real q| ≤ ((1 + 1/2^22)*|V|)*((1 + 1/2^22)*|Q|) := by gcongr
      _ = (1 + 1/2^22)^2*(|V| * |Q|) := by ring
      _ ≤ _ := by gcongr; norm_num
  have M0 : (1 - 1/2^20)*|V*Q| ≤ |real r.hi * real q| := by
    rw [abs_mul, abs_mul]
    calc (1 - 1/2^20)*(|V| * |Q|) ≤ (1 - 1/2^22)^2*(|V| * |Q|) := by gcongr; norm_num
      _ = ((1 - 1/2^22)*|V|)*((1 - 1/2^22)*|Q|) := by ring
      _ ≤ _ := by
        refine mul_le_mul r1 q1 (mul_nonneg (by norm_num) (abs_nonneg _)) (abs_nonneg _)
  obtain ⟨⟨x, p⟩, -, e⟩ := mulf_real hr.ok fq (by norm_num [-abs_nonneg] at *; linarith)
    (by norm_num [-abs_nonneg] at *; linarith)
  refine ⟨(ok_of_pair p).1, ?_⟩
  have p := product_near hr.err hq cross
  have t := abs_sub_le (dv (asif_df_mul_f r q)) (dv r*real q) (V*Q)
  have : (δ + ε + 2.002)/2^48*|V*Q| ≤ τ/2^48*|V*Q| := by gcongr
  refine le_trans ?_ this
  rw [show (δ + ε + 2.002)/2^48*|V*Q| = (δ + ε + 1/2^10)/2^48*|V*Q| + (2.002 - 1/2^10)/2^48*|V*Q| by ring]
  norm_num [-abs_nonneg] at *; linarith

/-- A sum that cancels at most 9 bits. -/
theorem Rel.add (hr : Rel r V δ) (hs : Rel s U ε) (d1 : δ ≤ 2^24) (e1 : ε ≤ 2^24)
    (keep : |V| + |U| ≤ 2^9*|V + U|) (hi : |V| + |U| ≤ 2^89)
    (hτ : δ*|V| + ε*|U| + 1.01*(2*|V + U| + |V| + |U|) ≤ τ*|V + U|) : Rel (asif_df_add r s) (V + U) τ := by
  obtain ⟨-, r2⟩ := hr.hi d1
  obtain ⟨-, s2⟩ := hs.hi e1
  have rl := hr.lo d1
  have sl := hs.lo e1
  have V0 := abs_nonneg V
  have U0 := abs_nonneg U
  have small {t : DF} {X η : ℝ} (h : Rel t X η) (h1 : η ≤ 2^24) : |real t.hi - X| ≤ 1/2^22*|X| := by
    have a := h.err
    have b := h.lo h1
    have c := abs_add_le (dv t - X) (-real t.lo)
    rw [abs_neg, show dv t - X + -real t.lo = real t.hi - X by unfold dv; ring] at c
    have : η/2^48*|X| ≤ 2^24/2^48*|X| := by gcongr
    have := abs_nonneg X
    norm_num [-abs_nonneg] at *; linarith
  have h1 := small hr d1
  have h2 := small hs e1
  have t := abs_add_le (real r.hi - V) (real s.hi - U)
  rw [show real r.hi - V + (real s.hi - U) = (real r.hi + real s.hi) - (V + U) by ring] at t
  have S : |real r.hi + real s.hi - (V + U)| ≤ 1/2^13*|V + U| := by
    norm_num [-abs_nonneg] at *; linarith
  have S1 := abs_near S
  have S2 := abs_near (x := V + U) (y := real r.hi + real s.hi) (le_of_eq_of_le (abs_sub_comm _ _) S)
  obtain ⟨o, e⟩ := Asin.df_add_real (L := 1/2^24*(1 + 1/2^22)*(|V| + |U|)) hr.ok.hi hr.ok.lo hs.ok.hi hs.ok.lo
    (by linarith) (by norm_num [-abs_nonneg] at *; linarith) (by norm_num [-abs_nonneg] at *; linarith)
  refine ⟨o, ?_⟩
  have E1 := hr.err
  have E2 := hs.err
  have a1 := abs_add_le (dv r - V) (dv s - U)
  have a2 := abs_add_le (dv (asif_df_add r s) - (dv r + dv s)) (dv r - V + (dv s - U))
  rw [show dv (asif_df_add r s) - (dv r + dv s) + (dv r - V + (dv s - U)) = dv (asif_df_add r s) - (V + U) by ring] at a2
  have : (δ*|V| + ε*|U| + 1.01*(2*|V + U| + |V| + |U|))/2^48 ≤ τ*|V + U|/2^48 := by gcongr
  rw [show τ/2^48*|V + U| = τ*|V + U|/2^48 by ring]
  refine le_trans ?_ this
  rw [show (δ*|V| + ε*|U| + 1.01*(2*|V + U| + |V| + |U|))/2^48 = δ/2^48*|V| + ε/2^48*|U| +
    1.01*(2*|V + U| + |V| + |U|)/2^48 by ring]
  norm_num [-abs_nonneg] at *; linarith

/-- A sum of two numbers with the same sign. -/
theorem Rel.grow (hr : Rel r V δ) (hs : Rel s U ε) (d1 : δ ≤ 2^24) (e1 : ε ≤ 2^24) (same : 0 ≤ V*U)
    (hi : |V| + |U| ≤ 2^89) (h1 : δ + 3.03 ≤ τ) (h2 : ε + 3.03 ≤ τ) : Rel (asif_df_add r s) (V + U) τ := by
  have a : |V + U| = |V| + |U| := by
    rcases le_total 0 V with v | v <;> rcases le_total 0 U with u | u
    · rw [abs_of_nonneg v, abs_of_nonneg u, abs_of_nonneg (by linarith)]
    · rcases mul_nonneg_iff.mp same with h | h
      · rw [show U = 0 by linarith]; simp
      · rw [show V = 0 by linarith]; simp
    · rcases mul_nonneg_iff.mp same with h | h
      · rw [show V = 0 by linarith]; simp
      · rw [show U = 0 by linarith]; simp
    · rw [abs_of_nonpos v, abs_of_nonpos u, abs_of_nonpos (by linarith)]; ring
  have V0 := abs_nonneg V
  have U0 := abs_nonneg U
  refine hr.add hs d1 e1 (by rw [a]; linarith) hi ?_
  rw [a]
  have b1 : (δ + 3.03)*|V| ≤ τ*|V| := by gcongr
  have b2 : (ε + 3.03)*|U| ≤ τ*|U| := by gcongr
  linarith

/-- The sum of a pair and a word. -/
theorem Rel.addf (hr : Rel r V δ) (fq : finite q) (d1 : δ ≤ 2^24) (keep : |V| ≤ 2^9*|V + real q|)
    (hi : |V| + |real q| ≤ 2^89) (hτ : δ*|V| + 1.01*(|V + real q| + |V|) ≤ τ*|V + real q|) :
    Rel (asif_df_add_f r q) (V + real q) τ := by
  obtain ⟨-, r2⟩ := hr.hi d1
  have rl := hr.lo d1
  have V0 := abs_nonneg V
  have E := hr.err
  have E' : |dv r - V| ≤ 1/2^24*|V| := E.trans (by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity); rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num at d1 ⊢; linarith)
  have c := abs_add_le (dv r - V) (-real r.lo)
  rw [abs_neg, show dv r - V + -real r.lo = real r.hi + real q - (V + real q) by unfold dv; ring] at c
  have S : |real r.hi + real q - (V + real q)| ≤ 1/2^13*|V + real q| := by
    norm_num [-abs_nonneg] at *; linarith
  have S1 := abs_near S
  have S2 := abs_near (x := V + real q) (y := real r.hi + real q) (le_of_eq_of_le (abs_sub_comm _ _) S)
  have os := hr.ok.small
  have h0 := abs_nonneg (real r.hi)
  have q0 := abs_nonneg (real q)
  obtain ⟨o, t, -, -, t3, e⟩ := addf_real hr.ok.hi hr.ok.lo (by norm_num [-abs_nonneg] at *; linarith) fq
    (by norm_num [-abs_nonneg] at *; linarith) (by norm_num [-abs_nonneg] at *; linarith)
  refine ⟨o, ?_⟩
  have a2 := abs_add_le (dv (asif_df_add_f r q) - (dv r + real q)) (dv r - V)
  rw [show dv (asif_df_add_f r q) - (dv r + real q) + (dv r - V) = dv (asif_df_add_f r q) - (V + real q) by ring] at a2
  have : (δ*|V| + 1.01*(|V + real q| + |V|))/2^48 ≤ τ*|V + real q|/2^48 := by gcongr
  rw [show τ/2^48*|V + real q| = τ*|V + real q|/2^48 by ring]
  refine le_trans ?_ this
  rw [show (δ*|V| + 1.01*(|V + real q| + |V|))/2^48 = δ/2^48*|V| + 1.01*(|V + real q| + |V|)/2^48 by ring]
  norm_num [-abs_nonneg] at *; linarith

/-- The quotient of two pairs. -/
theorem Rel.div (hr : Rel r V δ) (hd : Rel d D ε) (d1 : δ ≤ 2^24) (e0 : 0 ≤ ε) (e1 : ε ≤ 2^12) (D0 : 0.6 ≤ D)
    (D1 : D ≤ 3*2^54) (lo : 1/2^29 ≤ |V|) (hi : |V| ≤ 3*2^29) (hτ : δ + ε + 7.1 ≤ τ) :
    Rel (asif_df_div r d) (V/D) τ ∧ ∃ x, Alg.Pair x (asif_df_div r d) := by
  obtain ⟨r1, r2⟩ := hr.hi d1
  have e2 : ε ≤ 2^24 := e1.trans (by norm_num)
  obtain ⟨s1, s2⟩ := hd.hi e2
  have Dp : 0 < D := by linarith
  have ed := hd.err
  rw [abs_of_pos Dp] at s1 s2 ed
  have ed' : |dv d - D| ≤ 1/2^36*D := ed.trans (by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity); rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num at e1 ⊢; linarith)
  have hl := hd.lo e2
  rw [abs_of_pos Dp] at hl
  have pos : 0 < real d.hi := by
    have a := (abs_le.mp ed').1
    have b := (abs_le.mp hl).2
    unfold dv at a
    norm_num at a b; linarith
  rw [abs_of_pos pos] at s1 s2
  obtain ⟨o, own, e⟩ := div_norm hr.ok hd.ok (by norm_num at s1 ⊢; linarith) (by norm_num at s2 D1 ⊢; linarith)
    (by norm_num [-abs_nonneg] at *; linarith) (by norm_num [-abs_nonneg] at *; linarith)
  refine ⟨⟨o, ?_⟩, own⟩
  generalize asif_df_div r d = Z at *
  have E := hr.err
  have V0 := abs_nonneg V
  have a := abs_add_le (dv d*dv Z - dv r) (dv r - V)
  rw [sub_add_sub_cancel] at a
  have G : |dv d*dv Z - V| ≤ (δ + 7.05)/2^48*|V| := by
    rw [show (δ + 7.05)/2^48*|V| = δ/2^48*|V| + 7.05/2^48*|V| by ring]
    norm_num [-abs_nonneg] at *; linarith
  -- The size of the quotient.
  have dl := (abs_le.mp ed').1
  have δ0 : (δ + 7.05)/2^48 ≤ 1/2^23 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num at d1 ⊢; linarith
  have G' : |dv d*dv Z| ≤ (1 + 1/2^23)*|V| := by
    have := abs_near G
    have : (δ + 7.05)/2^48*|V| ≤ 1/2^23*|V| := by gcongr
    linarith
  have dp : (1 - 1/2^36)*D ≤ dv d := by linarith
  have dq : 0 < dv d := lt_of_lt_of_le (mul_pos (by norm_num) Dp) dp
  have Zb : |D*dv Z| ≤ (1 + 1/2^22)*|V| := by
    rw [abs_mul, abs_of_pos dq] at G'
    rw [abs_mul, abs_of_pos Dp]
    have a : (1 - 1/2^36)*D*|dv Z| ≤ dv d*|dv Z| := by gcongr
    have a : (1 - 1/2^36)*(D*|dv Z|) ≤ (1 + 1/2^23)*|V| := by linarith
    generalize D*|dv Z| = K at *
    norm_num [-abs_nonneg] at *; linarith
  have key : |D*dv Z - V| ≤ (δ + ε + 7.1)/2^48*|V| := by
    have b := abs_add_le (dv d*dv Z - V) ((D - dv d)*dv Z)
    rw [show dv d*dv Z - V + (D - dv d)*dv Z = D*dv Z - V by ring] at b
    have c : |(D - dv d)*dv Z| ≤ ε/2^48*((1 + 1/2^22)*|V|) := by
      rw [abs_mul, abs_sub_comm]
      calc |dv d - D| * |dv Z| ≤ ε/2^48*D*|dv Z| := by gcongr
        _ = ε/2^48*|D*dv Z| := by rw [abs_mul, abs_of_pos Dp]; ring
        _ ≤ _ := by gcongr
    have f : ε/2^48*((1 + 1/2^22)*|V|) ≤ ε/2^48*|V| + 0.04/2^48*|V| := by
      have : ε*(1/2^22) ≤ 0.04 := by norm_num at e1 ⊢; linarith
      calc _ = ε/2^48*|V| + ε*(1/2^22)/2^48*|V| := by ring
        _ ≤ _ := by gcongr
    rw [show (δ + ε + 7.1)/2^48*|V| = (δ + 7.05)/2^48*|V| + ε/2^48*|V| + 0.05/2^48*|V| by ring]
    norm_num [-abs_nonneg] at *; linarith
  rw [show dv Z - V/D = (D*dv Z - V)/D by field_simp, abs_div, abs_div, abs_of_pos Dp, ← mul_div_assoc]
  gcongr
  exact key.trans (by gcongr)

theorem Rel.neg (h : Rel r V δ) : Rel ⟨fneg r.hi, fneg r.lo⟩ (-V) δ := by
  refine ⟨ok_neg h.ok, ?_⟩
  have : dv (⟨fneg r.hi, fneg r.lo⟩ : DF) = -dv r := by unfold dv; dsimp only; rw [real_neg, real_neg]; ring
  rw [this, abs_neg, show -dv r - -V = -(dv r - V) by ring, abs_neg]
  exact h.err

/-- A word as a pair. -/
theorem rel_word {x : W} (fx : finite x) : Rel ⟨x, 0#32⟩ (real x) 0 := by
  have z : real (0#32) = 0 := by unfold real; rw [zero_word.2]; simp
  refine ⟨⟨fx, zero_word.1, by dsimp only; rw [z]; simp⟩, ?_⟩
  unfold dv; dsimp only; rw [z]; simp

/-- **The product of any two pairs**, from bounds of their words. -/
theorem mul_crude {A B M : ℝ} (r1 : finite r.hi) (r2 : finite r.lo) (s1 : finite s.hi) (s2 : finite s.lo)
    (rh : |real r.hi| ≤ A) (rl : |real r.lo| ≤ 1/2^16*A) (sh : |real s.hi| ≤ B) (sl : |real s.lo| ≤ 1/2^16*B)
    (hM : A*B ≤ M) (M1 : M ≤ 2^90) :
    finite (asif_df_mul r s).hi ∧ finite (asif_df_mul r s).lo ∧
    |real (asif_df_mul r s).hi| ≤ (1 + 1/2^12)*M + 1/2^145 ∧ |real (asif_df_mul r s).lo| ≤ 1/2^13*M + 1/2^144 ∧
    |dv (asif_df_mul r s) - dv r*dv s| ≤ 1/2^30*M + 1/2^144 := by
  have A0 := (abs_nonneg _).trans rh
  have B0 := (abs_nonneg _).trans sh
  have m0 : |real r.hi*real s.hi| ≤ M := by
    rw [abs_mul]; exact (mul_le_mul rh sh (abs_nonneg _) A0).trans hM
  have m1 : |real r.lo*real s.hi| ≤ 1/2^16*M := by
    rw [abs_mul]
    calc _ ≤ 1/2^16*A*B := mul_le_mul rl sh (abs_nonneg _) (by positivity)
      _ = 1/2^16*(A*B) := by ring
      _ ≤ _ := by gcongr
  have m2 : |real r.hi*real s.lo| ≤ 1/2^16*M := by
    rw [abs_mul]
    calc _ ≤ A*(1/2^16*B) := mul_le_mul rh sl (abs_nonneg _) A0
      _ = 1/2^16*(A*B) := by ring
      _ ≤ _ := by gcongr
  have m3 : |real r.lo*real s.lo| ≤ 1/2^32*M := by
    rw [abs_mul]
    calc _ ≤ 1/2^16*A*(1/2^16*B) := mul_le_mul rl sl (abs_nonneg _) (by positivity)
      _ = 1/2^32*(A*B) := by ring
      _ ≤ _ := by gcongr
  obtain ⟨p1, p2, p3, p4, p5⟩ := prod_real r1 s1 (m0.trans (M1.trans (by norm_num)))
  unfold asif_df_mul
  dsimp only
  generalize asif_df_2prod r.hi s.hi = P at *
  have dP : dv P = real P.hi + real P.lo := rfl
  have dr : dv r * dv s = real r.hi*real s.hi + real r.lo*real s.hi + real r.hi*real s.lo +
      real r.lo*real s.lo := by unfold dv; ring
  rw [dr]
  have M0 : 0 ≤ M := (abs_nonneg _).trans m0
  clear dr rh rl sh sl hM A0 B0
  generalize real r.hi*real s.hi = N at *
  generalize hA : real r.lo*real s.hi = A at *
  generalize hB : real r.hi*real s.lo = B at *
  generalize real r.lo*real s.lo = C at *
  have t1 := abs_add_le A (real P.lo)
  obtain ⟨f1, e1⟩ := fma_real r2 s1 p2 (by rw [hA]; crunch)
  rw [hA] at e1
  have n1 := abs_near e1
  generalize fmaf r.lo s.hi P.lo = L1 at *
  have t2 := abs_add_le B (real L1)
  obtain ⟨f2, e2⟩ := fma_real r1 s2 f1 (by rw [hB]; crunch)
  rw [hB] at e2
  have n2 := abs_near e2
  generalize fmaf r.hi s.lo L1 = L2 at *
  have n3 := abs_near p4
  have t3 := abs_add_le (real P.hi) (real L2)
  obtain ⟨g1, g2, g3, g4, g5⟩ := fast_crude p1 f2 (by crunch)
  refine ⟨g1, g2, by crunch, by crunch, ?_⟩
  have a0 := abs_add_le (dv (asif_df_fast2sum P.hi L2) - (real P.hi + real L2)) (dv P - N)
  have a1 := abs_add_le (dv (asif_df_fast2sum P.hi L2) - (real P.hi + real L2) + (dv P - N)) (real L1 - (A + real P.lo))
  have a2 := abs_add_le (dv (asif_df_fast2sum P.hi L2) - (real P.hi + real L2) + (dv P - N) + (real L1 - (A + real P.lo)))
    (real L2 - (B + real L1))
  have a3 := abs_add_le (dv (asif_df_fast2sum P.hi L2) - (real P.hi + real L2) + (dv P - N) +
    (real L1 - (A + real P.lo)) + (real L2 - (B + real L1))) (-C)
  rw [show dv (asif_df_fast2sum P.hi L2) - (real P.hi + real L2) + (dv P - N) + (real L1 - (A + real P.lo)) +
    (real L2 - (B + real L1)) + -C = dv (asif_df_fast2sum P.hi L2) - (N + A + B + C) by rw [dP]; ring] at a3
  rw [abs_neg] at a3
  clear hA hB dP
  crunch

end Relative

/-! ### `asif_mc_log2_df` for `1.1 ≤ y ≤ 2` -/

section BinaryLog
open Real32 AsIf.EFT AsIf.LogTools AsIf.Alg AsIfReal.Softsign AsIfReal.Rsqrt1p
open AsIf.Model (Within)
open AsIf.Softplus (reduced rest log2_low log2_two first_entry near_center Last rest_low rest_two)

theorem within_real {a b : ℚ} (h : Within a b) : |(a:ℝ)| ≤ b := by
  rw [abs_le]
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

theorem unit_real : ((AsIf.Model.unit : ℚ) : ℝ) = 2^160 := by
  rw [show AsIf.Model.unit = 2^160 from rfl]; push_cast; rfl

theorem one_neg : finite (fneg 0x3f800000#32) ∧ real (fneg 0x3f800000#32) = -1 :=
  ⟨finite_neg one_word.1, by rw [real_neg, one_word.2]⟩

/-- The last step of a sum, when the second word is small and the result is not. -/
theorem fast_ok {S c : W} (fS : finite S) (fc : finite c) (hc : |real c| ≤ 1/2^10) (hS : |real S| ≤ 2^10)
    (big : 1/2^8 ≤ |dv (asif_df_fast2sum S c)|) : Ok (asif_df_fast2sum S c) := by
  have a := abs_add_le (real S) (real c)
  rcases le_total |real c| |real S| with order | order
  · exact (fast_real fS fc (by norm_num [-abs_nonneg] at *; linarith) order).1
  · exfalso
    have g := abs_near (fast_crude fS fc (by norm_num [-abs_nonneg] at *; linarith)).2.2.1
    norm_num [-abs_nonneg] at *; linarith

/-- **The reduced argument** is `m*c - 1`, up to `10.4/2^49`. -/
theorem reduced_real {s l c : W} {M C : ℝ} (o : Ok ⟨s, l⟩) (hs : real s = M) (fc : finite c) (hc : real c = C)
    (M1 : 1 ≤ M) (M2 : M ≤ 2) (C1 : 1/2 ≤ C) (_C2 : C ≤ 1) (near : |M*C - 1| ≤ 77/2^13 - 1/2^19) :
    finite (reduced ⟨s, l⟩ c).hi ∧ finite (reduced ⟨s, l⟩ c).lo ∧ |real (reduced ⟨s, l⟩ c).hi| ≤ 77/2^13 ∧
      |real (reduced ⟨s, l⟩ c).lo| ≤ 1/2^30 ∧ |dv (reduced ⟨s, l⟩ c) - ((M + real l)*C - 1)| ≤ 104/10/2^49 := by
  have sm := o.small
  dsimp only at sm
  have MC := abs_le.mp near
  have P0 : 0 < M*C := by positivity
  have small : |real l| ≤ 1/2^23 := by
    rw [hs, abs_of_nonneg (by linarith : 0 ≤ M)] at sm; norm_num at *; linarith
  obtain ⟨⟨x, pr⟩, e1, e2⟩ := mulf_real o fc (by rw [hs, hc, abs_of_pos P0]; norm_num at *; linarith)
    (by rw [hs, hc, abs_of_pos P0]; norm_num at *; linarith)
  have or := (ok_of_pair pr).1
  unfold reduced
  generalize asif_df_mul_f ⟨s, l⟩ c = r at *
  rw [show dv ⟨s, l⟩ = M + real l by unfold dv; dsimp only; rw [hs], hc] at e2
  dsimp only at e1 e2
  rw [hs, hc, abs_of_pos P0] at e1
  rw [hs, abs_of_pos P0] at e2
  obtain ⟨fo, eo⟩ := one_neg
  have e1' := abs_le.mp e1
  have rh : |real r.hi| ≤ 1011/1000 := by rw [abs_le]; norm_num at *; constructor <;> linarith
  have rl := or.small.trans (mul_le_mul_of_nonneg_left rh (by positivity))
  obtain ⟨o1, d1⟩ := two_real or.hi fo (by rw [eo, abs_neg, abs_one]; norm_num [-abs_nonneg] at *; linarith)
  have sz1 := ok_parts o1
  rw [d1, eo] at sz1
  have near1 : |real r.hi + -1| ≤ 77/2^13 - 1/2^20 := by
    rw [abs_le]; norm_num at *; constructor <;> linarith
  unfold asif_df_add_f
  dsimp only
  generalize asif_df_2sum r.hi (fneg 0x3f800000#32) = t at *
  have t1 := sz1.2.2.trans (mul_le_mul_of_nonneg_left near1 (by positivity))
  have t0 := sz1.1
  obtain ⟨f2, d2⟩ := add_real o1.lo or.lo (by
    have := abs_add_le (real t.lo) (real r.lo); norm_num [-abs_nonneg] at *; linarith)
  generalize fadd t.lo r.lo = w at *
  have wz : |real w| ≤ 103/100/2^24 := by
    have a := abs_near d2
    have b := abs_add_le (real t.lo) (real r.lo)
    norm_num [-abs_nonneg] at *; linarith
  have total : dv r + -1 = real t.hi + (real t.lo + real r.lo) := by
    have : dv t = real t.hi + real t.lo := rfl
    have : dv r = real r.hi + real r.lo := rfl
    linarith
  have fin {R : DF} (h : |dv R - (real t.hi + real w)| ≤ 1/2^23*|real w| + 1/2^45*|real w|) :
      |dv R - ((M + real l)*C - 1)| ≤ 104/10/2^49 := by
    have a := abs_add_le (dv R - (real t.hi + real w)) (real w - (real t.lo + real r.lo))
    have b := abs_add_le (dv R - (real t.hi + real w) + (real w - (real t.lo + real r.lo))) (dv r - (M + real l)*C)
    rw [show dv R - (real t.hi + real w) + (real w - (real t.lo + real r.lo)) + (dv r - (M + real l)*C) =
      dv R - ((M + real l)*C - 1) by linarith] at b
    have : M*C ≤ 1011/1000 := by norm_num at *; linarith
    norm_num [-abs_nonneg] at *; linarith
  have hiB : |real t.hi| ≤ 77/2^13 - 1/2^21 := by
    norm_num [-abs_nonneg] at *; linarith
  rcases le_total |real w| |real t.hi| with order | order
  · obtain ⟨o3, d3⟩ := fast_real o1.hi f2 (by
      have := abs_add_le (real t.hi) (real w); norm_num [-abs_nonneg] at *; linarith) order
    have p := ok_parts o3
    have sm3 := o3.small
    have sum := abs_add_le (real t.hi) (real w)
    refine ⟨o3.hi, o3.lo, ?_, ?_, fin ?_⟩
    · rw [d3] at p; norm_num [-abs_nonneg] at *; linarith
    · rw [d3] at p; norm_num [-abs_nonneg] at *; linarith
    · rw [d3, _root_.sub_self, abs_zero]; positivity
  · obtain ⟨g1, g2, g3, g4, g5⟩ := fast_crude o1.hi f2 (by norm_num [-abs_nonneg] at *; linarith)
    have sum := abs_add_le (real t.hi) (real w)
    refine ⟨g1, g2, ?_, ?_, fin (g3.trans ?_)⟩
    · norm_num [-abs_nonneg] at *; linarith
    · norm_num [-abs_nonneg] at *; linarith
    · gcongr

/-- A real pair in the units of the analysis. -/
theorem inside_small {z : DF} (f1 : finite z.hi) (f2 : finite z.lo) (h1 : |real z.hi| ≤ 77/2^13)
    (h2 : |real z.lo| ≤ 1/2^30) : LogTools.Inside [z.hi, z.lo] Log2.small := by
  have go {w : W} {r : ℕ} (h : |real w| ≤ r/2^160) : Within (Real32.rv w*AsIf.Model.unit - ((0:ℤ) : ℚ)) (r : ℚ) := by
    rw [Softsign.real_rv, le_div_iff₀ (by positivity)] at h
    have h' : |Real32.rv w| * 2^160 ≤ (r:ℚ) := by exact_mod_cast h
    rw [Int.cast_zero, _root_.sub_zero, show AsIf.Model.unit = 2^160 from rfl]
    rw [← abs_of_pos (show (0:ℚ) < 2^160 by positivity), ← abs_mul] at h'
    exact abs_le.mp h'
  refine ⟨⟨f1, go (h1.trans ?_)⟩, ⟨f2, go (h2.trans ?_)⟩, trivial⟩ <;> push_cast <;> norm_num

theorem series_real (z : ℚ) : ((LogTools.series Log2.coeffs z : ℚ) : ℝ) = Log.poly Log2.coeffs z := by
  simp only [Log2.coeffs, LogTools.series, Log.poly]; push_cast; rfl

/-- The result after the reduction, in real numbers. -/
theorem last_real {r z : DF} {T : ℚ} {gap : ℕ}
    (L : Last r (LogTools.series Log2.coeffs (Real32.rv z.hi + Real32.rv z.lo) + T) gap) (size : |dv z| ≤ 77/2^13) :
    (1/2^8 ≤ |dv r| → Ok r) ∧ |dv r - (log (1 + dv z)*(1/log 2) + T)| ≤ gap/2^160 + 1/2^80 := by
  obtain ⟨⟨S, c, eq, fS, fc, cz, Sz⟩, -, -, near⟩ := L
  have U : (0:ℝ) < 2^160 := by positivity
  constructor
  · intro big
    rw [eq] at big ⊢
    refine fast_ok fS fc ?_ ?_ big
    · have := within_real cz
      rw [Rat.cast_mul, unit_real, ← Softsign.real_rv, abs_mul, abs_of_pos U] at this
      push_cast at this
      norm_num [-abs_nonneg] at *; linarith
    · have := within_real Sz
      rw [Rat.cast_mul, unit_real, ← Softsign.real_rv, abs_mul, abs_of_pos U] at this
      push_cast at this
      norm_num [-abs_nonneg] at *; linarith
  · have near := within_real near
    rw [Rat.cast_mul, unit_real, abs_mul, abs_of_pos U, Rat.cast_sub, Rat.cast_add, ← Softsign.real_rv,
      ← Softsign.real_rv, Rat.cast_add, series_real, Rat.cast_add, ← Softsign.real_rv, ← Softsign.real_rv,
      Rat.cast_natCast, ← le_div_iff₀ U] at near
    change |dv r - (Log.poly Log2.coeffs (dv z) + T)| ≤ gap/2^160 at near
    have p := Log2.poly2_near size
    have a := abs_sub (dv r - (Log.poly Log2.coeffs (dv z) + T)) (log (1 + dv z)*(1/log 2) - Log.poly Log2.coeffs (dv z))
    rw [show dv r - (Log.poly Log2.coeffs (dv z) + T) - (log (1 + dv z)*(1/log 2) - Log.poly Log2.coeffs (dv z)) =
      dv r - (log (1 + dv z)*(1/log 2) + T) by ring] at a
    refine a.trans (add_le_add near (p.trans (by norm_num)))

theorem inverse_bounds : 0 < 1/log 2 ∧ 1/log 2 ≤ 1.4431 := by
  have l := ln2_bounds
  have : 0 < log 2 := by linarith
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ this]; norm_num at *; linarith

/-- The error of the reduction in the logarithm. -/
theorem log_shift {a X : ℝ} (h : |a - (X - 1)| ≤ 104/10/2^49 + 1/2^60) (X1 : 0.9905 ≤ X) :
    |log (1 + a)*(1/log 2) - log X*(1/log 2)| ≤ 77/10/2^48 := by
  obtain ⟨p, q⟩ := inverse_bounds
  have h' := abs_le.mp h
  have c := Log.log_close (B := 0.99) (by norm_num) (show 0.99 ≤ 1 + a by norm_num at *; linarith)
    (show 0.99 ≤ X by linarith) (show |1 + a - X| ≤ 104/10/2^49 + 1/2^60 by rwa [show 1 + a - X = a - (X - 1) by ring])
  rw [← sub_mul, abs_mul, abs_of_pos p]
  calc _ ≤ ((104:ℝ)/10/2^49 + 1/2^60)/0.99*1.4431 := by gcongr
    _ ≤ _ := by norm_num

/-- Multiplication by 1 changes nothing. -/
theorem times_one {a : W} (fa : finite a) : finite (fmul a 0x3f800000#32) ∧ real (fmul a 0x3f800000#32) = real a := by
  obtain ⟨f, v⟩ := mul_exact (y := val a) fa one_word.1 (by rw [show val 0x3f800000#32 = 2^149 by decide +kernel]) (fits fa)
  exact ⟨f, by unfold real; rw [show val (fmul a 0x3f800000#32) = val a from v]⟩

/-- The fields of a word in `[1, 2)`. -/
theorem fields_of {h : W} (_fh : finite h) (lo : 1 ≤ real h) (hi : real h < 2) :
    ∃ m : ℕ, m < 2^23 ∧ h.toNat = 127*2^23 + m ∧ real h = 1 + (m:ℝ)/2^23 := by
  have P : (0:ℝ) < 2^149 := by positivity
  have c := (val_code h).1
  have lo' : (2^149 : ℤ) ≤ val h := by
    unfold real at lo; rw [le_div_iff₀ P, one_mul] at lo; exact_mod_cast lo
  have hi' : val h < (2^150 : ℤ) := by
    unfold real at hi; rw [div_lt_iff₀ P] at hi
    have : (val h : ℝ) < ((2^150 : ℤ) : ℝ) := hi.trans_le (by push_cast; norm_num)
    exact_mod_cast this
  have a : 127*2^23 ≤ h.toNat % 2^31 := by
    apply value_le.mp
    rw [← c, show value F.n (127*2^23) = 2^149 by decide +kernel]; omega
  have b : h.toNat % 2^31 < 128*2^23 := by
    by_contra n
    have := value_le.mpr (not_lt.mp n)
    rw [← c, show value F.n (128*2^23) = 2^150 by decide +kernel] at this; omega
  have s : h.toNat < 2^31 := by
    by_contra n
    have := h.isLt
    have := (real_sign h).1 (by linarith)
    omega
  refine ⟨h.toNat - 127*2^23, by omega, by omega, ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, m = h.toNat - 127*2^23 := ⟨_, rfl⟩
  rw [value_fields (by omega), show h.toNat % 2^31 / 2^23 - 1 = 126 by omega,
    show h.toNat % 2^31 % 2^23 = m by omega] at c
  have v : val h = ((2^23 + m)*2^126 : ℕ) := by omega
  rw [← hm]
  unfold real
  rw [v, div_eq_iff P.ne']
  push_cast
  rw [show (2:ℝ)^149 = 2^23*2^126 by norm_num]
  field_simp
  ring

/-- **`asif_mc_log2_df`** of a pair `y` near `[1.1, 2]`. The error is larger if the high word is 2. -/
theorem log2_real {y : DF} (o : Ok y) (lo : 1.1 ≤ real y.hi) (hi : real y.hi ≤ 2) :
    Ok (asif_mc_log2_df y) ∧ |dv (asif_mc_log2_df y) - log (dv y)*(1/log 2)| ≤ 41/2^48 ∧
      (real y.hi < 2 → |dv (asif_mc_log2_df y) - log (dv y)*(1/log 2)| ≤ 25/2^48) := by
  obtain ⟨q0, q1⟩ := inverse_bounds
  have sm := o.small
  rw [abs_of_pos (by linarith : 0 < real y.hi)] at sm
  have ylo : |real y.lo| ≤ 1/2^23 := by norm_num at *; linarith
  have ylo' := abs_le.mp ylo
  have dy : dv y = real y.hi + real y.lo := rfl
  -- The result is not small.
  have big : 0.12 ≤ log (dv y)*(1/log 2) := by
    have a : 0.09 ≤ log (dv y) := by
      have b := one_sub_inv_le_log_of_pos (show 0 < dv y by rw [dy]; norm_num at *; linarith)
      have c : (dv y)⁻¹ ≤ (1.0999)⁻¹ := by
        gcongr; rw [dy]; norm_num at *; linarith
      norm_num at b c ⊢; linarith
    have b : 1.44 ≤ 1/log 2 := by
      have l := ln2_bounds
      rw [le_div_iff₀ (by linarith)]; norm_num at *; linarith
    calc (0.12:ℝ) ≤ 0.09*1.44 := by norm_num
      _ ≤ _ := by gcongr
  have finish {r : DF} (imp : 1/2^8 ≤ |dv r| → Ok r) (h : |dv r - log (dv y)*(1/log 2)| ≤ 41/2^48) : Ok r := by
    refine imp (le_trans ?_ (le_abs_self _))
    have := (abs_le.mp h).1
    norm_num at *; linarith
  rcases lt_or_eq_of_le hi with lt | two
  · obtain ⟨m, m23, code, hm⟩ := fields_of o.hi (by linarith) lt
    obtain ⟨fs, vs⟩ := Log2.significand_val m23
    have rs : real (Log2.significand m) = real y.hi := by
      rw [hm]; refine Asin.of_val vs ?_
      push_cast; rw [show (2:ℝ)^149 = 2^23*2^126 by norm_num]; field_simp; ring
    obtain ⟨fl, el⟩ := times_one o.lo
    have j65 : (m+2^16)/2^17 < 65 := by omega
    obtain ⟨fc, -, -, vc, -, -, -, -, -, -, -⟩ := Log2.cell j65
    obtain ⟨I1, I2⟩ := Log.reciprocal_range _ j65
    have tab := Log2.table2_near j65
    have nc := near_center m23
    rw [log2_low code m23]
    generalize (m+2^16)/2^17 = j at *
    have rc : real (ASIF_LOG2_INVC.getD j 0) = ((Log2.reciprocals.getD j 0 : ℕ) : ℝ)/256 := by
      refine Asin.of_val vc ?_
      push_cast; norm_num; ring
    generalize ASIF_LOG2_INVC.getD j 0 = c at *
    generalize Log2.reciprocals.getD j 0 = I at *
    have I1 : (128:ℝ) ≤ I := by exact_mod_cast I1
    have I2 : (I:ℝ) ≤ 256 := by exact_mod_cast I2
    have near : |real y.hi*((I:ℝ)/256) - 1| ≤ 77/2^13 - 1/2^19 := by
      have h : |((((2^23+m)*I : ℕ) : ℤ) - 2^31 : ℤ)| ≤ 77*2^18 - 2^12 := by
        rw [Int.abs_eq_natAbs]; exact (Int.ofNat_le.mpr nc).trans (by norm_num)
      have h : |((((((2^23+m)*I : ℕ) : ℤ) - 2^31 : ℤ)) : ℝ)| ≤ 77*2^18 - 2^12 := by exact_mod_cast h
      rw [show real y.hi*((I:ℝ)/256) - 1 = ((((((2^23+m)*I : ℕ) : ℤ) - 2^31 : ℤ)) : ℝ)/2^31 by
        rw [hm]; push_cast; field_simp; ring, abs_div, abs_of_pos (show (0:ℝ) < 2^31 by positivity),
        div_le_iff₀ (by positivity)]
      exact h.trans (by norm_num)
    have ol : Ok ⟨Log2.significand m, fmul y.lo 0x3f800000#32⟩ := ⟨fs, fl, by dsimp only; rw [el, rs]; exact o.small⟩
    obtain ⟨z1, z2, z3, z4, z5⟩ := reduced_real ol rs fc rc (by linarith) hi (by linarith) (by linarith) near
    generalize reduced ⟨Log2.significand m, fmul y.lo 0x3f800000#32⟩ c = z at *
    rw [el, ← dy] at z5
    have C0 : (0:ℝ) < I/256 := by linarith
    have n1 := abs_le.mp near
    have lb : |real y.lo*((I:ℝ)/256)| ≤ 1/2^23 := by
      rw [abs_mul, abs_of_pos C0]
      exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith)).trans ylo
    have lb := abs_le.mp lb
    have X1 : 0.9905 ≤ dv y*((I:ℝ)/256) := by
      rw [dy, add_mul]; norm_num at n1 lb ⊢; linarith [n1.1, lb.1]
    have size : |dv z| ≤ 77/2^13 := by
      have a := abs_le.mp z5
      rw [dy, add_mul] at a
      rw [abs_le]; constructor <;> norm_num at a n1 lb ⊢ <;> linarith [a.1, a.2, n1.1, n1.2, lb.1, lb.2]
    obtain ⟨imp, near'⟩ := last_real (rest_low (inside_small z1 z2 z3 z4) j65) size
    have sh := log_shift (z5.trans (by norm_num)) (by norm_num at X1 ⊢; linarith)
    have val : log (dv y)*(1/log 2) = log (dv y*((I:ℝ)/256))*(1/log 2) + -log ((I:ℝ)/256)*(1/log 2) := by
      rw [Real.log_mul (by rw [dy]; norm_num at *; linarith) C0.ne']; ring
    have key : |dv (rest z j 0#32) - log (dv y)*(1/log 2)| ≤ 25/2^48 := by
      rw [val]
      rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat] at near'
      have g : (((2^116 + 3*2^109 + 2^110 : ℕ) : ℝ))/2^160 + 1/2^80 ≤ 167/10/2^48 := by push_cast; norm_num
      have a := abs_le.mp (near'.trans g)
      have b := abs_le.mp sh
      have c := abs_le.mp tab
      norm_num at a b c
      rw [abs_le]; norm_num; constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]
    exact ⟨finish imp (key.trans (by norm_num)), key.trans (by norm_num), fun _ => key⟩
  · have hw : y.hi = 0x40000000#32 := by
      have v : val y.hi = 2^150 := by
        have : (val y.hi : ℝ) = ((2^150 : ℤ) : ℝ) := by
          unfold real at two; rw [div_eq_iff (by positivity)] at two; rw [two]; push_cast; norm_num
        exact_mod_cast this
      refine word_eq o.hi (by unfold finite; decide) ?_ (by rw [v]; decide)
      rw [v]; decide +kernel
    have fh : finite 0x3f000000#32 := by unfold finite; decide
    have vh : val 0x3f000000#32 = 2^148 := by decide +kernel
    have rh : real 0x3f000000#32 = 1/2 := Asin.of_val vh (by push_cast; norm_num)
    obtain ⟨fl, sl, el⟩ : finite (fmul y.lo 0x3f000000#32) ∧ |real (fmul y.lo 0x3f000000#32)| ≤ 1/2^24 ∧
        |real (fmul y.lo 0x3f000000#32) - real y.lo/2| ≤ 1/2^60 := by
      by_cases c : 1/2^40 ≤ |real y.lo|
      · obtain ⟨f, e⟩ := AsIfReal.Sigmoid1.mul_two (k := -1) o.lo fh
          (vh.trans (by rw [show ((149:ℤ) + -1).toNat = 148 by decide])) c (ylo.trans (by norm_num)) (by decide) (by decide)
        rw [e, show real y.lo*(2:ℝ)^(-1:ℤ) = real y.lo/2 by rw [zpow_neg_one]; ring]
        refine ⟨f, ?_, by simp⟩
        rw [abs_div, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
        norm_num [-abs_nonneg] at *; linarith
      · have c := (not_le.mp c).le
        have t : |real y.lo*real 0x3f000000#32| ≤ 1/2^41 := by
          rw [rh, abs_mul, abs_of_pos (show (0:ℝ) < 1/2 by norm_num)]; norm_num [-abs_nonneg] at *; linarith
        obtain ⟨f, e⟩ := mul_real o.lo fh (t.trans (by norm_num))
        rw [rh] at e t
        have n := abs_near e
        rw [show real y.lo*(1/2) = real y.lo/2 by ring] at *
        refine ⟨f, ?_, ?_⟩ <;> norm_num [-abs_nonneg] at * <;> linarith
    have ol : Ok ⟨0x3f800000#32, fmul y.lo 0x3f000000#32⟩ :=
      ⟨one_word.1, fl, by dsimp only; rw [one_word.2, abs_one, mul_one]; exact sl⟩
    rw [log2_two hw, first_entry.1]
    obtain ⟨z1, z2, z3, z4, z5⟩ := reduced_real ol one_word.2 one_word.1 one_word.2 le_rfl (by norm_num) (by norm_num)
      le_rfl (by norm_num)
    generalize fmul y.lo 0x3f000000#32 = l at *
    generalize reduced ⟨0x3f800000#32, l⟩ 0x3f800000#32 = z at *
    rw [mul_one] at z5
    have hX : dv y = 2*(1 + real y.lo/2) := by rw [dy, two]; ring
    have el' := abs_le.mp el
    have z5' := abs_le.mp z5
    have sl' := abs_le.mp sl
    have size : |dv z| ≤ 77/2^13 := by
      rw [abs_le]; norm_num at *; constructor <;> linarith [z5'.1, z5'.2, sl'.1, sl'.2]
    obtain ⟨imp, near'⟩ := last_real (rest_two (inside_small z1 z2 z3 z4)) size
    have sh := log_shift (a := dv z) (X := 1 + real y.lo/2) (by
      rw [abs_le]; constructor <;> linarith [z5'.1, z5'.2, el'.1, el'.2]) (by norm_num at *; linarith)
    have val : log (dv y)*(1/log 2) = log (1 + real y.lo/2)*(1/log 2) + 1 := by
      have l2 : log 2 ≠ 0 := by have := ln2_bounds; linarith
      rw [hX, Real.log_mul (by norm_num) (by norm_num at *; linarith)]; field_simp; ring
    have key : |dv (rest z 0 0x3f800000#32) - log (dv y)*(1/log 2)| ≤ 41/2^48 := by
      rw [val]
      rw [Rat.cast_one] at near'
      have g : (((2^117 + 3*2^109 : ℕ) : ℝ))/2^160 + 1/2^80 ≤ 325/10/2^48 := by push_cast; norm_num
      have a := abs_le.mp (near'.trans g)
      have b := abs_le.mp sh
      norm_num at a b
      rw [abs_le]; norm_num; constructor <;> linarith [a.1, a.2, b.1, b.2]
    exact ⟨finish imp key, key, fun h => absurd two (ne_of_lt h)⟩

end BinaryLog

end AsIfReal.Softplus
