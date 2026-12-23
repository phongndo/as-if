import Mathlib.Analysis.Complex.ExponentialBounds
import AsIfReal.Softplus
import AsIf.MathCore.ExprelTable

/-! Correct rounding of `as_if_exprelf_cr`: `(e^x - 1)/x`, and 1 at 0. -/

namespace AsIfReal.Exprel
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real AsIfReal.Expm1 AsIfReal.Sigmoid1
open AsIf.EFT AsIf.Alg AsIfReal.Softsign AsIfReal.Rsqrt1p AsIfReal.Softplus
open AsIf.Sweep (forceNat_eq)
open AsIf.Sigmoid1 (Near Make Span pointIs pointOk of_pointRange coverOk_sound)
open AsIf.Softplus (scaled)
open AsIf.Exprel (exprelAt opposite tail fourth third second first near adjust below middle far outcome)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

/-! ### The function -/

/-- `(e^X - 1)/X`, continued by 1 at 0. -/
noncomputable def ratio (X : ℝ) : ℝ := if X = 0 then 1 else (exp X - 1)/X

theorem ratio_ne {X : ℝ} (h : X ≠ 0) : ratio X = (exp X - 1)/X := by unfold ratio; rw [ite_eq_right h]

theorem ratio_zero : ratio 0 = 1 := by unfold ratio; rw [ite_eq_left rfl]

theorem ratio_flip (X : ℝ) (h : X ≠ 0) : ratio X = (1 - exp X)/(-X) := by
  rw [ratio_ne h, ← neg_div_neg_eq, neg_sub]

theorem ratio_pos (X : ℝ) : 0 < ratio X := by
  rcases lt_trichotomy X 0 with h | h | h
  · rw [ratio_flip X h.ne]
    have : exp X < 1 := exp_lt_one_iff.mpr h
    exact div_pos (by linarith) (by linarith)
  · rw [h, ratio_zero]; norm_num
  · rw [ratio_ne h.ne']
    have := add_one_lt_exp h.ne'
    exact div_pos (by linarith) h

/-- The series, in the form of Horner's scheme. -/
theorem ratio_series {X : ℝ} (h : |X| ≤ 1) (k : ℕ) : |ratio X - hor X k 2| ≤ |X|^(k+1)*(2/((k+2).factorial : ℕ)) := by
  by_cases z : X = 0
  · have : hor X k 2 = 1 := by cases k <;> simp [hor, z]
    rw [this, z, ratio_zero, _root_.sub_self, abs_zero]; positivity
  have b := exp_bound (n := k+2) h (by omega)
  have q : hor X k 2 = ∑ m ∈ Finset.range (k+1), X^m*((1:ℕ).factorial:ℝ)/((1+m).factorial:ℝ) := hor_sum X k 1
  have s : ∑ m ∈ Finset.range (k+2), X^m/(m.factorial:ℝ) = X*hor X k 2 + 1 := by
    rw [Finset.sum_range_succ', q, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [Nat.factorial_one, add_comm 1 m, pow_succ, Nat.cast_one]; ring
    · simp
  rw [s] at b
  have F0 : (0:ℝ) < ((k+2).factorial : ℕ) := by exact_mod_cast Nat.factorial_pos _
  have two : (((k+2).succ : ℕ) : ℝ)/(((k+2).factorial : ℕ)*((k+2 : ℕ) : ℝ)) ≤ 2/((k+2).factorial : ℕ) := by
    rw [div_le_div_iff₀ (by positivity) F0]
    have : (((k+2).succ : ℕ) : ℝ) ≤ 2*((k+2 : ℕ) : ℝ) := by push_cast; linarith [show (0:ℝ) ≤ k by positivity]
    calc _ ≤ 2*((k+2 : ℕ) : ℝ)*((k+2).factorial : ℕ) := by gcongr
      _ = _ := by ring
  have X0 : 0 < |X| := abs_pos.mpr z
  have b : |exp X - (X*hor X k 2 + 1)| ≤ |X|^(k+2)*(2/((k+2).factorial : ℕ)) := by
    refine b.trans ?_
    gcongr
  rw [ratio_ne z, show (exp X - 1)/X - hor X k 2 = (exp X - (X*hor X k 2 + 1))/X by field_simp; ring, abs_div,
    div_le_iff₀ X0]
  refine b.trans (le_of_eq ?_)
  ring

/-! ### The maker -/

/-- The power of 2 that stands for `1/2^k`. -/
theorem unit_is {k : ℤ} (h : 0 ≤ k) (y : ℝ) : Is y ⟨[((2^(100-k.toNat) : ℕ) : ℤ)], 1⟩ (1/2^k) := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
  rw [Int.toNat_natCast, zpow_natCast]
  unfold Is
  simp only [line, mul_zero, add_zero]
  have M : (0:ℝ) < 2^m := by positivity
  by_cases c : m ≤ 100
  · have : (2:ℝ)^100 = 2^(100-m)*2^m := by rw [← pow_add, Nat.sub_add_cancel c]
    push_cast
    rw [this, show 1/(2:ℝ)^m*(2^(100-m)*2^m) - 2^(100-m) = 0 by field_simp; ring]
    simp
  · have a : (2:ℝ)^100 ≤ 2^m := pow_le_pow_right₀ (by norm_num) (by omega)
    have b : 0 < 1/(2:ℝ)^m*2^100 := by positivity
    have c : 1/(2:ℝ)^m*2^100 ≤ 1 := by rw [one_div_mul_eq_div, div_le_one M]; exact a
    rw [show 100 - m = 0 by omega]
    push_cast
    rw [abs_le]; constructor <;> linarith

theorem opposite_is (z : ℤ) (y : ℝ) : Is y (opposite z) (-(z/2^80 + y)) := negative_argument z y

/-- **The maker describes the function.** -/
theorem exprel_makes (n d : ℕ) : Makes (exprelAt n d) (fun _ => True) ratio := by
  intro R z f hR h y hy _
  have y1 : |y| ≤ 1 := (small_of hy hR).trans (by norm_num)
  have a := argument_is z y
  unfold exprelAt at h
  cases c : Nat.blt z.natAbs (2^75)
  · rw [c, cond_f] at h
    cases c : decide (z < 0)
    · rw [c, cond_f] at h
      obtain ⟨U, k, hU, h⟩ := exp_is hy hR a h
      rw [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨k0, h⟩ := h
      obtain ⟨N, hN, h⟩ := sub_is hU (unit_is k0 y) h
      obtain ⟨pos, q, hq, h⟩ := div_is hy hN a h
      refine ⟨q, k, ?_, h⟩
      rw [ratio_ne pos.ne']
      rwa [show (exp (z/2^80 + y)/2^k - 1/2^k)/(z/2^80 + y) = (exp (z/2^80 + y) - 1)/(z/2^80 + y)/2^k by
        rw [← sub_div, div_right_comm]] at hq
    · rw [c, cond_t] at h
      obtain ⟨U, k, hU, h⟩ := exp_is hy hR a h
      rw [Bool.and_eq_true, decide_eq_true_eq, hold_eq] at h
      obtain ⟨k0, h⟩ := h
      have sh : Is y (AsIf.Softplus.shift k U) (exp (z/2^80 + y)) := by
        have := shift_is k0 y1 hU
        rwa [show exp (z/2^80 + y)/2^k*2^k = exp (z/2^80 + y) by field_simp] at this
      obtain ⟨N, hN, h⟩ := sub_is (one_is y) sh h
      obtain ⟨pos, q, hq, h⟩ := div_is hy hN (opposite_is z y) h
      refine ⟨q, 0, ?_, h⟩
      rw [ratio_flip _ (by linarith), zpow_zero, div_one]; exact hq
  · rw [c, cond_t, forceNat_eq, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨small, h⟩ := h
    obtain ⟨s, hs⟩ : ∃ s, s = AsIf.Sigmoid1.norm R (AsIf.Sigmoid1.argumentAt z).p := ⟨_, rfl⟩
    rw [← hs] at small h
    have size : |(z:ℝ)/2^80 + y| ≤ (s:ℝ)/2^100 := size_of hy a (by rw [hs]; rfl)
    have one : |z/2^80 + y| ≤ 1 := by
      refine size.trans ?_
      rw [div_le_one (by positivity)]; exact_mod_cast small
    obtain ⟨m, hm, h⟩ := horner_is hy hR a (d+2) 2 (by decide) h
    rw [hold_eq] at h
    refine ⟨_, 0, ?_, h⟩
    have near := ratio_series one (d+2)
    generalize (z:ℝ)/2^80 + y = X at *
    rw [zpow_zero, div_one]
    have g := floor_div (a := s^(d+3)*2) (b := 2^(100*(d+2))*AsIf.Sigmoid1.fact (d+4))
      (Nat.mul_pos (Nat.pow_pos (by decide)) (by rw [fact_eq]; exact Nat.factorial_pos _))
    have F0 : (0:ℝ) < (d+4).factorial := by exact_mod_cast Nat.factorial_pos _
    have rem : |(ratio X - hor X (d+2) 2)*2^100| ≤ ((s^(d+3)*2/(2^(100*(d+2))*AsIf.Sigmoid1.fact (d+4)) : ℕ) : ℝ) + 1 := by
      refine le_trans ?_ g
      rw [abs_mul, abs_of_pos (show (0:ℝ) < 2^100 by positivity), fact_eq]
      calc |ratio X - hor X (d+2) 2| *2^100 ≤ (s/2^100)^(d+2+1)*(2/((d+2+2).factorial : ℕ))*2^100 := by
            refine mul_le_mul_of_nonneg_right (near.trans ?_) (by positivity)
            gcongr
        _ = _ := by
            push_cast
            rw [show d+2+1 = d+3 by ring, show d+2+2 = d+4 by ring, div_pow, ← pow_mul, show 100*(d+3) = 100*(d+2)+100 by ring,
              pow_add 2]
            field_simp
    unfold Is at hm ⊢
    dsimp only
    have hm := abs_le.mp hm
    have rem := abs_le.mp rem
    push_cast at rem ⊢
    rw [abs_le]
    constructor <;> linarith

/-! ### The quotient of a pair and a word -/

theorem Rel.near {r : DF} {Y Z δ ρ τ : ℝ} (h : Rel r Z δ) (e : |Z - Y| ≤ ρ) (δ0 : 0 ≤ δ)
    (hτ : δ/2^48*(|Y| + ρ) + ρ ≤ τ/2^48*|Y|) : Rel r Y τ := by
  refine ⟨h.ok, (abs_sub_le (dv r) Z Y).trans ?_⟩
  have Z1 := abs_near e
  have : δ/2^48*|Z| ≤ δ/2^48*(|Y| + ρ) := by gcongr
  have := h.err
  linarith

theorem Rel.over {r : DF} {x : W} {V δ τ : ℝ} (hr : Rel r V δ) (fx : finite x) (d1 : δ ≤ 2^24) (lo : 1/2^6 ≤ |real x|)
    (hi : |real x| ≤ 2^10) (vl : 1/2^29 ≤ |V|) (vh : |V| ≤ 2^49) (hτ : δ + 7.1 ≤ τ) :
    Rel (asif_df_div r ⟨x, 0#32⟩) (V/real x) τ ∧ ∃ p, Alg.Pair p (asif_df_div r ⟨x, 0#32⟩) := by
  obtain ⟨r1, r2⟩ := hr.hi d1
  have xo := (rel_word fx).ok
  have dx : dv (⟨x, 0#32⟩ : DF) = real x := by
    have := (rel_word fx).err
    rw [zero_div, zero_mul] at this
    linarith [abs_nonpos_iff.mp this]
  obtain ⟨o, own, e⟩ := div_any hr.ok xo lo (hi.trans (by norm_num)) (by norm_num [-abs_nonneg] at *; linarith)
    (by norm_num [-abs_nonneg] at *; linarith)
  refine ⟨⟨o, ?_⟩, own⟩
  rw [dx] at e
  generalize asif_df_div r ⟨x, 0#32⟩ = Z at *
  have x0 : 0 < |real x| := lt_of_lt_of_le (by positivity) lo
  have xn : real x ≠ 0 := abs_pos.mp x0
  have E := hr.err
  have V0 := abs_nonneg V
  have a := abs_add_le (real x*dv Z - dv r) (dv r - V)
  rw [sub_add_sub_cancel] at a
  have G : |real x*dv Z - V| ≤ (δ + 7.1)/2^48*|V| := by
    rw [show (δ + 7.1)/2^48*|V| = δ/2^48*|V| + 7.1/2^48*|V| by ring]
    norm_num [-abs_nonneg] at *; linarith
  rw [show dv Z - V/real x = (real x*dv Z - V)/real x by field_simp, abs_div, abs_div, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right (G.trans ?_) x0.le
  gcongr

/-! ### Small inputs -/

theorem fma_step {a t c : W} {T C ε κ M η : ℝ} (fa : finite a) (ft : finite t) (fc : finite c) (ha : |real a| ≤ 1/2^5)
    (ht : |real t - T| ≤ ε) (hc : |real c - C| ≤ κ) (hM : |C + real a*T| ≤ M) (M1 : M ≤ 1) (e1 : ε ≤ 1) (k1 : κ ≤ 1)
    (hη : 1/2^5*ε + κ + 8388609/2^47*(M + (1/2^5*ε + κ)) + 1/2^149 ≤ η) :
    finite (fmaf a t c) ∧ |real (fmaf a t c) - (C + real a*T)| ≤ η := by
  have d : |real a*real t + real c - (C + real a*T)| ≤ 1/2^5*ε + κ := by
    rw [show real a*real t + real c - (C + real a*T) = real a*(real t - T) + (real c - C) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ hc)
    rw [abs_mul]; gcongr
  have s := (abs_near d).trans (add_le_add hM le_rfl)
  obtain ⟨f, e⟩ := fma_real fa ft fc (by refine s.trans ?_; norm_num at *; linarith)
  refine ⟨f, ?_⟩
  have tri := abs_sub_le (real (fmaf a t c)) (real a*real t + real c) (C + real a*T)
  have : 8388609/2^47*|real a*real t + real c| ≤ 8388609/2^47*(M + (1/2^5*ε + κ)) := by gcongr
  linarith

/-- `1/120 + X/720 + ...`. -/
noncomputable def tailR (X : ℝ) : ℝ := 1/120 + X*(1/720 + X*(1/5040 + X*(1/40320)))

theorem tail_near {x : W} (fx : finite x) (h : |real x| ≤ 1/2^5) :
    finite (tail x) ∧ |real (tail x) - tailR (real x)| ≤ 1/10^9 ∧ |tailR (real x)| ≤ 0.0084 ∧ 0.0082 ≤ tailR (real x) := by
  have a : real 0x37d00d01#32 = 13634817/2^39 := (real_const (q := 13634817/2^39) (by decide +kernel)).trans (by norm_num)
  have b : real 0x39500d01#32 = 13634817/2^36 := (real_const (q := 13634817/2^36) (by decide +kernel)).trans (by norm_num)
  have c : real 0x3ab60b61#32 = 11930465/2^33 := (real_const (q := 11930465/2^33) (by decide +kernel)).trans (by norm_num)
  have d : real 0x3c088889#32 = 8947849/2^30 := (real_const (q := 8947849/2^30) (by decide +kernel)).trans (by norm_num)
  have X := abs_le.mp h
  have m1 : |real x*(1/40320)| ≤ 1/2^5*(1/40320) := by rw [abs_mul, abs_of_pos (show (0:ℝ) < 1/40320 by norm_num)]; gcongr
  have m1' := abs_le.mp m1
  obtain ⟨f1, e1⟩ := fma_step (T := 1/40320) (C := 1/5040) (ε := 1/10^11) (κ := 4/10^12) (M := 0.0002) (η := 1.7/10^11) fx
    (by unfold finite; decide : finite 0x37d00d01#32) (by unfold finite; decide : finite 0x39500d01#32) h
    (by rw [a, abs_le]; constructor <;> norm_num) (by rw [b, abs_le]; constructor <;> norm_num)
    (by rw [abs_le]; constructor <;> norm_num at m1' ⊢ <;> linarith [m1'.1, m1'.2]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have m2 : |1/5040 + real x*(1/40320)| ≤ 0.0002 := by
    rw [abs_le]; constructor <;> norm_num at m1' ⊢ <;> linarith [m1'.1, m1'.2]
  have m2' : |real x*(1/5040 + real x*(1/40320))| ≤ 1/2^5*0.0002 := by rw [abs_mul]; gcongr
  have m2'' := abs_le.mp m2'
  obtain ⟨f2, e2⟩ := fma_step (C := 1/720) (κ := 3.4/10^11) (M := 0.0014) (η := 1.2/10^10) fx f1
    (by unfold finite; decide : finite 0x3ab60b61#32) h e1 (by rw [c, abs_le]; constructor <;> norm_num)
    (by rw [abs_le]; constructor <;> norm_num at m2'' ⊢ <;> linarith [m2''.1, m2''.2]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have m3 : |1/720 + real x*(1/5040 + real x*(1/40320))| ≤ 0.0014 := by
    rw [abs_le]; constructor <;> norm_num at m2'' ⊢ <;> linarith [m2''.1, m2''.2]
  have m3' : |real x*(1/720 + real x*(1/5040 + real x*(1/40320)))| ≤ 1/2^5*0.0014 := by rw [abs_mul]; gcongr
  have m3'' := abs_le.mp m3'
  obtain ⟨f3, e3⟩ := fma_step (C := 1/120) (κ := 4.4/10^10) (M := 0.0084) (η := 1/10^9) fx f2
    (by unfold finite; decide : finite 0x3c088889#32) h e2 (by rw [d, abs_le]; constructor <;> norm_num)
    (by rw [abs_le]; constructor <;> norm_num at m3'' ⊢ <;> linarith [m3''.1, m3''.2]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨f3, e3, ?_, ?_⟩
  · unfold tailR; rw [abs_le]; constructor <;> norm_num at m3'' ⊢ <;> linarith [m3''.1, m3''.2]
  · unfold tailR; norm_num at m3'' ⊢; linarith [m3''.1]

/-- `1/24 + X*tailR`, and so on. -/
noncomputable def fourthR (X : ℝ) : ℝ := 1/24 + X*tailR X
noncomputable def thirdR (X : ℝ) : ℝ := 1/6 + fourthR X*X
noncomputable def secondR (X : ℝ) : ℝ := 1/2 + thirdR X*X

theorem coefficients : Rel ⟨0x3d2aaaab#32, 0xb0aaaaab#32⟩ (1/24) 0.26 ∧ Rel ⟨0x3e2aaaab#32, 0xb1aaaaab#32⟩ (1/6) 0.26 ∧
    Rel ⟨0x3f000000#32, 0x00000000#32⟩ (1/2) 0 := by
  have a : real 0x3d2aaaab#32 = 11184811/2^28 := (real_const (q := 11184811/2^28) (by decide +kernel)).trans (by norm_num)
  have b : real 0xb0aaaaab#32 = -(11184811/2^53) := (real_const (q := -(11184811/2^53)) (by decide +kernel)).trans (by norm_num)
  have c : real 0x3e2aaaab#32 = 11184811/2^26 := (real_const (q := 11184811/2^26) (by decide +kernel)).trans (by norm_num)
  have d : real 0xb1aaaaab#32 = -(11184811/2^51) := (real_const (q := -(11184811/2^51)) (by decide +kernel)).trans (by norm_num)
  have e : real 0x3f000000#32 = 1/2 := (real_const (q := 1/2) (by decide +kernel)).trans (by norm_num)
  refine ⟨⟨⟨by unfold finite; decide, by unfold finite; decide, ?_⟩, ?_⟩,
    ⟨⟨by unfold finite; decide, by unfold finite; decide, ?_⟩, ?_⟩, ?_⟩
  · dsimp only; rw [a, b, abs_neg, abs_of_pos (by norm_num), abs_of_pos (by norm_num)]; norm_num
  · unfold dv; dsimp only; rw [a, b, abs_le, abs_of_pos (by norm_num)]; constructor <;> norm_num
  · dsimp only; rw [c, d, abs_neg, abs_of_pos (by norm_num), abs_of_pos (by norm_num)]; norm_num
  · unfold dv; dsimp only; rw [c, d, abs_le, abs_of_pos (by norm_num)]; constructor <;> norm_num
  · have := rel_word (x := 0x3f000000#32) (by unfold finite; decide)
    rwa [e] at this

/-- The sizes of the exact partial sums. -/
theorem partial_sizes {X : ℝ} (h : |X| ≤ 1/2^5) (T : |tailR X| ≤ 0.0084) :
    |X*tailR X| ≤ 0.000263 ∧ |fourthR X*X| ≤ 0.0013105 ∧ |thirdR X*X| ≤ 0.00525 ∧ |secondR X*X| ≤ 0.0158 ∧
      0.0414 ≤ fourthR X ∧ 0.1653 ≤ thirdR X ∧ 0.4947 ≤ secondR X := by
  have a : |X*tailR X| ≤ 1/2^5*0.0084 := by rw [abs_mul]; gcongr
  have a' := abs_le.mp a
  have b : |fourthR X| ≤ 0.04193 := by
    unfold fourthR; rw [abs_le]; constructor <;> norm_num at a' ⊢ <;> linarith [a'.1, a'.2]
  have c : |fourthR X*X| ≤ 0.04193*(1/2^5) := by rw [abs_mul]; gcongr
  have c' := abs_le.mp c
  have d : |thirdR X| ≤ 0.16798 := by
    unfold thirdR; rw [abs_le]; constructor <;> norm_num at c' ⊢ <;> linarith [c'.1, c'.2]
  have e : |thirdR X*X| ≤ 0.16798*(1/2^5) := by rw [abs_mul]; gcongr
  have e' := abs_le.mp e
  have f : |secondR X| ≤ 0.50526 := by
    unfold secondR; rw [abs_le]; constructor <;> norm_num at e' ⊢ <;> linarith [e'.1, e'.2]
  have g : |secondR X*X| ≤ 0.50526*(1/2^5) := by rw [abs_mul]; gcongr
  refine ⟨a.trans (by norm_num), c.trans (by norm_num), e.trans (by norm_num), g.trans (by norm_num), ?_, ?_, ?_⟩
  · unfold fourthR; norm_num at a' ⊢; linarith [a'.1]
  · unfold thirdR; norm_num at c' ⊢; linarith [c'.1]
  · unfold secondR; norm_num at e' ⊢; linarith [e'.1]

theorem fourth_near {x : W} (fx : finite x) (h : |real x| ≤ 1/2^5) : Rel (fourth x) (fourthR (real x)) 345000 := by
  obtain ⟨ft, et, T1, T0⟩ := tail_near fx h
  obtain ⟨s1, -, -, -, s4, -, -⟩ := partial_sizes h T1
  have XT : |real x*real (tail x) - real x*tailR (real x)| ≤ 1/2^5*(1/10^9) := by rw [← mul_sub, abs_mul]; gcongr
  have p := abs_near XT
  obtain ⟨fp, ep⟩ := mul_real fx ft (by norm_num [-abs_nonneg] at *; linarith)
  have w : |real (fmul x (tail x)) - real x*tailR (real x)| ≤ 48/10^12 := by
    have t := abs_sub_le (real (fmul x (tail x))) (real x*real (tail x)) (real x*tailR (real x))
    norm_num [-abs_nonneg] at *; linarith
  have w' := abs_le.mp w
  have s1' := abs_le.mp s1
  have q : 0.0413 ≤ 1/24 + real (fmul x (tail x)) := by norm_num at w' s1' ⊢; linarith [w'.1, s1'.1]
  have q' : |real (fmul x (tail x))| ≤ 0.0003 := by
    rw [abs_le]; constructor <;> norm_num at w' s1' ⊢ <;> linarith [w'.1, s1'.1, w'.2, s1'.2]
  have a := coefficients.1.addf fp (by norm_num) (τ := 2.3)
    (by rw [abs_of_pos (by linarith : 0 < 1/24 + real (fmul x (tail x))), abs_of_pos (by norm_num)]; norm_num at q ⊢; linarith)
    (by rw [abs_of_pos (show (0:ℝ) < 1/24 by norm_num)]; norm_num [-abs_nonneg] at q' ⊢; linarith)
    (by rw [abs_of_pos (by linarith : 0 < 1/24 + real (fmul x (tail x))), abs_of_pos (show (0:ℝ) < 1/24 by norm_num)]
        norm_num at q ⊢; linarith)
  refine Rel.near a (Y := fourthR (real x)) (ρ := 48/10^12) ?_ (by norm_num) ?_
  · unfold fourthR; rwa [add_sub_add_left_eq_sub]
  · rw [abs_of_pos (by linarith)]; norm_num; linarith

/-- **The result for `2^-25 ≤ |x| ≤ 1/32`.** -/
theorem near_value {x : W} (fx : finite x) (lo : 1/2^25 ≤ |real x|) (h : |real x| ≤ 1/2^5) :
    ∃ V, Nearest V (near x) ∧ |V - ratio (real x)| ≤ 2/2^48*ratio (real x) := by
  obtain ⟨-, -, T1, -⟩ := tail_near fx h
  obtain ⟨-, s2, s3, s4, l4, l3, l2⟩ := partial_sizes h T1
  obtain ⟨-, c6, c2⟩ := coefficients
  have self (Y : ℝ) : |real x - real x| ≤ 0/2^48*Y := by simp
  have big {S : ℝ} (hS : 0.04 ≤ S) : 1/2^59 ≤ |S*real x| := by
    rw [abs_mul, abs_of_pos (by linarith)]
    calc (1:ℝ)/2^59 ≤ 0.04*(1/2^25) := by norm_num
      _ ≤ _ := by gcongr
  -- `1/6 + x/24 + ...`
  have a := (fourth_near fx h).mulf fx (self _) (by norm_num) (by norm_num) (by norm_num) (big (by linarith))
    (s2.trans (by norm_num)) (τ := 345002.1) (by norm_num)
  have s2' := abs_le.mp s2
  have a := c6.add a (by norm_num) (by norm_num) (τ := 2800)
    (by change _ ≤ 2^9*|thirdR (real x)|; rw [abs_of_pos (by linarith : 0 < thirdR (real x)), abs_of_pos (show (0:ℝ) < 1/6 by norm_num)]
        norm_num [-abs_nonneg] at s2 l3 ⊢; linarith)
    (by rw [abs_of_pos (show (0:ℝ) < 1/6 by norm_num)]; norm_num [-abs_nonneg] at s2 ⊢; linarith)
    (by change _ ≤ 2800*|thirdR (real x)|; change _ + _ + 1.01*(2*|thirdR (real x)| + _ + _) ≤ _
        rw [abs_of_pos (by linarith : 0 < thirdR (real x)), abs_of_pos (show (0:ℝ) < 1/6 by norm_num)]
        norm_num [-abs_nonneg] at s2 l3 ⊢; linarith)
  change Rel (third x) (thirdR (real x)) _ at a
  -- `1/2 + x/6 + ...`
  have a := a.mulf fx (self _) (by norm_num) (by norm_num) (by norm_num) (big (by linarith))
    (s3.trans (by norm_num)) (τ := 2802.1) (by norm_num)
  have a := c2.add a (by norm_num) (by norm_num) (τ := 33)
    (by change _ ≤ 2^9*|secondR (real x)|; rw [abs_of_pos (by linarith : 0 < secondR (real x)), abs_of_pos (show (0:ℝ) < 1/2 by norm_num)]
        norm_num [-abs_nonneg] at s3 l2 ⊢; linarith)
    (by rw [abs_of_pos (show (0:ℝ) < 1/2 by norm_num)]; norm_num [-abs_nonneg] at s3 ⊢; linarith)
    (by change _ ≤ 33*|secondR (real x)|; change _ + _ + 1.01*(2*|secondR (real x)| + _ + _) ≤ _
        rw [abs_of_pos (by linarith : 0 < secondR (real x)), abs_of_pos (show (0:ℝ) < 1/2 by norm_num)]
        norm_num [-abs_nonneg] at s3 l2 ⊢; linarith)
  change Rel (second x) (secondR (real x)) _ at a
  -- The sum with 1.
  have a := a.mulf fx (self _) (by norm_num) (by norm_num) (by norm_num) (big (by linarith))
    (s4.trans (by norm_num)) (τ := 35.1) (by norm_num)
  obtain ⟨f1, r1⟩ := one_word
  have s4' := abs_le.mp s4
  have P0 : 0.984 ≤ secondR (real x)*real x + 1 := by norm_num at s4' ⊢; linarith [s4'.1]
  have a := a.addf f1 (by norm_num) (τ := 1.7)
    (by rw [r1, abs_of_pos (by linarith : 0 < secondR (real x)*real x + 1)]; norm_num [-abs_nonneg] at s4 P0 ⊢; linarith)
    (by rw [r1, abs_one]; norm_num [-abs_nonneg] at s4 ⊢; linarith)
    (by rw [r1, abs_of_pos (by linarith : 0 < secondR (real x)*real x + 1)]; norm_num [-abs_nonneg] at s4 P0 ⊢; linarith)
  rw [r1] at a
  change Rel (first x) _ _ at a
  -- The series.
  have e : |secondR (real x)*real x + 1 - ratio (real x)| ≤ 1/2^56 := by
    have b := ratio_series (h.trans (by norm_num)) 7
    rw [show hor (real x) 7 2 = secondR (real x)*real x + 1 by
      simp only [hor, secondR, thirdR, fourthR, tailR]; norm_num; ring] at b
    rw [abs_sub_comm]
    refine b.trans ?_
    calc |real x|^(7+1)*(2/((7+2 : ℕ).factorial : ℕ)) ≤ (1/2^5)^(7+1)*(2/((7+2 : ℕ).factorial : ℕ)) := by gcongr
      _ ≤ _ := by rw [show (7+2 : ℕ).factorial = 362880 by decide]; norm_num
  have R0 : 0.98 ≤ ratio (real x) := by have := (abs_le.mp e).2; norm_num at this P0 ⊢; linarith
  have a := Rel.near a (Y := ratio (real x)) e (by norm_num) (τ := 1.9) (by rw [abs_of_pos (by linarith)]; norm_num at R0 ⊢; linarith)
  have er := a.err
  rw [abs_of_pos (by linarith : 0 < ratio (real x))] at er
  have v0 : 0 < dv (first x) := by have := (abs_le.mp er).1; norm_num at this R0 ⊢; linarith
  refine ⟨dv (first x), ?_, er.trans (by gcongr; norm_num)⟩
  rcases nearest_sum a.ok.hi a.ok.lo v0.ne' with N | N
  · exact N.2
  · exact absurd N.1 (not_lt.mpr v0.le)

/-! ### Ordinary inputs -/

theorem exp_ends {X : ℝ} (h : |X| ≤ 30) : 1/2^44 ≤ exp X ∧ exp X ≤ 2^44 := by
  obtain ⟨a, b⟩ := abs_le.mp h
  have top : exp 30 ≤ 2^44 := by
    rw [show (30:ℝ) = 1*(30:ℕ) by norm_num, exp_mul, rpow_natCast]
    calc exp 1^30 ≤ 2.7182818286^30 := by gcongr; exact exp_one_lt_d9.le
      _ ≤ _ := by norm_num
  refine ⟨?_, (exp_le_exp.mpr b).trans top⟩
  have := exp_le_exp.mpr a
  rw [exp_neg] at this
  refine le_trans ?_ this
  rw [one_div]
  exact inv_anti₀ (exp_pos _) top

/-- The cancellation in `e^x - 1`. -/
theorem grow_pos {X : ℝ} (h : 0 < X) : exp X ≤ (1 + 1/X)*|exp X - 1| := by
  have a := add_one_le_exp X
  rw [abs_of_pos (by linarith : 0 < exp X - 1), add_mul, one_mul, one_div_mul_eq_div]
  have : 1 ≤ (exp X - 1)/X := by rw [le_div_iff₀ h]; linarith
  linarith

theorem grow_neg {X : ℝ} (h : X < 0) : exp X ≤ 1/(-X + (-X)^2/2)*|exp X - 1| := by
  have a := quadratic_le_exp_of_nonneg (show 0 ≤ -X by linarith)
  have b : exp X*exp (-X) = 1 := by rw [← exp_add]; simp
  have E := exp_pos X
  have D : 0 < -X + (-X)^2/2 := by have : 0 < -X := by linarith
                                   positivity
  have l : exp X < 1 := exp_lt_one_iff.mpr h
  rw [abs_of_neg (by linarith : exp X - 1 < 0), one_div_mul_eq_div, le_div_iff₀ D]
  have := mul_le_mul_of_nonneg_left a E.le
  rw [b] at this
  linarith

/-- The exponent of a power that is neither tiny nor huge. -/
theorem power_exponent {Y B : ℝ} {v : DF} {k : W} (I : Inline Y B v k) {n : ℕ} (hn : n ≤ 68) (lo : 1/2^n ≤ Y) (hi : Y ≤ 2^n) :
    -70 ≤ k.toInt ∧ k.toInt ≤ 70 := by
  have L := I.low
  have H := I.high
  have Y0 : 0 < Y := lt_of_lt_of_le (by positivity) lo
  have p : (2:ℝ)^n ≤ 2^68 := pow_le_pow_right₀ (by norm_num) hn
  constructor
  · by_contra c
    have b : (2:ℝ)^(71:ℤ) ≤ 2^(-k.toInt) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have l : (1:ℝ)/2^68 ≤ Y := le_trans (one_div_le_one_div_of_le (by positivity) p) lo
    have : 1/2^68*2^(71:ℤ) ≤ Y*2^(-k.toInt) := by gcongr
    norm_num at this H; linarith
  · by_contra c
    have b : (2:ℝ)^(-k.toInt) ≤ 2^(-71:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have : Y*2^(-k.toInt) ≤ 2^68*2^(-71:ℤ) := by gcongr; exact hi.trans p
    norm_num at this L; linarith

/-- **The quotient `(e^x - 1)/x` for `1/32 ≤ |x| ≤ 30`.** `K` bounds the cancellation. -/
theorem middle_value {x : W} {v : DF} {k : W} {K : ℝ} (fx : finite x) (I : Inline (exp (real x)) (17.001 + 2.15*|real x|) v k)
    (lo : 1/2^5 ≤ |real x|) (hi : |real x| ≤ 30) (K0 : exp (real x) ≤ K*|exp (real x) - 1|) (K1 : K ≤ 33) :
    ∃ V, Nearest V (fadd (middle x v k).hi (middle x v k).lo) ∧
      |V - ratio (real x)| ≤ ((18.012 + 2.15*|real x|)*K + 8.11)/2^48*ratio (real x) := by
  obtain ⟨E0, E1⟩ := exp_ends hi
  obtain ⟨k1, k2⟩ := power_exponent I (n := 44) (by norm_num) E0 E1
  have x0 : 0 < |real x| := lt_of_lt_of_le (by positivity) lo
  have xn : real x ≠ 0 := abs_pos.mp x0
  have e := scaled_near I (by positivity) (by norm_num [-abs_nonneg]; linarith) k1 k2
  obtain ⟨f1, r1⟩ := one_neg
  have Ep := exp_pos (real x)
  have A := abs_nonneg (exp (real x) - 1)
  have Kp : 0 < K := by
    by_contra n
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp n) A
    linarith
  have K2 : exp (real x) ≤ 33*|exp (real x) - 1| := K0.trans (by gcongr)
  have big : 1/2^29 ≤ |exp (real x) - 1| := by
    by_contra n
    have a := (abs_lt.mp (not_le.mp n)).1
    have : 1/2 ≤ exp (real x) := by norm_num at a ⊢; linarith
    norm_num [-abs_nonneg] at n; linarith
  have top : |exp (real x) - 1| ≤ 2^45 := by rw [abs_le]; constructor <;> norm_num at E1 ⊢ <;> linarith
  have prod : (18.012 + 2.15*|real x|)*exp (real x) ≤ (18.012 + 2.15*|real x|)*(K*|exp (real x) - 1|) := by gcongr
  have τ1 : (18.012 + 2.15*|real x|)*K ≤ (18.012 + 2.15*30)*33 := by gcongr
  have D := e.addf f1 (by norm_num [-abs_nonneg]; linarith) (τ := (18.012 + 2.15*|real x|)*K + 1.01)
    (by rw [r1, ← sub_eq_add_neg, abs_of_pos Ep]; linarith)
    (by rw [r1, abs_of_pos Ep, abs_neg, abs_one]; norm_num at E1 ⊢; linarith)
    (by
      rw [r1, ← sub_eq_add_neg, abs_of_pos Ep]
      have : (17.001 + 2.15*|real x| + 1/2^10)*exp (real x) + 1.01*exp (real x) ≤ (18.012 + 2.15*|real x|)*exp (real x) := by
        rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by norm_num [-abs_nonneg]; linarith) Ep.le
      linarith)
  rw [r1, ← sub_eq_add_neg] at D
  obtain ⟨q, -⟩ := Rel.over D fx (by norm_num at τ1 ⊢; linarith) (le_trans (by norm_num) lo) (hi.trans (by norm_num)) big
    (top.trans (by norm_num)) (τ := (18.012 + 2.15*|real x|)*K + 8.11) (by linarith)
  rw [← ratio_ne xn] at q
  change Rel (middle x v k) _ _ at q
  have R := ratio_pos (real x)
  have er := q.err
  rw [abs_of_pos R] at er
  have v0 : 0 < dv (middle x v k) := by
    have : ((18.012 + 2.15*|real x|)*K + 8.11)/2^48*ratio (real x) ≤ 1/2*ratio (real x) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity); rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num at τ1 ⊢; linarith
    have := (abs_le.mp er).1
    linarith
  refine ⟨dv (middle x v k), ?_, er⟩
  rcases nearest_sum q.ok.hi q.ok.lo v0.ne' with N | N
  · exact N.2
  · exact absurd N.1 (not_lt.mpr v0.le)

/-- `Expm1.scale_rounds` for a smaller pair. -/
theorem scale_rounds_small {t : DF} {k : W} (p : Exp.Pair t.hi t.lo) (lo : 1/2^10 ≤ |realPair t|)
    (hi : |realPair t| ≤ 2^28) (hk : k.toInt.natAbs ≤ 512) :
    Rounds (realPair t*(2:ℝ)^k.toInt) (asif_mc_scale_df_pow2 t k) := by
  have S : realPair t = ((val t.hi + val t.lo : ℤ) : ℝ)/2^149 := by
    unfold realPair real; push_cast; ring
  have A : ((val t.hi + val t.lo).natAbs : ℝ) = |realPair t| * 2^149 := by
    rw [S, abs_div, abs_of_pos (show (0:ℝ) < 2^149 by positivity), Nat.cast_natAbs, Int.cast_abs]; field_simp
  have b1 : 2^100 ≤ (val t.hi + val t.lo).natAbs := by
    have : ((2^100 : ℕ) : ℝ) ≤ (val t.hi + val t.lo).natAbs := by
      rw [A]
      calc ((2^100 : ℕ) : ℝ) ≤ 1/2^10*2^149 := by norm_num
        _ ≤ _ := by gcongr
    exact_mod_cast this
  have b2 : (val t.hi + val t.lo).natAbs ≤ 2^200 := by
    have : ((val t.hi + val t.lo).natAbs : ℝ) ≤ ((2^200 : ℕ) : ℝ) := by
      rw [A]
      calc |realPair t| * 2^149 ≤ 2^28*2^149 := by gcongr
        _ ≤ _ := by norm_num
    exact_mod_cast this
  have c := AsIf.Hyp.scale_code (k := k) (p := k.toInt.toNat) (q := (-k.toInt).toNat) p b1 b2 (by omega) (by omega) (by omega)
  have r := rounds_code (by intro z; rw [z] at b1; norm_num at b1) c
  have e : (2:ℝ)^k.toInt = 2^k.toInt.toNat/2^(-k.toInt).toNat := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (by norm_num)]; congr 1; omega
  rw [S, e]
  exact r

/-- **From 30 on**, where the C code computes `e^x/x`. -/
theorem far_value {x : W} {v : DF} {k : W} {ρ : ℝ} (fx : finite x) (I : Inline (exp (real x)) (17.001 + 2.15*|real x|) v k)
    (lo : 30 ≤ real x) (hi : real x ≤ 94) (_ρ0 : 0 ≤ ρ) (ρ1 : ρ ≤ 30) (hρ : 2^48 ≤ ρ*(exp (real x) - 1)) :
    ∃ V, Nearest V (asif_mc_scale_df_pow2 (asif_df_div v ⟨x, 0x00000000#32⟩) k) ∧
      |V - ratio (real x)| ≤ (24.12 + 2.15*real x + ρ)/2^48*ratio (real x) := by
  have x0 : 0 < real x := by linarith
  have ax : |real x| = real x := abs_of_pos x0
  rw [ax] at I
  obtain ⟨Z0, v1, v2, v3, -⟩ := I.sizes (by positivity) (by norm_num; linarith)
  have L := I.low
  have H := I.high
  have er := I.err
  obtain ⟨S, hS⟩ : ∃ S, S = exp (real x)*(2:ℝ)^(-k.toInt) := ⟨_, rfl⟩
  rw [← hS] at L H er
  have Sp : 0 < S := by linarith
  have P : (0:ℝ) < 2^k.toInt := by positivity
  have vR : Rel v S (17.001 + 2.15*real x) := by
    refine ⟨⟨I.pair.hi, I.pair.lo, ?_⟩, by rw [abs_of_pos Sp]; exact er⟩
    rw [abs_of_pos (by linarith : 0 < real v.hi)]
    exact v3.trans (le_of_eq (by ring))
  obtain ⟨q, y, own⟩ := Rel.over vR fx (by norm_num; linarith) (by rw [ax]; norm_num; linarith) (by rw [ax]; norm_num; linarith)
    (by rw [abs_of_pos Sp]; norm_num; linarith) (by rw [abs_of_pos Sp]; norm_num; linarith) (τ := 24.101 + 2.15*real x) (by linarith)
  have Q0 : 0 < S/real x := by positivity
  have q0 : 1/100 ≤ S/real x := by rw [le_div_iff₀ x0]; linarith
  have q1 : S/real x ≤ 1 := by rw [div_le_one x0]; linarith
  obtain ⟨g1, g2⟩ := q.hi (by norm_num; linarith)
  have re := q.err
  rw [abs_of_pos Q0] at g1 g2 re
  generalize asif_df_div v ⟨x, 0#32⟩ = r at *
  have small : (24.101 + 2.15*real x)/2^48*(S/real x) ≤ 1/2^20*(S/real x) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity); rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num; linarith
  have r0 := abs_le.mp re
  have rp : 0 < dv r := by norm_num at small r0 ⊢; linarith [r0.1]
  have sc := scale_rounds_small (t := r) (k := k) (to_pair own (by
      intro z; rw [z, abs_zero] at g1; norm_num at g1 q0; linarith) (by norm_num [-abs_nonneg] at g2 q1 ⊢; linarith))
    (by change _ ≤ |dv r|; rw [abs_of_pos rp]; norm_num at small r0 q0 ⊢; linarith [r0.1])
    (by change |dv r| ≤ _; rw [abs_of_pos rp]; norm_num at small r0 q1 ⊢; linarith [r0.2]) I.small
  change Rounds (dv r*2^k.toInt) _ at sc
  have N : Nearest (dv r*2^k.toInt) (asif_mc_scale_df_pow2 r k) := by
    have : 0 < dv r*2^k.toInt := by positivity
    rcases sc with N | N
    · exact N.2
    · exact absurd N.1 (not_lt.mpr this.le)
  refine ⟨_, N, ?_⟩
  -- Without the 1.
  have back : S/real x*2^k.toInt = exp (real x)/real x := by
    rw [hS, div_mul_eq_mul_div, mul_assoc, ← zpow_add₀ (by norm_num)]; simp
  have e1 : |dv r*2^k.toInt - exp (real x)/real x| ≤ (24.101 + 2.15*real x)/2^48*(exp (real x)/real x) := by
    rw [← back, ← sub_mul, abs_mul, abs_of_pos P, ← mul_assoc]
    gcongr
  have Em : 0 < exp (real x) - 1 := by linarith [add_one_le_exp (real x)]
  have R := ratio_pos (real x)
  have e2 : exp (real x)/real x - ratio (real x) = 1/real x := by rw [ratio_ne x0.ne']; ring
  have e3 : 1/real x ≤ ρ/2^48*ratio (real x) := by
    rw [ratio_ne x0.ne', ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ x0.le
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul]; exact hρ
  have e4 : 0 < 1/real x := by positivity
  have e5 : ρ/2^48*ratio (real x) ≤ 30/2^48*ratio (real x) := by gcongr
  have t := abs_sub_le (dv r*2^k.toInt) (exp (real x)/real x) (ratio (real x))
  rw [e2, abs_of_pos e4] at t
  have e6 : exp (real x)/real x ≤ (1 + 30/2^48)*ratio (real x) := by linarith
  have e7 : (24.101 + 2.15*real x)/2^48*(exp (real x)/real x) ≤ (24.101 + 2.15*real x)/2^48*((1 + 30/2^48)*ratio (real x)) := by gcongr
  have e8 : (24.101 + 2.15*real x)/2^48*((1 + 30/2^48)*ratio (real x)) ≤ (24.12 + 2.15*real x)/2^48*ratio (real x) := by
    rw [← mul_assoc]; gcongr
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]; norm_num; linarith
  rw [show (24.12 + 2.15*real x + ρ)/2^48*ratio (real x) = (24.12 + 2.15*real x)/2^48*ratio (real x) + ρ/2^48*ratio (real x) by ring]
  linarith

theorem thirty_pos : finite 0x41f00000#32 ∧ real 0x41f00000#32 = 30 :=
  ⟨by unfold finite; decide, (real_const (q := 30) (by decide +kernel)).trans (by norm_num)⟩

theorem thirty_neg : finite (fneg 0x41f00000#32) ∧ real (fneg 0x41f00000#32) = -30 :=
  ⟨by unfold finite; decide, (real_const (q := -30) (by decide +kernel)).trans (by norm_num)⟩

/-! ### Up to -30: the quotient `-1/x` -/

/-- The word that division returns for `-1/x`. -/
theorem nearest_inverse {x : W} (neg : 2^31 ≤ x.toNat) (h0 : x.toNat % 2^31 ≠ 0) (h2 : x.toNat % 2^31 < 0x7f800000) :
    Nearest (1/(-real x)) (fdiv (fneg 0x3f800000#32) x) := by
  obtain ⟨d, hd⟩ : ∃ d, d = value F.n (x.toNat % 2^31) := ⟨_, rfl⟩
  have d0 : 0 < d := by rw [hd]; exact lt_of_lt_of_le (show 0 < value F.n 1 by decide +kernel) (value_le.mpr (by omega))
  have one : value F.n 0x3f800000 = 2^149 := by decide +kernel
  have o : (fneg 0x3f800000#32 : W).toNat = 0xbf800000 := by decide
  have m : (0xbf800000 : ℕ) % F.sign = 0x3f800000 := by decide
  have c := round_correct F d0 (2^149*2^149)
  have code : (fdiv (fneg 0x3f800000#32) x).toNat = round F d (2^149*2^149) := by
    rw [Alg.fdiv_form (by rw [o, m, F_inf]; decide) (by rw [F_sign, F_inf]; exact h2) (by rw [F_sign]; exact h0), o, m, one,
      show value F.n (x.toNat % F.sign) = d by rw [hd, F_sign], show decide (F.sign ≤ x.toNat) = true from decide_eq_true (by rw [F_sign]; exact neg),
      show decide (F.sign ≤ 0xbf800000) = true by decide, show F.q = 149 by decide]
    simp only [Bool.xor_self, Format.pack, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat]
    apply Nat.mod_eq_of_lt
    have := c.1
    rw [F_inf] at this; omega
  have v := val_code x
  have rx : -real x = (d : ℝ)/2^149 := by
    unfold real
    rw [show val x = -((d : ℕ) : ℤ) by have := v.2.2 neg; have := v.1; rw [← hd] at this; omega]
    push_cast; ring
  refine ⟨by rw [code, ← F_inf]; exact c.1, fun i hi => ?_⟩
  rw [code, c.2 i (by rwa [F_inf]), rx]
  have D : (0:ℝ) < d := by exact_mod_cast d0
  unfold Above cut mid
  rw [← Nat.mul_add]
  generalize value F.n i + value F.n (i+1) = M
  have big : ((2*(2^149*2^149) : ℕ) : ℝ) = 2^149*2^150 := by push_cast; ring
  have lt : (M:ℝ)/2^150 < 1/((d:ℝ)/2^149) ↔ d*M < 2*(2^149*2^149) := by
    rw [one_div_div, div_lt_div_iff₀ (by positivity) D, ← big, mul_comm (M:ℝ)]
    exact_mod_cast Iff.rfl
  have eq : (M:ℝ)/2^150 = 1/((d:ℝ)/2^149) ↔ d*M = 2*(2^149*2^149) := by
    rw [one_div_div, div_eq_div_iff (by positivity) D.ne', ← big, mul_comm (M:ℝ)]
    exact_mod_cast Iff.rfl
  rw [lt, eq]

/-- **No midpoint is close to `1/a`**: the product of `a` with a midpoint is an odd number above 1 times a power of 2. -/
theorem inverse_apart {a : ℝ} {n s : ℕ} (n0 : 0 < n) (n24 : n < 2^24) (ha : a = n*2^s/2^149) (small : a < 2^149) (i : ℕ) :
    1/2^49 ≤ |cut i*a - 1| := by
  obtain ⟨M, E, em, m24, -, M2⟩ := mid_spec i
  by_cases z : M = 0
  · -- The first midpoint.
    have E0 : E = 0 := by omega
    subst z E0
    have e : cut i*a ≤ 1/2 := by
      unfold cut; rw [em]
      norm_num at small ⊢; linarith
    have f : 1/2 ≤ |cut i*a - 1| := by
      rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
    exact le_trans (by norm_num) f
  obtain ⟨N, hN⟩ : ∃ N, N = (2*M+1)*n := ⟨_, rfl⟩
  have N49 : N < 2^49 := by
    rw [hN]
    calc (2*M+1)*n < (2*M+1)*2^24 := by gcongr
      _ ≤ (2^25)*2^24 := by gcongr; omega
      _ = _ := by norm_num
  have N3 : 3 ≤ N := by rw [hN]; nlinarith [Nat.mul_le_mul (show 3 ≤ 2*M+1 by omega) (show 1 ≤ n by omega)]
  have e : cut i*a = N*2^(E+s)/2^299 := by
    unfold cut
    rw [em, ha, hN, show (2:ℝ)^299 = 2^150*2^149 by rw [← pow_add], pow_add]
    push_cast; field_simp
  by_cases k : E + s < 299
  · obtain ⟨j, hj⟩ : ∃ j, j = 299 - (E+s) := ⟨_, rfl⟩
    have e : cut i*a = N/2^j := by
      rw [e, show 299 = (E+s) + j by omega, pow_add (2:ℝ) (E+s) j]; field_simp
    have J : (0:ℝ) < 2^j := by positivity
    have ne : N ≠ 2^j := by
      intro h
      have d : 2*M+1 ∣ 2^j := ⟨n, by rw [← h, hN]⟩
      obtain ⟨r, -, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp d
      rcases r with _ | r
      · rw [pow_zero] at hr; omega
      · rw [pow_succ] at hr; omega
    have far : 1/2^j ≤ |cut i*a - 1| := by
      rw [e]
      rcases lt_or_gt_of_ne ne with l | l
      · have : (N:ℝ) + 1 ≤ 2^j := by exact_mod_cast l
        rw [abs_sub_comm]
        refine le_trans ?_ (le_abs_self _)
        rw [show 1 - (N:ℝ)/2^j = (2^j - N)/2^j by field_simp]
        gcongr; linarith
      · have : (2:ℝ)^j + 1 ≤ N := by exact_mod_cast l
        refine le_trans ?_ (le_abs_self _)
        rw [show (N:ℝ)/2^j - 1 = (N - 2^j)/2^j by field_simp]
        gcongr; linarith
    by_cases j49 : j ≤ 49
    · refine le_trans ?_ far
      exact one_div_le_one_div_of_le J (pow_le_pow_right₀ (by norm_num) j49)
    · -- `cut i*a` is below 1/2.
      have : (N:ℝ)/2^j ≤ 1/2 := by
        rw [div_le_iff₀ J]
        have a1 : (N:ℝ) ≤ 2^49 := by exact_mod_cast N49.le
        have a2 : (2:ℝ)^50 ≤ 2^j := pow_le_pow_right₀ (by norm_num) (by omega)
        calc (N:ℝ) ≤ 2^49 := a1
          _ = 1/2*2^50 := by norm_num
          _ ≤ _ := by gcongr
      rw [e, abs_sub_comm]
      exact le_trans (by norm_num; linarith) (le_abs_self _)
  · have f : 1 ≤ |cut i*a - 1| := by
      have a1 : (3:ℝ) ≤ N := by exact_mod_cast N3
      have a2 : (2:ℝ)^299 ≤ 2^(E+s) := pow_le_pow_right₀ (by norm_num) (by omega)
      have : 3 ≤ cut i*a := by
        rw [e, le_div_iff₀ (by positivity)]; gcongr
      exact le_trans (by linarith) (le_abs_self _)
    exact le_trans (by norm_num) f

theorem flt_real {a b : W} (ha : finite a) (hb : finite b) : flt a b = decide (real a < real b) := by
  have T : (0:ℝ) < 2^149 := by positivity
  rw [Bool.eq_iff_iff, AsIf.Exp.flt_iff ha hb, decide_eq_true_eq]
  unfold real
  rw [div_lt_div_iff_of_pos_right T]
  exact_mod_cast Iff.rfl

theorem limit_word : finite (fneg 0x42000000#32) ∧ real (fneg 0x42000000#32) = -32 :=
  ⟨by unfold finite; decide, (real_const (q := -32) (by decide +kernel)).trans (by norm_num)⟩

/-- Up to -32 the quotient stays. -/
theorem adjust_below {x : W} (fx : finite x) (h : real x ≤ -32) (q : W) : adjust x q = q := by
  unfold adjust
  rw [flt_real limit_word.1 fx, limit_word.2, decide_eq_false (by linarith), Bool.false_and, cond_f]

/-- What the integer test of the C code says: `m*(2*r - 1) = 2^48 - 1` for the significands `m` and `r`, modulo `2^32`. -/
theorem gap_word {m r : W} (h0 : m ≠ 0x800000#32) (r1 : 0 < r.toNat) (r2 : r.toNat < 2^24) {q : W} (hr : asif_mc_sig q = r)
    (h : asif_mc_recip_gap m q 0#32 = 1#32) : (m.toNat*(2*r.toNat - 1) + 1) % 2^32 = 0 := by
  unfold asif_mc_recip_gap at h
  dsimp only at h
  rw [beq_eq_false_iff_ne.mpr h0, cond_f, show (0#32 != (0 : W)) = false by decide, cond_f, hr] at h
  have h := congrArg BitVec.toNat h
  have e : ((2#32*r) - 1#32 : W).toNat = 2*r.toNat - 1 := by
    rw [BitVec.toNat_sub, BitVec.toNat_mul]
    simp only [BitVec.toNat_ofNat]
    omega
  rw [BitVec.toNat_sub, BitVec.toNat_mul, e] at h
  simp only [BitVec.toNat_ofNat] at h
  generalize m.toNat*(2*r.toNat - 1) = P at *
  omega

theorem sig_toNat (u : W) : (asif_mc_sig u).toNat = 2^23 + u.toNat % 2^23 := by
  unfold asif_mc_sig
  rw [BitVec.toNat_or, BitVec.toNat_and, show (0x7fffff#32 : W).toNat = 2^23 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod,
    show (0x800000#32 : W).toNat = 1 <<< 23 by decide, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (by norm_num)), Nat.shiftLeft_eq, one_mul]

/-- For `15 ≤ m/2^20 < 16` the quotient lies between 1/32 and 1/16. -/
theorem gap_binade {m : ℕ} {q : W} (m1 : 30*2^19 ≤ m) (m2 : m < 2^24) (N : Nearest (2^19/(m:ℝ)) q) :
    0x3d000000 ≤ q.toNat ∧ q.toNat < 0x3d800000 := by
  have M0 : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have a1 : (30:ℝ)*2^19 ≤ m := by exact_mod_cast m1
  have a2 : (m:ℝ) < 2^24 := by exact_mod_cast m2
  have v1 : 2^19/(m:ℝ) ≤ 1/30 := by rw [div_le_div_iff₀ M0 (by norm_num)]; linarith
  have v2 : 1/2^5 < 2^19/(m:ℝ) := by rw [div_lt_div_iff₀ (by positivity) M0]; norm_num at a2 ⊢; linarith
  constructor
  · by_contra n
    have t := mt (N.2 q.toNat (by omega)).mpr (Nat.lt_irrefl _)
    rw [not_or, not_lt] at t
    have a : cut q.toNat ≤ cut 0x3cffffff := by
      unfold cut; gcongr; exact mid_mono (by omega)
    have b : cut 0x3cffffff ≤ 1/2^5 := by
      unfold cut
      rw [show mid 0x3cffffff = 2^145 - 2^120 by decide +kernel, div_le_iff₀ (by positivity)]
      norm_num
    linarith [t.1]
  · by_contra n
    have t := (N.2 0x3d7fffff (by decide)).mp (by omega)
    have b : 1/30 < cut 0x3d7fffff := by
      unfold cut
      rw [show mid 0x3d7fffff = 2^146 - 2^121 by decide +kernel, lt_div_iff₀ (by positivity)]
      norm_num
    rcases t with l | l <;> linarith

/-- The midpoints next to `q` in that binade. -/
theorem gap_sums {q r : ℕ} (q1 : 0x3d000000 ≤ q) (q2 : q < 0x3d800000) (hr : r = 2^23 + q % 2^23) (r23 : r ≠ 2^23) :
    value F.n (q-1) + value F.n (q-1+1) = (2*r-1)*2^121 ∧ value F.n q + value F.n (q+1) = (2*r+1)*2^121 := by
  have vq : value F.n q = r*2^121 := by
    rw [value_fields (by omega), show q/2^23 - 1 = 121 by omega, ← hr]
  have vb : value F.n (q-1) = (r-1)*2^121 := by
    rw [value_fields (by omega), show (q-1)/2^23 - 1 = 121 by omega, show 2^23 + (q-1) % 2^23 = r - 1 by omega]
  have va : value F.n (q+1) = (r+1)*2^121 := by
    by_cases l : q + 1 = 0x3d800000
    · rw [l, show value F.n 0x3d800000 = 2^24*2^121 by decide +kernel, show r + 1 = 2^24 by omega]
    · rw [value_fields (by omega), show (q+1)/2^23 - 1 = 121 by omega, show 2^23 + (q+1) % 2^23 = r + 1 by omega]
  rw [show q - 1 + 1 = q by omega, vq, vb, va, ← Nat.add_mul, ← Nat.add_mul, show r - 1 + r = 2*r - 1 by omega,
    show r + (r + 1) = 2*r + 1 by omega]
  exact ⟨rfl, rfl⟩

theorem gap_mod {A B m : ℕ} (m2 : m < 2^24) (e : 4294967296*A + m = 4294967296*B + 16777217) : False := by omega

theorem gap_first {m : ℕ} (m2 : m < 2^24) (key : (m*(2*2^23 - 1) + 1) % 2^32 = 0) : False := by
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero key
  have hk : m*16777215 + 1 = 4294967296*k := hk
  exact gap_mod m2 (by linarith : 4294967296*(k*16777217) + m = 4294967296*(m*65536) + 16777217)

theorem gap_unique {P m : ℕ} (m2 : m < 2^24) (key : (P + 1) % 2^32 = 0) (low : P ≤ 2^48) (high : 2^48 ≤ P + 2*m) :
    P + 1 = 2^48 := by omega

/-- Where the rule for the last place acts, a midpoint lies `2^-48` below `1/|x|`, relative to it. -/
theorem gap_midpoint {x q : W} (h1 : 0x41f00000 ≤ x.toNat % 2^31) (h2 : x.toNat % 2^31 < 0x42000000)
    (N : Nearest (1/|real x|) q) (h : asif_mc_recip_gap (asif_mc_sig (x &&& 0x7fffffff#32)) q 0#32 = 1#32) :
    ∃ i, cut i = 1/|real x| *(1 - 1/2^48) := by
  have T : (0:ℝ) < 2^149 := by positivity
  have ax : (x &&& 0x7fffffff#32).toNat = x.toNat % 2^31 := AsIf.MathCore.mag_eq x
  obtain ⟨m, hm⟩ : ∃ m, m = 2^23 + x.toNat % 2^31 % 2^23 := ⟨_, rfl⟩
  have X : |real x| = (m:ℝ)/2^19 := by
    rw [Hypot1.abs_code, value_fields (by omega), show x.toNat % 2^31/2^23 - 1 = 130 by omega, ← hm]
    push_cast; rw [div_eq_div_iff T.ne' (by positivity)]; ring
  have m1 : 30*2^19 ≤ m := by omega
  have m2 : m < 2^24 := by omega
  have M0 : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have X1 : 1/|real x| = 2^19/(m:ℝ) := by rw [X, one_div_div]
  rw [X1] at N ⊢
  obtain ⟨q1, q2⟩ := gap_binade m1 m2 N
  obtain ⟨r, hr⟩ : ∃ r, r = 2^23 + q.toNat % 2^23 := ⟨_, rfl⟩
  have m3 : m ≠ 2^23 := by omega
  have key := gap_word (m := asif_mc_sig (x &&& 0x7fffffff#32)) (r := asif_mc_sig q) (by
      intro z
      have z := congrArg BitVec.toNat z
      rw [sig_toNat, ax, ← hm] at z
      exact m3 z) (by rw [sig_toNat]; omega) (by rw [sig_toNat]; omega) rfl h
  rw [sig_toNat, sig_toNat, ax, ← hm, ← hr] at key
  have r23 : r ≠ 2^23 := by intro z; rw [z] at key; exact gap_first m2 key
  obtain ⟨sl, sh⟩ := gap_sums q1 q2 hr r23
  -- The two midpoints next to the quotient.
  have low : cut (q.toNat-1) ≤ 2^19/(m:ℝ) := by
    rcases (N.2 (q.toNat-1) (by omega)).mp (by omega) with l | l
    · exact l.le
    · exact l.1.le
  have high : 2^19/(m:ℝ) ≤ cut q.toNat := by
    have t := mt (N.2 q.toNat (by omega)).mpr (Nat.lt_irrefl _)
    rw [not_or, not_lt] at t
    exact t.1
  have form (i A : ℕ) (e : value F.n i + value F.n (i+1) = A*2^121) : cut i = (A:ℝ)/2^29 := by
    rw [show cut i = ((value F.n i + value F.n (i+1) : ℕ) : ℝ)/2^150 from rfl, e]
    push_cast; rw [div_eq_div_iff (by positivity) (by positivity)]; ring
  have cl := form _ _ sl
  rw [cl, le_div_iff₀ M0, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at low
  rw [form _ _ sh, div_le_iff₀ M0, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at high
  have p : (2:ℝ)^19*2^29 = ((2^48 : ℕ) : ℝ) := by norm_num
  rw [p] at low high
  have low : (2*r-1)*m ≤ 2^48 := by exact_mod_cast low
  have high : 2^48 ≤ (2*r+1)*m := by exact_mod_cast high
  have r0 : 2*r + 1 = 2*r - 1 + 2 := by omega
  rw [r0, Nat.add_mul] at high
  rw [Nat.mul_comm] at key
  have eq := gap_unique m2 key low high
  refine ⟨q.toNat - 1, ?_⟩
  rw [cl, eq_comm, div_mul_eq_mul_div, div_eq_div_iff M0.ne' (by positivity)]
  have e : ((2*r-1 : ℕ) : ℝ)*m + 1 = ((2^48 : ℕ) : ℝ) := by exact_mod_cast eq
  have e : ((2*r-1 : ℕ) : ℝ)*m = 2^48 - 1 := by rw [← p] at e; norm_num at e ⊢; linarith
  rw [e]; norm_num

/-- **`-34 < x ≤ -30`** for an input that is far from the midpoints. -/
theorem below_rounds {x : W} (fx : finite x) (neg : 2^31 ≤ x.toNat) (h0 : x.toNat % 2^31 ≠ 0) (h : real x ≤ -30)
    (apart : ∀ i, exp (real x)*(1/(-real x)) < |ratio (real x) - cut i|) : Nearest (ratio (real x)) (below x) := by
  have h2 : x.toNat % 2^31 < 0x7f800000 := by have := fx; unfold finite at this; rwa [F_sign, F_inf] at this
  have N := nearest_inverse neg h0 h2
  have P : 0 < 1/(-real x) := one_div_pos.mpr (by linarith)
  have E := exp_pos (real x)
  have e : ratio (real x) = 1/(-real x) - exp (real x)*(1/(-real x)) := by rw [ratio_flip _ (by linarith)]; ring
  have N' := nearest_of_far N (Y := ratio (real x)) (δ := exp (real x)*(1/(-real x))) (by
    rw [e, sub_sub_cancel, abs_of_pos (by positivity)]) apart
  unfold AsIf.Exprel.below
  suffices a : adjust x (fdiv (fneg 0x3f800000#32) x) = fdiv (fneg 0x3f800000#32) x by rwa [a]
  by_cases c : real x ≤ -32
  · exact adjust_below fx c _
  have c := not_le.mp c
  unfold adjust
  rw [flt_real limit_word.1 fx, limit_word.2, decide_eq_true c, Bool.true_and]
  cases g : (asif_mc_recip_gap (asif_mc_sig (x &&& 0x7fffffff#32)) (fdiv (fneg 0x3f800000#32) x) 0#32 == 1#32)
  · rw [cond_f]
  exfalso
  have T : (0:ℝ) < 2^149 := by positivity
  have ab : |real x| = -real x := abs_of_neg (by linarith)
  have code := Hypot1.abs_code x
  rw [ab] at code
  have r1 : 0x41f00000 ≤ x.toNat % 2^31 := by
    by_contra n
    have a : value F.n (x.toNat % 2^31) < value F.n 0x41f00000 := by
      refine Nat.lt_of_le_of_ne (value_le.mpr (by omega)) fun z => ?_
      have := value_le |>.mp (le_of_eq z.symm)
      omega
    rw [show value F.n 0x41f00000 = 30*2^149 by decide +kernel] at a
    have : -real x < 30 := by rw [code, div_lt_iff₀ T]; exact_mod_cast a
    linarith
  have r2 : x.toNat % 2^31 < 0x42000000 := by
    by_contra n
    have a : value F.n 0x42000000 ≤ value F.n (x.toNat % 2^31) := value_le.mpr (by omega)
    rw [show value F.n 0x42000000 = 32*2^149 by decide +kernel] at a
    have : 32 ≤ -real x := by rw [code, le_div_iff₀ T]; exact_mod_cast a
    linarith
  obtain ⟨i, hi⟩ := gap_midpoint r1 r2 (by rw [ab]; exact N) (eq_of_beq g)
  have := apart i
  rw [hi, ab, e] at this
  have big : 1/2^48 ≤ exp (real x) := by
    have l := ln2_bounds
    have : (1:ℝ)/2^48 = exp (-(log 2*(48:ℕ))) := by rw [exp_neg, exp_mul, exp_log (by norm_num), rpow_natCast, one_div]
    rw [this]
    exact exp_le_exp.mpr (by push_cast; norm_num at l ⊢; linarith [l.1])
  rw [show 1/(-real x) - exp (real x)*(1/(-real x)) - 1/(-real x)*(1 - 1/2^48) = -((exp (real x) - 1/2^48)*(1/(-real x))) by ring,
    abs_neg, abs_of_nonneg (mul_nonneg (by linarith) P.le)] at this
  have : (exp (real x) - 1/2^48)*(1/(-real x)) ≤ exp (real x)*(1/(-real x)) := by gcongr; linarith [show (0:ℝ) < 1/2^48 by positivity]
  linarith

/-- **`x ≤ -34`**: no midpoint lies between `(e^x - 1)/x` and `-1/x`. -/
theorem low_rounds {x : W} (fx : finite x) (neg : 2^31 ≤ x.toNat) (h0 : x.toNat % 2^31 ≠ 0) (h : real x ≤ -34) :
    Nearest (ratio (real x)) (below x) := by
  have T : (0:ℝ) < 2^149 := by positivity
  have h2 : x.toNat % 2^31 < 0x7f800000 := by have := fx; unfold finite at this; rwa [F_sign, F_inf] at this
  have N := nearest_inverse neg h0 h2
  have A : 0 < -real x := by linarith
  have P : 0 < 1/(-real x) := one_div_pos.mpr A
  have E := exp_pos (real x)
  have e : ratio (real x) = 1/(-real x) - exp (real x)*(1/(-real x)) := by rw [ratio_flip _ (by linarith)]; ring
  have small : exp (real x) < 1/2^49 := by
    have l := ln2_bounds
    have : (1:ℝ)/2^49 = exp (-(log 2*(49:ℕ))) := by rw [exp_neg, exp_mul, exp_log (by norm_num), rpow_natCast, one_div]
    rw [this]
    exact exp_lt_exp.mpr (by push_cast; norm_num at l ⊢; linarith [l.2])
  unfold AsIf.Exprel.below
  rw [adjust_below fx (by linarith)]
  obtain ⟨n, s, vx, n24, -, s253⟩ := mantissa fx
  have ab : |real x| = -real x := abs_of_neg (by linarith)
  have shape : -real x = (n:ℝ)*2^s/2^149 := by
    rw [← ab]; unfold real; rw [abs_div, abs_int, vx, abs_of_pos T]; push_cast; ring
  have n0 : 0 < n := by
    by_contra z
    rw [show n = 0 by omega] at shape
    simp at shape; linarith
  have top : -real x < 2^149 := by
    rw [shape, div_lt_iff₀ T]
    calc (n:ℝ)*2^s ≤ 2^24*2^253 := by
          have : (n:ℝ) ≤ 2^24 := by exact_mod_cast n24.le
          gcongr; norm_num
      _ < _ := by norm_num
  refine nearest_same N fun i => ?_
  have far := inverse_apart n0 n24 shape top i
  have back : cut i = cut i*(-real x)*(1/(-real x)) := by rw [mul_assoc, mul_one_div_cancel A.ne', mul_one]
  generalize cut i*(-real x) = B at far back
  rw [e, back]
  rcases le_total B 1 with c | c
  · rw [abs_of_nonpos (by linarith)] at far
    left
    constructor
    · exact mul_lt_of_lt_one_left P (by linarith [show (0:ℝ) < 1/2^49 by positivity])
    · rw [show 1/(-real x) - exp (real x)*(1/(-real x)) = (1 - exp (real x))*(1/(-real x)) by ring]
      exact mul_lt_mul_of_pos_right (by linarith) P
  · rw [abs_of_nonneg (by linarith)] at far
    right
    have : 1/(-real x) < B*(1/(-real x)) := lt_mul_of_one_lt_left P (by linarith [show (0:ℝ) < 1/2^49 by positivity])
    exact ⟨this, by linarith [mul_pos E P]⟩

/-- The branch for `x ≤ -30`. -/
theorem low_form {x : W} (fx : finite x) (neg : 2^31 ≤ x.toNat) (h : real x ≤ -30) :
    cond (decide (x.toNat % 2^31 < 0x3d000000)) (near x) (outcome x) = below x := by
  have T : (0:ℝ) < 2^149 := by positivity
  have big : ¬ x.toNat % 2^31 < 0x3d000000 := by
    intro m
    have a : value F.n (x.toNat % 2^31) ≤ value F.n 0x3d000000 := value_le.mpr (by omega)
    rw [show value F.n 0x3d000000 = 2^144 by decide +kernel] at a
    have : |real x| ≤ 1 := by
      rw [Hypot1.abs_code, div_le_one T]
      calc (value F.n (x.toNat % 2^31) : ℝ) ≤ ((2^144 : ℕ) : ℝ) := by exact_mod_cast a
        _ ≤ _ := by push_cast; norm_num
    rw [abs_of_neg (by linarith)] at this; linarith
  rw [decide_eq_false big, cond_f, outcome, AsIf.Alg.sign_test, decide_eq_true neg, fle_real fx thirty_neg.1,
    thirty_neg.2, decide_eq_true h]
  rfl

/-! ### All inputs outside the table -/

theorem enough_sound {neg : Bool} {g a b r : ℕ} (h : AsIf.Exprel.enough neg g a b r = true) {X : ℝ}
    (Xa : (a:ℝ)/2^g ≤ |X|) (Xb : |X| ≤ (b:ℝ)/2^g) :
    (28 < g → 2 ≤ (r:ℝ)/2^32) ∧
    (g ≤ 28 → 30*2^g ≤ a → (cond neg 26.5 (50.6 + 2.2*|X|) : ℝ) ≤ (r:ℝ)/2^32 ∨
      (32 ≤ |X| ∧ (cond neg 3.6 (27.8 + 2.2*|X|) : ℝ) ≤ (r:ℝ)/2^32)) ∧
    (g ≤ 28 → a < 30*2^g → (cond neg ((18.011 + 2.15*|X|)*(1/(|X| + |X|^2/2)) + 8.2)
      ((18.011 + 2.15*|X|)*(1 + 1/|X|) + 8.2) : ℝ) ≤ (r:ℝ)/2^32) := by
  have T : (0:ℝ) < 2^32 := by positivity
  have G : (0:ℝ) < 2^g := by positivity
  have A : 0 < a → (0:ℝ) < a := fun h => by exact_mod_cast h
  unfold AsIf.Exprel.enough at h
  refine ⟨fun c => ?_, fun c d => ?_, fun c d => ?_⟩
  · rw [Nat.ble_eq_true_of_le c, cond_t, Nat.ble_eq] at h
    rw [le_div_iff₀ T]; exact_mod_cast h
  · have n : Nat.ble 29 g = false := by
      cases z : Nat.ble 29 g
      · rfl
      · have := Nat.le_of_ble_eq_true z; omega
    rw [n, cond_f, Nat.ble_eq_true_of_le d, cond_t] at h
    have far (z : 32*2^g ≤ a) : 32 ≤ |X| := by
      refine le_trans ?_ Xa
      rw [le_div_iff₀ G]; exact_mod_cast z
    cases neg
    · rw [cond_f, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq, Nat.ble_eq] at h
      have key {c : ℕ} (z : (c*2^g + 22*b)*2^32 ≤ 10*2^g*r) : (c:ℝ)/10 + 2.2*|X| ≤ (r:ℝ)/2^32 := by
        have z : ((c:ℝ)*2^g + 22*b)*2^32 ≤ 10*2^g*r := by exact_mod_cast z
        refine le_trans (b := (c:ℝ)/10 + 2.2*(b/2^g)) (by gcongr) ?_
        rw [show (c:ℝ)/10 + 2.2*(b/2^g) = (c*2^g + 22*b)/(10*2^g) by field_simp; ring, div_le_div_iff₀ (by positivity) T]
        linarith
      simp only [Bool.cond_false]
      rcases h with z | ⟨z, w⟩
      · left; have := key z; norm_num at this ⊢; linarith
      · right; refine ⟨far z, ?_⟩; have := key w; norm_num at this ⊢; linarith
    · rw [cond_t, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq, Nat.ble_eq] at h
      simp only [Bool.cond_true]
      rcases h with z | ⟨z, w⟩
      · left
        rw [le_div_iff₀ T]
        have z : (53*2^32 : ℝ) ≤ 2*r := by exact_mod_cast z
        linarith
      · right
        refine ⟨far z, ?_⟩
        rw [le_div_iff₀ T]
        have w : (18*2^32 : ℝ) ≤ 5*r := by exact_mod_cast w
        linarith
  · have n : Nat.ble 29 g = false := by
      cases z : Nat.ble 29 g
      · rfl
      · have := Nat.le_of_ble_eq_true z; omega
    have n' : Nat.ble (30*2^g) a = false := by
      cases z : Nat.ble (30*2^g) a
      · rfl
      · have := Nat.le_of_ble_eq_true z; omega
    rw [n, cond_f, n', cond_f] at h
    have a0 : 0 < a := by
      rcases Nat.eq_zero_or_pos a with z | z
      · exfalso
        rw [z] at h
        cases neg
        · rw [cond_f, Nat.ble_eq, show 1000*2^g*0*r = 0 by simp] at h
          have P : 0 < ((18011*2^g + 2150*b)*(0 + 2^g) + 8200*2^g*0)*2^32 := by positivity
          exact absurd h (Nat.not_le.mpr P)
        · rw [cond_t, Nat.ble_eq, show 1000*(2*0*2^g + 0*0)*r = 0 by simp] at h
          have P : 0 < ((18011*2^g + 2150*b)*(2*2^g) + 8200*(2*0*2^g + 0*0))*2^32 := by positivity
          exact absurd h (Nat.not_le.mpr P)
      · exact z
    have A := A a0
    have Y : (0:ℝ) < a/2^g := by positivity
    have X0 : 0 < |X| := lt_of_lt_of_le Y Xa
    cases neg
    · rw [cond_f, Nat.ble_eq] at h
      have h : ((18011*2^g + 2150*b)*(a + 2^g) + 8200*2^g*a)*2^32 ≤ (1000*2^g*a*r : ℝ) := by exact_mod_cast h
      simp only [Bool.cond_false]
      refine le_trans (b := (18.011 + 2.15*((b:ℝ)/2^g))*(1 + 1/((a:ℝ)/2^g)) + 8.2) (by gcongr) ?_
      generalize (2:ℝ)^g = H at *
      rw [show (18.011 + 2.15*((b:ℝ)/H))*(1 + 1/((a:ℝ)/H)) + 8.2 = ((18011*H + 2150*b)*(a + H) + 8200*H*a)/(1000*H*a) by
        field_simp; ring, div_le_div_iff₀ (by positivity) T]
      linarith
    · rw [cond_t, Nat.ble_eq] at h
      have h : ((18011*2^g + 2150*b)*(2*2^g) + 8200*(2*a*2^g + a*a))*2^32 ≤ (1000*(2*a*2^g + a*a)*r : ℝ) := by exact_mod_cast h
      simp only [Bool.cond_true]
      refine le_trans (b := (18.011 + 2.15*((b:ℝ)/2^g))*(1/((a:ℝ)/2^g + ((a:ℝ)/2^g)^2/2)) + 8.2) (by gcongr) ?_
      generalize (2:ℝ)^g = H at *
      rw [show (18.011 + 2.15*((b:ℝ)/H))*(1/((a:ℝ)/H + (a/H)^2/2)) + 8.2 =
        ((18011*H + 2150*b)*(2*H) + 8200*(2*a*H + a*a))/(1000*(2*a*H + a*a)) by field_simp; ring, div_le_div_iff₀ (by positivity) T]
      linarith

theorem power_30 : 2^48 ≤ 26.36*(exp 30 - 1) ∧ 2^48 ≤ 3.57*(exp 32 - 1) := by
  have p (n : ℕ) : 2.7182818283^n ≤ exp (n:ℝ) := by
    rw [show (n:ℝ) = 1*(n:ℕ) by norm_num, exp_mul, rpow_natCast]
    gcongr; exact exp_one_gt_d9.le
  have a := p 30
  have b := p 32
  norm_num at a b ⊢
  constructor <;> linarith

/-- **`2^-25 ≤ |x|` up to the ends of the range**, without the table. -/
theorem ordinary_rounds {x : W} (fx : finite x) (h1 : 0x33000000 ≤ x.toNat % 2^31) (h2 : x.toNat % 2^31 < 0x42ba999a)
    (low : -34 < real x) (soft : x ∉ AsIf.Exprel.hardWords) :
    Nearest (ratio (real x)) (cond (decide (x.toNat % 2^31 < 0x3d000000)) (near x) (outcome x)) := by
  have T : (0:ℝ) < 2^149 := by positivity
  obtain ⟨g, s, hg, hs, sg, s1, s2, e, w⟩ := AsIf.Exp.word_at (x := x) (by omega) (by omega)
  have hX := word_real (by omega) e
  obtain ⟨Z1, Z2⟩ := scale_bounds hX (by omega) (by omega)
  have G : (0:ℝ) < 2^g := by positivity
  have sr := Expm1.sign_word hX
  have code := Hypot1.abs_code x
  -- The span.
  obtain ⟨r, mem, rg, rlo, rhi⟩ : ∃ r ∈ AsIf.Exprel.spans, r.g = g ∧ r.lo ≤ s ∧ s < r.hi := by
    rcases lt_or_ge s 0 with n | n
    · have : x.toNat % 2^31 < 0x42080000 := by
        by_contra m
        have a : value F.n 0x42080000 ≤ value F.n (x.toNat % 2^31) := value_le.mpr (by omega)
        rw [show value F.n 0x42080000 = 34*2^149 by decide +kernel] at a
        have : 34 ≤ |real x| := by rw [code, le_div_iff₀ T]; exact_mod_cast a
        rw [abs_of_neg (sr.mpr n)] at this; linarith
      exact coverOk_sound AsIf.Exprel.spans_cover.2 h1 this hg (by rw [cond_t]; omega)
    · exact coverOk_sound AsIf.Exprel.spans_cover.1 h1 h2 hg (by rw [cond_f]; omega)
  obtain ⟨swept, points⟩ := AsIf.Exprel.all_spans r mem
  have fit := List.all_eq_true.mp AsIf.Exprel.spans_fit r mem
  simp only [AsIf.Exprel.spanFits, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Nat.ble_eq, Nat.blt_eq] at fit
  obtain ⟨⟨⟨⟨sound, g17⟩, sides⟩, hrel⟩, side⟩ := fit
  subst rg
  have neg : r.lo < 0 ↔ real x < 0 := by
    rw [sr]
    constructor
    · intro h; have := sides.mp h; omega
    · intro h; omega
  have branch : decide (29 ≤ r.g) = decide (x.toNat % 2^31 < 0x3d000000) := decide_eq_decide.mpr (by omega)
  have same : decide (r.lo < 0) = decide (real x < 0) := decide_eq_decide.mpr neg
  rw [same] at hrel
  rw [branch] at points
  have R := ratio_pos (real x)
  by_cases sk : (s - r.lo).toNat ∈ r.skip
  · have ok := of_pointRange points sk rlo rhi
    rw [AsIf.Sigmoid1.pointOk, forceWord_eq, w, Bool.or_eq_true] at ok
    have ok := ok.resolve_left (fun c => soft (List.contains_iff_mem.mp c))
    exact point_nearest (exprel_makes 1 12) (AsIf.Exprel.branchF_sound ok) hX trivial
  obtain ⟨-, apart⟩ := span_far (exprel_makes r.n r.n) sound swept rlo rhi sk hX trivial
  -- The sizes.
  obtain ⟨a, ha⟩ : ∃ a, a = min r.lo.natAbs (r.hi-1).natAbs := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = max r.lo.natAbs (r.hi-1).natAbs := ⟨_, rfl⟩
  rw [← ha, ← hb] at hrel side
  have mags : a ≤ s.natAbs ∧ s.natAbs ≤ b := by omega
  have size : |real x| *2^r.g = (s.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs, ← hX, abs_mul, abs_of_pos G]
  have Xa : (a:ℝ)/2^r.g ≤ |real x| := by rw [div_le_iff₀ G, size]; exact_mod_cast mags.1
  have Xb : |real x| ≤ (b:ℝ)/2^r.g := by rw [le_div_iff₀ G, size]; exact_mod_cast mags.2
  have x0 : 0 < |real x| := lt_of_lt_of_le (by positivity) Z1
  have xn : real x ≠ 0 := abs_pos.mp x0
  have sgn : 2^31 ≤ x.toNat ↔ real x < 0 := by rw [sr]; omega
  suffices main : (real x ≤ -30 ∧ Nearest (ratio (real x)) (below x)) ∨ -30 < real x ∧
      ∃ V, Nearest V (cond (decide (x.toNat % 2^31 < 0x3d000000)) (near x) (outcome x)) ∧
        |V - ratio (real x)| ≤ (r.rel:ℝ)/2^32/2^48*ratio (real x) by
    rcases main with ⟨h, N⟩ | ⟨h, V, N, near⟩
    · rw [low_form fx (sgn.mpr (by linarith)) h]; exact N
    · exact nearest_of_far N (near.trans (le_of_eq (by rw [div_div, ← pow_add]))) apart
  obtain ⟨E1, E2, E3⟩ := enough_sound hrel Xa Xb
  by_cases small : x.toNat % 2^31 < 0x3d000000
  · -- The series.
    have g29 : 28 < r.g := by omega
    have top : |real x| ≤ 1/2^5 := by
      refine Z2.trans ?_
      calc (2:ℝ)^24/2^r.g ≤ 2^24/2^29 := by gcongr <;> [norm_num; omega]
        _ = _ := by norm_num
    have bot : 1/2^25 ≤ |real x| := by
      refine le_trans ?_ Z1
      calc (1:ℝ)/2^25 = 2^23/2^48 := by norm_num
        _ ≤ _ := by gcongr; norm_num; omega
    right
    refine ⟨by linarith [(abs_le.mp top).1, show -(30:ℝ) < -(1/2^5) by norm_num], ?_⟩
    rw [decide_eq_true small, cond_t]
    obtain ⟨V, N, h⟩ := near_value fx bot top
    refine ⟨V, N, h.trans ?_⟩
    have := E1 g29
    gcongr
  have g28 : r.g ≤ 28 := by omega
  have bot : 1/2^5 ≤ |real x| := by
    refine le_trans ?_ Z1
    calc (1:ℝ)/2^5 = 2^23/2^28 := by norm_num
      _ ≤ _ := by gcongr; norm_num
  rw [decide_eq_false small, cond_f]
  have thirty : 30*2^r.g ≤ a ∧ 30 ≤ |real x| ∨ a < 30*2^r.g ∧ |real x| < 30 := by
    rcases side with c | c
    · left
      refine ⟨c, le_trans ?_ Xa⟩
      rw [le_div_iff₀ G]; exact_mod_cast c
    · right
      refine ⟨by omega, lt_of_le_of_lt Xb ?_⟩
      rw [div_lt_iff₀ G]; exact_mod_cast c
  rcases thirty with ⟨c, big⟩ | ⟨c, big⟩
  · -- From 30 on.
    have E := E2 g28 c
    by_cases m : real x < 0
    · left
      have ab := abs_of_neg m
      rw [ab] at big
      rw [decide_eq_true m, Bool.cond_true, Bool.cond_true, ab] at E
      have h30 : real x ≤ -30 := by linarith
      refine ⟨h30, below_rounds fx (sgn.mpr m) (by omega) h30 fun i => lt_of_le_of_lt ?_ (apart i)⟩
      have P : 0 < 1/(-real x) := one_div_pos.mpr (by linarith)
      have Ep := exp_pos (real x)
      have key {ρ t : ℝ} (hρ : 2^48 ≤ ρ*(exp t - 1)) (ht : t ≤ -real x) (r0 : 0 < ρ) (le : ρ ≤ (r.rel:ℝ)/2^32) :
          exp (real x)*(1/(-real x)) ≤ (r.rel:ℝ)/2^80*ratio (real x) := by
        rw [show ratio (real x) = (1 - exp (real x))*(1/(-real x)) by rw [ratio_flip _ xn]; ring, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ P.le
        have a := exp_le_exp.mpr ht
        have b : exp (real x)*exp (-real x) = 1 := by rw [← exp_add]; simp
        have c : 2^48*exp (real x) ≤ ρ*(1 - exp (real x)) := by
          have : 2^48 ≤ ρ*(exp (-real x) - 1) := hρ.trans (by gcongr)
          calc 2^48*exp (real x) ≤ ρ*(exp (-real x) - 1)*exp (real x) := by gcongr
            _ = ρ*(exp (real x)*exp (-real x) - exp (real x)) := by ring
            _ = _ := by rw [b]
        have l : 0 < 1 - exp (real x) := by linarith [exp_lt_one_iff.mpr m]
        have d : ρ*(1 - exp (real x)) ≤ (r.rel:ℝ)/2^32*(1 - exp (real x)) := by gcongr
        rw [show (r.rel:ℝ)/2^80 = (r.rel:ℝ)/2^32/2^48 by rw [div_div, ← pow_add], div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        linarith
      rcases E with E | ⟨far32, E⟩
      · exact key power_30.1 big (by norm_num) (le_trans (by norm_num) E)
      · exact key power_30.2 far32 (by norm_num) (le_trans (by norm_num) E)
    · right
      have ab := abs_of_nonneg (not_lt.mp m)
      rw [ab] at big
      rw [decide_eq_false m, Bool.cond_false, Bool.cond_false, ab] at E
      refine ⟨by linarith, ?_⟩
      have top : real x ≤ 94 := by
        rw [← ab, code, div_le_iff₀ T]
        have a : value F.n (x.toNat % 2^31) ≤ value F.n 0x42bc0000 := value_le.mpr (by omega)
        rw [show value F.n 0x42bc0000 = 94*2^149 by decide +kernel] at a
        exact_mod_cast a
      have I := core_word fx (by rw [ab]; linarith)
      have form : outcome x = asif_mc_scale_df_pow2 (asif_df_div (asif_exp_df_scaled ⟨x, 0#32⟩).1 ⟨x, 0x00000000#32⟩)
          (asif_exp_df_scaled ⟨x, 0#32⟩).2 := by
        unfold outcome far
        rw [AsIf.Alg.sign_test, decide_eq_false (fun h => m (sgn.mp h)), Bool.false_and, cond_f, Bool.not_false, Bool.true_and,
          fle_real thirty_pos.1 fx, thirty_pos.2, decide_eq_true big, cond_t]
      rw [form]
      have key {ρ t : ℝ} (hρ : 2^48 ≤ ρ*(exp t - 1)) (ht : t ≤ real x) (r0 : 0 < ρ) (r1 : ρ ≤ 30)
          (le : 24.12 + 2.15*real x + ρ ≤ (r.rel:ℝ)/2^32) : ∃ V, Nearest V (asif_mc_scale_df_pow2
            (asif_df_div (asif_exp_df_scaled ⟨x, 0#32⟩).1 ⟨x, 0x00000000#32⟩) (asif_exp_df_scaled ⟨x, 0#32⟩).2) ∧
          |V - ratio (real x)| ≤ (r.rel:ℝ)/2^32/2^48*ratio (real x) := by
        have a := exp_le_exp.mpr ht
        obtain ⟨V, N, h⟩ := far_value fx I big top r0.le r1 (hρ.trans (by gcongr))
        exact ⟨V, N, h.trans (by gcongr)⟩
      rcases E with E | ⟨far32, E⟩
      · exact key power_30.1 big (by norm_num) (by norm_num) (le_trans (by norm_num; linarith) E)
      · exact key power_30.2 far32 (by norm_num) (by norm_num) (le_trans (by norm_num; linarith) E)
  · -- Below 30.
    have E := E3 g28 c
    obtain ⟨b1, b2⟩ := abs_lt.mp big
    right
    refine ⟨b1, ?_⟩
    have I := core_word fx (big.le.trans (by norm_num))
    have form : outcome x = fadd (middle x (asif_exp_df_scaled ⟨x, 0#32⟩).1 (asif_exp_df_scaled ⟨x, 0#32⟩).2).hi
        (middle x (asif_exp_df_scaled ⟨x, 0#32⟩).1 (asif_exp_df_scaled ⟨x, 0#32⟩).2).lo := by
      unfold outcome far
      rw [fle_real fx thirty_neg.1, thirty_neg.2, decide_eq_false (by linarith), Bool.and_false, cond_f,
        fle_real thirty_pos.1 fx, thirty_pos.2, decide_eq_false (by linarith), Bool.and_false, cond_f]
    rw [form]
    have key {K : ℝ} (K0 : exp (real x) ≤ K*|exp (real x) - 1|) (K1 : K ≤ 33)
        (le : (18.011 + 2.15*|real x|)*K + 8.2 ≤ (r.rel:ℝ)/2^32) : ∃ V, Nearest V
          (fadd (middle x (asif_exp_df_scaled ⟨x, 0#32⟩).1 (asif_exp_df_scaled ⟨x, 0#32⟩).2).hi
            (middle x (asif_exp_df_scaled ⟨x, 0#32⟩).1 (asif_exp_df_scaled ⟨x, 0#32⟩).2).lo) ∧
        |V - ratio (real x)| ≤ (r.rel:ℝ)/2^32/2^48*ratio (real x) := by
      obtain ⟨V, N, h⟩ := middle_value fx I bot big.le K0 K1
      refine ⟨V, N, h.trans ?_⟩
      gcongr
      refine le_trans ?_ le
      rw [show (18.012 + 2.15*|real x|)*K = (18.011 + 2.15*|real x|)*K + 0.001*K by ring]
      linarith
    by_cases m : real x < 0
    · rw [decide_eq_true m, Bool.cond_true] at E
      have ab := abs_of_neg m
      refine key (grow_neg m) ?_ (by rw [ab] at E ⊢; exact E)
      rw [ab] at bot
      have : 1/2^5 ≤ -real x + (-real x)^2/2 := by linarith [sq_nonneg (-real x)]
      calc 1/(-real x + (-real x)^2/2) ≤ 1/(1/2^5) := one_div_le_one_div_of_le (by positivity) this
        _ ≤ _ := by norm_num
    · rw [decide_eq_false m, Bool.cond_false] at E
      have p : 0 < real x := lt_of_le_of_ne (not_lt.mp m) xn.symm
      have ab := abs_of_pos p
      refine key (grow_pos p) ?_ (by rw [ab] at E ⊢; exact E)
      rw [ab] at bot
      have : 1/real x ≤ 1/(1/2^5) := one_div_le_one_div_of_le (by positivity) bot
      norm_num at this ⊢; linarith

/-- The inputs of the table. -/
theorem hard_rounds {x : W} (h : x ∈ AsIf.Exprel.hardWords) : Nearest (ratio (real x)) (as_if_exprelf_cr x) := by
  have ok := List.all_eq_true.mp AsIf.Exprel.entries_ok x h
  unfold AsIf.Sigmoid1.hardOk at ok
  extract_lets g m s at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at ok
  exact point_nearest (exprel_makes 1 12) ok.2 (word_real ok.1.2 ok.1.1) trivial

theorem nearest_unique {v : ℝ} {a b : W} (A : Nearest v a) (B : Nearest v b) : a = b := by
  apply BitVec.eq_of_toNat_eq
  rcases Nat.lt_trichotomy a.toNat b.toNat with h | h | h
  · have i := lt_of_lt_of_le h B.1
    exact absurd ((A.2 a.toNat i).mpr ((B.2 a.toNat i).mp h)) (lt_irrefl _)
  · exact h
  · have i := lt_of_lt_of_le h A.1
    exact absurd ((B.2 b.toNat i).mpr ((A.2 b.toNat i).mp h)) (lt_irrefl _)

/-- **`|x| < 2^-25`**: the result is 1. -/
theorem tiny_rounds {x : W} (h : x.toNat % 2^31 < 0x33000000) :
    Nearest (ratio (real x)) (fadd 0x3f800000#32 (fmul 0x3f000000#32 x)) := by
  have T : (0:ℝ) < 2^149 := by positivity
  have fx : finite x := by unfold finite; rw [F_sign, F_inf]; omega
  have s : |real x| < 1/2^25 := by
    rw [Hypot1.abs_code, div_lt_div_iff₀ T (by positivity)]
    have : value F.n (x.toNat % 2^31) ≤ value F.n 0x32ffffff := value_le.mpr (by omega)
    have : value F.n (x.toNat % 2^31) < 2^124 := lt_of_le_of_lt this (by decide +kernel)
    have : (value F.n (x.toNat % 2^31) : ℝ) < 2^124 := by exact_mod_cast this
    calc (value F.n (x.toNat % 2^31) : ℝ)*2^25 < 2^124*2^25 := by gcongr
      _ = _ := by norm_num
  have rh : real 0x3f000000#32 = 1/2 := (real_const (q := 1/2) (by decide +kernel)).trans (by norm_num)
  have m : |real 0x3f000000#32*real x| = |real x|/2 := by rw [rh, abs_mul, abs_of_pos (by norm_num)]; ring
  obtain ⟨fp, ep⟩ := mul_real (by unfold finite; decide : finite 0x3f000000#32) fx (by
    rw [m]; norm_num [-abs_nonneg] at s ⊢; linarith)
  have p := abs_near ep
  rw [m] at p
  have p : |real (fmul 0x3f000000#32 x)| < 1/2^25 := by norm_num [-abs_nonneg] at p s ⊢; linarith
  obtain ⟨p1, p2⟩ := abs_lt.mp p
  obtain ⟨f1, r1⟩ := one_word
  have N := nearest_sum f1 fp (by rw [r1]; intro z; norm_num at p1; linarith)
  rw [r1] at N
  have N : Nearest (1 + real (fmul 0x3f000000#32 x)) (fadd 0x3f800000#32 (fmul 0x3f000000#32 x)) := by
    rcases N with N | N
    · exact N.2
    · exact absurd N.1 (not_lt.mpr (by norm_num at p1; linarith))
  rw [nearest_unique N (AsIfReal.nearest_one (by linarith) (by norm_num at p2 ⊢; linarith))]
  have near := ratio_series (s.le.trans (by norm_num)) 0
  rw [show hor (real x) 0 2 = 1 from rfl] at near
  have near : |ratio (real x) - 1| < 1/2^25 := by
    refine lt_of_le_of_lt (near.trans (le_of_eq ?_)) s
    simp [Nat.factorial]
  obtain ⟨a, b⟩ := abs_lt.mp near
  exact AsIfReal.nearest_one (by linarith) (by norm_num at b ⊢; linarith)

theorem top_word : finite 0x42ba999a#32 ∧ real 0x42ba999a#32 = 12229018/2^17 :=
  ⟨by unfold finite; decide, (real_const (q := 12229018/2^17) (by decide +kernel)).trans (by norm_num)⟩

theorem nonzero {x : W} (h : x.toNat % 2^31 ≠ 0) : real x ≠ 0 := by
  have T : (0:ℝ) < 2^149 := by positivity
  have a : 0 < value F.n (x.toNat % 2^31) := by
    have := value_le (i := 1) (j := x.toNat % 2^31) |>.mpr (by omega)
    have : 0 < value F.n 1 := by decide +kernel
    omega
  rw [← abs_pos, Hypot1.abs_code]
  have : (0:ℝ) < value F.n (x.toNat % 2^31) := by exact_mod_cast a
  positivity

/-- **From 93.3 on** the function is above the largest finite number. -/
theorem high_rounds {X : ℝ} (h : 93.3 ≤ X) : Nearest (ratio X) 0x7f800000#32 := by
  refine AsIfReal.nearest_top ?_
  have X0 : 0 < X := by linarith
  rw [ratio_ne X0.ne', le_div_iff₀ X0]
  have a : 2.7182818283^93 ≤ exp (93:ℝ) := by
    rw [show (93:ℝ) = 1*(93:ℕ) by norm_num, exp_mul, rpow_natCast]
    gcongr; exact exp_one_gt_d9.le
  have b := add_one_le_exp (X - 93)
  have c : exp X = exp 93*exp (X - 93) := by rw [← exp_add]; congr 1; ring
  have d : 2.7182818283^93*(X - 93 + 1) ≤ exp X := by
    rw [c]; exact mul_le_mul a b (by linarith) (exp_pos _).le
  norm_num at d ⊢
  linarith

end AsIfReal.Exprel

namespace AsIfReal
open AsIf AsIf.Exprel AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real

set_option maxRecDepth 10000

/-- **`as_if_exprelf_cr` is correctly rounded.** For every finite input, subnormals and zeros included, the result is the
binary32 number nearest to `(e^x - 1)/x`, continued by 1 at 0, ties to even, with overflow to infinity. -/
theorem exprelf_correct {x : BitVec 32} (fx : finite x) :
    Nearest (if real x = 0 then 1 else (exp (real x) - 1)/real x) (as_if_exprelf_cr x) := by
  change Nearest (AsIfReal.Exprel.ratio (real x)) _
  have T : (0:ℝ) < 2^149 := by positivity
  have f := AsIf.Exp.fields fx
  have code := AsIfReal.Hypot1.abs_code x
  obtain ⟨fc, rc⟩ := AsIfReal.Exprel.top_word
  by_cases zero : x.toNat % 2^31 = 0
  · have z : real x = 0 := by
      have c := (val_code x).1
      rw [zero, show value F.n 0 = 0 by decide +kernel, Int.natAbs_eq_zero] at c
      unfold real; rw [c]; simp
    rw [unfolded, AsIf.Exprel.of_zero zero, z, AsIfReal.Exprel.ratio_zero]
    exact AsIfReal.nearest_one (by norm_num) (by norm_num)
  by_cases hard : x ∈ AsIf.Exprel.hardWords
  · exact AsIfReal.Exprel.hard_rounds hard
  rw [unfolded]
  have n := AsIfReal.Exprel.nonzero zero
  have sg : 2^31 ≤ x.toNat ↔ real x < 0 := by
    have v := val_code x
    constructor
    · intro h
      have : val x ≤ 0 := v.2.2 h
      refine lt_of_le_of_ne ?_ n
      unfold real
      exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast this) T.le
    · intro h
      by_contra m
      have : 0 ≤ val x := v.2.1 (by omega)
      have : 0 ≤ real x := by unfold real; exact div_nonneg (by exact_mod_cast this) T.le
      linarith
  by_cases hi : 12229018/2^17 ≤ real x
  · rw [AsIf.Exprel.of_high zero f (by by_contra m; norm_num at hi; linarith [sg.mp (by omega)])
      (by rw [Sigmoid1.fle_real fc fx, rc]; exact decide_eq_true hi)]
    exact AsIfReal.Exprel.high_rounds (by norm_num at hi ⊢; linarith)
  have hi' : x.toNat < 2^31 → fle 0x42ba999a#32 x = false := fun _ => by
    rw [Sigmoid1.fle_real fc fx, rc]; exact decide_eq_false hi
  by_cases tiny : x.toNat % 2^31 < 0x33000000
  · rw [AsIf.Exprel.of_tiny zero tiny hi']; exact AsIfReal.Exprel.tiny_rounds tiny
  rw [AsIf.Exprel.of_ordinary (by omega) f hi' hard]
  by_cases low : real x ≤ -34
  · have neg := sg.mpr (by linarith)
    rw [AsIfReal.Exprel.low_form fx neg (by linarith)]
    exact AsIfReal.Exprel.low_rounds fx neg zero low
  refine AsIfReal.Exprel.ordinary_rounds fx (by omega) ?_ (not_le.mp low) hard
  by_contra m
  have a : value F.n 0x42ba999a ≤ value F.n (x.toNat % 2^31) := value_le.mpr (by omega)
  rw [show value F.n 0x42ba999a = 12229018*2^132 by decide +kernel] at a
  have a : ((12229018*2^132 : ℕ) : ℝ) ≤ value F.n (x.toNat % 2^31) := by exact_mod_cast a
  have big : 12229018/2^17 ≤ |real x| := by
    rw [code, le_div_iff₀ T]
    refine le_trans (le_of_eq ?_) a
    push_cast; norm_num
  rcases abs_cases (real x) with c | c
  · exact hi (by rw [← c.1]; exact big)
  · rw [c.1] at big; norm_num at big; linarith

/-- The remaining inputs: `+inf` gives itself, `-inf` gives 0, and a NaN gives a NaN. -/
theorem exprelf_special : as_if_exprelf_cr 0x7f800000#32 = 0x7f800000#32 ∧ as_if_exprelf_cr 0xff800000#32 = 0#32 ∧
    ∀ x : BitVec 32, 0x7f800000 < x.toNat % 2^31 → 0x7f800000 < (as_if_exprelf_cr x).toNat % 2^31 := by
  refine ⟨by decide +kernel, by decide +kernel, fun x h => ?_⟩
  rw [unfolded, AsIf.Exprel.of_nan h]
  exact Hypot1.nan_add h

end AsIfReal
