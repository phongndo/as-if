import AsIfReal.E1Frac
import AsIf.MathCore.E1Const
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.MeanValue

/-!
The series of `E_1`. `E_1(x) + ln x - (x - x^2/4 + ...)` is constant up to the remainder of the series. Its value is
known from the continued fraction at 1, so nothing about Euler's constant is needed.
-/

namespace AsIfReal.E1
open Real Set

set_option maxRecDepth 10000

variable {x : ℝ}

/-- Term `n` of the series, by the recursion of the code. -/
noncomputable def tm : ℕ → ℝ → ℝ
  | 0, x => x
  | n+1, x => tm n x*(-x)*(n+1)/(n+2)^2

/-- The sum of the terms up to `n`. -/
noncomputable def pt : ℕ → ℝ → ℝ
  | 0, x => x
  | n+1, x => pt n x + tm (n+1) x

theorem tm_eq (n : ℕ) (x : ℝ) : tm n x = (-1)^n*x^(n+1)/((n+1)*(n+1).factorial) := by
  induction n with
  | zero => simp [tm]
  | succ n ih =>
    have f : ((n+1).factorial : ℝ) ≠ 0 := by exact_mod_cast (n+1).factorial_ne_zero
    have n1 : (n:ℝ)+1 ≠ 0 := by positivity
    have n2 : (n:ℝ)+2 ≠ 0 := by positivity
    have n3 : (n:ℝ)+1+1 ≠ 0 := by positivity
    rw [tm, ih, Nat.factorial_succ (n+1)]
    push_cast
    field_simp
    ring

theorem hasDerivAt_tm (n : ℕ) (x : ℝ) : HasDerivAt (tm n) ((-1)^n*x^n/(n+1).factorial) x := by
  have f : ((n+1).factorial : ℝ) ≠ 0 := by exact_mod_cast (n+1).factorial_ne_zero
  have n1 : (n:ℝ)+1 ≠ 0 := by positivity
  have h := ((hasDerivAt_pow (n+1) x).const_mul ((-1:ℝ)^n)).div_const (((n:ℝ)+1)*(n+1).factorial)
  rw [show tm n = fun t : ℝ => (-1:ℝ)^n*t^(n+1)/(((n:ℝ)+1)*(n+1).factorial) from funext fun t => tm_eq n t]
  refine h.congr_deriv ?_
  rw [Nat.add_sub_cancel]
  push_cast
  field_simp

theorem hasDerivAt_pt (hx : x ≠ 0) (n : ℕ) :
    HasDerivAt (pt n) ((1 - ∑ m ∈ Finset.range (n+2), (-x)^m/m.factorial)/x) x := by
  induction n with
  | zero =>
    refine (hasDerivAt_id x).congr_deriv ?_
    simp [Finset.sum_range_succ]
    field_simp
  | succ n ih =>
    refine (ih.add (hasDerivAt_tm (n+1) x)).congr_deriv ?_
    rw [Finset.sum_range_succ _ (n+2), show n+1+1 = n+2 from rfl, neg_pow x (n+2)]
    have f : ((n+2).factorial : ℝ) ≠ 0 := by exact_mod_cast (n+2).factorial_ne_zero
    field_simp
    ring

theorem exp_neg_near (x0 : 0 ≤ x) (x1 : x ≤ 5/4) :
    |exp (-x) - ∑ m ∈ Finset.range 19, (-x)^m/m.factorial| ≤ x^19/(19:ℕ).factorial*2 := by
  have n : ‖((-x : ℝ) : ℂ)‖ = x := by rw [Complex.norm_real, norm_neg, Real.norm_of_nonneg x0]
  have h := Complex.exp_bound' (x := ((-x : ℝ) : ℂ)) (n := 19) (by rw [n]; norm_num; linarith)
  rw [n] at h
  have e : Complex.exp ((-x : ℝ) : ℂ) - ∑ m ∈ Finset.range 19, ((-x : ℝ) : ℂ)^m/(m.factorial : ℂ) =
      ((exp (-x) - ∑ m ∈ Finset.range 19, (-x)^m/m.factorial : ℝ) : ℂ) := by push_cast; rfl
  rw [e, Complex.norm_real] at h
  exact h

/-- The constant of the series. It is `-γ` up to the first term left out. -/
noncomputable def c0 : ℝ := E1 1 - pt 17 1

/-- **The series.** -/
theorem series_near (x0 : 0 < x) (x1 : x ≤ 5/4) : |E1 x - (c0 - log x + pt 17 x)| ≤ 1.1/2^50 := by
  have d (t : ℝ) (ht : t ∈ Ioc (0:ℝ) (5/4)) : HasDerivWithinAt (fun t => E1 t + log t - pt 17 t)
      (((∑ m ∈ Finset.range 19, (-t)^m/m.factorial) - exp (-t))/t) (Ioc 0 (5/4)) t := by
    refine (((hasDerivAt ht.1).add (hasDerivAt_log ht.1.ne')).sub (hasDerivAt_pt ht.1.ne' 17)).hasDerivWithinAt.congr_deriv ?_
    have := ht.1.ne'
    rw [show 17+2 = 19 from rfl]
    field_simp
    ring
  have b (t : ℝ) (ht : t ∈ Ioc (0:ℝ) (5/4)) :
      ‖((∑ m ∈ Finset.range 19, (-t)^m/m.factorial) - exp (-t))/t‖ ≤ 1.1/2^50 := by
    have h := exp_neg_near ht.1.le ht.2
    rw [Real.norm_eq_abs, abs_div, abs_of_pos ht.1, abs_sub_comm, div_le_iff₀ ht.1]
    refine h.trans ?_
    have p : t^18 ≤ (5/4)^18 := pow_le_pow_left₀ ht.1.le ht.2 18
    have f : ((19:ℕ).factorial : ℝ) = 121645100408832000 := by norm_num [Nat.factorial]
    rw [f, show t^19/121645100408832000*2 = (t^18*(2/121645100408832000))*t by ring]
    refine mul_le_mul_of_nonneg_right ?_ ht.1.le
    exact (mul_le_mul_of_nonneg_right p (by norm_num)).trans (by norm_num)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le d b (convex_Ioc 0 (5/4))
    (show (1:ℝ) ∈ Ioc (0:ℝ) (5/4) by constructor <;> norm_num) (show x ∈ Ioc (0:ℝ) (5/4) from ⟨x0, x1⟩)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, log_one, add_zero] at h
  have s : |x - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have e : E1 x - (c0 - log x + pt 17 x) = E1 x + log x - pt 17 x - (E1 1 - pt 17 1) := by unfold c0; ring
  rw [e]
  exact h.trans ((mul_le_mul_of_nonneg_left s (by norm_num)).trans (by norm_num))

/-! ### The constant -/

theorem conv_sound (m i : ℕ) {a b c d : ℤ} {k : ℤ → ℤ → Bool} (ha : (a:ℝ) = num i 1) (hb : (b:ℝ) = num (i+1) 1)
    (hc : (c:ℝ) = den i 1) (hd : (d:ℝ) = den (i+1) 1) (ok : AsIf.E1.conv m i a b c d k = true) :
    ∃ b d : ℤ, (b:ℝ) = num (i+1+m) 1 ∧ (d:ℝ) = den (i+1+m) 1 ∧ k b d = true := by
  induction m generalizing i a b c d with
  | zero => exact ⟨b, d, hb, hd, ok⟩
  | succ m ih =>
    rw [AsIf.E1.conv, AsIf.Program.forceNat_eq, AsIf.EFT.Lane.forceInt_eq, AsIf.EFT.Lane.forceInt_eq] at ok
    obtain ⟨b', d', e1, e2, e3⟩ := ih (i+1) hb (by
      rw [show num (i+1+1) 1 = (1+2*i+3)*num (i+1) 1 - (i+1)^2*num i 1 from rfl, ← ha, ← hb]; push_cast; ring) hd (by
      rw [show den (i+1+1) 1 = (1+2*i+3)*den (i+1) 1 - (i+1)^2*den i 1 from rfl, ← hc, ← hd]; push_cast; ring) ok
    exact ⟨b', d', by rw [e1]; congr 1; omega, by rw [e2]; congr 1; omega, e3⟩

theorem fact_eq (n : ℕ) : AsIf.E1.fact n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [AsIf.E1.fact, ih, Nat.factorial_succ]

theorem G_one : (AsIf.E1.g0 : ℝ)/2^60 ≤ G 1 ∧ G 1 ≤ (AsIf.E1.g0 + 1 : ℝ)/2^60 + 1/2^56 := by
  obtain ⟨b, d, eb, ed, ok⟩ := conv_sound 127 0 (by simp [num]) (by simp [num]) (by simp [den]) (by norm_num [den]) AsIf.E1.conv_ok
  simp only [AsIf.E1.factN_eq, fact_eq, Nat.one_mul, Bool.and_eq_true, decide_eq_true_eq] at ok
  -- The factorial stays a variable, so that nothing evaluates it.
  obtain ⟨f, hf, fp⟩ : ∃ f : ℕ, f = Nat.factorial 128 ∧ 0 < f := ⟨_, rfl, Nat.factorial_pos _⟩
  rw [← hf] at ok
  obtain ⟨o1, o2, o3⟩ := ok
  obtain ⟨c1, c2⟩ := conv_near (x := 1) one_pos 127
  rw [show 0+1+127 = 127+1 from rfl] at eb ed
  have p := den_pos (x := 1) one_pos (127+1)
  have f0 : (0:ℝ) < f := Nat.cast_pos.mpr fp
  have g : gap 127 1 ≤ 1/2^56 := by
    unfold gap
    rw [show Nat.factorial (127+1) = f from hf.symm]
    rw [← ed] at p ⊢
    have h : (f:ℝ)*2^28 ≤ d := by
      have := (Int.cast_le (R := ℝ)).mpr o3
      rw [Int.cast_natCast, Nat.cast_mul, Nat.cast_pow] at this
      exact this
    rw [one_mul, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc (f:ℝ)^2*2^56 = ((f:ℝ)*2^28)^2 := by ring
      _ ≤ (d:ℝ)^2 := pow_le_pow_left₀ (by positivity) h 2
  rw [← eb, ← ed] at c1 c2
  rw [← ed] at p
  have o1 : (AsIf.E1.g0:ℝ)*d ≤ b*2^60 := by exact_mod_cast o1
  have o2 : (b:ℝ)*2^60 ≤ (AsIf.E1.g0+1)*d := by exact_mod_cast o2
  constructor
  · refine le_trans ?_ c1
    rw [div_le_div_iff₀ (by positivity) p]; exact o1
  · have : (b:ℝ)/d ≤ (AsIf.E1.g0 + 1 : ℝ)/2^60 := by rw [div_le_div_iff₀ p (by positivity)]; exact o2
    linarith

theorem exp_one : |exp (-1) - 424136118829305330/2^60| ≤ 1/2^59 := by
  have h := Real.exp_bound (x := -1) (by norm_num) (n := 22) (by norm_num)
  have s : (∑ m ∈ Finset.range 22, (-1:ℝ)^m/m.factorial) = 72289643288657479/196503623737344000 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [s] at h
  have b : |(-1:ℝ)|^22*((22:ℕ).succ/((22:ℕ).factorial*(22:ℕ))) ≤ 1/2^60 := by norm_num [Nat.factorial]
  have h := abs_le.mp (h.trans b)
  rw [abs_le]
  norm_num at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- The pair of the code for `-γ`. -/
theorem const_near : |c0 - (-9684072/2^24 + 14946938/2^51)| ≤ 1/2^51 := by
  obtain ⟨g1, g2⟩ := G_one
  have e := abs_le.mp exp_one
  have g0 : (AsIf.E1.g0:ℝ) = 687541698237981439 := by unfold AsIf.E1.g0; norm_num
  rw [g0] at g1 g2
  have p : pt 17 1 = 31243998155992054970143/39221709606134415360000 := by
    simp only [pt, tm]; norm_num
  have E : E1 1 = G 1*exp (-1) := G_eq 1
  have e1 : (424136118829305330/2^60 - 1/2^59 : ℝ) ≤ exp (-1) := by linarith [e.1]
  have e2 : exp (-1) ≤ (424136118829305330/2^60 + 1/2^59 : ℝ) := by linarith [e.2]
  have G0 : 0 ≤ G 1 := (G_pos one_pos).le
  have u := mul_le_mul g2 e2 (exp_pos _).le (by norm_num)
  have l := mul_le_mul g1 e1 (by norm_num) G0
  unfold c0
  rw [E, p, abs_le]
  norm_num at u l ⊢
  constructor <;> linarith

end AsIfReal.E1
