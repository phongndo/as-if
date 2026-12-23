import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Real.Pi.Bounds

/-!
The arctangent for the fast path of `atan2f`: its series for `|t| ≤ 1/8`, the values at `i/4`, and
the reduction of a quotient `n/d ≤ 1` to one of these points.
-/

namespace AsIfReal.Math64.Atan2
open Real

/-- The size of an approximation. -/
theorem size_of {x y e M N : ℝ} (h : |x - y| ≤ e) (m : |y| ≤ M) (le : M + e ≤ N) : |x| ≤ N := by
  have a := abs_le.mp h
  have b := abs_le.mp m
  rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]

theorem near_trans {x y z d e f : ℝ} (h1 : |x - y| ≤ d) (h2 : |y - z| ≤ e) (le : d + e ≤ f) :
    |x - z| ≤ f := by
  have a := abs_le.mp h1
  have b := abs_le.mp h2
  rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]

theorem lipschitz (a b : ℝ) : |arctan a - arctan b| ≤ |a - b| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := arctan) (C := 1) (s := Set.univ)
    (x := b) (y := a) (fun x _ => differentiableAt_arctan x) (fun x _ => by
      rw [Real.deriv_arctan, Real.norm_eq_abs, abs_of_pos (by positivity),
        div_le_one (by positivity)]
      linarith [sq_nonneg x]) convex_univ (Set.mem_univ _) (Set.mem_univ _)
  simpa [Real.norm_eq_abs] using h

/-- The first `n` terms of the series. -/
noncomputable def ser (n : ℕ) (r : ℝ) : ℝ := ∑ j ∈ Finset.range n, (-1)^j*(r^(2*j+1)/(2*j+1))

theorem series_pos {r : ℝ} (r0 : 0 ≤ r) (r1 : r < 1) (n : ℕ) :
    |arctan r - ser n r| ≤ r^(2*n+1)/(2*n+1) := by
  have s := Real.hasSum_arctan (x := r) (by rw [Real.norm_of_nonneg r0]; exact r1)
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, f = fun j : ℕ => r^(2*j+1)/(2*(j:ℝ)+1) := ⟨_, rfl⟩
  have e : (fun j : ℕ => (-1:ℝ)^j*r^(2*j+1)/((2*j+1 : ℕ) : ℝ)) = fun j => (-1)^j*f j := by
    funext j; rw [hf]; push_cast; ring
  rw [e] at s
  have anti : Antitone f := by
    refine antitone_nat_of_succ_le fun j => ?_
    rw [hf]
    dsimp only
    have p : r^(2*(j+1)+1) ≤ r^(2*j+1) := pow_le_pow_of_le_one r0 r1.le (by omega)
    have p0 : 0 ≤ r^(2*(j+1)+1) := pow_nonneg r0 _
    push_cast
    gcongr
    linarith
  have sum : Summable f := by
    refine s.summable.abs.congr fun j => ?_
    have : 0 ≤ f j := by rw [hf]; positivity
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg this]
  have b := alternating_series_error_bound f anti sum n
  rw [s.tsum_eq, hf] at b
  exact b

theorem ser_neg (n : ℕ) (r : ℝ) : ser n (-r) = -ser n r := by
  unfold ser
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(show Odd (2*j+1) from ⟨j, rfl⟩).neg_pow]
  ring

theorem series {r : ℝ} (r1 : |r| < 1) (n : ℕ) :
    |arctan r - ser n r| ≤ |r|^(2*n+1)/(2*n+1) := by
  have h := series_pos (abs_nonneg r) r1 n
  rcases le_or_gt 0 r with p | p
  · rw [abs_of_nonneg p] at h ⊢; exact h
  · rw [abs_of_neg p] at h ⊢
    rwa [arctan_neg, ser_neg, neg_sub_neg, abs_sub_comm] at h

/-- The factor of `t^3`. -/
noncomputable def poly (t : ℝ) : ℝ := t^2/5 - 1/3 +
  t^4*(t^2/9 - 1/7 + t^4*(t^2/13 - 1/11 + t^4*(-1/15)))

theorem series_poly {t : ℝ} (h : |t| < 1) : |arctan t - (t + t^3*poly t)| ≤ |t|^17/17 := by
  have s := series h 8
  have e : ser 8 t = t + t^3*poly t := by
    simp only [ser, Finset.sum_range_succ, Finset.sum_range_zero, poly]; push_cast; ring
  rw [e] at s
  refine s.trans (le_of_eq ?_)
  norm_num

/-! The values at the points of the table. -/

theorem sub_eq {a b : ℝ} (h : -1 < a*b) : arctan a - arctan b = arctan ((a - b)/(1 + a*b)) := by
  have := arctan_add (x := a) (y := -b) (by linarith)
  rw [arctan_neg] at this
  rw [sub_eq_add_neg, this]
  congr 1
  ring

theorem quarter : |arctan (1/4) - 0.2449786631268641541720824812| ≤ 1/10^19 := by
  have s := series_pos (r := 1/4) (by norm_num) (by norm_num) 17
  simp only [ser, Finset.sum_range_succ, Finset.sum_range_zero] at s
  rw [abs_le] at s ⊢
  norm_num at s ⊢
  constructor <;> linarith [s.1, s.2]

theorem third : |arctan (1/3) - 0.3217505543966421934014046143| ≤ 1/10^19 := by
  have s := series_pos (r := 1/3) (by norm_num) (by norm_num) 20
  simp only [ser, Finset.sum_range_succ, Finset.sum_range_zero] at s
  rw [abs_le] at s ⊢
  norm_num at s ⊢
  constructor <;> linarith [s.1, s.2]

theorem seventh : |arctan (1/7) - 0.1418970546041639228128517110| ≤ 1/10^19 := by
  have s := series_pos (r := 1/7) (by norm_num) (by norm_num) 12
  simp only [ser, Finset.sum_range_succ, Finset.sum_range_zero] at s
  rw [abs_le] at s ⊢
  norm_num at s ⊢
  constructor <;> linarith [s.1, s.2]

theorem half_eq : arctan (1/2) = π/4 - arctan (1/3) := by
  have := sub_eq (a := 1) (b := 1/3) (by norm_num)
  rw [arctan_one] at this
  rw [this]; norm_num

theorem three_quarters_eq : arctan (3/4) = π/4 - arctan (1/7) := by
  have := sub_eq (a := 1) (b := 1/7) (by norm_num)
  rw [arctan_one] at this
  rw [this]; norm_num

/-- `arctan (n/d) = arctan (i/4) + arctan T` for the quotient `T` of the C code. -/
theorem split {n d : ℝ} {i : ℕ} (hn : 0 < n) (hd : 0 < d) (hi : i ≤ 4)
    (near : |4*n - i*d| ≤ d/2) :
    arctan (n/d) = arctan (i/4) + arctan ((4*n - i*d)/(4*d + i*n)) ∧
      |(4*n - i*d)/(4*d + i*n)| ≤ 1/8 := by
  have i0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
  have i4 : (i:ℝ) ≤ 4 := by exact_mod_cast hi
  have p : 0 < 4*d + i*n := by positivity
  constructor
  · have pr : -1 < n/d*(i/4) := lt_of_lt_of_le neg_one_lt_zero (by positivity)
    have s := sub_eq pr
    have e : (n/d - i/4)/(1 + n/d*(i/4)) = (4*n - i*d)/(4*d + i*n) := by
      rw [div_eq_div_iff (by positivity) p.ne']
      field_simp
    rw [e] at s
    linarith
  · rw [abs_div, abs_of_pos p, div_le_iff₀ p]
    have : 0 ≤ i*n := by positivity
    linarith

end AsIfReal.Math64.Atan2
