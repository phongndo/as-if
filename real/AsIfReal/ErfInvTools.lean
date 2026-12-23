import AsIfReal.Erff

/-!
The inverses of `erf` and `erfc`, one step of Halley's method, and correct rounding of a value that is
compared with the midpoints through a monotone function.
-/

namespace AsIfReal
open Real MeasureTheory Set Filter Topology

open Classical in
/-- The inverse of the error function: the number `y` with `erf y = x`, for `-1 < x < 1`. -/
noncomputable def erfInv (x : ℝ) : ℝ := if h : ∃ y, erf y = x then h.choose else 0
open Classical in
/-- The inverse of the complementary error function: the number `y` with `erfc y = x`, for `0 < x < 2`. -/
noncomputable def erfcInv (x : ℝ) : ℝ := if h : ∃ y, erfc y = x then h.choose else 0
namespace ErfInv
open Erf

theorem erfc_strictAnti : StrictAnti erfc := fun a b h => by unfold erfc; have := erf_strictMono h; linarith

theorem erf_continuous : Continuous erf := continuous_iff_continuousAt.mpr fun x => (hasDerivAt_erf x).continuousAt

theorem erf_exists {x : ℝ} (lo : -1 < x) (hi : x < 1) : ∃ y, erf y = x := by
  have up {t : ℝ} (ht : t < 1) : ∃ b, t < erf b := by
    have h := (erfc_tendsto.eventually (gt_mem_nhds (show 0 < 1 - t by linarith))).exists
    obtain ⟨b, hb⟩ := h
    exact ⟨b, by unfold erfc at hb; linarith⟩
  obtain ⟨b, hb⟩ := up hi
  obtain ⟨a, ha⟩ := up (show -x < 1 by linarith)
  exact mem_range_of_exists_le_of_exists_ge erf_continuous ⟨-a, by rw [erf_neg]; linarith⟩ ⟨b, hb.le⟩

end ErfInv
open ErfInv Erf

/-- **The defining property of `erfInv`.** -/
theorem erf_erfInv {x : ℝ} (lo : -1 < x) (hi : x < 1) : erf (erfInv x) = x := by
  unfold erfInv
  rw [dite_eq_left (erf_exists lo hi)]
  exact (erf_exists lo hi).choose_spec

/-- **No other number has it.** -/
theorem erfInv_unique {x y : ℝ} (h : erf y = x) : y = erfInv x := by
  have e : ∃ y, erf y = x := ⟨y, h⟩
  unfold erfInv
  rw [dite_eq_left e]
  exact erf_strictMono.injective (h.trans e.choose_spec.symm)

/-- **The defining property of `erfcInv`.** -/
theorem erfc_erfcInv {x : ℝ} (lo : 0 < x) (hi : x < 2) : erfc (erfcInv x) = x := by
  have e : ∃ y, erfc y = x := by
    obtain ⟨y, h⟩ := erf_exists (x := 1-x) (by linarith) (by linarith)
    exact ⟨y, by unfold erfc; rw [h]; ring⟩
  unfold erfcInv
  rw [dite_eq_left e]
  exact e.choose_spec

/-- **No other number has it.** -/
theorem erfcInv_unique {x y : ℝ} (h : erfc y = x) : y = erfcInv x := by
  have e : ∃ y, erfc y = x := ⟨y, h⟩
  unfold erfcInv
  rw [dite_eq_left e]
  exact erfc_strictAnti.injective (h.trans e.choose_spec.symm)

/-- `erfcInv` and `erfInv` are the same function, moved by one. -/
theorem erfcInv_eq {x : ℝ} (lo : 0 < x) (hi : x < 2) : erfcInv x = erfInv (1-x) :=
  erfInv_unique (by have := erfc_erfcInv lo hi; unfold erfc at this; linarith)

theorem erfInv_neg {x : ℝ} (lo : -1 < x) (hi : x < 1) : erfInv (-x) = -erfInv x :=
  (erfInv_unique (by rw [erf_neg, erf_erfInv lo hi])).symm

namespace ErfInv
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid

set_option maxRecDepth 10000

/-! ### One step of Halley's method -/

/-- The correction that the code computes at `y`, for the target `z`. -/
noncomputable def corr (y z : ℝ) : ℝ := √π/2*exp (y^2)*(erf z - erf y)

theorem corr_side {y : ℝ} (y0 : 0 ≤ y) {s : ℝ} (hs : s = 1 ∨ s = -1) {x : ℝ} (x0 : 0 ≤ x) (x1 : x*(2*y+1) ≤ 1/2) :
    |corr y (y+s*x) - (s*x - y*x^2)| ≤ (1+4*y^2+4*y+1)*x^3/3 := by
  have ss : s^2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have sp : 0 < √π := sqrt_pos.mpr pi_pos
  have one : exp (y^2)*exp (-y^2) = 1 := by rw [← exp_add]; simp
  have core := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := x)
    (f := fun t => corr y (y+s*t) - (s*t - y*t^2)) (f' := fun t => s*exp (-(2*y*(s*t)+t^2)) - (s - 2*y*t))
    (B := fun t => (1+4*y^2+4*y+1)*t^3/3) (B' := fun t => (1+4*y^2+4*y+1)*t^2)
    (fun t _ => ?_) (fun t _ => ?_) ?_ (fun t => ?_) (fun t ht => ?_) ⟨x0, le_rfl⟩
  · simpa using core
  · have : Continuous fun t => corr y (y+s*t) - (s*t - y*t^2) := by
      unfold corr
      have := erf_continuous
      fun_prop
    exact this.continuousAt.continuousWithinAt
  · have h1 : HasDerivAt (fun t => y+s*t) s t := by
      simpa using ((hasDerivAt_id t).const_mul s).const_add y
    have h2 := ((((hasDerivAt_erf (y+s*t)).comp t h1).sub_const (erf y)).const_mul (√π/2*exp (y^2)))
    have h3 : HasDerivAt (fun t => s*t - y*t^2) (s - 2*y*t) t := by
      refine (((hasDerivAt_id t).const_mul s).sub ((hasDerivAt_pow 2 t).const_mul y)).congr_deriv ?_
      simp; ring
    refine (h2.sub h3).hasDerivWithinAt.congr_deriv ?_
    have e : -(y+s*t)^2 = -y^2 + -(2*y*(s*t)+t^2) := by linear_combination (-t^2)*ss
    rw [e, exp_add]
    have : √π/2*exp (y^2)*(2/√π*(exp (-y^2)*exp (-(2*y*(s*t)+t^2)))*s) =
        (exp (y^2)*exp (-y^2))*(s*exp (-(2*y*(s*t)+t^2))) := by field_simp
    rw [this, one, one_mul]
  · simp [corr]
  · refine (((hasDerivAt_pow 3 t).const_mul (1+4*y^2+4*y+1)).div_const 3).congr_deriv ?_
    simp; ring
  · have t0 := ht.1
    have t1 : t ≤ x := ht.2.le
    obtain ⟨u, hu⟩ : ∃ u, u = -(2*y*(s*t)+t^2) := ⟨_, rfl⟩
    have u1 : |u| ≤ (2*y+1)*t := by
      have : |2*y*(s*t)| ≤ 2*y*t := by
        rcases hs with rfl | rfl <;> rw [abs_le] <;> constructor <;> nlinarith
      have := abs_le.mp this
      rw [hu, abs_le]; constructor <;> nlinarith
    have u2 : |u| ≤ 1 := u1.trans (by nlinarith)
    have e := abs_exp_sub_one_sub_id_le u2
    rw [← hu]
    have f : s*exp u - (s - 2*y*t) = s*(exp u - 1 - u) - s*t^2 := by
      rw [hu]; linear_combination (-(2*y*t))*ss
    rw [f, norm_eq_abs]
    have a1 : |s*(exp u - 1 - u)| ≤ ((2*y+1)*t)^2 := by
      have : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
      rw [abs_mul, this, one_mul]
      exact e.trans (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) u1 2)
    have a2 : |s*t^2| = t^2 := by
      rcases hs with rfl | rfl
      · rw [one_mul, abs_of_nonneg (sq_nonneg _)]
      · rw [neg_one_mul, abs_neg, abs_of_nonneg (sq_nonneg _)]
    have := abs_sub (s*(exp u - 1 - u)) (s*t^2)
    nlinarith

/-- **The step leaves an error of third order.** -/
theorem halley_near {y z : ℝ} (y0 : 0 ≤ y) (h : |z-y| * (2*y+1) ≤ 1/2^10) :
    |z - (y + (corr y z + y*corr y z^2))| ≤ (4*y^2+2*y+1)*|z-y|^3 ∧ |corr y z - (z-y)| ≤ 1/2^9 * |z-y| := by
  obtain ⟨s, x, hs, x0, e⟩ : ∃ s x : ℝ, (s = 1 ∨ s = -1) ∧ 0 ≤ x ∧ z - y = s*x := by
    rcases le_total 0 (z-y) with c | c
    · exact ⟨1, z-y, .inl rfl, c, by ring⟩
    · exact ⟨-1, -(z-y), .inr rfl, by linarith, by ring⟩
  have ax : |z-y| = x := by
    rw [e]; rcases hs with rfl | rfl <;> simp [abs_of_nonneg x0]
  have ss : s^2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have as : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  rw [ax] at h ⊢
  have yx : 0 ≤ y*x := mul_nonneg y0 x0
  have x1 : x ≤ 1/2^10 := by nlinarith
  have x2 : y*x ≤ 1/2^11 := by nlinarith
  have c := corr_side y0 hs x0 (by linarith)
  rw [show y+s*x = z by linarith] at c
  rw [show z - (y + (corr y z + y*corr y z^2)) = s*x - corr y z - y*corr y z^2 by linarith, e]
  generalize corr y z = D at *
  obtain ⟨R, hR⟩ : ∃ R, R = D - (s*x - y*x^2) := ⟨_, rfl⟩
  rw [← hR] at c
  have hD : D = s*x - y*x^2 + R := by linarith
  have x3 : 0 ≤ x^3 := by positivity
  have R1 : |R| ≤ (2/3+4/3*y+4/3*y^2)*x^3 := c.trans (le_of_eq (by ring))
  have R2 : |R| ≤ 1/2^10*x := by
    refine R1.trans ?_
    have a : y*x*(y*x) ≤ 1/2^11*(1/2^11) := mul_le_mul x2 x2 yx (by norm_num)
    have b : x*x ≤ 1/2^10*(1/2^10) := mul_le_mul x1 x1 x0 (by norm_num)
    have d : y*x*x ≤ 1/2^11*(1/2^10) := mul_le_mul x2 x1 x0 (by norm_num)
    calc (2/3+4/3*y+4/3*y^2)*x^3 = (2/3*(x*x)+4/3*(y*x*x)+4/3*(y*x*(y*x)))*x := by ring
      _ ≤ (2/3*(1/2^10*(1/2^10))+4/3*(1/2^11*(1/2^10))+4/3*(1/2^11*(1/2^11)))*x := by gcongr
      _ ≤ _ := by gcongr; norm_num
  have q : |y*x^2| ≤ 1/2^11*x := by
    rw [abs_of_nonneg (by positivity)]
    calc y*x^2 = y*x*x := by ring
      _ ≤ _ := by gcongr
  constructor
  · -- `D + y*D^2 - s*x = R + y*(D-s*x)*(D+s*x)`
    have k : s*x - D - y*D^2 = -(R + y*((R - y*x^2)*(2*(s*x) + (R - y*x^2)))) := by
      rw [hD]; linear_combination (-(y*x^2))*ss
    have q1 : |R - y*x^2| ≤ y*x^2 + |R| := by
      have := abs_sub R (y*x^2)
      rw [abs_of_nonneg (show 0 ≤ y*x^2 by positivity)] at this; linarith
    have q2 : |2*(s*x) + (R - y*x^2)| ≤ (2+1/2^9)*x := by
      have a := abs_add_le (2*(s*x)) (R - y*x^2)
      have b : |2*(s*x)| = 2*x := by rw [abs_mul, abs_mul, as, abs_of_nonneg x0]; norm_num
      have := abs_sub R (y*x^2)
      norm_num at *; linarith
    have q3 : |(R - y*x^2)*(2*(s*x) + (R - y*x^2))| ≤ (y*x^2+|R|)*((2+1/2^9)*x) := mul_le_abs q1 q2
    rw [k, abs_neg]
    have a := abs_add_le R (y*((R - y*x^2)*(2*(s*x) + (R - y*x^2))))
    rw [abs_mul y, abs_of_nonneg y0] at a
    have b := mul_le_mul_of_nonneg_left q3 y0
    have m : y*(|R| * ((2+1/2^9)*x)) ≤ 1/2^9 * |R| := by
      calc y*(|R| * ((2+1/2^9)*x)) = |R| * ((2+1/2^9)*(y*x)) := by ring
        _ ≤ |R| * ((2+1/2^9)*(1/2^11)) := by gcongr
        _ ≤ |R| * (1/2^9) := by gcongr; norm_num
        _ = _ := by ring
    have n : y*(y*x^2*((2+1/2^9)*x)) = (2+1/2^9)*(y^2*x^3) := by ring
    have o : y*((y*x^2+|R|)*((2+1/2^9)*x)) = y*(y*x^2*((2+1/2^9)*x)) + y*(|R| * ((2+1/2^9)*x)) := by ring
    have w : (2/3+4/3*y+4/3*y^2)*x^3 = 2/3*x^3 + 4/3*(y*x^3) + 4/3*(y^2*x^3) := by ring
    have w' : (4*y^2+2*y+1)*x^3 = x^3 + 2*(y*x^3) + 4*(y^2*x^3) := by ring
    rw [w] at R1
    rw [w']
    have p1 : 0 ≤ y*x^3 := by positivity
    have p2 : 0 ≤ y^2*x^3 := by positivity
    generalize y^2*x^3 = Y2 at *
    generalize y*x^3 = Y1 at *
    norm_num [-abs_mul] at *; linarith
  · rw [show D - s*x = R - y*x^2 by rw [hD]; ring]
    have := abs_sub R (y*x^2)
    norm_num at *; linarith

/-! ### Rounding through a comparison -/

/-- `V` is near `Y`. The word `w` that `V` rounds to is on the right side of every midpoint near `Y`. -/
theorem nearest_shift {V Y E : ℝ} {w : BitVec 32} (h : Nearest V w) (near : |V-Y| ≤ E)
    (far : ∀ i < 0x7f800000, |cut i - Y| ≤ E → (i < w.toNat ↔ cut i < Y) ∧ cut i ≠ Y) : Nearest Y w := by
  refine ⟨h.1, fun i hi => ?_⟩
  by_cases c : |cut i - Y| ≤ E
  · obtain ⟨a, b⟩ := far i hi c
    rw [a]
    exact ⟨.inl, fun h => h.elim id fun h => absurd h.1 b⟩
  · rw [h.2 i hi]
    have c := not_le.mp c
    have n := abs_le.mp near
    rcases lt_abs.mp c with c | c
    · constructor
      · rintro (h | h)
        · linarith
        · linarith [h.1]
      · rintro (h | h)
        · linarith
        · linarith [h.1]
    · exact ⟨fun _ => .inl (by linarith), fun _ => .inl (by linarith)⟩

/-- The midpoint after a normal word is `(2*n+1)/2^g`. -/
theorem cut_word {i : ℕ} (lo : 2^23 ≤ i) (hi : i < 0x7f800000) : ∃ g n : ℤ, ∃ m : ℕ, n = m ∧ 2^23 ≤ m ∧ m < 2^24 ∧
    (i:ℤ) = (150-g)*2^23 + m ∧ g ≤ 150 ∧ -103 ≤ g ∧ cut i = (2*m+1)*(2:ℝ)^(-g) := by
  refine ⟨151-(i/2^23 : ℕ), _, 2^23+i%2^23, rfl, by omega, by omega, by omega, by omega, by omega, ?_⟩
  have m := value_fields lo
  have s : value F.n (i+1) = (2^23+i%2^23+1)*2^(i/2^23-1) := by
    by_cases c : (i+1)%2^23 = 0
    · rw [value_fields (by omega), c, show (i+1)/2^23-1 = (i/2^23-1)+1 by omega, pow_succ 2 (i/2^23-1),
        show 2^23+i%2^23+1 = 2*2^23 by omega]
      ring
    · rw [value_fields (by omega), show (i+1)/2^23 = i/2^23 by omega, show (i+1)%2^23 = i%2^23+1 by omega]
      rfl
  unfold cut mid
  change value F.n i = _ at m
  rw [m, s, show (-(151-((i/2^23 : ℕ):ℤ))) = ((i/2^23-1 : ℕ):ℤ) - 150 by omega, zpow_sub₀ (by norm_num), zpow_natCast]
  generalize i/2^23-1 = E
  push_cast
  rw [show (2:ℝ)^(150:ℤ) = 2^150 by norm_cast]
  ring

end ErfInv
end AsIfReal
