import AsIfReal.Softsign
import AsIfReal.Pi
import AsIf.MathCore.SincosCore
import AsIf.MathCore.TanpiNear

/-!
The error of `asif_mc_sincos_reduced` for a pair `r` within `ρ` of an angle `t`.
The polynomial lemmas are those of `AsIfReal.BesselJ` (BesselJOsc.lean), copied so that the
sine and cosine do not depend on the Bessel files.
-/

namespace AsIfReal.Trig
open Real AsIf AsIf.MathCore AsIf.EFT.Lane AsIfReal AsIfReal.Softsign

set_option maxRecDepth 10000

/-! ### The Taylor polynomials of the core -/

theorem horner_sum (l : List ℤ) (x : ℚ) : Stage.horner l x = ∑ i ∈ Finset.range l.length, ((l.getD i 0 : ℤ) : ℚ)/2^160*x^i := by
  induction l with
  | nil => simp [Stage.horner]
  | cons c l ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [Stage.horner, ih, Finset.mul_sum, List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one]
    rw [show (Model.unit : ℚ) = 2^160 from rfl, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ]; ring

theorem coeffs_near : (∀ i < 24, |((Sincos.sinCoeffs.getD i 0 : ℤ) : ℚ)/2^160 - coeff false i| ≤ 1/2^159) ∧
    (∀ i < 24, |((Sincos.cosCoeffs.getD i 0 : ℤ) : ℚ)/2^160 - coeff true i| ≤ 1/2^159) ∧
    Sincos.sinCoeffs.length = 24 ∧ Sincos.cosCoeffs.length = 24 ∧ Sincos.sinCoeffs.getD 0 0 = 0 ∧ coeff false 0 = 0 := by decide +kernel

theorem tail_near (cos : Bool) {v : ℝ} (h : |v| ≤ 1) : |trig cos v - series cos 24 v| ≤ |v|/2^75 := by
  have t := trig_near cos (x := v) (n := 24) (by push_cast; linarith)
  refine t.trans ?_
  have p : |v|^24 ≤ |v| := by
    calc |v|^24 = |v|^23*|v| := pow_succ _ _
      _ ≤ 1*|v| := by gcongr; exact pow_le_one₀ (abs_nonneg _) h
      _ = |v| := one_mul _
  have f : ((Nat.factorial 24 : ℕ) : ℝ) = 620448401733239439360000 := by norm_num [Nat.factorial]
  rw [f, div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) (by norm_num)]
  have := abs_nonneg v
  norm_num [-abs_nonneg, -abs_mul] at *; linarith

theorem sinPoly_near {v : ℚ} (h : |(v:ℝ)| ≤ 1) : |((Sincos.sinPoly v : ℚ) : ℝ) - Real.sin v| ≤ |(v:ℝ)|/2^74 := by
  obtain ⟨c1, -, l1, -, z1, z2⟩ := coeffs_near
  have t := tail_near false h
  have e : ((Sincos.sinPoly v : ℚ) : ℝ) - series false 24 v =
      ∑ i ∈ Finset.range 24, ((((Sincos.sinCoeffs.getD i 0 : ℤ) : ℚ)/2^160 - coeff false i : ℚ) : ℝ)*(v:ℝ)^i := by
    unfold Sincos.sinPoly series
    rw [horner_sum, l1, Rat.cast_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast; ring
  have b : |((Sincos.sinPoly v : ℚ) : ℝ) - series false 24 v| ≤ 24*(1/2^159 * |(v:ℝ)|) := by
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (1/2^159 * |(v:ℝ)|) fun i hi => ?_).trans (by simp)
    rw [abs_mul, abs_pow]
    rcases Nat.eq_zero_or_pos i with rfl | p
    · rw [z1, z2]; simp
    · have c := (Rat.cast_le (K := ℝ)).mpr (c1 i (Finset.mem_range.mp hi))
      rw [Rat.cast_abs] at c
      have q : |(v:ℝ)|^i ≤ |(v:ℝ)| := by
        obtain ⟨j, rfl⟩ : ∃ j, i = j+1 := ⟨i-1, by omega⟩
        calc |(v:ℝ)|^(j+1) = |(v:ℝ)|^j * |(v:ℝ)| := pow_succ _ _
          _ ≤ 1 * |(v:ℝ)| := by gcongr; exact pow_le_one₀ (abs_nonneg _) h
          _ = _ := one_mul _
      refine mul_le_mul (c.trans (by push_cast; exact le_rfl)) q (by positivity) (by positivity)
  have s := abs_sub_le ((Sincos.sinPoly v : ℚ) : ℝ) (series false 24 v) (Real.sin v)
  rw [abs_sub_comm (series false 24 (v:ℝ))] at s
  change |Real.sin v - series false 24 v| ≤ _ at t
  have := abs_nonneg (v:ℝ)
  norm_num [-abs_nonneg, -abs_mul] at *; linarith

theorem cosPoly_near {v : ℚ} (h : |(v:ℝ)| ≤ 1) : |((Sincos.cosPoly v : ℚ) : ℝ) - Real.cos v| ≤ 1/2^74 := by
  obtain ⟨-, c1, -, l1, -, -⟩ := coeffs_near
  have t := tail_near true h
  have e : ((Sincos.cosPoly v : ℚ) : ℝ) - series true 24 v =
      ∑ i ∈ Finset.range 24, ((((Sincos.cosCoeffs.getD i 0 : ℤ) : ℚ)/2^160 - coeff true i : ℚ) : ℝ)*(v:ℝ)^i := by
    unfold Sincos.cosPoly series
    rw [horner_sum, l1, Rat.cast_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast; ring
  have b : |((Sincos.cosPoly v : ℚ) : ℝ) - series true 24 v| ≤ 24*(1/2^159) := by
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (1/2^159) fun i hi => ?_).trans (by simp)
    rw [abs_mul, abs_pow]
    have c := (Rat.cast_le (K := ℝ)).mpr (c1 i (Finset.mem_range.mp hi))
    rw [Rat.cast_abs] at c
    calc _ ≤ 1/2^159*(1:ℝ) := mul_le_mul (c.trans (by push_cast; exact le_rfl)) (pow_le_one₀ (abs_nonneg _) h) (by positivity) (by positivity)
      _ = _ := mul_one _
  have s := abs_sub_le ((Sincos.cosPoly v : ℚ) : ℝ) (series true 24 v) (Real.cos v)
  rw [abs_sub_comm (series true 24 (v:ℝ))] at s
  change |Real.cos v - series true 24 v| ≤ _ at t
  norm_num [-abs_nonneg, -abs_mul] at *; linarith

/-! ### Moving the angle -/

theorem abs_sin_le (z : ℝ) : |Real.sin z| ≤ |z| := Real.abs_sin_le_abs

theorem cos_move (a b : ℝ) : |Real.cos a - Real.cos b| ≤ |a-b| * (|Real.sin b| + |a-b|) := by
  have mid : |Real.sin ((a+b)/2)| ≤ |Real.sin b| + |a-b| := by
    have e : Real.sin ((a+b)/2) - Real.sin b = 2*Real.sin (((a+b)/2-b)/2)*Real.cos (((a+b)/2+b)/2) := Real.sin_sub_sin _ _
    refine abs_near ?_
    rw [e, abs_mul, abs_mul, abs_two]
    have h1 := abs_sin_le (((a+b)/2-b)/2)
    have h2 := Real.abs_cos_le_one (((a+b)/2+b)/2)
    rw [show ((a+b)/2-b)/2 = (a-b)/4 by ring, abs_div, abs_of_pos (show (0:ℝ) < 4 by norm_num)] at h1
    rw [show ((a+b)/2-b)/2 = (a-b)/4 by ring]
    have := abs_nonneg (a-b)
    calc 2 * |Real.sin ((a-b)/4)| * |Real.cos (((a+b)/2+b)/2)| ≤ 2*(|a-b|/4)*1 := by gcongr
      _ ≤ _ := by linarith
  rw [Real.cos_sub_cos, abs_mul, abs_mul, abs_neg, abs_two]
  have h1 := abs_sin_le ((a-b)/2)
  rw [abs_div, abs_two] at h1
  calc 2 * |Real.sin ((a+b)/2)| * |Real.sin ((a-b)/2)| ≤ 2*(|Real.sin b| + |a-b|)*(|a-b|/2) := by gcongr
    _ = _ := by ring

theorem sin_move (a b : ℝ) : |Real.sin a - Real.sin b| ≤ |a-b| * (|Real.cos b| + |a-b|) := by
  have mid : |Real.cos ((a+b)/2)| ≤ |Real.cos b| + |a-b| := by
    refine abs_near ?_
    rw [Real.cos_sub_cos, abs_mul, abs_mul, abs_neg, abs_two]
    have h1 := abs_sin_le (((a+b)/2-b)/2)
    have h2 := Real.abs_sin_le_one (((a+b)/2+b)/2)
    rw [show ((a+b)/2-b)/2 = (a-b)/4 by ring, abs_div, abs_of_pos (show (0:ℝ) < 4 by norm_num)] at h1
    rw [show ((a+b)/2-b)/2 = (a-b)/4 by ring]
    have := abs_nonneg (a-b)
    calc 2 * |Real.sin (((a+b)/2+b)/2)| * |Real.sin ((a-b)/4)| ≤ 2*1*(|a-b|/4) := by gcongr
      _ ≤ _ := by linarith
  rw [Real.sin_sub_sin, abs_mul, abs_mul, abs_two]
  have h1 := abs_sin_le ((a-b)/2)
  rw [abs_div, abs_two] at h1
  calc 2 * |Real.sin ((a-b)/2)| * |Real.cos ((a+b)/2)| ≤ 2*(|a-b|/2)*(|Real.cos b| + |a-b|) := by gcongr
    _ = _ := by ring

/-! ### The core -/

theorem rv_real (w : W) : ((Real32.rv w : ℚ) : ℝ) = real w := by
  unfold Real32.rv real; push_cast; rfl

theorem size_real (w : BitVec 32) : ((Sincos.size w : ℚ) : ℝ) = |real w| := by
  unfold Sincos.size real
  rw [abs_div, abs_int, abs_of_pos (by positivity : (0:ℝ) < 2^149)]; push_cast; rfl

theorem ok_normal {r : DF} (f1 : finite r.hi) (f2 : finite r.lo) (n : fadd r.hi r.lo = r.hi) : Ok r :=
  ⟨f1, f2, natAbs_real (AsIf.Tanpi.low_of f1 f2 n)⟩

/-- The bound of `Sincos.sinError` on reals. -/
noncomputable def sinErr (x : ℝ) : ℝ := if x ≤ 1/41 then 5/2^44*x else 27/2^48*(x+1/8)

/-- **The core.** `r` is within `ρ` of `t`. The sine is off by the core error, the polynomial error and
the move of the angle; so is the cosine. -/
theorem core_near {r : DF} {t ρ : ℝ} (o : Ok r) (s0 : 1/2^40 ≤ |real r.hi|) (s1 : |real r.hi| ≤ 51/64)
    (v1 : |dv r| ≤ 1) (h : |dv r - t| ≤ ρ) :
    Ok (asif_mc_sincos_reduced r).1 ∧ Ok (asif_mc_sincos_reduced r).2 ∧
    |dv (asif_mc_sincos_reduced r).1 - Real.sin t| ≤ sinErr |real r.hi| + |dv r|/2^74 + ρ*(|Real.cos t| + ρ) ∧
    |dv (asif_mc_sincos_reduced r).2 - Real.cos t| ≤ 29/2^48 + 1/2^74 + ρ*(|Real.sin t| + ρ) := by
  have low : Sincos.Low r.hi r.lo := by
    have s := o.small
    unfold real at s
    rw [abs_div, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^149), ← mul_div_assoc, div_le_div_iff_of_pos_right (by positivity),
      abs_int, abs_int, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm] at s
    unfold Sincos.Low
    exact_mod_cast s
  have sz := size_real r.hi
  obtain ⟨n1, n2⟩ := Sincos.sincos_reduced o.hi o.lo low
    (by have : (((1/2^40 : ℚ)) : ℝ) ≤ ((Sincos.size r.hi : ℚ) : ℝ) := by rw [sz]; push_cast; exact s0
        exact Rat.cast_le.mp this)
    (by have : ((Sincos.size r.hi : ℚ) : ℝ) ≤ ((51/64 : ℚ) : ℝ) := by rw [sz]; push_cast; exact s1
        exact Rat.cast_le.mp this)
  rw [show (⟨r.hi, r.lo⟩ : DF) = r from rfl] at n1 n2
  have vr : ((Real32.rv r.hi + Real32.rv r.lo : ℚ) : ℝ) = dv r := by rw [Rat.cast_add, rv_real, rv_real]; rfl
  have v1' : |((Real32.rv r.hi + Real32.rv r.lo : ℚ) : ℝ)| ≤ 1 := by rw [vr]; exact v1
  have p1 := sinPoly_near v1'
  have p2 := cosPoly_near v1'
  rw [vr] at p1 p2
  have near {p : DF} {T e : ℚ} (N : Sincos.Near p T e) : |dv p - (T:ℝ)| ≤ (e:ℝ) := by
    have b := N.near
    have b1 := (Rat.cast_le (K := ℝ)).mpr b.1
    have b2 := (Rat.cast_le (K := ℝ)).mpr b.2
    unfold Sincos.sum at b1 b2
    push_cast at b1 b2
    rw [rv_real, rv_real] at b1 b2
    rw [abs_le]; exact ⟨b1, b2⟩
  have e1 := near n1
  have e2 := near n2
  have E1 : ((Sincos.sinError (Sincos.size r.hi) : ℚ) : ℝ) = sinErr |real r.hi| := by
    unfold Sincos.sinError sinErr
    rw [← sz]
    by_cases c : Sincos.size r.hi ≤ 1/41
    · have c' : ((Sincos.size r.hi : ℚ) : ℝ) ≤ 1/41 := by
        have := (Rat.cast_le (K := ℝ)).mpr c; push_cast at this; exact this
      rw [ite_eq_left c, ite_eq_left c']; push_cast; ring
    · have c' : ¬((Sincos.size r.hi : ℚ) : ℝ) ≤ 1/41 := fun h =>
        c (Rat.cast_le (K := ℝ).mp (by push_cast; exact h))
      rw [ite_eq_right c, ite_eq_right c']; push_cast; ring
  have E2 : ((Sincos.cosError : ℚ) : ℝ) = 29/2^48 := by unfold Sincos.cosError; push_cast; rfl
  rw [E1] at e1
  rw [E2] at e2
  have h0 := abs_nonneg (dv r - t)
  have ρ0 : 0 ≤ ρ := h0.trans h
  refine ⟨ok_normal n1.fh n1.fl n1.normal, ok_normal n2.fh n2.fl n2.normal, ?_, ?_⟩
  · have m := sin_move (dv r) t
    have m' : |dv r - t| * (|Real.cos t| + |dv r - t|) ≤ ρ*(|Real.cos t| + ρ) := by gcongr
    have s1 := abs_sub_le (dv (asif_mc_sincos_reduced r).1) ((Sincos.sinPoly (Real32.rv r.hi + Real32.rv r.lo) : ℚ) : ℝ) (Real.sin (dv r))
    have s2 := abs_sub_le (dv (asif_mc_sincos_reduced r).1) (Real.sin (dv r)) (Real.sin t)
    linarith
  · have m := cos_move (dv r) t
    have m' : |dv r - t| * (|Real.sin t| + |dv r - t|) ≤ ρ*(|Real.sin t| + ρ) := by gcongr
    have s1 := abs_sub_le (dv (asif_mc_sincos_reduced r).2) ((Sincos.cosPoly (Real32.rv r.hi + Real32.rv r.lo) : ℚ) : ℝ) (Real.cos (dv r))
    have s2 := abs_sub_le (dv (asif_mc_sincos_reduced r).2) (Real.cos (dv r)) (Real.cos t)
    linarith

end AsIfReal.Trig
