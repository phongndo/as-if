import AsIfReal.BesselJTurn
import AsIfReal.BesselJAmp
import AsIfReal.Pi
import AsIfReal.Atanpi
import AsIf.MathCore.SincosCore

/-!
The sum `P*cos χ - Q*sin χ` (first kind) or `P*sin χ + Q*cos χ` (second kind) of the C code for `x ≥ 8`.
-/

namespace AsIfReal.BesselJ
open Real AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIf.Erf AsIf.BesselI AsIf.BesselJ AsIf.BesselJ.Run Softsign AsIfReal.Erf AsIfReal.BesselI

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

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

/-! ### The sine and the cosine of the rest -/

theorem abs_sin_le (z : ℝ) : |Real.sin z| ≤ |z| := by
  have up {z : ℝ} (h : 0 ≤ z) : -z ≤ Real.sin z := by
    rcases le_total z 1 with c | c
    · have := Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith [Real.pi_gt_three]); linarith
    · linarith [Real.neg_one_le_sin z]
  rcases le_total 0 z with h | h
  · rw [abs_of_nonneg h, abs_le]; exact ⟨up h, Real.sin_le h⟩
  · have h' : 0 ≤ -z := by linarith
    rw [abs_of_nonpos h, ← abs_neg, ← Real.sin_neg, abs_le]; exact ⟨up h', Real.sin_le h'⟩

theorem cos_move (a b : ℝ) : |Real.cos a - Real.cos b| ≤ |a-b| * (|Real.sin b| + |a-b|) := by
  have mid : |Real.sin ((a+b)/2)| ≤ |Real.sin b| + |a-b| := by
    have e : Real.sin ((a+b)/2) - Real.sin b = 2*Real.sin (((a+b)/2-b)/2)*Real.cos (((a+b)/2+b)/2) := Real.sin_sub_sin _ _
    have m := abs_near (x := Real.sin ((a+b)/2)) (y := Real.sin b) (d := |a-b|) (by
      rw [e, abs_mul, abs_mul, abs_two]
      have h1 := abs_sin_le (((a+b)/2-b)/2)
      have h2 := Real.abs_cos_le_one (((a+b)/2+b)/2)
      rw [show ((a+b)/2-b)/2 = (a-b)/4 by ring, abs_div, abs_of_pos (show (0:ℝ) < 4 by norm_num)] at h1
      rw [show ((a+b)/2-b)/2 = (a-b)/4 by ring]
      have := abs_nonneg (a-b)
      calc 2 * |Real.sin ((a-b)/4)| * |Real.cos (((a+b)/2+b)/2)| ≤ 2*(|a-b|/4)*1 := by gcongr
        _ ≤ _ := by linarith)
    exact m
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

/-- The bounds of the two errors, in units of `2^-48`, for an angle `θ ≥ 0`. -/
noncomputable def cosBound (θ : ℝ) : ℝ := 29 + 10.41*θ*Real.sin θ + 1/200
noncomputable def sinBound (θ : ℝ) : ℝ :=
  (if θ*(1+1/2^20) ≤ 1/41 then 80*(θ*(1+1/2^20)) else 27*(θ*(1+1/2^20)+1/8)) + 10.41*θ*Real.cos θ + 1/200

theorem size_real (w : BitVec 32) : ((Sincos.size w : ℚ) : ℝ) = |real w| := by
  unfold Sincos.size real
  rw [abs_div, abs_int, abs_of_pos (by positivity : (0:ℝ) < 2^149)]; push_cast; rfl

theorem sincos_near {r : DF} {t : ℝ} (o : Ok r) (t0 : 1/2^36 ≤ |t|) (t1 : |t| ≤ (1+1/2^60)*(π/4)) (h : |dv r - t| ≤ 10.4/2^48 * |t|) :
    Ok (asif_mc_sincos_reduced r).1 ∧ Ok (asif_mc_sincos_reduced r).2 ∧
    |dv (asif_mc_sincos_reduced r).1 - Real.sin t| ≤ sinBound |t|/2^48 ∧ |dv (asif_mc_sincos_reduced r).2 - Real.cos t| ≤ cosBound |t|/2^48 ∧
    |dv (asif_mc_sincos_reduced r).1 - Real.sin t| ≤ 1/2^38 * |t| := by
  have c1 := Real.pi_lt_d6
  have top : |t| ≤ 0.7854 := by norm_num [-abs_nonneg, -abs_mul] at *; linarith
  have db := abs_near h
  obtain ⟨k1, k2⟩ := parts_of o
  have hb : |real r.hi| ≤ (1+1/2^21) * |t| := by norm_num [-abs_nonneg, -abs_mul] at *; linarith
  have hl : (1-1/2^21) * |t| ≤ |real r.hi| := by
    have a1 := abs_sub_abs_le_abs_sub t (dv r)
    rw [abs_sub_comm] at a1
    have a2 : |dv r| ≤ |real r.hi| + |real r.lo| := abs_add_le _ _
    norm_num [-abs_nonneg, -abs_mul] at *; linarith
  have low : Sincos.Low r.hi r.lo := by
    have s := o.small
    unfold real at s
    rw [abs_div, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^149), ← mul_div_assoc, div_le_div_iff_of_pos_right (by positivity),
      abs_int, abs_int, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm] at s
    unfold Sincos.Low
    exact_mod_cast s
  have sz := size_real r.hi
  obtain ⟨n1, n2⟩ := Sincos.sincos_reduced o.hi o.lo low
    (by have : (((1/2^40 : ℚ)) : ℝ) ≤ ((Sincos.size r.hi : ℚ) : ℝ) := by rw [sz]; push_cast; norm_num [-abs_nonneg, -abs_mul] at *; linarith
        exact Rat.cast_le.mp this)
    (by have : ((Sincos.size r.hi : ℚ) : ℝ) ≤ ((51/64 : ℚ) : ℝ) := by rw [sz]; push_cast; norm_num [-abs_nonneg, -abs_mul] at *; linarith
        exact Rat.cast_le.mp this)
  rw [show (⟨r.hi, r.lo⟩ : DF) = r from rfl] at n1 n2
  have vr : ((Real32.rv r.hi + Real32.rv r.lo : ℚ) : ℝ) = dv r := by rw [Rat.cast_add, real_rv, real_rv]; rfl
  have v1 : |((Real32.rv r.hi + Real32.rv r.lo : ℚ) : ℝ)| ≤ 1 := by rw [vr]; norm_num [-abs_nonneg, -abs_mul] at *; linarith
  have p1 := sinPoly_near v1
  have p2 := cosPoly_near v1
  rw [vr] at p1 p2
  have near {p : DF} {T e : ℚ} (N : Sincos.Near p T e) : |dv p - (T:ℝ)| ≤ (e:ℝ) := by
    have b := N.near
    have b1 := (Rat.cast_le (K := ℝ)).mpr b.1
    have b2 := (Rat.cast_le (K := ℝ)).mpr b.2
    unfold Sincos.sum at b1 b2
    push_cast at b1 b2
    rw [real_rv, real_rv] at b1 b2
    rw [abs_le]; exact ⟨b1, b2⟩
  have e1 := near n1
  have e2 := near n2
  refine ⟨Atanpi.ok_of_normal n1.fh n1.fl n1.normal, Atanpi.ok_of_normal n2.fh n2.fl n2.normal, ?_, ?_, ?_⟩
  · have m := sin_move (dv r) t
    have ce : |Real.cos t| = Real.cos |t| := by
      rw [Real.cos_abs, abs_of_nonneg]
      exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by have := (abs_le.mp top).1; have := Real.pi_gt_three; norm_num [-abs_nonneg, -abs_mul] at *; linarith)
        (by have := (abs_le.mp top).2; have := Real.pi_gt_three; norm_num [-abs_nonneg, -abs_mul] at *; linarith)
    have m' : |Real.sin (dv r) - Real.sin t| ≤ (10.41 * |t| * Real.cos |t|)/2^48 + 1/2^60 := by
      refine m.trans ?_
      rw [ce]
      have c0 := Real.cos_le_one |t|
      have c0' : 0 ≤ Real.cos |t| := by rw [← ce]; exact abs_nonneg _
      calc |dv r - t| * (Real.cos |t| + |dv r - t|) ≤ (10.4/2^48 * |t|)*(Real.cos |t| + 10.4/2^48 * |t|) := by gcongr
        _ ≤ _ := by
          have : (10.4/2^48 * |t|)*(10.4/2^48 * |t|) ≤ 1/2^60 := by
            calc _ ≤ (10.4/2^48 * 0.7854)*(10.4/2^48 * 0.7854 : ℝ) := by gcongr
              _ ≤ _ := by norm_num
          have q : 0 ≤ |t| * Real.cos |t| := mul_nonneg (abs_nonneg _) c0'
          norm_num [-abs_nonneg, -abs_mul] at *; linarith
    have s1 := abs_sub_le (dv (asif_mc_sincos_reduced r).1) ((Sincos.sinPoly (Real32.rv r.hi + Real32.rv r.lo) : ℚ) : ℝ) (Real.sin (dv r))
    have s2 := abs_sub_le (dv (asif_mc_sincos_reduced r).1) (Real.sin (dv r)) (Real.sin t)
    have E : ((Sincos.sinError (Sincos.size r.hi) : ℚ) : ℝ) ≤
        (if |t| * (1+1/2^20) ≤ 1/41 then 80*(|t| * (1+1/2^20)) else 27*(|t| * (1+1/2^20)+1/8))/2^48 := by
      have hb' : |real r.hi| ≤ |t| * (1+1/2^20) := by norm_num [-abs_nonneg, -abs_mul] at *; linarith
      unfold Sincos.sinError
      by_cases c : Sincos.size r.hi ≤ 1/41
      · rw [ite_eq_left c]
        have c' : |real r.hi| ≤ 1/41 := by
          rw [← sz]; have := (Rat.cast_le (K := ℝ)).mpr c; push_cast at this ⊢; exact this
        push_cast; rw [sz]
        split
        · norm_num [-abs_nonneg, -abs_mul] at *; linarith
        · norm_num [-abs_nonneg, -abs_mul] at *; linarith
      · rw [ite_eq_right c]
        have c' : 1/41 < |real r.hi| := by
          rw [← sz]; have := (Rat.cast_lt (K := ℝ)).mpr (not_le.mp c); push_cast at this ⊢; exact this
        rw [ite_eq_right (by linarith)]
        push_cast; rw [sz]
        norm_num [-abs_nonneg, -abs_mul] at *; linarith
    unfold sinBound
    rw [add_div, add_div]
    norm_num [-abs_nonneg, -abs_mul] at *; linarith
  · have m := cos_move (dv r) t
    have se : |Real.sin t| = Real.sin |t| := by
      rcases le_total 0 t with c | c
      · rw [abs_of_nonneg c, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi c (by
          have := (abs_le.mp top).2; have := Real.pi_gt_three; norm_num [-abs_nonneg, -abs_mul] at *; linarith))]
      · rw [abs_of_nonpos c, Real.sin_neg, abs_of_nonpos]
        have := Real.sin_nonneg_of_nonneg_of_le_pi (x := -t) (by linarith) (by
          have := (abs_le.mp top).1; have := Real.pi_gt_three; norm_num [-abs_nonneg, -abs_mul] at *; linarith)
        rw [Real.sin_neg] at this; linarith
    have m' : |Real.cos (dv r) - Real.cos t| ≤ (10.41 * |t| * Real.sin |t|)/2^48 + 1/2^60 := by
      refine m.trans ?_
      rw [se]
      have c0' : 0 ≤ Real.sin |t| := by rw [← se]; exact abs_nonneg _
      calc |dv r - t| * (Real.sin |t| + |dv r - t|) ≤ (10.4/2^48 * |t|)*(Real.sin |t| + 10.4/2^48 * |t|) := by gcongr
        _ ≤ _ := by
          have : (10.4/2^48 * |t|)*(10.4/2^48 * |t|) ≤ 1/2^60 := by
            calc _ ≤ (10.4/2^48 * 0.7854)*(10.4/2^48 * 0.7854 : ℝ) := by gcongr
              _ ≤ _ := by norm_num
          have q : 0 ≤ |t| * Real.sin |t| := mul_nonneg (abs_nonneg _) c0'
          norm_num [-abs_nonneg, -abs_mul] at *; linarith
    have s1 := abs_sub_le (dv (asif_mc_sincos_reduced r).2) ((Sincos.cosPoly (Real32.rv r.hi + Real32.rv r.lo) : ℚ) : ℝ) (Real.cos (dv r))
    have s2 := abs_sub_le (dv (asif_mc_sincos_reduced r).2) (Real.cos (dv r)) (Real.cos t)
    have E : ((Sincos.cosError : ℚ) : ℝ) = 29/2^48 := by unfold Sincos.cosError; push_cast; rfl
    rw [E] at e2
    unfold cosBound
    rw [add_div, add_div]
    norm_num [-abs_nonneg, -abs_mul] at *; linarith
  · have m := sin_move (dv r) t
    have c0 := Real.abs_cos_le_one t
    have m' : |Real.sin (dv r) - Real.sin t| ≤ 10.4/2^48 * |t| * 2 := by
      refine m.trans ?_
      have : |Real.cos t| + |dv r - t| ≤ 2 := by norm_num [-abs_nonneg, -abs_mul] at *; linarith
      gcongr
    have s1 := abs_sub_le (dv (asif_mc_sincos_reduced r).1) ((Sincos.sinPoly (Real32.rv r.hi + Real32.rv r.lo) : ℚ) : ℝ) (Real.sin (dv r))
    have s2 := abs_sub_le (dv (asif_mc_sincos_reduced r).1) (Real.sin (dv r)) (Real.sin t)
    have E : ((Sincos.sinError (Sincos.size r.hi) : ℚ) : ℝ) ≤ 200/2^48 * |real r.hi| := by
      have h0 := abs_nonneg (real r.hi)
      unfold Sincos.sinError
      by_cases c : Sincos.size r.hi ≤ 1/41
      · rw [ite_eq_left c]; push_cast; rw [sz]; norm_num [-abs_nonneg, -abs_mul] at *; linarith
      · rw [ite_eq_right c]
        have c' : 1/41 < |real r.hi| := by
          rw [← sz]; have := (Rat.cast_lt (K := ℝ)).mpr (not_le.mp c); push_cast at this ⊢; exact this
        push_cast; rw [sz]; norm_num [-abs_nonneg, -abs_mul] at *; linarith
    norm_num [-abs_nonneg, -abs_mul] at *; linarith

/-! ### The quadrants -/

theorem ok_dneg {r : DF} (h : Ok r) : Ok (dneg r) ∧ dv (dneg r) = -dv r :=
  ⟨ok_neg h, by change real (fneg r.hi) + real (fneg r.lo) = _; rw [real_neg, real_neg]; unfold dv; ring⟩

/-- The pair `C` is near `c`, the pair `S` near `s`, one like a cosine and the other like a sine of `θ`. -/
def Turn (θ c s : ℝ) (C S : DF) : Prop := Ok C ∧ Ok S ∧ |dv C - c| ≤ 1/2^30 * |c| ∧ |dv S - s| ≤ 1/2^30 * |s| ∧
  ((|c| = Real.cos θ ∧ |s| = Real.sin θ ∧ |dv C - c| ≤ cosBound θ/2^48 ∧ |dv S - s| ≤ sinBound θ/2^48) ∨
    (|c| = Real.sin θ ∧ |s| = Real.cos θ ∧ |dv C - c| ≤ sinBound θ/2^48 ∧ |dv S - s| ≤ cosBound θ/2^48))

theorem quad_near {q : ℕ} (hq : q < 4) {t : ℝ} {T : DF × DF} (t1 : |t| ≤ 0.7854) (o1 : Ok T.1) (o2 : Ok T.2)
    (h1 : |dv T.1 - Real.sin t| ≤ sinBound |t|/2^48) (h2 : |dv T.2 - Real.cos t| ≤ cosBound |t|/2^48)
    (h3 : |dv T.1 - Real.sin t| ≤ 1/2^38 * |t|) :
    Turn |t| (Real.cos (q*(π/2) + t)) (Real.sin (q*(π/2) + t)) (quad (BitVec.ofNat 32 q) T).1 (quad (BitVec.ofNat 32 q) T).2 := by
  have p3 := Real.pi_gt_three
  have ce : |Real.cos t| = Real.cos |t| := by
    rw [Real.cos_abs, abs_of_nonneg]
    exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by have := (abs_le.mp t1).1; norm_num [-abs_nonneg, -abs_mul] at *; linarith)
      (by have := (abs_le.mp t1).2; norm_num [-abs_nonneg, -abs_mul] at *; linarith)
  have se : |Real.sin t| = Real.sin |t| := by
    rcases le_total 0 t with c | c
    · rw [abs_of_nonneg c, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi c (by
        have := (abs_le.mp t1).2; norm_num [-abs_nonneg, -abs_mul] at *; linarith))]
    · rw [abs_of_nonpos c, Real.sin_neg, abs_of_nonpos]
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := -t) (by linarith) (by have := (abs_le.mp t1).1; norm_num [-abs_nonneg, -abs_mul] at *; linarith)
      rw [Real.sin_neg] at this; linarith
  obtain ⟨n1, d1⟩ := ok_dneg o1
  obtain ⟨n2, d2⟩ := ok_dneg o2
  have h1' : |dv (dneg T.1) - -Real.sin t| ≤ sinBound |t|/2^48 := by rw [d1, neg_sub_neg, abs_sub_comm]; exact h1
  have h2' : |dv (dneg T.2) - -Real.cos t| ≤ cosBound |t|/2^48 := by rw [d2, neg_sub_neg, abs_sub_comm]; exact h2
  have k0 := abs_nonneg t
  have hp := Real.pi_lt_d6
  have g1 : |dv T.1 - Real.sin t| ≤ 1/2^30 * |Real.sin t| := by
    have := Real.mul_le_sin k0 (by linarith)
    have w : 1/2 * |t| ≤ 2/π * |t| := mul_le_mul_of_nonneg_right (by rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith) k0
    rw [se]; norm_num [-abs_nonneg, -abs_mul] at *; linarith
  have g2 : |dv T.2 - Real.cos t| ≤ 1/2^30 * |Real.cos t| := by
    have lo : 1/2 ≤ Real.cos |t| := by
      have := Real.one_sub_sq_div_two_le_cos (x := |t|)
      nlinarith
    have up : cosBound |t| ≤ 100 := by
      unfold cosBound
      have := Real.sin_le_one |t|
      have : |t| * Real.sin |t| ≤ 0.7854*1 := mul_le_mul t1 this (by rw [← se]; exact abs_nonneg _) (by norm_num)
      norm_num [-abs_nonneg, -abs_mul] at *; linarith
    rw [ce]
    refine h2.trans ?_
    norm_num [-abs_nonneg, -abs_mul] at *; linarith
  have g1' : |dv (dneg T.1) - -Real.sin t| ≤ 1/2^30 * |(-Real.sin t)| := by rw [d1, neg_sub_neg, abs_sub_comm, abs_neg]; exact g1
  have g2' : |dv (dneg T.2) - -Real.cos t| ≤ 1/2^30 * |(-Real.cos t)| := by rw [d2, neg_sub_neg, abs_sub_comm, abs_neg]; exact g2
  interval_cases q
  · rw [show ((0:ℕ):ℝ)*(π/2) + t = t by push_cast; ring]
    exact ⟨o2, o1, g2, g1, .inl ⟨ce, se, h2, h1⟩⟩
  · rw [show ((1:ℕ):ℝ)*(π/2) + t = t + π/2 by push_cast; ring, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    exact ⟨n1, o2, g1', g2, .inr ⟨by rw [abs_neg]; exact se, ce, h1', h2⟩⟩
  · rw [show ((2:ℕ):ℝ)*(π/2) + t = t + π by push_cast; ring, Real.cos_add_pi, Real.sin_add_pi]
    exact ⟨n2, n1, g2', g1', .inl ⟨by rw [abs_neg]; exact ce, by rw [abs_neg]; exact se, h2', h1'⟩⟩
  · rw [show ((3:ℕ):ℝ)*(π/2) + t = t + π/2 + π by push_cast; ring, Real.cos_add_pi, Real.sin_add_pi, Real.cos_add_pi_div_two,
      Real.sin_add_pi_div_two, neg_neg]
    exact ⟨o1, n2, g1, g2', .inr ⟨se, by rw [abs_neg]; exact ce, h1, h2'⟩⟩

/-- The phase: `x - π/4`, or `x - 3π/4` with `shift`. -/
noncomputable def chi (shift : Bool) (x : ℝ) : ℝ := x - π/4 - cond shift (π/2) 0

theorem wave_code (shift : Bool) {x : BitVec 32} (lo : 0x41000000 ≤ x.toNat) (hi : x.toNat < 0x7f800000) :
    ∃ θ : ℝ, 1/2^36 ≤ θ ∧ θ ≤ 0.7854 ∧
      Turn θ (Real.cos (chi shift (real x))) (Real.sin (chi shift (real x))) (waveOf shift x).1 (waveOf shift x).2 := by
  obtain ⟨j, q, r, q4, hq, hx, r0, r1, o, e⟩ := reduce_near lo hi
  have top : |r| ≤ 0.7854 := by have := Real.pi_lt_d6; norm_num [-abs_nonneg, -abs_mul] at *; linarith
  obtain ⟨o1, o2, h1, h2, h3⟩ := sincos_near o r0 r1 e
  obtain ⟨j', q', q4', word, ph⟩ : ∃ (j' : ℤ) (q' : ℕ), q' < 4 ∧
      cond shift (((asif_bessel_payne_hanek x).1 - 1#32) &&& 3#32) (asif_bessel_payne_hanek x).1 = BitVec.ofNat 32 q' ∧
      chi shift (real x) = (q'*(π/2) + r) + j'*(2*π) := by
    rw [hq]
    unfold chi
    cases shift
    · refine ⟨j, q, q4, rfl, ?_⟩
      rw [hx]; simp only [Bool.cond_false]; ring
    · simp only [Bool.cond_true]
      rcases Nat.eq_zero_or_pos q with z | p
      · refine ⟨j-1, 3, by omega, by rw [z]; decide, ?_⟩
        rw [hx, z]; push_cast; ring
      · refine ⟨j, q-1, by omega, (by decide : ∀ q < 4, 0 < q → ((BitVec.ofNat 32 q - 1#32) &&& 3#32) = BitVec.ofNat 32 (q-1)) q q4 p, ?_⟩
        rw [hx, Nat.cast_sub p]; push_cast; ring
  refine ⟨|r|, r0, top, ?_⟩
  rw [ph, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  unfold waveOf
  rw [word]
  exact quad_near q4' top o1 o2 h1 h2 h3

/-! ### The sum -/

theorem osc_core {P Q C S : DF} {p q c s ec es : ℝ} (FP : Fit (1003/1000) P) (eP : |dv P - p| ≤ 3.3/2^48) (p0 : 998/1000 ≤ p)
    (p1 : p ≤ 1002/1000) (FQ : Fit (475/10000) Q) (eQ : |dv Q - q| ≤ 1/2^48) (q1 : |q| ≤ 472/10000) (oC : Ok C) (oS : Ok S)
    (c0 : 1/2^38 ≤ |c|) (c1 : |c| ≤ 1) (s0 : 1/2^38 ≤ |s|) (s1 : |s| ≤ 1) (hc : |dv C - c| ≤ ec/2^48) (hs : |dv S - s| ≤ es/2^48)
    (rc : |dv C - c| ≤ 1/2^30 * |c|) (rs : |dv S - s| ≤ 1/2^30 * |s|) :
    Fit (1004/1000 * |c| + 48/1000 * |s|) (asif_df_add (asif_df_mul P C) (asif_df_mul Q S)) ∧
    |dv (asif_df_add (asif_df_mul P C) (asif_df_mul Q S)) - (p*c + q*s)| ≤
      (1002/1000*ec + 33/10 * |c| + 472/10000*es + 2 * |s| + 911/100*(1004/1000 * |c| + 48/1000 * |s|))/2^48 ∧
    |real (asif_df_add (asif_df_mul P C) (asif_df_mul Q S)).lo| ≤ 1/2^22 * |p*c + q*s| + 1/2^35 := by
  have bC : |dv C| ≤ (1+1/2^30) * |c| := by have := abs_near rc; linarith
  have bS : |dv S| ≤ (1+1/2^30) * |s| := by have := abs_near rs; linarith
  have FC : Fit ((1+1/2^21) * |c|) C := Fit.of_ok oC bC (by norm_num [-abs_nonneg, -abs_mul] at *; linarith) (by positivity)
  have FS : Fit ((1+1/2^21) * |s|) S := Fit.of_ok oS bS (by norm_num [-abs_nonneg, -abs_mul] at *; linarith) (by positivity)
  obtain ⟨F1, e1⟩ := mul_fit FP FC (by norm_num [-abs_nonneg, -abs_mul] at *; linarith) (by norm_num [-abs_nonneg, -abs_mul] at *; linarith)
  obtain ⟨F2, e2⟩ := mul_fit FQ FS (by norm_num [-abs_nonneg, -abs_mul] at *; linarith) (by norm_num [-abs_nonneg, -abs_mul] at *; linarith)
  obtain ⟨F3, e3⟩ := add_fit F1 F2 (by norm_num [-abs_nonneg, -abs_mul] at *; linarith) (by norm_num [-abs_nonneg, -abs_mul] at *; linarith)
  obtain ⟨-, -, -, l3⟩ := add_crude (M := 1.1) F1.hi F1.lo F2.hi F2.lo (F1.big.trans (by norm_num [-abs_nonneg, -abs_mul] at *; linarith))
    (F1.small.trans (by norm_num [-abs_nonneg, -abs_mul] at *; linarith)) (F2.big.trans (by norm_num [-abs_nonneg, -abs_mul] at *; linarith)) (F2.small.trans (by norm_num [-abs_nonneg, -abs_mul] at *; linarith))
    (by norm_num)
  refine ⟨fit_mono F3 (by norm_num [-abs_nonneg, -abs_mul] at *; linarith), ?_⟩
  generalize real (asif_df_add (asif_df_mul P C) (asif_df_mul Q S)).lo = L at *
  generalize dv (asif_df_add (asif_df_mul P C) (asif_df_mul Q S)) = R at *
  generalize dv (asif_df_mul P C) = U at *
  generalize dv (asif_df_mul Q S) = V at *
  have m1 := mul_le_abs eP bC
  have m2 : |p*(dv C - c)| ≤ 1002/1000*(ec/2^48) := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < p)]; gcongr
  have m3 := mul_le_abs eQ bS
  have m4 := mul_le_abs q1 hs
  have m5 : |p*(dv C - c)| ≤ 1002/1000*(1/2^30 * |c|) := by rw [abs_mul, abs_of_pos (by linarith : 0 < p)]; gcongr
  have m6 := mul_le_abs q1 rs
  have e : R - (p*c + q*s) = (R - (U + V)) + (U - dv P*dv C) + (V - dv Q*dv S) + (dv P - p)*dv C + p*(dv C - c) + (dv Q - q)*dv S + q*(dv S - s) := by ring
  have e' : U + V - (p*c + q*s) = (U - dv P*dv C) + (V - dv Q*dv S) + (dv P - p)*dv C + p*(dv C - c) + (dv Q - q)*dv S + q*(dv S - s) := by ring
  have t1 := abs_add_le ((R - (U + V)) + (U - dv P*dv C) + (V - dv Q*dv S) + (dv P - p)*dv C + p*(dv C - c) + (dv Q - q)*dv S) (q*(dv S - s))
  have t2 := abs_add_le ((R - (U + V)) + (U - dv P*dv C) + (V - dv Q*dv S) + (dv P - p)*dv C + p*(dv C - c)) ((dv Q - q)*dv S)
  have t3 := abs_add_le ((R - (U + V)) + (U - dv P*dv C) + (V - dv Q*dv S) + (dv P - p)*dv C) (p*(dv C - c))
  have t4 := abs_add_le ((R - (U + V)) + (U - dv P*dv C) + (V - dv Q*dv S)) ((dv P - p)*dv C)
  have t5 := abs_add_le ((R - (U + V)) + (U - dv P*dv C)) (V - dv Q*dv S)
  have t6 := abs_add_le (R - (U + V)) (U - dv P*dv C)
  have u1 := abs_add_le ((U - dv P*dv C) + (V - dv Q*dv S) + (dv P - p)*dv C + p*(dv C - c) + (dv Q - q)*dv S) (q*(dv S - s))
  have u2 := abs_add_le ((U - dv P*dv C) + (V - dv Q*dv S) + (dv P - p)*dv C + p*(dv C - c)) ((dv Q - q)*dv S)
  have u3 := abs_add_le ((U - dv P*dv C) + (V - dv Q*dv S) + (dv P - p)*dv C) (p*(dv C - c))
  have u4 := abs_add_le ((U - dv P*dv C) + (V - dv Q*dv S)) ((dv P - p)*dv C)
  have u5 := abs_add_le (U - dv P*dv C) (V - dv Q*dv S)
  constructor
  · rw [e]
    clear e e' u1 u2 u3 u4 u5 l3 m5 m6
    simp only [add_div, mul_add] at *
    norm_num [-abs_nonneg, -abs_mul] at *; linarith
  · have w : |U + V - (p*c + q*s)| ≤ 1/2^29 := by
      rw [e']
      clear e e' t1 t2 t3 t4 t5 t6 l3 m2 m4 hc hs
      norm_num [-abs_nonneg, -abs_mul] at *; linarith
    have := abs_near w
    clear t1 t2 t3 t4 t5 t6 u1 u2 u3 u4 u5 m1 m2 m3 m4 m5 m6 e e' w
    norm_num [-abs_nonneg, -abs_mul] at *; linarith

end AsIfReal.BesselJ
