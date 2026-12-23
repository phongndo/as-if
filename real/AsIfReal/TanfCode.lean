import AsIf.MathCore.TanfShape
import AsIf.MathCore.SinhPair
import AsIfReal.TrigReduce
import AsIfReal.Atanh

/-!
The error of the C code: the pair before the last rounding against `tan x`.
-/

namespace AsIfReal.Tanf
open Real AsIf AsIf.MathCore AsIf.Tanf AsIf.Trig.Reduce AsIfReal.Trig.Reduce Softsign AsIfReal.BesselJ
open AsIfReal.Asinh (within_real)
open AsIf.Model (Within)
open AsIf.EFT.Lane (val)

set_option maxRecDepth 10000
set_option exponentiation.threshold 6000

theorem word_ratio {x y : W} (h : |real x| ≤ 1/2^24 * |real y|) : 2^24*(val x).natAbs ≤ (val y).natAbs := by
  unfold real at h
  rw [abs_div, abs_div, abs_int, abs_int, abs_of_pos (by positivity : (0:ℝ) < 2^149), mul_div_assoc',
    div_le_div_iff_of_pos_right (by positivity)] at h
  have : ((2^24*(val x).natAbs : ℕ) : ℝ) ≤ ((val y).natAbs : ℕ) := by push_cast; linarith
  exact_mod_cast this

/-- The quotient of two pairs. -/
theorem quot_pair {A B : DF} (oA : Ok A) (oB : Ok B) (a0 : 1/2^40 ≤ |real A.hi|) (a1 : |real A.hi| ≤ 2^20) (b0 : 1/2^40 ≤ |real B.hi|)
    (b1 : |real B.hi| ≤ 2^20) : Ok (asif_df_div A B) ∧ |dv (asif_df_div A B) * dv B - dv A| ≤ |real A.hi|/2^44 := by
  have la := word_ratio oA.small
  have lb := word_ratio oB.small
  obtain ⟨X, hX⟩ : ∃ X, X = |Real32.rv A.hi| := ⟨_, rfl⟩
  have eX : ((X:ℚ):ℝ) = |real A.hi| := by rw [hX, Softsign.real_rv]; push_cast; rfl
  have hx : Real32.rv A.hi = X ∨ Real32.rv A.hi = -X := by
    rw [hX]; rcases abs_choice (Real32.rv A.hi) with h | h <;> rw [h] <;> simp
  have x0 : 1/2^40 ≤ X := by
    have : ((1/2^40 : ℚ):ℝ) ≤ (X:ℝ) := by rw [eX]; push_cast; exact a0
    exact_mod_cast this
  have x1 : X ≤ 2^20 := by
    have : (X:ℝ) ≤ ((2^20 : ℚ):ℝ) := by rw [eX]; push_cast; exact a1
    exact_mod_cast this
  have eB : ((|Real32.rv B.hi| : ℚ):ℝ) = |real B.hi| := by rw [Softsign.real_rv]; push_cast; rfl
  have wide : Within (Real32.rv B.hi) (2^20) := by
    have : |Real32.rv B.hi| ≤ 2^20 := by
      have : ((|Real32.rv B.hi| : ℚ):ℝ) ≤ ((2^20 : ℚ):ℝ) := by rw [eB]; push_cast; exact b1
      exact_mod_cast this
    exact abs_le.mp this
  have away : 1/2^40 ≤ Real32.rv B.hi ∨ Real32.rv B.hi ≤ -(1/2^40) := by
    have : 1/2^40 ≤ |Real32.rv B.hi| := by
      have : ((1/2^40 : ℚ):ℝ) ≤ ((|Real32.rv B.hi| : ℚ):ℝ) := by rw [eB]; push_cast; exact b0
      exact_mod_cast this
    rcases le_abs.mp this with h | h
    · exact .inl h
    · exact .inr (by linarith)
  obtain ⟨f1, f2, near⟩ := AsIf.Tanpi.div_near oA.hi oA.lo oB.hi oB.lo la lb hx x0 x1 wide away
  have small := AsIf.Hyp.div_ratio oA.hi oA.lo oB.hi oB.lo la lb hx x0 x1 wide away
  refine ⟨⟨f1, f2, natAbs_real small⟩, ?_⟩
  have near := within_real near
  push_cast at near
  rw [eX] at near
  unfold dv
  simp only [Softsign.real_rv] at near ⊢
  exact near

theorem hi_near {A : DF} (o : Ok A) : |real A.hi - dv A| ≤ 1/2^23*|dv A| := by
  have s := o.small
  have e : real A.hi - dv A = -real A.lo := by unfold dv; ring
  have h := abs_sub_abs_le_abs_sub (real A.hi) (dv A)
  rw [e, abs_neg] at h ⊢
  linarith [abs_nonneg (real A.hi)]

/-- The quotient of two pairs that are near `a` and `b`, relative to `a/b`. -/
theorem quot_near {A B : DF} {a b α β : ℝ} (gA : Good A a α) (gB : Good B b β) (a0 : 1/2^32 ≤ |a|) (a1 : |a| ≤ 1) (b0 : 1/2^32 ≤ |b|) (b1 : |b| ≤ 1)
    (hα : α ≤ |a|/2^20) (hβ : β ≤ |b|/2^20) : Ok (asif_df_div A B) ∧
    |dv (asif_df_div A B) - a/b| ≤ (1+1/2^18)*(|a|/|b|)*(α/|a| + β/|b| + 1/2^44) := by
  have ha := hi_near gA.ok
  have hb := hi_near gB.ok
  have na := gA.near
  have nb := gB.near
  have pa : 0 < |a| := lt_of_lt_of_le (by positivity) a0
  have pb : 0 < |b| := lt_of_lt_of_le (by positivity) b0
  have α0 := (abs_nonneg _).trans na
  have β0 := (abs_nonneg _).trans nb
  have s1 := abs_sub_abs_le_abs_sub (dv A) a
  have s2 := abs_sub_abs_le_abs_sub (dv B) b
  have s2' := abs_sub_abs_le_abs_sub b (dv B)
  have s1' := abs_sub_abs_le_abs_sub a (dv A)
  rw [abs_sub_comm] at s1' s2'
  have t1 := abs_sub_abs_le_abs_sub (real A.hi) (dv A)
  have t1' := abs_sub_abs_le_abs_sub (dv A) (real A.hi)
  have t2 := abs_sub_abs_le_abs_sub (real B.hi) (dv B)
  have t2' := abs_sub_abs_le_abs_sub (dv B) (real B.hi)
  rw [abs_sub_comm] at t1' t2'
  obtain ⟨o, q⟩ := quot_pair gA.ok gB.ok (by linarith) (by linarith) (by linarith) (by linarith)
  refine ⟨o, ?_⟩
  have Bl : (1-1/2^20)*|b| ≤ |dv B| := by linarith
  have Bp : 0 < |dv B| := lt_of_lt_of_le (by positivity) Bl
  have B0 : dv B ≠ 0 := abs_pos.mp Bp
  have b0' : b ≠ 0 := abs_pos.mp pb
  have e : dv (asif_df_div A B) - a/b = ((dv (asif_df_div A B)*dv B - dv A)*b + ((dv A - a)*b - a*(dv B - b)))/(dv B*b) := by field_simp; ring
  rw [e, abs_div, abs_mul, div_le_iff₀ (mul_pos Bp pb)]
  have n1 : |(dv (asif_df_div A B)*dv B - dv A)*b| ≤ (1+1/2^19)*|a|/2^44*|b| := by
    rw [abs_mul]; refine mul_le_mul_of_nonneg_right (q.trans ?_) pb.le
    gcongr; linarith
  have n2 : |(dv A - a)*b - a*(dv B - b)| ≤ α*|b| + |a| *β := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right na pb.le) (mul_le_mul_of_nonneg_left nb pa.le)
  refine (abs_add_le _ _).trans ((add_le_add n1 n2).trans ?_)
  have e2 : (1+1/2^18)*(|a|/|b|)*(α/|a| + β/|b| + 1/2^44)*(|dv B| * |b|) = (1+1/2^18)*|dv B| *(α + |a| *β/|b| + |a|/2^44) := by field_simp
  rw [e2]
  have k : (1+1/2^19)*|b| ≤ (1+1/2^18)*|dv B| := by linarith
  have r0 : 0 ≤ α + |a| *β/|b| + |a|/2^44 := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right k r0)
  have e3 : (1+1/2^19)*|b| *(α + |a| *β/|b| + |a|/2^44) = (1+1/2^19)*(α*|b| + |a| *β) + (1+1/2^19)*|a|/2^44*|b| := by field_simp
  rw [e3]
  have : 0 ≤ α*|b| + |a| *β := by positivity
  linarith

/-- The error of the C code relative to the tangent, in units of `2^-48`, at the distance `θ` from a zero or a pole. -/
noncomputable def relErr (g θ : ℝ) : ℝ := (if θ ≤ 2/83 then (80.01+g)*θ else 27.01*θ + 3.38 + g*θ*cos θ)/sin θ + (29.01 + g*θ*sin θ)/cos θ + 16

/-- The size of the tangent at the distance `θ` from a zero, or with `flip` from a pole. -/
noncomputable def tanS' (flip : Bool) (θ : ℝ) : ℝ := cond flip (cos θ/sin θ) (sin θ/cos θ)

theorem combine {s c a b e : ℝ} (s0 : 0 < s) (c0 : 0 < c) (one : s^2 + c^2 = 1) (e0 : 0 ≤ e) (flip : Bool) :
    cond flip (c/s) (s/c)*((a/2^48 + e)/s + (b/2^48 + e)/c + 1/2^44) ≤
      cond flip (c/s) (s/c)*(a/s + b/c + 16)/2^48 + 1.42*e*(1 + (cond flip (c/s) (s/c))^2) := by
  have sc : s + c ≤ 1.42 := by nlinarith [sq_nonneg (s-c)]
  have key : cond flip (c/s) (s/c)*(1/s + 1/c) ≤ 1.42*(1 + (cond flip (c/s) (s/c))^2) := by
    cases flip
    · have h1 : s/c*(1/s+1/c) = (s+c)/c^2 := by field_simp; ring
      have h2 : 1 + (s/c)^2 = 1/c^2 := by rw [div_pow, one_add_div (pow_ne_zero 2 c0.ne'), add_comm, one]
      rw [Bool.cond_false, h1, h2, mul_one_div]; gcongr
    · have h1 : c/s*(1/s+1/c) = (s+c)/s^2 := by field_simp; ring
      have h2 : 1 + (c/s)^2 = 1/s^2 := by rw [div_pow, one_add_div (pow_ne_zero 2 s0.ne'), one]
      rw [Bool.cond_true, h1, h2, mul_one_div]; gcongr
  generalize cond flip (c/s) (s/c) = T at *
  have h : T*((a/2^48 + e)/s + (b/2^48 + e)/c + 1/2^44) = T*(a/s + b/c + 16)/2^48 + e*(T*(1/s + 1/c)) := by ring
  rw [h]
  have := mul_le_mul_of_nonneg_left key e0
  linarith

/-- **The C code before the last rounding.** -/
theorem pair_near {x : W} (lo : 0x39800000 ≤ x.toNat) (hi : x.toNat < 0x7f800000) : ∃ (k : ℤ) (t : ℝ), real x = k*(π/2) + t ∧ 1/2^30 ≤ |t| ∧ |t| ≤ 0.79 ∧
    Ok (tanPair x) ∧ |dv (tanPair x) - tan (real x)| ≤ (1+1/2^18)*(tanS' (decide (k%2 = 1)) |t| *relErr (argRel x) |t|/2^48 + 1.42*argAbs x*(1+tanS' (decide (k%2 = 1)) |t|^2)) := by
  obtain ⟨k, q, t, q4, kq, hq, hx, t0, t1, gs, gs', gc⟩ := waves_near lo hi
  refine ⟨k, t, hx, t0, t1, ?_⟩
  have g := argRel_range x
  have ab := argAbs_range lo
  have θ0 : 0 < |t| := lt_of_lt_of_le (by positivity) t0
  have c1 := cos_big t1
  have s1 := sin_big t1
  have cl : cos t ≤ 1 := cos_le_one t
  have sl : |sin t| ≤ |t| := abs_sin_le_abs
  have sb : 0.89*|t| ≤ |sin t| := by
    refine le_trans ?_ s1
    have : |t|^2 ≤ 0.79^2 := by gcongr
    nlinarith
  have s0 : 0 < |sin t| := lt_of_lt_of_le (by positivity) sb
  have c0 : 0 < cos t := by linarith
  -- the errors of the two waves are small
  have cosE : cosErr x t ≤ |cos t|/2^20 := by
    unfold cosErr
    have : argRel x*|t| * |sin t| ≤ 10.4*0.79*0.79 := by
      refine mul_le_mul (mul_le_mul g.2 t1 (abs_nonneg _) (by norm_num)) (sl.trans t1) (abs_nonneg _) (by norm_num)
    rw [abs_of_pos c0]; linarith [ab.2]
  have hcl : |cos t| ≤ 1 := by rw [abs_of_pos c0]; exact cl
  have hcb : 1/2^32 ≤ |cos t| := by rw [abs_of_pos c0]; linarith
  have hsl : |sin t| ≤ 1 := by linarith
  have hsb : 1/2^32 ≤ |sin t| := by linarith
  have ca : cos |t| = cos t := cos_abs t
  have sa : sin |t| = |sin t| := by
    rcases abs_cases t with ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [h, abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi h' (by linarith [pi_gt_three]))]
    · rw [h, sin_neg, abs_of_nonpos (by rw [← neg_nonneg, ← sin_neg]; exact sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_gt_three]))]
  have one : (sin |t|)^2 + (cos |t|)^2 = 1 := sin_sq_add_cos_sq _
  have s0' : 0 < sin |t| := by rw [sa]; exact s0
  have c0' : 0 < cos |t| := by rw [ca]; exact c0
  have sinE : sinErr x t ≤ |sin t|/2^20 := by
    have : sinErr x t ≤ |t|/2^26 := by
      unfold sinErr
      have h1 : argRel x*|t| ≤ 10.4*|t| := mul_le_mul_of_nonneg_right g.2 (abs_nonneg _)
      have h2 : argRel x*|t| *cos t ≤ 10.4*|t| := (mul_le_of_le_one_right (mul_nonneg g.1 (abs_nonneg _)) cl).trans h1
      split
      · have : (80.01+argRel x)*|t| ≤ 200*|t| := by linarith
        linarith [ab.2]
      · linarith [ab.2]
    linarith
  have par : (k%2 = 1 ↔ q%2 = 1) := by omega
  have cE : cosErr x t = (29.01 + argRel x*|t| *sin |t|)/2^48 + argAbs x := by unfold cosErr; rw [sa]
  have sE : sinErr x t = (if |t| ≤ 2/83 then (80.01+argRel x)*|t| else 27.01*|t| + 3.38 + argRel x*|t| *cos |t|)/2^48 + argAbs x := by
    unfold sinErr; rw [ca]
  by_cases odd : k%2 = 1
  · have w : ((quadOf x &&& 1#32) != 0) = true := by
      rw [hq]; have := par.mp odd; interval_cases q <;> first | omega | decide
    have eP : tanPair x = asif_df_div ⟨fneg (wavesOf x).2.hi, fneg (wavesOf x).2.lo⟩ (wavesOf x).1 := by unfold tanPair; rw [w, Bool.cond_true]
    obtain ⟨m, hm⟩ : ∃ m, k = 2*m+1 := ⟨k/2, by omega⟩
    have T : tan (real x) = -cos t/sin t := by
      rw [hx, hm, show ((2*m+1 : ℤ):ℝ)*(π/2) + t = t + π/2 + m*π by push_cast; ring, tan_add_int_mul_pi, tan_eq_sin_div_cos, sin_add_pi_div_two, cos_add_pi_div_two,
        div_neg, neg_div]
    obtain ⟨o, e⟩ := quot_near gc.neg gs (by rw [abs_neg]; exact hcb) (by rw [abs_neg]; exact hcl) hsb hsl (by rw [abs_neg]; exact cosE) sinE
    rw [eP, T]
    refine ⟨o, e.trans ?_⟩
    rw [abs_neg, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [abs_of_pos c0, ← ca, ← sa, cE, sE, add_comm (_/cos |t|)]
    have := combine (a := if |t| ≤ 2/83 then (80.01+argRel x)*|t| else 27.01*|t| + 3.38 + argRel x*|t| *cos |t|) (b := 29.01 + argRel x*|t| *sin |t|) s0' c0' one ab.1 true
    unfold tanS' relErr
    rw [decide_eq_true odd]
    exact this
  · have w : ((quadOf x &&& 1#32) != 0) = false := by
      rw [hq]; have : ¬ q%2 = 1 := fun h => odd (par.mpr h)
      interval_cases q <;> first | omega | decide
    have eP : tanPair x = asif_df_div (wavesOf x).1 (wavesOf x).2 := by unfold tanPair; rw [w, Bool.cond_false]
    obtain ⟨m, hm⟩ : ∃ m, k = 2*m := ⟨k/2, by omega⟩
    have T : tan (real x) = sin t/cos t := by
      rw [hx, hm, show ((2*m : ℤ):ℝ)*(π/2) + t = t + m*π by push_cast; ring, tan_add_int_mul_pi, tan_eq_sin_div_cos]
    obtain ⟨o, e⟩ := quot_near gs gc hsb hsl hcb hcl sinE cosE
    rw [eP, T]
    refine ⟨o, e.trans ?_⟩
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [abs_of_pos c0, ← ca, ← sa, cE, sE]
    have := combine (a := if |t| ≤ 2/83 then (80.01+argRel x)*|t| else 27.01*|t| + 3.38 + argRel x*|t| *cos |t|) (b := 29.01 + argRel x*|t| *sin |t|) s0' c0' one ab.1 false
    unfold tanS' relErr
    rw [decide_eq_false odd]
    exact this

end AsIfReal.Tanf
