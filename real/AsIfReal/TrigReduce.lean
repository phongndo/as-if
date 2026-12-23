import AsIfReal.TrigReduceMid
import AsIfReal.TrigReduceCore

/-!
The argument reduction of `sinf`, `cosf`, `tanf` and `sincf` for a word `x` with `2^-12 ≤ x < ∞`: the error of the reduced argument, of its
sine and cosine, and of `sin x` and `cos x` before the last rounding.
-/

namespace AsIfReal.Trig.Reduce
open Real AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIf.Trig.Reduce Softsign

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

/-! ### The reduced argument -/

/-- The part of the error that is relative to the rest, in units of `2^-48`. -/
noncomputable def argRel (x : W) : ℝ := if x.toNat < 0x3f490fdb then 0 else if x.toNat < 0x47000000 then 2.1 else 10.4

/-- The part that is not: the missing digits of `π/2` below `2^15`, the cut after 64 bits of the fraction above. -/
noncomputable def argAbs (x : W) : ℝ := if x.toNat < 0x3f490fdb then 0 else if x.toNat < 0x47000000 then real x/2^72 else 1/2^63

theorem size_between {x : W} (lo : 0x39800000 ≤ x.toNat) {n v : ℕ} (hv : value F.n n = v) (hi : x.toNat ≤ n) (h : n < 2^31) :
    0 < real x ∧ real x ≤ (v:ℝ)/2^149 := by
  have c := val_code x
  rw [Nat.mod_eq_of_lt (by omega)] at c
  have p : 0 < value F.n x.toNat := lt_of_lt_of_le (by decide +kernel : 0 < value F.n 0x39800000) (value_le.mpr lo)
  have l := value_le.mpr hi
  rw [hv] at l
  have := c.2.1 (by omega)
  have e : val x = (value F.n x.toNat : ℤ) := by omega
  unfold real
  rw [e, Int.cast_natCast]
  refine ⟨div_pos (by exact_mod_cast p) (by positivity), ?_⟩
  rw [div_le_div_iff_of_pos_right (by positivity)]
  exact_mod_cast l

theorem first_shape {x : W} (hi : x.toNat < 0x3f490fdb) : asif_mc_trig_reduce x = (0#32, ⟨x, 0#32⟩) := by
  have m : x &&& 0x7fffffff#32 = x := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    exact (Nat.and_two_pow_sub_one_eq_mod _ 31).trans (Nat.mod_eq_of_lt (by omega))
  have c1 : BitVec.ult (x &&& 0x7fffffff#32) 0x3f490fdb#32 = true := by
    rw [m]; exact decide_eq_true hi
  unfold asif_mc_trig_reduce
  dsimp only
  rw [c1]
  rfl

theorem last_shape {x : W} (lo : 0x47000000 ≤ x.toNat) (hi : x.toNat < 0x7f800000) : asif_mc_trig_reduce x = asif_mc_payne_hanek x := by
  have m : x &&& 0x7fffffff#32 = x := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    exact (Nat.and_two_pow_sub_one_eq_mod _ 31).trans (Nat.mod_eq_of_lt (by omega))
  have c1 : BitVec.ult (x &&& 0x7fffffff#32) 0x3f490fdb#32 = false := by
    rw [m]; exact decide_eq_false (by change ¬ x.toNat < 0x3f490fdb; omega)
  have c2 : BitVec.ule 0x47000000#32 (x &&& 0x7fffffff#32) = true := by
    rw [m]; exact decide_eq_true lo
  unfold asif_mc_trig_reduce
  dsimp only
  rw [c1, c2]
  rfl

/-- **`asif_mc_trig_reduce`**: the quadrant and the rest of `x`. -/
theorem reduce_near {x : W} (lo : 0x39800000 ≤ x.toNat) (hi : x.toNat < 0x7f800000) : ∃ (k : ℤ) (q : ℕ) (t : ℝ), q < 4 ∧ k%4 = q ∧
    quadOf x = BitVec.ofNat 32 q ∧ real x = k*(π/2) + t ∧ 1/2^30 ≤ |t| ∧ |t| ≤ 0.79 ∧ Ok (asif_mc_trig_reduce x).2 ∧
      |dv (asif_mc_trig_reduce x).2 - t| ≤ argRel x/2^48*|t| + argAbs x := by
  have away {k : ℤ} {t : ℝ} (h : real x = k*(π/2) + t) : 1/2^30 ≤ |t| := by
    have := far_from_multiples lo hi k
    rwa [h, add_sub_cancel_left] at this
  unfold quadOf argRel argAbs
  by_cases c1 : x.toNat < 0x3f490fdb
  · rw [ite_eq_left c1, ite_eq_left c1, first_shape c1]
    obtain ⟨p, u⟩ := size_between lo (n := 0x3f490fdb) (v := 13176795*2^125) (by decide +kernel) c1.le (by decide)
    have fx : finite x := by unfold finite; rw [F_inf, Nat.mod_eq_of_lt (by change _ < 2^31; omega)]; exact hi
    have z : real 0#32 = 0 := by unfold real; rw [show val 0#32 = 0 by decide +kernel]; simp
    have e : real x = ((0:ℤ):ℝ)*(π/2) + real x := by simp
    refine ⟨0, 0, real x, by decide, rfl, rfl, e, away e, ?_, ⟨fx, (by decide +kernel : finite 0#32), ?_⟩, ?_⟩
    · rw [abs_of_pos p]; refine u.trans ?_; norm_num
    · dsimp only; rw [z, abs_zero]; positivity
    · unfold dv; dsimp only; rw [z]; simp
  · rw [ite_eq_right c1, ite_eq_right c1]
    by_cases c2 : x.toNat < 0x47000000
    · rw [ite_eq_left c2, ite_eq_left c2]
      obtain ⟨k, q, t, h1, h2, h3, h4, h5, h6, h7⟩ := mid_near (not_lt.mp c1) c2
      exact ⟨k, q, t, h1, h2, h3, h4, away h4, h5, h6, h7⟩
    · rw [ite_eq_right c2, ite_eq_right c2, last_shape (not_lt.mp c2) hi]
      obtain ⟨k, q, t, h1, h2, h3, h4, h5, h6, h7⟩ := payne_near (not_lt.mp c2) hi
      refine ⟨k, q, t, h1, h2, h3, h4, away h4, h5.trans ?_, h6, h7⟩
      have := Real.pi_lt_d4
      norm_num at *; linarith

theorem argRel_range (x : W) : 0 ≤ argRel x ∧ argRel x ≤ 10.4 := by
  unfold argRel; split
  · norm_num
  · split <;> norm_num

theorem argAbs_range {x : W} (lo : 0x39800000 ≤ x.toNat) : 0 ≤ argAbs x ∧ argAbs x ≤ 1/2^57 := by
  unfold argAbs; split
  · norm_num
  · split
    · rename_i h
      obtain ⟨p, u⟩ := size_between lo (n := 0x47000000) (v := 2^164) (by decide +kernel) h.le (by decide)
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ (by positivity)]; refine u.trans ?_; norm_num
    · norm_num

/-- The same error relative to the rest. -/
theorem arg_relative {x : W} (lo : 0x39800000 ≤ x.toNat) {t : ℝ} (t0 : 1/2^30 ≤ |t|) :
    argRel x/2^48*|t| + argAbs x ≤ 1/2^26*|t| := by
  obtain ⟨r0, r1⟩ := argRel_range x
  obtain ⟨a0, a1⟩ := argAbs_range lo
  have : argRel x/2^48*|t| ≤ 10.4/2^48*|t| := by gcongr
  norm_num [-abs_nonneg] at *; linarith

theorem reduce_relative {x : W} (lo : 0x39800000 ≤ x.toNat) (hi : x.toNat < 0x7f800000) : ∃ (k : ℤ) (q : ℕ) (t : ℝ), q < 4 ∧ k%4 = q ∧
    quadOf x = BitVec.ofNat 32 q ∧ real x = k*(π/2) + t ∧ 1/2^30 ≤ |t| ∧ |t| ≤ 0.79 ∧ Ok (asif_mc_trig_reduce x).2 ∧
      |dv (asif_mc_trig_reduce x).2 - t| ≤ 1/2^26*|t| := by
  obtain ⟨k, q, t, h1, h2, h3, h4, h5, h6, h7, h8⟩ := reduce_near lo hi
  exact ⟨k, q, t, h1, h2, h3, h4, h5, h6, h7, h8.trans (arg_relative lo h5)⟩

/-! ### The sine and the cosine of the rest -/

/-- The errors of `wavesOf` for the rest `t`. -/
noncomputable def sinErr (x : W) (t : ℝ) : ℝ :=
  (if |t| ≤ 2/83 then (80.01 + argRel x)*|t| else 27.01*|t| + 3.38 + argRel x*|t| * Real.cos t)/2^48 + argAbs x
noncomputable def cosErr (x : W) (t : ℝ) : ℝ := (29.01 + argRel x*|t| * |Real.sin t|)/2^48 + argAbs x

theorem waves_near {x : W} (lo : 0x39800000 ≤ x.toNat) (hi : x.toNat < 0x7f800000) : ∃ (k : ℤ) (q : ℕ) (t : ℝ), q < 4 ∧ k%4 = q ∧
    quadOf x = BitVec.ofNat 32 q ∧ real x = k*(π/2) + t ∧ 1/2^30 ≤ |t| ∧ |t| ≤ 0.79 ∧
      Good (wavesOf x).1 (Real.sin t) (sinErr x t) ∧ Good (wavesOf x).1 (Real.sin t) (1/2^25*|t|) ∧
      Good (wavesOf x).2 (Real.cos t) (cosErr x t) := by
  obtain ⟨k, q, t, h1, h2, h3, h4, h5, h6, h7, h8⟩ := reduce_near lo hi
  obtain ⟨r0, r1⟩ := argRel_range x
  obtain ⟨a0, a1⟩ := argAbs_range lo
  have rel := arg_relative lo h5
  have cb := cos_big h6
  have c1 := Real.cos_le_one t
  have s1 := Real.abs_sin_le_one t
  have small : argRel x/2^48*|t| + argAbs x ≤ 1/2^44 := by
    calc _ ≤ (10.4/2^48*0.79 + 1/2^57 : ℝ) := by gcongr
      _ ≤ _ := by norm_num
  obtain ⟨S, C⟩ := core_near h7 h5 h6 h8 rel small
  have p : 0 ≤ argRel x/2^48*|t| := by positivity
  refine ⟨k, q, t, h1, h2, h3, h4, h5, h6, S.mono ?_, S.mono ?_, C.mono ?_⟩
  · have m : argAbs x*Real.cos t ≤ argAbs x := mul_le_of_le_one_right a0 c1
    unfold sinErr
    split
    · have m2 : argRel x/2^48*|t| * Real.cos t ≤ argRel x/2^48*|t| := mul_le_of_le_one_right p c1
      calc _ = 80.01*|t|/2^48 + argRel x/2^48*|t| * Real.cos t + argAbs x*Real.cos t := by ring
        _ ≤ 80.01*|t|/2^48 + argRel x/2^48*|t| + argAbs x := by linarith
        _ = _ := by ring
    · calc _ = (27.01*|t| + 3.38)/2^48 + argRel x/2^48*|t| * Real.cos t + argAbs x*Real.cos t := by ring
        _ ≤ (27.01*|t| + 3.38)/2^48 + argRel x/2^48*|t| * Real.cos t + argAbs x := by linarith
        _ = _ := by ring
  · have m : (argRel x/2^48*|t| + argAbs x)*Real.cos t ≤ 1/2^26*|t| := (mul_le_of_le_one_right (add_nonneg p a0) c1).trans rel
    clear S C h8 rel small
    split <;> norm_num [-abs_nonneg, -abs_mul] at * <;> linarith
  · have m : argAbs x*|Real.sin t| ≤ argAbs x := mul_le_of_le_one_right a0 s1
    unfold cosErr
    calc _ = 29.01/2^48 + argRel x/2^48*|t| * |Real.sin t| + argAbs x*|Real.sin t| := by ring
      _ ≤ 29.01/2^48 + argRel x/2^48*|t| * |Real.sin t| + argAbs x := by linarith
      _ = _ := by ring

/-! ### `sin x` and `cos x` before the last rounding -/

/-- The error by the size `y` of the result. -/
noncomputable def waveErr (x : W) (y : ℝ) : ℝ := (if y ≤ 1/42 then (80 + argRel x)*1.001*y else if y ≤ 0.7 then (30.1 + argRel x)*y + 3.4
  else 29.02 + 0.5625*argRel x)/2^48 + argAbs x

theorem cos_fits {x : W} {t : ℝ} (t1 : |t| ≤ 0.79) : cosErr x t ≤ waveErr x |Real.cos t| := by
  obtain ⟨r0, r1⟩ := argRel_range x
  have cb := cos_big t1
  have sm : |Real.sin t| ≤ 0.7122 := by
    have := Real.sin_sq_add_cos_sq t
    apply abs_le_of_sq_le_sq _ (by norm_num)
    nlinarith
  have p : |t| * |Real.sin t| ≤ 0.79*0.7122 := by gcongr
  have p' : argRel x*(|t| * |Real.sin t|) ≤ argRel x*(0.79*0.7122) := by gcongr
  unfold cosErr waveErr
  rw [abs_of_pos (by linarith : 0 < Real.cos t), ite_eq_right (by norm_num at *; linarith), ite_eq_right (by norm_num at *; linarith)]
  have m : 29.01 + argRel x*|t| * |Real.sin t| ≤ 29.02 + 0.5625*argRel x := by
    rw [mul_assoc]; norm_num [-abs_nonneg] at *; linarith
  exact add_le_add_left (div_le_div_of_nonneg_right m (by positivity)) _

theorem sin_fits {x : W} {t : ℝ} (t0 : 1/2^30 ≤ |t|) (t1 : |t| ≤ 0.79) : sinErr x t ≤ waveErr x |Real.sin t| := by
  obtain ⟨r0, r1⟩ := argRel_range x
  obtain ⟨r, hr⟩ : ∃ r, r = argRel x := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = |Real.sin t| := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = |t| := ⟨_, rfl⟩
  have low := sin_big t1
  have cc : Real.cos t = Real.cos u := by rw [hu, Real.cos_abs]
  have ys : y = Real.sin u := by
    have := Real.pi_gt_three
    rw [hy, hu]
    rcases le_total 0 t with c | c
    · rw [abs_of_nonneg c] at t1 ⊢
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi c (by norm_num at *; linarith))
    · rw [abs_of_nonpos c] at t1 ⊢
      rw [Real.sin_neg, abs_of_nonpos]
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := -t) (by linarith) (by norm_num at *; linarith)
      rw [Real.sin_neg] at this; linarith
  unfold sinErr waveErr
  rw [cc, ← hy, ← hr, ← hu]
  rw [← hr] at r0 r1
  rw [← hy, ← hu] at low
  rw [← hu] at t0 t1
  clear hr hy hu cc
  have u0 : 0 < u := lt_of_lt_of_le (by positivity) t0
  have cb := cos_big (t := u) (by rwa [abs_of_pos u0])
  -- `u cos u ≤ sin u`
  have tan : u*Real.cos u ≤ y := by
    have h := Real.le_tan u0.le (by have := Real.pi_gt_three; norm_num at *; linarith)
    rw [Real.tan_eq_sin_div_cos, le_div_iff₀ (by linarith)] at h
    rw [ys]; exact h
  have rt : r*u*Real.cos u ≤ r*y := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left tan r0
  gcongr
  by_cases s : u ≤ 2/83
  · rw [ite_eq_left s]
    have l : u*0.9999 ≤ y := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ u0.le) low
      have : u^2 ≤ (2/83)^2 := by gcongr
      norm_num at *; linarith
    have y0 : 0 < y := lt_of_lt_of_le (by positivity) l
    have ry : r*u ≤ r*(1.0002*y) := mul_le_mul_of_nonneg_left (by norm_num at *; linarith) r0
    have ry0 : 0 ≤ r*y := by positivity
    split
    · norm_num at *; linarith
    · split
      · have r2 : r*(1.0002*y) ≤ r*y + 0.01 := by
          have : y ≤ 2/83 := (by rw [ys]; exact Real.sin_le u0.le : y ≤ u).trans s
          have : r*y ≤ 10.4*(2/83) := by gcongr
          norm_num at *; linarith
        norm_num at *; linarith
      · rename_i n
        exact absurd ((by rw [ys]; exact Real.sin_le u0.le : y ≤ u).trans (s.trans (by norm_num))) n
  · rw [ite_eq_right s]
    have s' := not_le.mp s
    have big : 1/42 < y := by
      have m : Real.sin (2/83) ≤ Real.sin u :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by have := Real.pi_gt_three; linarith) (by have := Real.pi_gt_three; norm_num at *; linarith) s'.le
      have c := Real.sin_ge_sub_cube (x := 2/83) (by norm_num)
      rw [ys]
      refine lt_of_lt_of_le ?_ (c.trans m)
      norm_num
    rw [ite_eq_right (not_le.mpr big)]
    split
    · rename_i top
      have u78 : u ≤ 0.78 := by
        by_contra no
        have m : Real.sin 0.78 ≤ Real.sin u :=
          Real.sin_le_sin_of_le_of_le_pi_div_two (by have := Real.pi_gt_three; norm_num at *; linarith)
            (by have := Real.pi_gt_three; norm_num at *; linarith) (not_le.mp no).le
        have c := Real.sin_ge_sub_cube (x := 0.78) (by norm_num)
        rw [← ys] at m
        norm_num at *; linarith
      have l : u*0.8986 ≤ y := by
        refine le_trans (mul_le_mul_of_nonneg_left ?_ u0.le) low
        have : u^2 ≤ 0.78^2 := by gcongr
        norm_num at *; linarith
      norm_num at *; linarith
    · have yh : y ≤ 0.7122 := by
        have := Real.sin_sq_add_cos_sq u
        rw [ys]
        refine le_of_sq_le_sq ?_ (by norm_num)
        nlinarith
      have : r*y ≤ r*0.7122 := by gcongr
      norm_num at *; linarith

/-- Adding `k` quarter turns. -/
theorem turns {k : ℤ} {q : ℕ} (q4 : q < 4) (h : k%4 = q) (t : ℝ) :
    (q = 0 → Real.sin (k*(π/2)+t) = Real.sin t ∧ Real.cos (k*(π/2)+t) = Real.cos t) ∧
    (q = 1 → Real.sin (k*(π/2)+t) = Real.cos t ∧ Real.cos (k*(π/2)+t) = -Real.sin t) ∧
    (q = 2 → Real.sin (k*(π/2)+t) = -Real.sin t ∧ Real.cos (k*(π/2)+t) = -Real.cos t) ∧
    (q = 3 → Real.sin (k*(π/2)+t) = -Real.cos t ∧ Real.cos (k*(π/2)+t) = Real.sin t) := by
  obtain ⟨j, hj⟩ : ∃ j : ℤ, k = 4*j + q := ⟨k/4, by omega⟩
  have e : (k:ℝ)*(π/2)+t = (t + q*(π/2)) + j*(2*π) := by rw [hj]; push_cast; ring
  rw [e, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl
  · simp
  · rw [show t + ((1:ℕ):ℝ)*(π/2) = t + π/2 by push_cast; ring, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two]; exact ⟨rfl, rfl⟩
  · rw [show t + ((2:ℕ):ℝ)*(π/2) = t + π by push_cast; ring, Real.sin_add_pi, Real.cos_add_pi]; exact ⟨rfl, rfl⟩
  · rw [show t + ((3:ℕ):ℝ)*(π/2) = t + π/2 + π by push_cast; ring, Real.sin_add_pi, Real.cos_add_pi, Real.sin_add_pi_div_two,
      Real.cos_add_pi_div_two, neg_neg]
    exact ⟨rfl, rfl⟩

/-- **`sin x`**, for the word that `as_if_sinf_cr` rounds last. -/
theorem sin_near {x : W} (lo : 0x39800000 ≤ x.toNat) (hi : x.toNat < 0x7f800000) :
    Good (sinPair x) (Real.sin (real x)) (waveErr x |Real.sin (real x)|) ∧ sinBody x = (sinPair x).hi := by
  obtain ⟨k, q, t, h1, h2, h3, h4, h5, h6, S, -, C⟩ := waves_near lo hi
  have T := turns h1 h2 t
  rw [← h4] at T
  have body : sinBody x = cond ((quadOf x &&& 2#32) != 0) (fneg (fadd (cond ((quadOf x &&& 1#32) != 0) (wavesOf x).2 (wavesOf x).1).hi
      (cond ((quadOf x &&& 1#32) != 0) (wavesOf x).2 (wavesOf x).1).lo)) (fadd (cond ((quadOf x &&& 1#32) != 0) (wavesOf x).2 (wavesOf x).1).hi
      (cond ((quadOf x &&& 1#32) != 0) (wavesOf x).2 (wavesOf x).1).lo) := rfl
  unfold sinPair
  rw [body, h3]
  have S' := S.mono (sin_fits h5 h6)
  have C' := C.mono (cos_fits h6)
  obtain rfl | rfl | rfl | rfl : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
  · rw [(T.1 rfl).1]; exact ⟨S', S.normal⟩
  · rw [(T.2.1 rfl).1]; exact ⟨C', C.normal⟩
  · rw [(T.2.2.1 rfl).1, abs_neg]; exact ⟨S'.neg, congrArg fneg S.normal⟩
  · rw [(T.2.2.2 rfl).1, abs_neg]; exact ⟨C'.neg, congrArg fneg C.normal⟩

/-- **`cos x`**, for the word that `as_if_cosf_cr` rounds last. -/
theorem cos_near {x : W} (lo : 0x39800000 ≤ x.toNat) (hi : x.toNat < 0x7f800000) :
    Good (cosPair x) (Real.cos (real x)) (waveErr x |Real.cos (real x)|) ∧ cosBody x = (cosPair x).hi := by
  obtain ⟨k, q, t, h1, h2, h3, h4, h5, h6, S, -, C⟩ := waves_near lo hi
  have T := turns h1 h2 t
  rw [← h4] at T
  have body : cosBody x = cond ((quadOf x == 1#32) || (quadOf x == 2#32)) (fneg (fadd (cond ((quadOf x &&& 1#32) != 0) (wavesOf x).1
      (wavesOf x).2).hi (cond ((quadOf x &&& 1#32) != 0) (wavesOf x).1 (wavesOf x).2).lo)) (fadd (cond ((quadOf x &&& 1#32) != 0) (wavesOf x).1
      (wavesOf x).2).hi (cond ((quadOf x &&& 1#32) != 0) (wavesOf x).1 (wavesOf x).2).lo) := rfl
  unfold cosPair
  rw [body, h3]
  have S' := S.mono (sin_fits h5 h6)
  have C' := C.mono (cos_fits h6)
  obtain rfl | rfl | rfl | rfl : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
  · rw [(T.1 rfl).2]; exact ⟨C', C.normal⟩
  · rw [(T.2.1 rfl).2, abs_neg]; exact ⟨S'.neg, congrArg fneg S.normal⟩
  · rw [(T.2.2.1 rfl).2, abs_neg]; exact ⟨C'.neg, congrArg fneg C.normal⟩
  · rw [(T.2.2.2 rfl).2]; exact ⟨S', S.normal⟩

end AsIfReal.Trig.Reduce
