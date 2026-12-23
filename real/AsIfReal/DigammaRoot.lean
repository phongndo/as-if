import AsIfReal.DigammaPairs

/-! The error of `asif_digamma_ge1_df` between 1 and 2, around the root. -/

namespace AsIfReal.Digamma
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Alg Real AsIfReal.Softsign AsIfReal.Stirling
open AsIf.Digamma
open AsIf.BesselI (evalT argMax)
open AsIfReal.Erf (Fit parts_of)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

variable {r x : DF} {X : ℝ}

theorem root_words : (finite (fneg 0x3fbb16c3#32) ∧ finite (fneg 0x3255af90#32) ∧ finite (fneg 0xa511e563#32)) ∧
    (2^126 : ℤ) ∣ val (fneg 0x3fbb16c3#32) ∧ (val (fneg 0x3fbb16c3#32) + val (fneg 0x3255af90#32) + val (fneg 0xa511e563#32) = -(rootAt : ℤ)) ∧
    (-val (fneg 0x3255af90#32) * 10^12 ≤ 12440*2^149 ∧ 12430*2^149 ≤ -val (fneg 0x3255af90#32) * 10^12) ∧
    (val (fneg 0xa511e563#32) * 10^18 ≤ 127*2^149 ∧ 126*2^149 ≤ val (fneg 0xa511e563#32) * 10^18) ∧
    -(147/100:ℚ)*2^149 ≤ val (fneg 0x3fbb16c3#32) ∧ (val (fneg 0x3fbb16c3#32) : ℚ) ≤ -(146/100)*2^149 := by
  unfold finite; decide +kernel

/-- The distance from the root. -/
theorem dist_near (h : Arg X x) (l : 2^149 ≤ val x.hi) (u : val x.hi < 2*2^149) (far : 1/2^27 ≤ |X - root|) :
    Is (asif_df_add (asif_df_add_f (asif_df_add_f x (fneg 0x3fbb16c3#32)) (fneg 0x3255af90#32)) ⟨fneg 0xa511e563#32, 0#32⟩)
      (X - root) (68/10/2^48 * |X - root|) := by
  obtain ⟨⟨f1, f2, f3⟩, dv1, tot, ⟨m1, m2⟩, ⟨l1, l2⟩, h1, h2⟩ := root_words
  have T : (0:ℝ) < 2^149 := by positivity
  have tot : real (fneg 0x3fbb16c3#32) + real (fneg 0x3255af90#32) + real (fneg 0xa511e563#32) = -root := by
    unfold real root
    rw [← add_div, ← add_div, ← neg_div]; congr 1; exact_mod_cast tot
  have M : 12430/10^12 ≤ -real (fneg 0x3255af90#32) ∧ -real (fneg 0x3255af90#32) ≤ 12440/10^12 := by
    unfold real
    rw [← neg_div, div_le_div_iff₀ (by positivity) T, div_le_div_iff₀ T (by positivity)]
    exact ⟨by exact_mod_cast m2, by exact_mod_cast m1⟩
  have L : 126/10^18 ≤ real (fneg 0xa511e563#32) ∧ real (fneg 0xa511e563#32) ≤ 127/10^18 := by
    unfold real
    rw [div_le_div_iff₀ (by positivity) T, div_le_div_iff₀ T (by positivity)]
    exact ⟨by exact_mod_cast l2, by exact_mod_cast l1⟩
  have h1 : -(147/100:ℝ)*2^149 ≤ val (fneg 0x3fbb16c3#32) := by have := (Rat.cast_le (K := ℝ)).mpr h1; push_cast at this; exact this
  have h2 : (val (fneg 0x3fbb16c3#32) : ℝ) ≤ -(146/100)*2^149 := by have := (Rat.cast_le (K := ℝ)).mpr h2; push_cast at this; exact this
  have H : -(147/100) ≤ real (fneg 0x3fbb16c3#32) ∧ real (fneg 0x3fbb16c3#32) ≤ -(146/100) := by
    unfold real; rw [le_div_iff₀ T, div_le_iff₀ T]; exact ⟨h1, h2⟩
  have rh : 1 ≤ real x.hi ∧ real x.hi < 2 := by
    unfold real; rw [le_div_iff₀ T, div_lt_iff₀ T]
    exact ⟨by rw [one_mul]; exact_mod_cast l, by exact_mod_cast u⟩
  have ah : |real x.hi| = real x.hi := abs_of_pos (by linarith)
  have small : (val x.hi + val (fneg 0x3fbb16c3#32)).natAbs ≤ 2^(126+24) := by
    have a1 : (-(147:ℤ))*2^149 ≤ val (fneg 0x3fbb16c3#32)*100 := by
      have : (-(147:ℝ))*2^149 ≤ val (fneg 0x3fbb16c3#32)*100 := by linarith
      exact_mod_cast this
    have a2 : val (fneg 0x3fbb16c3#32)*100 ≤ (-(146:ℤ))*2^149 := by
      have : (val (fneg 0x3fbb16c3#32):ℝ)*100 ≤ (-(146:ℝ))*2^149 := by linarith
      exact_mod_cast this
    omega
  obtain ⟨p, e⟩ := shift (q := fneg 0x3fbb16c3#32) 126 h.ok f1 (by omega) (by omega) dv1 small (by norm_num) (by
    rw [ah, abs_of_neg (by linarith [H.2])]; norm_num; linarith [H.1])
  have o := (ok_of_pair p).1
  rw [h.value] at e
  generalize asif_df_add_f x (fneg 0x3fbb16c3#32) = d at *
  obtain ⟨z, hz⟩ : ∃ z, z = X - root := ⟨_, rfl⟩
  rw [← hz] at far ⊢
  have Z0 : 0 < |z| := lt_of_lt_of_le (by positivity) far
  -- The sums of the first words.
  have s1 : X + real (fneg 0x3fbb16c3#32) + real (fneg 0x3255af90#32) = z - real (fneg 0xa511e563#32) := by rw [hz]; linarith
  have q1 : |real (fneg 0x3255af90#32)| ≤ 167/100 * |z| := by
    rw [abs_of_neg (by linarith [M.1])]; norm_num at *; linarith [M.2]
  have q3 : |real (fneg 0xa511e563#32)| ≤ 1/2^25 * |z| := by
    rw [abs_of_pos (by linarith [L.1])]; norm_num at *; linarith [L.2]
  have c1 : |z - real (fneg 0xa511e563#32)| ≤ (1+1/2^25) * |z| := by
    have := abs_sub z (real (fneg 0xa511e563#32)); linarith
  have c0 : (1-1/2^25) * |z| ≤ |z - real (fneg 0xa511e563#32)| := by
    have := abs_sub_abs_le_abs_sub z (real (fneg 0xa511e563#32)); linarith
  have c2 : |X + real (fneg 0x3fbb16c3#32)| ≤ 268/100 * |z| := by
    have := abs_sub (X + real (fneg 0x3fbb16c3#32) + real (fneg 0x3255af90#32)) (real (fneg 0x3255af90#32))
    rw [add_sub_cancel_right, s1] at this
    norm_num [-abs_nonneg] at *; linarith
  have Z1 : |z| ≤ 1 := by
    have rp := root_place
    have n := abs_le.mp h.near
    rw [ah] at n
    rw [hz, abs_le]; constructor <;> norm_num at * <;> linarith
  have i1 : Is d (X + real (fneg 0x3fbb16c3#32)) 0 := ⟨o, by rw [e, _root_.sub_self, abs_zero]⟩
  have i2 := i1.addf (q := fneg 0x3255af90#32) (E := 373/100/2^48 * |z|) f2 (by positivity) (by
    rw [s1]; norm_num [-abs_nonneg] at *; linarith) (by norm_num [-abs_nonneg] at *; linarith) (by
    rw [s1]; norm_num [-abs_nonneg] at *; linarith)
  rw [s1] at i2
  have z0 : finite (0#32 : W) ∧ real (0#32 : W) = 0 := by
    refine ⟨by unfold finite; decide +kernel, ?_⟩
    unfold real; rw [show val (0#32 : W) = 0 by decide +kernel]; simp
  have i3 : Is ⟨fneg 0xa511e563#32, 0#32⟩ (real (fneg 0xa511e563#32)) 0 := by
    refine ⟨⟨f3, z0.1, ?_⟩, ?_⟩
    · dsimp only; rw [z0.2, abs_zero]; positivity
    · unfold dv; dsimp only; rw [z0.2, add_zero, _root_.sub_self, abs_zero]
  have i4 := i2.add (E := 68/10/2^48 * |z|) i3 (by norm_num [-abs_nonneg] at *; linarith) (by positivity) (by
    rw [sub_add_cancel]; norm_num [-abs_nonneg] at *; linarith) (by norm_num [-abs_nonneg] at *; linarith) (by
    rw [sub_add_cancel]; norm_num [-abs_nonneg] at *; linarith)
  rwa [sub_add_cancel] at i4

theorem seg_12 (h : Arg X x) (l : 2^149 ≤ val x.hi) (u : val x.hi < 2*2^149) (X1 : 1 ≤ X) (far : 1/2^27 ≤ |X - root|) :
    Is (asif_df_mul (asif_df_add (asif_df_add_f (asif_df_add_f x (fneg 0x3fbb16c3#32)) (fneg 0x3255af90#32)) ⟨fneg 0xa511e563#32, 0#32⟩)
      (evalT T12 (asif_df_add_f (asif_df_mul_f x 0x40000000#32) (fneg 0x40400000#32)))) (digamma X) (23/2^48 * |digamma X|) := by
  have i1 := dist_near h l u far
  generalize asif_df_add (asif_df_add_f (asif_df_add_f x (fneg 0x3fbb16c3#32)) (fneg 0x3255af90#32)) ⟨fneg 0xa511e563#32, 0#32⟩ = D at *
  have T : (0:ℝ) < 2^149 := by positivity
  have rh : 1 ≤ real x.hi ∧ real x.hi < 2 := by
    unfold real; rw [le_div_iff₀ T, div_lt_iff₀ T]
    exact ⟨by rw [one_mul]; exact_mod_cast l, by exact_mod_cast u⟩
  have ah : |real x.hi| = real x.hi := abs_of_pos (by linarith)
  have n := abs_le.mp h.near
  rw [ah] at n
  have X2 : X ≤ 2 + 1/2^20 := by norm_num at *; linarith
  -- Twice the argument, minus 3.
  obtain ⟨p, e⟩ := double h.ok (by omega)
  have o := (ok_of_pair p).1
  rw [h.value] at e
  have ps := p.sum
  have sum := h.ge (2^149) (by push_cast; linarith)
  have lo := low_nat h.ok
  obtain ⟨m, hm⟩ := AsIf.Exp2.grain (e := 126) h.ok.hi (by omega)
  generalize asif_df_mul_f x 0x40000000#32 = y at *
  have y1 := hi_ge o 126 (by rw [ps]; norm_num; omega)
  have y2 := hi_le o 127 (by rw [ps]; norm_num; omega)
  have q := words.1
  have rq : real (fneg 0x40400000#32) = -3 := by simpa using real_of (n := -3) q.2
  have ry : 2 ≤ real y.hi ∧ real y.hi ≤ 4 := by
    norm_num at y1 y2
    unfold real; rw [le_div_iff₀ T, div_le_iff₀ T]
    refine ⟨?_, ?_⟩
    · refine le_trans (by norm_num) (Int.cast_le.mpr y1)
    · refine le_trans (Int.cast_le.mpr y2) (by norm_num)
  have ay : |real y.hi| = real y.hi := abs_of_pos (by linarith)
  obtain ⟨p2, e2⟩ := shift (q := fneg 0x40400000#32) 127 o q.1 (by norm_num at *; omega) (by norm_num at *; omega)
    (by rw [q.2]; exact ⟨-3*2^22, by norm_num⟩) (by rw [q.2]; norm_num at *; omega) (by norm_num) (by rw [ay, rq]; norm_num; linarith)
  have o2 := (ok_of_pair p2).1
  have e2 : dv (asif_df_add_f y (fneg 0x40400000#32)) = 2*X - 3 := by rw [e2, e, rq]; ring
  generalize asif_df_add_f y (fneg 0x40400000#32) = w at *
  have B : |dv w| ≤ 1+1/2^18 := by rw [e2, abs_le]; constructor <;> norm_num at * <;> linarith
  have s := steady_12
  rw [Bool.and_eq_true] at s
  have main : Is (evalT T12 w) (AsIfReal.Erf.poly T12 (2*X-3)) ((742/100 : ℝ)/2^48*AsIfReal.Erf.poly T12 (2*X-3)) ∧ 7/10 ≤ AsIfReal.Erf.poly T12 (2*X-3) ∧
      AsIfReal.Erf.poly T12 (2*X-3) ≤ 5 := by
    rw [← e2]
    rcases le_total (2*X) 3 with c | c
    · have := steady_sound s.1 (by norm_num) (by norm_num) (by norm_num) o2 B (by rw [e2, abs_le]; push_cast; constructor <;> norm_num at * <;> linarith)
      push_cast at this; exact this
    · have := steady_sound s.2 (by norm_num) (by norm_num) (by norm_num) o2 B (by rw [e2, abs_le]; push_cast; constructor <;> norm_num at * <;> linarith)
      push_cast at this; exact this
  obtain ⟨i2, P0, P1⟩ := main
  have v := value_12 (by linarith) X2 far
  generalize AsIfReal.Erf.poly T12 (2*X-3) = P at *
  obtain ⟨z, hz⟩ : ∃ z, z = X - root := ⟨_, rfl⟩
  rw [← hz] at far v i1
  have Z0 : 0 < |z| := lt_of_lt_of_le (by positivity) far
  have Z1 : |z| ≤ 1 := by
    have rp := root_place
    rw [hz, abs_le]; constructor <;> norm_num at * <;> linarith
  have zne : z ≠ 0 := abs_pos.mp Z0
  obtain ⟨g, hg⟩ : ∃ g, g = digamma X/z := ⟨_, rfl⟩
  have eg : digamma X = z*g := by rw [hg]; field_simp
  rw [eg] at v ⊢
  have dg : |P - g| ≤ 5120/2^60 := by
    rw [show P*z - z*g = (P-g)*z by ring, abs_mul] at v
    exact le_of_mul_le_mul_right v Z0
  have dg' := abs_le.mp dg
  have g0 : 0 < g := by norm_num at *; linarith
  have ag : |g| = g := abs_of_pos g0
  have i3 : Is (evalT T12 w) g (922/100/2^48*g) := by
    refine ⟨i2.1, ?_⟩
    have t := abs_add_le (dv (evalT T12 w) - P) (P - g)
    rw [sub_add_sub_cancel] at t
    have := i2.2
    norm_num [-abs_nonneg] at *; linarith
  have zg : 0 < |z| * g := by positivity
  have z7 : 1/2^27*(6/10) ≤ |z| * g := by gcongr; norm_num at *; linarith
  have z8 : |z| * g ≤ 1*6 := by gcongr; norm_num at *; linarith
  refine i1.mul (E := 23/2^48 * |z*g|) i3 (by norm_num [-abs_nonneg] at *; linarith) (by rw [ag]; norm_num at *; linarith)
    (by rw [ag]; norm_num [-abs_nonneg] at *; linarith) (by rw [ag]; norm_num [-abs_nonneg] at *; linarith) ?_
  rw [abs_mul, ag]
  have : (1:ℝ)/2^145 ≤ 1/2^60*(|z| * g) := by norm_num [-abs_nonneg] at *; linarith
  calc _ ≤ (68/10/2^48 * |z| * g + 922/100/2^48*g * |z|)*(1+1/2^21) + 601/100/2^48*(|z| * g) + 1/2^60*(|z| * g) := by gcongr
    _ = ((68/10/2^48 + 922/100/2^48)*(1+1/2^21) + 601/100/2^48 + 1/2^60)*(|z| * g) := by ring
    _ ≤ _ := by gcongr; norm_num

end AsIfReal.Digamma
