import AsIfReal.BesselKRise
import AsIfReal.Log2

/-!
`K_1` and `e^x*K_1` below 2, from the errors to the results: the ranges of `BesselKSeries1.lean`, and the inputs below `2^-27`, where
one sweep over the significands of `1/x` serves all scales.
-/

namespace AsIfReal.BesselK
open Real Set AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIf.Erf AsIf.BesselK Softsign AsIfReal.Erf
open AsIf.Sweep (forceNat_eq)
open AsIfReal.BesselI (fit_ok fit_mono fit_dv real_of_val ok_word pair_nearest mul_pair ok_of_exp)

set_option maxRecDepth 10000
set_option exponentiation.threshold 20000

set_option maxHeartbeats 1000000 in
/-- `BesselI.near_core` for values up to `2^30`. -/
theorem near_core_wide {v : DF} {a : BitVec 32} {A δ Y : ℝ} {e : ℕ} (fa : finite a) (xe : |real a| ≤ 2^e) (e7 : e ≤ 7)
    (hv : Fit A v) (A0 : 1/2^40 ≤ A) (A1 : A ≤ 2^30) (big : A ≤ 500*real v.hi) (Y0 : 0 < Y) (near : |dv v - Y| ≤ δ/2^48) :
    ∃ V, Nearest V (BesselI.nearOut v a) ∧
      |V - exp (-real a)*Y| ≤ exp (-real a)*(1.001*δ + 6.1*A + (17+5*2^e)*Y)/2^48 := by
  have fb : finite (fneg a) := finite_neg fa
  have rb : real (fneg a) = -real a := real_neg a
  have size : (val (fneg a)).natAbs ≤ 2^(149+e) := by
    have : |real (fneg a)| ≤ 2^e := by rw [rb, abs_neg]; exact xe
    unfold real at this
    rw [abs_div, abs_int, abs_of_pos (show (0:ℝ) < 2^149 by positivity), div_le_iff₀ (by positivity), ← pow_add, add_comm] at this
    exact_mod_cast this
  have X := exp_core (AsIf.Exp.Valid.word fb e7 size)
  have ra : realPair ⟨fneg a, 0#32⟩ = -real a := by rw [← rb]; exact (ok_word fb).2
  rw [ra] at X
  unfold AsIf.BesselI.nearOut
  generalize asif_exp_df_scaled (DF.mk (fneg a) 0x00000000#32) = r at *
  obtain ⟨t, w⟩ := r
  dsimp only at X ⊢
  obtain ⟨pv, w1, ev, v0, v1⟩ := X
  change |dv t - _| ≤ _ at ev
  have ot : Ok t := ok_of_exp pv
  obtain ⟨E, hE⟩ : ∃ E, E = exp (-real a)*(2:ℝ)^(-w.toInt) := ⟨_, rfl⟩
  rw [← hE] at ev v0 v1
  have e2 : (2:ℝ)^e ≤ 128 := by
    calc (2:ℝ)^e ≤ 2^7 := by gcongr; norm_num
      _ = _ := by norm_num
  obtain ⟨u, hu⟩ : ∃ u, u = (17+5*2^e : ℝ) := ⟨_, rfl⟩
  have u0 : 0 ≤ u := by rw [hu]; positivity
  have u1 : u ≤ 657 := by rw [hu]; linarith
  rw [← hu] at ev ⊢
  have evb : u/2^48*E ≤ 657/2^48*E := by gcongr
  have ev' := abs_le.mp ev
  have tp : 0 < dv t := by norm_num at *; linarith
  have th := Rsqrt1p.hi_pos ot tp
  obtain ⟨t1, t2, -⟩ := Rsqrt1p.ok_parts ot
  rw [abs_of_pos tp, abs_of_pos th] at t1 t2
  have ft := fit_ok ot
  rw [abs_of_pos th] at ft
  have b0 : 0.97 ≤ real t.hi := by norm_num at *; linarith
  have b1 : real t.hi ≤ 1.0001*E := by norm_num at *; linarith
  have b2 : real t.hi ≤ 2.03 := by norm_num at *; linarith
  have vh : 0 < real v.hi := by
    have : (0:ℝ) < 1/2^40 := by positivity
    linarith
  have a0 : 0 < A := lt_of_lt_of_le (by positivity) A0
  have AB0 : 0.97*A ≤ A*real t.hi := by rw [mul_comm A]; gcongr
  have AB1 : A*real t.hi ≤ A*2.03 := by gcongr
  have l0 : 1/2^60 ≤ A*real t.hi := by norm_num at *; linarith
  have l1 : A*real t.hi ≤ 2^60 := by norm_num at *; linarith
  obtain ⟨z, pz⟩ := mul_pair hv ft l0 l1 (by
    rw [abs_of_pos (by positivity)]
    have : A*real t.hi ≤ 500*real v.hi*real t.hi := by gcongr
    have : 0 < real v.hi*real t.hi := by positivity
    linarith)
  obtain ⟨-, eo⟩ := mul_fit hv ft l0 l1
  generalize asif_df_mul v t = o at *
  have E0 : 0 < E := by linarith
  -- The size of the product.
  have vlo := abs_le.mp hv.small
  have dvv : dv v = real v.hi + real v.lo := rfl
  have vl : A/501 ≤ dv v := by norm_num at *; linarith
  have vu : dv v ≤ 1.001*A := by have := abs_le.mp hv.big; norm_num at *; linarith
  have p1 : A/501*0.96 ≤ dv v*dv t := mul_le_mul vl (by norm_num at *; linarith) (by norm_num) (by linarith [div_pos a0 (by norm_num : (0:ℝ) < 501)])
  have p2 : dv v*dv t ≤ 1.001*A*2.04 := by gcongr; norm_num at *; linarith
  have eo' := abs_le.mp eo
  have o0 : 1/2^60 ≤ dv o := by norm_num at *; linarith
  have o1 : dv o ≤ 2^40 := by norm_num at *; linarith
  have N := pair_nearest (k := w) pz o0 o1 (by omega) (by omega)
  refine ⟨_, N, ?_⟩
  -- The error.
  have δ0 : 0 ≤ δ/2^48 := (abs_nonneg _).trans near
  have g1 : |(dv v - Y)*dv t| ≤ δ/2^48*(1.001*E) := by
    rw [abs_mul, abs_of_pos tp]; gcongr; norm_num at *; linarith
  have g2 : |Y*(dv t - E)| ≤ Y*(u/2^48*E) := by rw [abs_mul, abs_of_pos Y0]; gcongr
  have g3 : (6+1/2^4)/2^48*(A*real t.hi) ≤ 6.1/2^48*(A*E) := by
    calc (6+1/2^4)/2^48*(A*real t.hi) ≤ (6+1/2^4)/2^48*(A*(1.0001*E)) := by gcongr
      _ = (6+1/2^4)*1.0001/2^48*(A*E) := by ring
      _ ≤ _ := by gcongr; norm_num
  have h1 := abs_add_le ((dv v - Y)*dv t) (Y*(dv t - E))
  have h2 := abs_add_le (dv o - dv v*dv t) ((dv v - Y)*dv t + Y*(dv t - E))
  rw [show dv o - dv v*dv t + ((dv v - Y)*dv t + Y*(dv t - E)) = dv o - E*Y by ring] at h2
  have s : |dv o - E*Y| ≤ E*(1.001*δ + 6.1*A + u*Y)/2^48 := by
    rw [show E*(1.001*δ + 6.1*A + u*Y)/2^48 = δ/2^48*(1.001*E) + 6.1/2^48*(A*E) + Y*(u/2^48*E) by ring]
    linarith
  have P : (0:ℝ) < 2^w.toInt := by positivity
  have back : exp (-real a) = E*2^w.toInt := by
    rw [hE, zpow_neg, mul_assoc, inv_mul_cancel₀ P.ne', mul_one]
  rw [back, show dv o*(2:ℝ)^w.toInt - E*2^w.toInt*Y = (dv o - E*Y)*2^w.toInt by ring, abs_mul, abs_of_pos P,
    show E*2^w.toInt*(1.001*δ + 6.1*A + u*Y)/2^48 = E*(1.001*δ + 6.1*A + u*Y)/2^48*2^w.toInt by ring]
  gcongr

/-! ### The ranges -/

theorem rise_facts : ∀ j < 19, 262144 ≤ (rises.getD j noRise).k ∧ riseEnds.getD j 0 ≤ 408 ∧
    (rises.getD j noRise).x1*2^73 ≤ ((2^cellS false (riseEnds.getD j 0)*cellLo false (riseEnds.getD j 0) : ℕ) : ℚ) ∧
    (((rises.getD j noRise).r = 0 ∧ (rises.getD j noRise).x1 ≤ 1) ∨
      ((rises.getD j noRise).r = 1 ∧ 1 ≤ (rises.getD j noRise).x0 ∧ (rises.getD j noRise).x1 ≤ 5/4) ∨
      ((rises.getD j noRise).r = 2 ∧ 5/4 ≤ (rises.getD j noRise).x0)) := by decide +kernel

/-- The range of a cell, with its bound of the values from below. -/
theorem rise_of {i m : ℕ} (i1 : 184 ≤ i) (i2 : i < 408) (m1 : cellLo false i ≤ m) (m2 : m < cellHi false i) :
    riseOk (riseOf i) = true ∧ ((riseOf i).x0:ℝ) ≤ at' false i m ∧ at' false i m ≤ (riseOf i).x1 ∧ Range (riseOf i).r (at' false i m) ∧
      ((riseOf i).k:ℝ)/2^20 ≤ at' false i m*besselK 1 (at' false i m) ∧ (262144:ℝ) ≤ (riseOf i).k := by
  have z := in_rises i i2 i1
  simp only [inRise, Bool.and_eq_true, decide_eq_true_eq] at z
  obtain ⟨⟨z1, z2⟩, z3⟩ := z
  have ok := List.all_eq_true.mp rises_ok (riseNo i) (List.mem_range.mpr z1)
  have en := List.all_eq_true.mp rise_ends (riseNo i) (List.mem_range.mpr z1)
  obtain ⟨f1, f2, f3, f4⟩ := rise_facts (riseNo i) z1
  change riseOk (riseOf i) = true at ok
  change riseEnd _ (riseOf i).k = true at en
  change 262144 ≤ (riseOf i).k at f1
  change (riseOf i).x1*2^73 ≤ _ at f3
  change ((riseOf i).r = 0 ∧ (riseOf i).x1 ≤ 1) ∨ ((riseOf i).r = 1 ∧ 1 ≤ (riseOf i).x0 ∧ (riseOf i).x1 ≤ 5/4) ∨
    ((riseOf i).r = 2 ∧ 5/4 ≤ (riseOf i).x0) at f4
  generalize riseEnds.getD (riseNo i) 0 = e at *
  generalize riseOf i = z at *
  have P : (0:ℝ) < 2^73 := by positivity
  have x1 : (z.x0:ℝ) ≤ at' false i m := by
    rw [low_at (by omega), le_div_iff₀ P]
    have z2 : (z.x0:ℝ)*2^73 ≤ ((2^cellS false i*cellLo false i : ℕ) : ℝ) := by exact_mod_cast z2
    exact z2.trans (by exact_mod_cast Nat.mul_le_mul_left _ m1)
  have x2 : at' false i m ≤ z.x1 := by
    rw [low_at (by omega), div_le_iff₀ P]
    have z3 : ((2^cellS false i*cellHi false i : ℕ) : ℝ) ≤ (z.x1:ℝ)*2^73 := by exact_mod_cast z3
    exact le_trans (by exact_mod_cast Nat.mul_le_mul_left _ m2.le) z3
  have x3 : (z.x1:ℝ) ≤ at' false e (cellLo false e) := by
    rw [low_at (by omega), le_div_iff₀ P]
    exact_mod_cast f3
  have x0 : 0 < at' false i m := at_pos (by rw [Bool.cond_false]; omega) m1
  refine ⟨ok, x1, x2, ?_, ?_, by exact_mod_cast f1⟩
  · rcases f4 with ⟨r, h⟩ | ⟨r, h, h'⟩ | ⟨r, h⟩
    · have h : (z.x1:ℝ) ≤ 1 := by exact_mod_cast h
      exact .inl ⟨r, x2.trans h⟩
    · have h : (1:ℝ) ≤ z.x0 := by exact_mod_cast h
      have h' : (z.x1:ℝ) ≤ ((5/4 : ℚ) : ℝ) := Rat.cast_le.mpr h'
      exact .inr (.inl ⟨r, h.trans x1, x2.trans (h'.trans (by norm_num))⟩)
    · have h : ((5/4 : ℚ) : ℝ) ≤ (z.x0:ℝ) := Rat.cast_le.mpr h
      exact .inr (.inr ⟨r, le_trans (by norm_num) (h.trans x1)⟩)
  · refine le_trans ?_ (xK1_anti x0 (x2.trans x3))
    have he : e < cond false 816 520 := by rw [Bool.cond_false]; omega
    have c := cell_line (v := false) (n := 1) (by norm_num) he le_rfl (by
      have : ∀ e < 520, cellLo false e ≤ cellHi false e := by decide +kernel
      exact this e he)
    rw [Y_plain, Erf.ev_int] at c
    have ex : at' false e (cellLo false e) = ((2^cellS false e*cellLo false e : ℕ) : ℝ)/2^73 := low_at (by omega) _
    have xe : 0 < at' false e (cellLo false e) := x0.trans_le (x2.trans x3)
    simp only [riseEnd, cellLineI_eq, forceNat_eq, Arc.evalI_eq, decide_eq_true_eq] at en
    generalize at' false e (cellLo false e) = x at *
    generalize 2^cellS false e*cellLo false e = N at *
    generalize Poly.eval (cellLine false 1 e) ((cellLo false e:ℤ)-(cellO false e:ℤ)) = S at *
    generalize lineU false 1 e = U at *
    have PU : (0:ℝ) < 2^U := by positivity
    have en : (z.k:ℝ)*2^(U+73)*(2^30+1) ≤ 2^50*S*(N:ℝ) := by exact_mod_cast en
    have en : (z.k:ℝ)*(2^30+1)/2^50 ≤ S/2^U*x := by
      rw [ex, div_mul_div_comm, ← pow_add, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    generalize (S:ℝ)/2^U = s at *
    generalize besselK 1 x = y at *
    have k0 : (0:ℝ) ≤ z.k := Nat.cast_nonneg _
    have c := mul_le_mul_of_nonneg_right (abs_le.mp c).2 xe.le
    have c : s*x ≤ x*y*(1+1/2^72) := by
      calc s*x = (s-y)*x + x*y := by ring
        _ ≤ y/2^72*x + x*y := by linarith
        _ = _ := by ring
    generalize x*y = q at *
    generalize s*x = p at *
    norm_num at *; linarith

/-! ### The results -/

theorem kap_rise : (∀ i < 408, 184 ≤ i → kapRise false i = (riseOf i).kp ∧ (192 ≤ i → kapRise true i = (riseOf i).ks)) ∧
    ∀ i < 192, 184 ≤ i → riseOf i = riseOf 184 := by
  constructor
  · intro i h1 h2
    unfold kapRise
    refine ⟨by rw [Bool.cond_false], fun h3 => ?_⟩
    rw [Bool.cond_true, blt_false h2, Bool.cond_false, blt_false h3, Bool.cond_false]
  · intro i h1 h2
    have : ∀ i < 192, 184 ≤ i → riseNo i = riseNo 184 := by decide +kernel
    unfold riseOf; rw [this i h1 h2]

theorem kap_bounds (v : Bool) : ∀ i < 408, cond v 0 184 ≤ i → 1 ≤ kapRise v i ∧ kapRise v i ≤ 2^20 := by cases v <;> decide +kernel

theorem first_rise : (riseOf 184).ks = 42 ∧ (riseOf 184).r = 0 := by decide +kernel

/-- The number that the code rounds from `2^-27` on, for `K_1` and for `e^x*K_1`. -/
theorem rise_value {i m : ℕ} (i1 : 184 ≤ i) (i2 : i < 408) (m1 : cellLo false i ≤ m) (m2 : m < cellHi false i) {a : BitVec 32}
    (w : cellWord false i m = a) :
    (∃ V, Nearest V (fadd (near1 a).hi (near1 a).lo) ∧ |V - Y false 1 (real a)| ≤ ((kapRise false i : ℕ)-1/2)/2^48*Y false 1 (real a)) ∧
    ((192 ≤ i → ∃ V, Nearest V (nearOut (near1 a) a) ∧ |V - Y true 1 (real a)| ≤ ((kapRise true i : ℕ)-1/2)/2^48*Y true 1 (real a)) ∧
     (i < 192 → ∃ V, Nearest V (nearOne (near1 a) a) ∧ |V - Y true 1 (real a)| ≤ ((kapRise true i : ℕ)-1/2)/2^48*Y true 1 (real a))) := by
  obtain ⟨w1, w2, w3⟩ := word_real (v := false) (by rw [Bool.cond_false]; omega) m1 m2
  rw [w] at w1 w2 w3
  obtain ⟨ok, x1, x2, r, k, k4⟩ := rise_of i1 i2 m1 m2
  have k0 : (0:ℝ) < (riseOf i).k := by linarith
  rw [← w3] at x1 x2 r k
  obtain ⟨-, -, -, -, s, g⟩ := low_same i i2
  obtain ⟨f1, f2, -⟩ := cell_facts false i (by rw [Bool.cond_false]; omega)
  rw [s, g] at w1
  have a1 : a.toNat < 0x40000000 := by omega
  have a0 : 0x32000000 ≤ a.toNat := by omega
  obtain ⟨δ, T, T0, T1, δ1, e, F, g1, g2⟩ := near1_value ok a1 x1 x2 r k k0
  have xp : 0 < real a := lt_of_lt_of_le (by positivity) (word_low (by omega) (by omega))
  have x27 : 1/2^27 ≤ real a := by
    have := value_le.mpr a0
    rw [rise_marks.1] at this
    have : ((2^122 : ℕ) : ℝ) ≤ value AsIf.EFT.Lane.F.n a.toNat := by exact_mod_cast this
    rw [Atan.real_of_code (by omega), le_div_iff₀ (by positivity)]
    push_cast at this; norm_num at *; linarith
  have x2' : real a < 2 := by
    have := (BesselI.real_ge (a := a) (by omega) (c := 0x40000000) (v := 2) (by decide +kernel)).not.mp (by omega)
    push_cast at this; exact not_le.mp this
  -- The size of the value.
  have y1 : besselK 1 (real a) ≤ 2^27 := by
    have h := xK1_le xp
    have : 1/2^27*besselK 1 (real a) ≤ real a*besselK 1 (real a) := mul_le_mul_of_nonneg_right x27 (K1_pos xp).le
    norm_num at *; linarith
  have y0 : 1/8 ≤ besselK 1 (real a) := by
    have q : 1/4 ≤ real a*besselK 1 (real a) := le_trans (by rw [le_div_iff₀ (by positivity)]; norm_num at *; linarith) k
    have : real a*besselK 1 (real a) ≤ 2*besselK 1 (real a) := mul_le_mul_of_nonneg_right x2'.le (K1_pos xp).le
    linarith
  have κ1 := (kap_rise.1 i i2 i1).1
  have κ2 := (kap_rise.1 i i2 i1).2
  have κ3 := kap_rise.2 i
  have x26 : i < 192 → real a ≤ 1/2^26 := fun h => by
    have : a.toNat ≤ 0x32800000 := by omega
    have := value_le.mpr this
    rw [marks_low.1] at this
    have : (value AsIf.EFT.Lane.F.n a.toNat : ℝ) ≤ ((2^123 : ℕ) : ℝ) := by exact_mod_cast this
    rw [Atan.real_of_code (by omega), div_le_iff₀ (by positivity)]
    push_cast at this; norm_num at *; linarith
  rw [Y_plain, Y_scaled, κ1]
  generalize near1 a = v at *
  generalize besselK 1 (real a) = y at *
  have yp : 0 < y := by linarith
  obtain ⟨e1, e2⟩ := abs_le.mp e
  refine ⟨⟨dv v, BesselI.sum_nearest F.hi F.lo (by norm_num at *; linarith), e.trans ?_⟩, fun i3 => ?_, fun i3 => ?_⟩
  · rw [div_mul_eq_mul_div]; gcongr
  · -- The factor `e^x`.
    rw [κ2 i3]
    generalize riseOf i = z at *
    have lowpart := (abs_le.mp F.small).2
    have d : dv v = real v.hi + real v.lo := rfl
    have go {q : ℕ} (q7 : q ≤ 7) (xq : real a ≤ 2^q) (c : (17+5*(2:ℝ)^q) ≤ cond (Nat.beq z.r 0) 22 27) :
        ∃ V, Nearest V (nearOut v a) ∧ |V - exp (real a)*y| ≤ ((z.ks:ℝ)-1/2)/2^48*(exp (real a)*y) := by
      have fb : finite (fneg a) := finite_neg w2
      have rb : real (fneg a) = -real a := real_neg a
      obtain ⟨V, N, h⟩ := near_core_wide (v := v) (a := fneg a) (A := y*(1+1/2^19) + T/2^10) (δ := δ) (Y := y) (e := q) fb
        (by rw [rb, abs_neg, abs_of_pos xp]; exact xq) q7 F (by norm_num at *; linarith) (by norm_num at *; linarith)
        (by norm_num at *; linarith) yp e
      rw [rb, neg_neg] at h
      have nn : fneg (fneg a) = a := by
        change (a ^^^ 0x80000000#32) ^^^ 0x80000000#32 = a
        rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
      refine ⟨V, ?_, h.trans ?_⟩
      · unfold BesselI.nearOut at N; rw [nn] at N; exact N
      · have c := mul_le_mul_of_nonneg_right c yp.le
        rw [show ((z.ks:ℝ)-1/2)/2^48*(exp (real a)*y) = exp (real a)*(((z.ks:ℝ)-1/2)*y)/2^48 by ring]
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le) (by positivity)
        rw [show ((z.ks:ℝ)-1/2-6.11-cond (Nat.beq z.r 0) 22 27)*y = ((z.ks:ℝ)-1/2)*y - 6.11*y - cond (Nat.beq z.r 0) 22 27*y by ring] at g2
        generalize cond (Nat.beq z.r 0) (22:ℝ) 27*y = p at *
        generalize ((z.ks:ℝ)-1/2)*y = p' at *
        generalize (17+5*(2:ℝ)^q)*y = p'' at *
        norm_num at *; linarith
    rcases r with ⟨r, h⟩ | ⟨r, h⟩ | ⟨r, h⟩
    · exact go (q := 0) (by norm_num) (by simpa using h) (by rw [r]; norm_num [Nat.beq])
    · exact go (q := 1) (by norm_num) (by simpa using x2'.le) (by rw [r]; norm_num [Nat.beq])
    · exact go (q := 1) (by norm_num) (by simpa using x2'.le) (by rw [r]; norm_num [Nat.beq])
  · -- `v + v*x` for `v*e^x`.
    have x26 := x26 i3
    rw [show kapRise true i = 18 by
      unfold kapRise; rw [Bool.cond_true, blt_false i1, Bool.cond_false, blt_true i3, Bool.cond_true]]
    obtain ⟨s1, s2⟩ := first_rise
    rw [κ3 i3 i1, s1, s2, show Nat.beq 0 0 = true from rfl, Bool.cond_true] at g2
    obtain ⟨A, hA⟩ : ∃ A, A = y*(1+1/2^19) + T/2^10 := ⟨_, rfl⟩
    rw [← hA] at F
    have A0 : 1/8 ≤ A := by norm_num at *; linarith
    have A1 : A ≤ 2^30 := by norm_num at *; linarith
    have q0 : 1/2^29 ≤ A*(1/2^26) := by
      calc (1:ℝ)/2^29 = 1/8*(1/2^26) := by norm_num
        _ ≤ _ := by gcongr
    obtain ⟨P, p⟩ := mulf_fit F w2 (by rw [abs_of_pos xp]; exact x26) (le_trans (by norm_num) q0) (by norm_num at *; linarith)
    obtain ⟨R, r⟩ := add_fit F P (by norm_num at *; linarith) (by norm_num at *; linarith)
    unfold nearOne
    generalize asif_df_mul_f v a = p1 at *
    generalize asif_df_add v p1 = r1 at *
    have ex := abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x := real a) (by rw [abs_of_pos xp]; exact x26.trans (by norm_num)))
    have sq : real a^2 ≤ 1/2^52 := by
      calc real a^2 ≤ (1/2^26)^2 := by gcongr
        _ = _ := by norm_num
    obtain ⟨p2, p3⟩ := abs_le.mp p
    obtain ⟨r2, r3⟩ := abs_le.mp r
    -- The error of the first factor.
    have δ0 : 0 ≤ δ := by have := (abs_nonneg _).trans e; rwa [le_div_iff₀ (by positivity), zero_mul] at this
    have t1 : |(dv v - y)*real a| ≤ δ/2^48*(1/2^26) := mul_le_abs e (by rw [abs_of_pos xp]; exact x26)
    have t2 : |y*(exp (real a) - 1 - real a)| ≤ y*(1/2^52) :=
      mul_le_abs (abs_of_pos yp).le (by rw [abs_le]; constructor <;> linarith [ex.1, ex.2])
    obtain ⟨t3, t4⟩ := abs_le.mp t1
    obtain ⟨t5, t6⟩ := abs_le.mp t2
    rw [show (dv v - y)*real a = dv v*real a - y*real a by ring] at t3 t4
    rw [show y*(exp (real a) - 1 - real a) = exp (real a)*y - y - y*real a by ring] at t5 t6
    have ey : y ≤ exp (real a)*y := le_mul_of_one_le_left yp.le (one_le_exp xp.le)
    have ey2 : exp (real a)*y ≤ 2*y := by
      refine mul_le_mul_of_nonneg_right ?_ yp.le
      have := ex.2; norm_num at *; linarith
    generalize dv v*real a = z1 at *
    generalize y*real a = z2 at *
    generalize exp (real a)*y = z3 at *
    have near : |dv r1 - z3| ≤ ((((18:ℕ):ℝ)-1/2)/2^48)*z3 := by
      have : |dv r1 - z3| ≤ (17.5/2^48)*y := by
        rw [hA] at p2 p3 r2 r3
        rw [abs_le]; constructor <;> norm_num at * <;> linarith
      refine this.trans ?_
      push_cast
      norm_num at *; linarith
    obtain ⟨n1, n2⟩ := abs_le.mp near
    exact ⟨dv r1, BesselI.sum_nearest R.hi R.lo (by push_cast at n1; norm_num at *; linarith), near⟩

/-! ### From the error to the result -/

/-- An input whose value is known up to `κ/2^48`. -/
theorem cell_nearest {v : Bool} {κ n i m : ℕ} {hard : List (BitVec 32)} {run : BitVec 32 → (BitVec 32 → Bool) → Bool}
    {code : BitVec 32 → BitVec 32} {l : List Piece} (sound : ∀ a k, run a k = true → k (code a) = true) (hn : n < 2) (hi : i < cond v 816 520)
    (k1 : 1 ≤ κ) (k2 : κ ≤ 2^20)
    (C : clear v κ n i l = true) (R : runs v n i hard.contains run l = true) (m1 : cellLo v i ≤ m) (m2 : m < cellHi v i)
    {a : BitVec 32} (w : cellWord v i m = a) (nt : a ∉ hard) {V : ℝ} (N : Nearest V (code a))
    (near : |V - Y v n (real a)| ≤ ((κ : ℕ)-1/2)/2^48*Y v n (real a)) : Nearest (Y v n (real a)) (code a) := by
  obtain ⟨-, -, w3⟩ := word_real hi m1 m2
  rw [w] at w3
  rw [w3] at near ⊢
  obtain ⟨u, hu, ul, uh, h⟩ := sweep (t := 0) hn hi k1 k2 C (f := fun j => Y v n (at' v i j))
    (fun h1 h2 => Y_anti hn (at_pos hi h1) (at_mono v i h2))
    (fun j hj => by
      rw [_root_.sub_self, abs_zero]
      have := Y_pos v hn (at_pos hi hj)
      positivity) (.inl rfl) m1 m2
  rcases h with skip | h
  · have r := runs_nearest sound hn hi R hu skip uh m1 m2.le (by rw [w, ← Bool.not_eq_true, List.contains_iff_mem]; exact nt)
    rwa [w] at r
  · simpa using h (V := V) near (by simpa using N)

/-! ### The inputs below `2^-27` -/

theorem unit_spec {a : BitVec 32} {e : ℤ} {m : ℕ} (d : Log2.Decoded a e m) :
    (unit a).toNat = 0x3f800000 + m ∧ (unitE a).toInt = e := by
  have b := d.bound
  have f := d.frac
  have x := d.exp
  have top : (127#32 <<< 23 : BitVec 32).toNat = 127*2^23 := by decide
  unfold unit unitE
  unfold Log2.decode at f x
  generalize BitVec.ult a 0x800000#32 = q at f x ⊢
  cases q
  · rw [cond_f] at f x ⊢
    rw [cond_f]
    dsimp only at f x
    refine ⟨?_, x⟩
    rw [or_eq_add (k := 23) (by rw [f]; omega) (by decide), top, f]; norm_num
  · rw [cond_t] at f x ⊢
    rw [cond_t]
    dsimp only at f x
    refine ⟨?_, x⟩
    have l : ((a <<< (clz a - 8#32).toNat) &&& 0x7fffff#32).toNat < 2^23 := by rw [frac_eq]; omega
    rw [frac_eq, or_eq_add (k := 23) l (by decide), top] at f
    rw [or_eq_add (k := 23) l (by decide), top]
    omega

theorem first_facts {i b c : ℕ} (h : riseFirst i b c = true) :
    ((2^cellS false i*cellLo false i : ℕ) : ℝ)*2^b = 2^73 ∧ ((2:ℝ)^56-c)*2^(lineU false 1 i+b) ≤
      (2^56-1)*(Poly.eval (cellLine false 1 i) ((cellLo false i:ℤ)-(cellO false i:ℤ)) : ℤ) := by
  simp only [riseFirst, cellLineI_eq, forceNat_eq, Arc.evalI_eq, Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  constructor
  · have := congrArg (fun n : ℕ => (n:ℝ)) h1
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using this
  · have := (Int.cast_le (R := ℝ)).mpr h2
    simpa only [Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast, Int.cast_one] using this

theorem first_sum {c s y : ℝ} (y0 : 0 ≤ y) (l : s - y ≤ y/2^72) (h : (2:ℝ)^56-c ≤ (2^56-1)*s) : 1 - c/2^56 ≤ y := by
  norm_num at *; linarith

/-- `x*K_1 x` is close to 1 up to `2^-27`, and closer up to `2^-49`. -/
theorem xK1_first {i b c : ℕ} (hi : i < 409) (h : riseFirst i b c = true) {x : ℝ} (x0 : 0 < x) (x1 : x ≤ 1/2^b) :
    1 - (c:ℝ)/2^56 ≤ x*besselK 1 x := by
  obtain ⟨h1, h2⟩ := first_facts h
  have hj : i < cond false 816 520 := by rw [Bool.cond_false]; omega
  have l := cell_line (v := false) (n := 1) (i := i) (m := cellLo false i) (by norm_num) hj le_rfl (by
    have : ∀ e < 520, cellLo false e ≤ cellHi false e := by decide +kernel
    exact this i hj)
  have ex : at' false i (cellLo false i) = 1/2^b := by
    rw [low_at hi, div_eq_div_iff (by positivity) (by positivity), one_mul]
    exact h1
  rw [ex, Y_plain, ev_int] at l
  refine le_trans ?_ (xK1_anti x0 x1)
  generalize Poly.eval (cellLine false 1 i) ((cellLo false i:ℤ)-(cellO false i:ℤ)) = S at *
  generalize lineU false 1 i = U at *
  have PU : (0:ℝ) < 2^U := by positivity
  have PB : (0:ℝ) < 2^b := by positivity
  have h2 : ((2:ℝ)^56-c) ≤ (2^56-1)*(1/2^b*(S/2^U)) := by
    rw [show (2^56-1)*(1/2^b*((S:ℝ)/2^U)) = (2^56-1)*S/2^(U+b) by rw [pow_add]; field_simp, le_div_iff₀ (by positivity)]
    exact h2
  have l := mul_le_mul_of_nonneg_left (abs_le.mp l).2 (by positivity : (0:ℝ) ≤ 1/2^b)
  rw [mul_sub, show 1/2^b*(besselK 1 (1/2^b)/2^72) = 1/2^b*besselK 1 (1/2^b)/2^72 by ring] at l
  have y0 : 0 ≤ 1/2^b*besselK 1 (1/2^b) := mul_nonneg (by positivity) (K1_pos (by positivity)).le
  exact first_sum y0 l h2

/-- `x*K_1 x` and `x*e^x*K_1 x` below `2^-27`. -/
theorem xY_near (v : Bool) {x : ℝ} (x0 : 0 < x) (x1 : x ≤ 1/2^27) :
    |x*Y v 1 x - (1 + cond v x 0)| ≤ 65/2^56 ∧ (x ≤ 1/2^49 → |x*Y v 1 x - (1 + cond v x 0)| ≤ 5/2^56) := by
  have up := xK1_le x0
  have a := xK1_first (by norm_num) rise_first.1 x0 x1
  have b := fun h => xK1_first (by norm_num) rise_first.2 x0 h
  push_cast at a b
  have sq : x^2 ≤ 1/2^54 := by
    calc x^2 ≤ (1/2^27)^2 := by gcongr
      _ ≤ _ := by norm_num
  cases v
  · rw [Bool.cond_false, Y_plain, add_zero]
    refine ⟨by rw [abs_le]; constructor <;> norm_num at * <;> linarith, fun h => ?_⟩
    have b := b h
    rw [abs_le]; constructor <;> norm_num at * <;> linarith
  · rw [Bool.cond_true, Y_scaled]
    have e := abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x := x) (by rw [abs_of_pos x0]; exact x1.trans (by norm_num)))
    have e2 : exp x ≤ 1+1/2^26 := by have := e.2; norm_num at *; linarith
    rw [show x*(exp x*besselK 1 x) = exp x*(x*besselK 1 x) by ring]
    generalize x*besselK 1 x = k at *
    have go {c : ℝ} (c0 : 0 ≤ c) (h : 1 - c ≤ k) : |exp x*k - (1+x)| ≤ (1+1/2^26)*c + x^2 := by
      have h1 : exp x*k ≤ exp x := mul_le_of_le_one_right (exp_pos x).le up
      have h2 : exp x*(1-c) ≤ exp x*k := mul_le_mul_of_nonneg_left h (exp_pos x).le
      have h3 : exp x*c ≤ (1+1/2^26)*c := mul_le_mul_of_nonneg_right e2 c0
      rw [abs_le]; constructor <;> linarith [e.1, e.2, mul_nonneg (exp_pos x).le c0]
    refine ⟨(go (by norm_num) a).trans (by norm_num at *; linarith), fun h => ?_⟩
    have sq : x^2 ≤ 1/2^98 := by
      calc x^2 ≤ (1/2^49)^2 := by gcongr
        _ ≤ _ := by norm_num
    exact (go (by norm_num) (b h)).trans (by norm_num at *; linarith)

theorem xY_one (v : Bool) {x : ℝ} (x0 : 0 < x) (x1 : x ≤ 1/2^27) (h : v = true → x ≤ 1/2^50) : |x*Y v 1 x - 1| ≤ 70/2^56 := by
  obtain ⟨n1, n2⟩ := xY_near v x0 x1
  cases v
  · rw [Bool.cond_false, add_zero] at n1; exact n1.trans (by norm_num)
  · have x2 := h rfl
    obtain ⟨n3, n4⟩ := abs_le.mp (n2 (x2.trans (by norm_num)))
    rw [Bool.cond_true] at n3 n4
    clear n1 n2 h
    generalize x*Y true 1 x = p at *
    rw [abs_le]; constructor <;> norm_num at * <;> linarith

theorem recip_cells : ∀ i < 8, cellS false i = 0 ∧ cellLo false i = (8+i)*2^20 ∧ cellHi false i = (9+i)*2^20 ∧ 78 ≤ lineU false 1 i := by
  decide +kernel

/-- The significand and the scale of an input below `2^-27`. -/
theorem recip_split {a : BitVec 32} (lo : 0x200000 < a.toNat) (hi : a.toNat < 0x32000000) :
    ∃ (t m : ℕ), t ≤ 100 ∧ 2^23 ≤ m ∧ m < 2^24 ∧ (unit a).toNat = 0x3f000000+m ∧ (unitE a).toInt = (t:ℤ)-128 ∧
      m%2^(2-t) = 0 ∧ ¬(t = 0 ∧ m = 2^23) ∧ real a = (m:ℝ)*2^t/2^151 ∧ (a.toNat < 0x26800000 → t ≤ 77) := by
  obtain ⟨e, m, d⟩ := Log2.decoded (x := a) (by omega) (by omega)
  obtain ⟨u1, u2⟩ := unit_spec d
  have b := d.bound
  have r := Log2.decoded_value d
  have small : a.toNat < 2^31 := by omega
  obtain ⟨r1, r2, r3⟩ := rise_marks
  have v1 : (2:ℝ)^21/2^149 < real a := by
    have := value_strict lo
    rw [r3] at this
    have : ((2^21 : ℕ) : ℝ) < value AsIf.EFT.Lane.F.n a.toNat := by exact_mod_cast this
    rw [Atan.real_of_code small]; rw [Nat.cast_pow, Nat.cast_ofNat] at this; exact div_lt_div_of_pos_right this (by positivity)
  have v2 : real a < 2^122/2^149 := by
    have := value_strict hi
    rw [r1] at this
    have : (value AsIf.EFT.Lane.F.n a.toNat : ℝ) < ((2^122 : ℕ) : ℝ) := by exact_mod_cast this
    rw [Atan.real_of_code small]; rw [Nat.cast_pow, Nat.cast_ofNat] at this; exact div_lt_div_of_pos_right this (by positivity)
  have v3 (h : a.toNat < 0x26800000) : real a < 2^99/2^149 := by
    have := value_strict h
    rw [r2] at this
    have : (value AsIf.EFT.Lane.F.n a.toNat : ℝ) < ((2^99 : ℕ) : ℝ) := by exact_mod_cast this
    rw [Atan.real_of_code small]; rw [Nat.cast_pow, Nat.cast_ofNat] at this; exact div_lt_div_of_pos_right this (by positivity)
  have m0 : (0:ℝ) ≤ (m:ℝ)/2^23 := by positivity
  have m1 : (m:ℝ)/2^23 < 1 := by rw [div_lt_one (by positivity)]; exact_mod_cast b
  have P : (0:ℝ) < 2^e := by positivity
  have low : (2:ℝ)^e ≤ real a := by rw [r]; exact le_mul_of_one_le_left P.le (by linarith)
  have high : real a < 2^(e+1) := by
    rw [r, zpow_add₀ (by norm_num), zpow_one, mul_comm]; exact mul_lt_mul_of_pos_left (by linarith) P
  have e1 : -128 ≤ e := by
    by_contra h
    have : (2:ℝ)^(e+1) ≤ 2^(-128:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    norm_num at *; linarith
  have e2 : e ≤ -28 := by
    by_contra h
    have : (2:ℝ)^(-27:ℤ) ≤ 2^e := zpow_le_zpow_right₀ (by norm_num) (by omega)
    norm_num at *; linarith
  obtain ⟨t, ht⟩ : ∃ t : ℕ, (t:ℤ) = e+128 := ⟨(e+128).toNat, by omega⟩
  have pe : (2:ℝ)^e = 2^t/2^128 := by
    rw [show e = (t:ℤ)-(128:ℕ) by omega, zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
  refine ⟨t, 2^23+m, by omega, by omega, by omega, by omega, by omega, ?_, ?_, ?_, fun h => ?_⟩
  · rcases Nat.lt_or_ge t 2 with c | c
    · have v := d.value
      rw [show (e+126).toNat = 0 by omega, pow_zero, Nat.cast_one, mul_one, show (-126-e).toNat = 2-t by omega] at v
      have v : (2^23+m : ℕ) = (val a).natAbs*2^(2-t) := by
        have := congrArg Int.natAbs v
        rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at this
        exact this.symm
      rw [v]; exact Nat.mul_mod_left _ _
    · rw [show 2-t = 0 by omega, pow_zero]; exact Nat.mod_one _
  · rintro ⟨t0, m0⟩
    have m0 : m = 0 := by omega
    rw [r, pe, t0, m0] at v1
    norm_num at v1
  · rw [r, pe]; push_cast; field_simp; norm_num
  · by_contra c
    have : (2:ℝ)^(-50:ℤ) ≤ 2^e := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have := v3 h
    norm_num at *; linarith

theorem pair_scaled {r : DF} {k : BitVec 32} {e : ℤ} (p : ∃ z, Pair z r) (lo : 1/2^60 ≤ dv r) (hi : dv r ≤ 2^40)
    (hk : k.toInt = e) (e1 : -200 ≤ e) (e2 : e ≤ 200) : Nearest (dv r*(2:ℝ)^(-e)) (asif_mc_scale_df_pow2 r (-k)) := by
  obtain ⟨z, p⟩ := p
  have n : (-k).toInt = -e := by
    rw [BitVec.toInt_neg, hk, Int.bmod_def]; split <;> omega
  have := pair_nearest (k := -k) p lo hi (by omega) (by omega)
  rwa [n] at this

/-- **`1/x`** for `K_1 x` below `2^-27` and for `e^x*K_1 x` below `2^-50`. -/
theorem recip_nearest (v : Bool) {P : ℕ → List Piece} (C : ∀ i < 8, recipClear i (P i) = true) (R : ∀ i < 8, recipRuns i (P i) = true)
    {a : BitVec 32} (lo : 0x200000 < a.toNat) (hi : a.toNat < cond v 0x26800000 0x32000000) :
    Nearest (Y v 1 (real a)) (recipOut a) := by
  have hi' : a.toNat < 0x32000000 := by cases v <;> [rw [Bool.cond_false] at hi; rw [Bool.cond_true] at hi] <;> omega
  obtain ⟨t, m, t1, m1, m2, u1, u2, div, two, ra, tv⟩ := recip_split lo hi'
  have tv : v = true → t ≤ 77 := fun h => tv (by rw [h, Bool.cond_true] at hi; exact hi)
  -- The cell.
  obtain ⟨i, hi⟩ : ∃ i, i = m/2^20-8 := ⟨_, rfl⟩
  have i8 : i < 8 := by omega
  obtain ⟨c1, c2, c3, c4⟩ := recip_cells i i8
  have k1 : cellLo false i ≤ m := by omega
  have k2 : m < cellHi false i := by omega
  have hc : i < cond false 816 520 := by rw [Bool.cond_false]; omega
  have T0 : (0:ℝ) < 2^t := by positivity
  have at_eq (j : ℕ) : at' false i j = (j:ℝ)/2^73 := by rw [low_at (by omega), c1, pow_zero, one_mul]
  have ats {j : ℕ} (h1 : cellLo false i ≤ j) (h2 : j ≤ cellHi false i) : 0 < (j:ℝ) ∧ (j:ℝ) ≤ 2^24 := by
    constructor
    · exact_mod_cast (by omega : 0 < j)
    · exact_mod_cast (by omega : j ≤ 2^24)
  -- The scaled function is close to that of the cell.
  have t100 : (2:ℝ)^t ≤ 2^100 := pow_le_pow_right₀ (by norm_num) t1
  have near {j : ℕ} (h1 : cellLo false i ≤ j) (h2 : j ≤ cellHi false i) :
      |2^t*Y v 1 ((j:ℝ)*2^t/2^151) - 2^78*Y false 1 (at' false i j)| ≤ 2^78*Y false 1 (at' false i j)*(3/2^51) := by
    obtain ⟨j0, j1⟩ := ats h1 h2
    rw [at_eq]
    have x0 : 0 < (j:ℝ)*2^t/2^151 := by positivity
    have x1 : (j:ℝ)*2^t/2^151 ≤ 1/2^27 := by
      calc (j:ℝ)*2^t/2^151 ≤ 2^24*2^100/2^151 := by gcongr
        _ = _ := by norm_num
    have y0 : 0 < (j:ℝ)/2^73 := by positivity
    have y1 : (j:ℝ)/2^73 ≤ 1/2^49 := by
      calc (j:ℝ)/2^73 ≤ 2^24/2^73 := by gcongr
        _ = _ := by norm_num
    have g := abs_le.mp ((xY_near false y0 (y1.trans (by norm_num))).2 y1)
    have up := xK1_le y0
    have f : |(j:ℝ)*2^t/2^151*Y v 1 ((j:ℝ)*2^t/2^151) - 1| ≤ 70/2^56 := xY_one v x0 x1 fun c => by
      calc (j:ℝ)*2^t/2^151 ≤ 2^24*2^77/2^151 := by gcongr; exacts [by norm_num, tv c]
        _ = _ := by norm_num
    rw [Bool.cond_false, add_zero, Y_plain] at g
    rw [Y_plain]
    have Q0 : (0:ℝ) < 2^151/j := by positivity
    rw [show 2^t*Y v 1 ((j:ℝ)*2^t/2^151) - 2^78*besselK 1 ((j:ℝ)/2^73) =
      2^151/j*((j:ℝ)*2^t/2^151*Y v 1 ((j:ℝ)*2^t/2^151) - (j:ℝ)/2^73*besselK 1 ((j:ℝ)/2^73)) by field_simp,
      show 2^78*besselK 1 ((j:ℝ)/2^73)*(3/2^51) = 2^151/j*((j:ℝ)/2^73*besselK 1 ((j:ℝ)/2^73)*(3/2^51)) by field_simp,
      abs_mul, abs_of_pos Q0]
    refine mul_le_mul_of_nonneg_left ?_ Q0.le
    generalize (j:ℝ)*2^t/2^151*Y v 1 ((j:ℝ)*2^t/2^151) = p at *
    generalize (j:ℝ)/2^73*besselK 1 ((j:ℝ)/2^73) = q at *
    obtain ⟨f1, f2⟩ := abs_le.mp f
    rw [abs_le]; constructor <;> norm_num at * <;> linarith
  have line {j : ℕ} (h1 : cellLo false i ≤ j) (h2 : j ≤ cellHi false i) :
      |ev (cellLine false 1 i) (((j:ℤ)-(cellO false i:ℤ) : ℤ) : ℝ)/2^(recipU i) - 2^78*Y false 1 (at' false i j)| ≤
        2^78*Y false 1 (at' false i j)/2^72 := by
    have c := cell_line (v := false) (n := 1) (by norm_num) hc h1 h2
    have e : (2:ℝ)^(lineU false 1 i) = 2^(recipU i)*2^78 := by unfold recipU; rw [← pow_add]; congr 1; omega
    rw [e] at c
    generalize ev (cellLine false 1 i) (((j:ℤ)-(cellO false i:ℤ) : ℤ) : ℝ) = p at *
    generalize Y false 1 (at' false i j) = q at *
    have PU : (0:ℝ) < 2^(recipU i) := by positivity
    rw [show p/2^(recipU i) - 2^78*q = 2^78*(p/(2^(recipU i)*2^78) - q) by field_simp, abs_mul,
      abs_of_pos (show (0:ℝ) < 2^78 by positivity), mul_div_assoc]
    exact mul_le_mul_of_nonneg_left c (by positivity)
  have C := C i i8
  simp only [recipClear, cellLineI_eq, Bool.and_eq_true] at C
  have fm : 2^t*Y v 1 ((m:ℝ)*2^t/2^151)/2^t = Y v 1 (real a) := by rw [ra]; field_simp
  obtain ⟨u, hu, ul, uh, h⟩ := sweep_line (t := t) (g := fun j => 2^78*Y false 1 (at' false i j)) (f := fun j => 2^t*Y v 1 ((j:ℝ)*2^t/2^151))
    (by norm_num) (by norm_num) C.1 C.2 (fun j h1 h2 => line h1 h2)
    (fun j h => mul_pos (by positivity) (Y_pos false (by norm_num) (at_pos hc h)))
    (fun h1 h2 => mul_le_mul_of_nonneg_left (Y_anti (by norm_num) (at_pos hc h1) (at_mono false i h2)) (by positivity))
    (fun {j j'} h1 h2 => by
      have j0 : 0 < (j:ℝ) := by exact_mod_cast (by omega : 0 < j)
      have jj : (j:ℝ) ≤ j' := by exact_mod_cast h2
      exact mul_le_mul_of_nonneg_left (Y_anti (by norm_num) (by positivity) (by gcongr)) T0.le)
    (fun j h1 h2 => near h1 h2) (.inr (by
      obtain ⟨j0, j1⟩ := ats le_rfl (k1.trans k2.le)
      have y0 : 0 < ((cellLo false i : ℕ) : ℝ)/2^73 := by positivity
      have k := (K1_near y0).1
      rw [at_eq, Y_plain]
      have : 1/2 ≤ besselK 1 (((cellLo false i : ℕ) : ℝ)/2^73) := by
        have y1 : ((cellLo false i : ℕ) : ℝ)/2^73 ≤ 1/2^49 := by
          calc ((cellLo false i : ℕ) : ℝ)/2^73 ≤ 2^24/2^73 := by gcongr
            _ = _ := by norm_num
        have b := xK1_first (by norm_num) rise_first.2 y0 y1
        have : ((cellLo false i : ℕ) : ℝ)/2^73*besselK 1 (((cellLo false i : ℕ) : ℝ)/2^73) ≤ 1*besselK 1 (((cellLo false i : ℕ) : ℝ)/2^73) :=
          mul_le_mul_of_nonneg_right (y1.trans (by norm_num)) (K1_pos y0).le
        push_cast at b; norm_num at *; linarith
      calc (2:ℝ)^t ≤ 2^100 := t100
        _ ≤ 2^70*(2^78*(1/2)) := by norm_num
        _ ≤ _ := by gcongr)) k1 k2
  -- The quotient.
  have ru : real (unit a) = (m:ℝ)/2^23 ∧ finite (unit a) := by
    obtain ⟨r, fin⟩ := BesselI.code_real (a := unit a) (b := 127) (m := m) (by norm_num) (by norm_num) m1 m2 (by omega)
    exact ⟨by rw [r]; norm_num; ring, fin⟩
  have mr0 : (2:ℝ)^23 ≤ m := by exact_mod_cast m1
  have mr1 : (m:ℝ) < 2^24 := by exact_mod_cast m2
  have us : 1 ≤ (m:ℝ)/2^23 ∧ (m:ℝ)/2^23 < 2 :=
    ⟨by rw [le_div_iff₀ (by positivity), one_mul]; exact mr0, by rw [div_lt_iff₀ (by positivity)]; exact mr1.trans_eq (by norm_num)⟩
  obtain ⟨o, p, e⟩ := inverse_near (a := unit a) ru.2 (by rw [ru.1]; exact le_trans (by norm_num) us.1)
    (by rw [ru.1]; exact us.2.le.trans (by norm_num))
  rw [ru.1] at e
  rcases h with skip | h
  · have R := R i i8
    simp only [recipRuns, cellLineI_eq, forceNat_eq, List.all_eq_true] at R
    have q := R u hu m skip
    have wu : BitVec.ofNat 32 (0x3f000000+m) = unit a := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, u1, Nat.mod_eq_of_lt (by omega)]
    rw [show Nat.ble (u.band.lo+u.band.n) m = false by rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega, Bool.false_or, wu, dfDivF_eq,
      Arc.evalI_eq, forceInt_eq, List.all_eq_true] at q
    have q := q t (List.mem_range.mpr (by omega))
    rw [show Nat.blt 0 (m%2^(2-t)) = false by rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq, div]; omega, Bool.false_or,
      show (Nat.beq t 0 && Nat.beq m (2^23)) = false by
        rw [Bool.eq_false_iff, ne_eq, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq]; exact two, Bool.false_or,
      show (128:ℤ)-t = (-unitE a).toInt by rw [BitVec.toInt_neg, u2, Int.bmod_def]; split <;> omega] at q
    have q := AsIf.Expm1.scale_pair q
    change inside _ _ _ (recipOut a).toNat = true at q
    refine inside_nearest q ?_
    have l := line k1 k2.le
    have n := near k1 k2.le
    rw [ev_int] at l
    rw [← fm]
    generalize Poly.eval (cellLine false 1 i) ((m:ℤ)-(cellO false i:ℤ)) = S at *
    have g0 := Y_pos false (n := 1) (by norm_num) (at_pos hc k1)
    have fl : (S:ℝ)*13/2^53 ≤ ((S*13/2^53+1 : ℤ) : ℝ) := by
      have := Int.lt_ediv_add_one_mul_self (S*13) (show (0:ℤ) < 2^53 by norm_num)
      have : (S:ℝ)*13 < ((S*13/2^53 : ℤ)+1)*2^53 := by exact_mod_cast this
      rw [div_le_iff₀ (by positivity)]; push_cast; exact this.le
    have PU : (0:ℝ) < 2^(recipU i) := by positivity
    refine le_trans ?_ (div_le_div_of_nonneg_right fl (by positivity))
    generalize 2^t*Y v 1 ((m:ℝ)*2^t/2^151) = f at *
    generalize Y false 1 (at' false i m) = g at *
    rw [pow_add, show f/2^t - S/(2^(recipU i)*2^t) = (f - S/2^(recipU i))/2^t by field_simp, abs_div, abs_of_pos T0,
      show (S:ℝ)*13/2^53/(2^(recipU i)*2^t) = S/2^(recipU i)*13/2^53/2^t by field_simp]
    refine div_le_div_of_nonneg_right ?_ T0.le
    generalize (S:ℝ)/2^(recipU i) = s at *
    obtain ⟨l1, l2⟩ := abs_le.mp l
    obtain ⟨n1, n2⟩ := abs_le.mp n
    rw [abs_le]; constructor <;> norm_num at * <;> linarith
  · -- Away from the midpoints.
    have x0 : 0 < real a := lt_of_lt_of_le (by positivity) (word_low (by omega) (by omega))
    have mp : (0:ℝ) < m := by linarith [show (0:ℝ) < 2^23 by positivity]
    have x1 : real a ≤ 1/2^27 := by
      rw [ra]
      calc (m:ℝ)*2^t/2^151 ≤ 2^24*2^100/2^151 := by gcongr
        _ = _ := by norm_num
    obtain ⟨e1, e2⟩ := abs_le.mp e
    have d0 : 1/4 ≤ dv (inverse (unit a)) := by
      by_contra h
      have h := not_le.mp h
      have k := mul_le_mul_of_nonneg_left h.le (le_trans zero_le_one us.1)
      have w := us.2
      norm_num at e1 k w; linarith
    have d1 : dv (inverse (unit a)) ≤ 2 := by
      have : 1*dv (inverse (unit a)) ≤ m/2^23*dv (inverse (unit a)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by linarith)
        rw [le_div_iff₀ (by positivity), one_mul]; exact mr0
      norm_num at *; linarith
    have N := pair_scaled p (le_trans (by norm_num) d0) (d1.trans (by norm_num)) u2 (by omega) (by omega)
    have f : |real a*Y v 1 (real a) - 1| ≤ 70/2^56 := xY_one v x0 x1 fun c => by
      rw [ra]
      calc (m:ℝ)*2^t/2^151 ≤ 2^24*2^77/2^151 := by gcongr; exacts [by norm_num, tv c]
        _ = _ := by norm_num
    have pt : (2:ℝ)^(-((t:ℤ)-128)) = 2^128/2^t := by
      rw [show -((t:ℤ)-128) = ((128:ℕ):ℤ)-(t:ℤ) by push_cast; ring, zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
    have := h (V := dv (inverse (unit a))*2^128) (y := recipOut a) ?_ ?_
    · rwa [fm] at this
    · rw [ra] at f
      generalize Y v 1 ((m:ℝ)*2^t/2^151) = y at *
      generalize dv (inverse (unit a)) = d at *
      have Q0 : (0:ℝ) < 2^151/m := by positivity
      rw [show d*2^128 - 2^t*y = 2^151/m*((m:ℝ)/2^23*d - (m:ℝ)*2^t/2^151*y) by field_simp,
        show (((8:ℕ):ℝ)-1/2)/2^48*(2^t*y) = 2^151/m*((((8:ℕ):ℝ)-1/2)/2^48*((m:ℝ)*2^t/2^151*y)) by field_simp, abs_mul, abs_of_pos Q0]
      refine mul_le_mul_of_nonneg_left ?_ Q0.le
      generalize (m:ℝ)*2^t/2^151*y = p at *
      generalize (m:ℝ)/2^23*d = q at *
      obtain ⟨f1, f2⟩ := abs_le.mp f
      push_cast
      rw [abs_le]; constructor <;> norm_num at * <;> linarith
    · rw [pt] at N
      rwa [show dv (inverse (unit a))*2^128/2^t = dv (inverse (unit a))*(2^128/2^t) by ring]

/-- **`1/x + 1`** for `e^x*K_1 x` from `2^-50` to `2^-27`. -/
theorem one_value {a : BitVec 32} (lo : 0x26800000 ≤ a.toNat) (hi : a.toNat < 0x32000000) :
    ∃ V, Nearest V (recipOne a) ∧ |V - Y true 1 (real a)| ≤ (((10:ℕ):ℝ)-1/2)/2^48*Y true 1 (real a) := by
  obtain ⟨t, m, t1, m1, m2, u1, u2, -, -, ra, -⟩ := recip_split (by omega) hi
  have t2 : 78 ≤ t := by
    by_contra h
    have x : 2^99/2^149 ≤ real a := by
      have := value_le.mpr lo
      rw [rise_marks.2.1] at this
      have : ((2^99 : ℕ) : ℝ) ≤ value AsIf.EFT.Lane.F.n a.toNat := by exact_mod_cast this
      rw [Atan.real_of_code (by omega)]; rw [Nat.cast_pow, Nat.cast_ofNat] at this; exact div_le_div_of_nonneg_right this (by positivity)
    have mr : (m:ℝ) < 2^24 := by exact_mod_cast m2
    have : real a < 2^24*2^77/2^151 := by
      rw [ra]
      have : (2:ℝ)^t ≤ 2^77 := pow_le_pow_right₀ (by norm_num) (by omega)
      have m0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
      have : (m:ℝ)*2^t < 2^24*2^77 := by
        calc (m:ℝ)*2^t ≤ m*2^77 := by gcongr
          _ < _ := by gcongr
      gcongr
    norm_num at *; linarith
  have ru : real (unit a) = (m:ℝ)/2^23 ∧ finite (unit a) := by
    obtain ⟨r, fin⟩ := BesselI.code_real (a := unit a) (b := 127) (m := m) (by norm_num) (by norm_num) m1 m2 (by omega)
    exact ⟨by rw [r]; norm_num; ring, fin⟩
  have mr0 : (2:ℝ)^23 ≤ m := by exact_mod_cast m1
  have mr1 : (m:ℝ) < 2^24 := by exact_mod_cast m2
  have mp : (0:ℝ) < m := by linarith [show (0:ℝ) < 2^23 by positivity]
  have us : 1 ≤ (m:ℝ)/2^23 ∧ (m:ℝ)/2^23 < 2 :=
    ⟨by rw [le_div_iff₀ (by positivity), one_mul]; exact mr0, by rw [div_lt_iff₀ (by positivity)]; exact mr1.trans_eq (by norm_num)⟩
  obtain ⟨o, p, e⟩ := inverse_near (a := unit a) ru.2 (by rw [ru.1]; exact le_trans (by norm_num) us.1)
    (by rw [ru.1]; exact us.2.le.trans (by norm_num))
  -- The word `2^k`.
  have cw : ((unitE a + 127#32) <<< 23).toNat = (t-1)*2^23 := by
    have : (unitE a + 127#32).toNat = t-1 := by
      rw [BitVec.toNat_add, show (127#32 : BitVec 32).toNat = 127 from rfl]
      have := BitVec.toInt_eq_toNat_cond (unitE a)
      rw [u2] at this
      split at this <;> omega
    rw [BitVec.toNat_shiftLeft, this, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have rc : real ((unitE a + 127#32) <<< 23) = 2^t/2^128 ∧ finite ((unitE a + 127#32) <<< 23) := by
    obtain ⟨r, fin⟩ := BesselI.code_real (a := (unitE a + 127#32) <<< 23) (b := t-1) (m := 2^23) (by omega) (by omega) (by norm_num) (by norm_num)
      (by rw [cw]; omega)
    refine ⟨?_, fin⟩
    obtain ⟨s, rfl⟩ : ∃ s, t = s+1 := ⟨t-1, by omega⟩
    rw [r, Nat.add_sub_cancel, Nat.cast_pow, Nat.cast_ofNat, pow_succ (2:ℝ) s, div_eq_div_iff (by positivity) (by positivity)]; ring
  unfold recipOne
  generalize (unitE a + 127#32) <<< 23 = c at *
  rw [ru.1] at e
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = m/2^23 := ⟨_, rfl⟩
  have s1 : 1 ≤ s := by rw [hs, le_div_iff₀ (by positivity), one_mul]; exact mr0
  have s2 : s ≤ 2 := by rw [hs, div_le_iff₀ (by positivity)]; norm_num at *; linarith
  have T0 : (0:ℝ) < 2^t := by positivity
  have xs : real a = s*real c := by rw [ra, rc.1, hs]; field_simp
  have c0 : 0 < real c := by rw [rc.1]; positivity
  have c1 : real c ≤ 1/2^28 := by
    rw [rc.1]
    calc (2:ℝ)^t/2^128 ≤ 2^100/2^128 := by gcongr; norm_num
      _ = _ := by norm_num
  rw [← hs] at e
  generalize inverse (unit a) = q at *
  -- The sum.
  have sp : 0 < s := by linarith
  obtain ⟨b, hb⟩ : ∃ b, b = 1/s := ⟨_, rfl⟩
  have sb : s*b = 1 := by rw [hb]; field_simp
  have b0 : 1/2 ≤ b := by rw [hb]; exact one_div_le_one_div_of_le sp s2
  have b1 : b ≤ 1 := by rw [hb, div_le_one sp]; exact s1
  have eq : |dv q - b| ≤ 7.04/2^48*b := by
    rw [show dv q - b = (s*dv q - 1)*b by linear_combination (-dv q)*sb, abs_mul, abs_of_pos (by linarith : 0 < b)]
    exact mul_le_mul_of_nonneg_right e (by linarith)
  obtain ⟨q1, q2⟩ := abs_le.mp eq
  have qp : 0 < dv q := by norm_num at *; linarith
  have hq := Rsqrt1p.hi_pos o qp
  obtain ⟨p1, p2, -⟩ := Rsqrt1p.ok_parts o
  rw [abs_of_pos qp, abs_of_pos hq] at p1 p2
  have hA : |real q.hi| ≤ (1+1/2^20)*b := by rw [abs_of_pos hq]; norm_num at *; linarith
  obtain ⟨F, f⟩ := BesselI.addf_fit (r := q) (q := c) (A := (1+1/2^20)*b) (C := (1+1/2^20)*b) (E := 2*((1+1/2^20)*b)) o hA rc.2
    (by rw [abs_of_pos (by linarith)]; norm_num at *; linarith) (by norm_num at *; linarith) (by norm_num at *; linarith) (by linarith) (by linarith)
    (by rw [abs_of_pos c0]; norm_num at *; linarith)
  have pr := AtOver.addf_pair (r := q) (q := c) o.hi o.lo (by
      have := o.small
      refine this.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))) rc.2
    (by rw [abs_of_pos hq, abs_of_pos c0]; norm_num at *; linarith)
    (by rw [abs_of_pos hq, abs_of_pos (by linarith)]; norm_num at *; linarith)
  obtain ⟨f1, f2⟩ := abs_le.mp f
  generalize asif_df_add_f q c = r at *
  have N := pair_scaled pr (by norm_num at *; linarith) (by norm_num at *; linarith) u2 (by omega) (by omega)
  refine ⟨_, N, ?_⟩
  have ic : (2:ℝ)^(-((t:ℤ)-128)) = 1/real c := by
    rw [rc.1, show -((t:ℤ)-128) = ((128:ℕ):ℤ)-(t:ℤ) by push_cast; ring, zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast, one_div_div]
  rw [ic]
  have x0 : 0 < real a := by rw [xs]; positivity
  have x1 : real a ≤ 1/2^27 := by
    rw [xs]
    calc s*real c ≤ 2*(1/2^28) := by gcongr
      _ = _ := by norm_num
  have n := abs_le.mp (xY_near true x0 x1).1
  rw [Bool.cond_true] at n
  have Q0 : 0 < 1/real a := by positivity
  generalize Y true 1 (real a) = y at *
  have sr : |s*dv r - real a*y| ≤ 9.4/2^48 := by
    have t := mul_le_abs (abs_of_pos sp).le f
    have es : s*((1+1/2^7)/2^48*(2*((1+1/2^20)*b))) = (1+1/2^7)/2^48*(2*(1+1/2^20)) := by
      rw [show s*((1+1/2^7)/2^48*(2*((1+1/2^20)*b))) = (1+1/2^7)/2^48*(2*(1+1/2^20))*(s*b) by ring, sb, mul_one]
    rw [es, show s*(dv r - (dv q + real c)) = s*dv r - s*dv q - real a by rw [xs]; ring] at t
    obtain ⟨t1, t2⟩ := abs_le.mp t
    obtain ⟨e1, e2⟩ := abs_le.mp e
    generalize s*dv r = z1 at *
    generalize s*dv q = z2 at *
    generalize real a*y = z3 at *
    rw [abs_le]; constructor <;> norm_num at * <;> linarith [n.1, n.2]
  rw [show dv r*(1/real c) - y = 1/real a*(s*dv r - real a*y) by rw [xs]; field_simp,
    show (((10:ℕ):ℝ)-1/2)/2^48*y = 1/real a*((((10:ℕ):ℝ)-1/2)/2^48*(real a*y)) by field_simp, abs_mul, abs_of_pos Q0]
  refine mul_le_mul_of_nonneg_left (sr.trans ?_) Q0.le
  generalize real a*y = z at *
  have := n.1
  push_cast; norm_num at *; linarith

/-- Values up to `2^-128` overflow. -/
theorem top_nearest (v : Bool) {x : ℝ} (x0 : 0 < x) (x1 : x ≤ 1/2^128) : Nearest (Y v 1 x) 0x7f800000#32 := by
  have n := (abs_le.mp (xY_near v x0 (x1.trans (by norm_num))).1).1
  have c : 0 ≤ cond v x 0 := by
    cases v
    · rw [Bool.cond_false]
    · rw [Bool.cond_true]; exact x0.le
  have h : 2^128*(1-65/2^56) ≤ Y v 1 x := by
    have y0 := Y_pos v (n := 1) (by norm_num) x0
    have : x*Y v 1 x ≤ 1/2^128*Y v 1 x := mul_le_mul_of_nonneg_right x1 y0.le
    norm_num at *; linarith
  refine ⟨by decide, fun i hi => ⟨fun _ => .inl (lt_of_lt_of_le ?_ h), fun _ => hi⟩⟩
  have : MathCore.mid i ≤ 2^278 - 2^253 := (mid_mono (show i ≤ 0x7f7fffff by omega)).trans (by decide +kernel)
  have : (MathCore.mid i : ℝ) ≤ 2^278 - 2^253 := by
    have := (Nat.cast_le (α := ℝ)).mpr this
    rwa [Nat.cast_sub (by norm_num), Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at this
  unfold cut
  rw [div_lt_iff₀ (by positivity)]
  refine this.trans_lt ?_
  norm_num

theorem first_top {a : BitVec 32} (h : a.toNat ≤ 0x200000) : real a ≤ 1/2^128 := by
  have := value_le.mpr h
  rw [rise_marks.2.2] at this
  have : (value AsIf.EFT.Lane.F.n a.toNat : ℝ) ≤ ((2^21 : ℕ) : ℝ) := by exact_mod_cast this
  rw [Atan.real_of_code (by omega), div_le_iff₀ (by positivity)]
  push_cast at this; norm_num at *; linarith

end AsIfReal.BesselK
