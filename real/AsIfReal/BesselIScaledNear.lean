import AsIfReal.BesselINear
import AsIfReal.BesselIScaled
import AsIf.MathCore.BesselIScaledMain

/-!
The arithmetic of the C code for `e^(-x)*I_n x`: a value near `y` times the exponential below 8, and
`P*√(2/π)/√x/2` from 8 on. One rounding follows the scaling by a power of two.
-/

namespace AsIfReal.BesselI
open Real AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIf.Erf AsIf.BesselI Softsign AsIfReal.Erf

set_option maxRecDepth 10000
set_option exponentiation.threshold 20000

/-- The rounding function of the proofs gives the word nearest to `N/d` units. -/
theorem nearest_round {d : ℕ} (hd : 0 < d) (N : ℕ) {w : BitVec 32} (hw : w.toNat = round AsIf.EFT.Lane.F d N) :
    Nearest ((N:ℝ)/d/2^149) w := by
  have c := round_correct AsIf.EFT.Lane.F hd N
  rw [F_inf, ← hw] at c
  refine ⟨c.1, fun i hi => ?_⟩
  rw [c.2 i hi]
  have D : (0:ℝ) < d := by exact_mod_cast hd
  have two : (2:ℝ)^150 = 2*2^149 := by norm_num
  have key : cut i = ((mid i : ℕ) : ℝ)/2/2^149 := by unfold cut; rw [two]; field_simp
  have m : mid i*d = d*value AsIf.EFT.Lane.F.n i + d*value AsIf.EFT.Lane.F.n (i+1) := by unfold mid; ring
  have p : (2:ℝ)^149 ≠ 0 := by positivity
  rw [key, div_lt_div_iff_of_pos_right (by positivity), div_left_inj₀ p, div_lt_div_iff₀ two_pos D,
    div_eq_div_iff two_ne_zero D.ne']
  have a : ((mid i : ℕ) : ℝ)*d < N*2 ↔ mid i*d < 2*N := by rw [mul_comm (2:ℕ)]; exact_mod_cast Iff.rfl
  have b : ((mid i : ℕ) : ℝ)*d = N*2 ↔ mid i*d = 2*N := by rw [mul_comm (2:ℕ)]; exact_mod_cast Iff.rfl
  rw [a, b, m]
  exact Iff.rfl

/-- The last step rounds a scaled pair, which may be small or large. -/
theorem pair_nearest {r : DF} {z : ℤ} {k : BitVec 32} (p : Pair z r) (lo : 1/2^60 ≤ dv r) (hi : dv r ≤ 2^40)
    (k1 : -2^30 ≤ k.toInt) (k2 : k.toInt ≤ 2^30) : Nearest (dv r*(2:ℝ)^k.toInt) (asif_mc_scale_df_pow2 r k) := by
  obtain ⟨o, e⟩ := ok_of_pair p
  have v0 : 0 < dv r := lt_of_lt_of_le (by positivity) lo
  have h0 := Rsqrt1p.hi_pos o v0
  obtain ⟨a1, a2, -⟩ := Rsqrt1p.ok_parts o
  rw [abs_of_pos v0, abs_of_pos h0] at a1 a2
  have z0 : 0 < z := by
    have t : (0:ℝ) < (z:ℝ)/2^149 := by rw [← e]; exact v0
    exact_mod_cast (div_pos_iff_of_pos_right (by positivity)).mp t
  have vh : 0 < val r.hi := by
    unfold real at h0
    exact_mod_cast (div_pos_iff_of_pos_right (by positivity)).mp h0
  have n := Atanpi.normal_of_pair p z0 vh
  have pos : r.hi.toNat < 2^31 := by
    by_contra c
    have := val_signed r.hi
    rw [ite_eq_left (by omega)] at this
    omega
  have v : real r.hi = (value AsIf.EFT.Lane.F.n r.hi.toNat : ℝ)/2^149 := by
    unfold real; rw [val_signed, ite_eq_right (by omega), Nat.mod_eq_of_lt pos, Int.cast_natCast]
  rw [v] at a1 a2
  have e1 : 50*2^23 ≤ r.hi.toNat := by
    by_contra c
    have le : value AsIf.EFT.Lane.F.n r.hi.toNat ≤ value AsIf.EFT.Lane.F.n (50*2^23) := value_le.mpr (by omega)
    rw [show value AsIf.EFT.Lane.F.n (50*2^23) = 2^72 by decide +kernel] at le
    have le : (value AsIf.EFT.Lane.F.n r.hi.toNat : ℝ) ≤ 2^72 := by exact_mod_cast le
    have le : (value AsIf.EFT.Lane.F.n r.hi.toNat : ℝ)/2^149 ≤ 2^72/2^149 := by gcongr
    norm_num at *; linarith
  have e2 : r.hi.toNat < 254*2^23 := by
    by_contra c
    have le : value AsIf.EFT.Lane.F.n (254*2^23) ≤ value AsIf.EFT.Lane.F.n r.hi.toNat := value_le.mpr (by omega)
    rw [show value AsIf.EFT.Lane.F.n (254*2^23) = 2^276 by decide +kernel] at le
    have le : (2:ℝ)^276 ≤ value AsIf.EFT.Lane.F.n r.hi.toNat := by exact_mod_cast le
    have le : (2:ℝ)^276/2^149 ≤ (value AsIf.EFT.Lane.F.n r.hi.toNat : ℝ)/2^149 := by gcongr
    norm_num at *; linarith
  have s := scale_spec (p := k.toInt.toNat) (q := (-k.toInt).toNat) o.hi o.lo n (by omega) (by omega) (by omega) k1 k2
  rw [show r.hi.toNat/2^31 = 0 by omega, Nat.zero_mul, Nat.zero_add, p.sum] at s
  have n := nearest_round (Nat.pow_pos (by norm_num)) _ s
  have c : ((z.natAbs : ℕ) : ℝ) = z := by rw [Nat.cast_natAbs, abs_of_pos z0]
  have t : (2:ℝ)^k.toInt = 2^k.toInt.toNat/2^(-k.toInt).toNat := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (by norm_num)]; congr 1; omega
  have g : dv r*(2:ℝ)^k.toInt = ((z.natAbs*2^k.toInt.toNat : ℕ) : ℝ)/((2^(-k.toInt).toNat : ℕ) : ℝ)/2^149 := by
    rw [e, t]; push_cast; rw [c]; ring
  rw [g]
  exact n

set_option maxHeartbeats 1000000 in
/-- **The arithmetic below 8.** `v` is near `Y`, and the code rounds a value `V` near `e^(-x)*Y`. -/
theorem near_core {v : DF} {a : BitVec 32} {A δ Y : ℝ} {e : ℕ} (fa : finite a) (xe : |real a| ≤ 2^e) (e7 : e ≤ 7)
    (hv : Fit A v) (A0 : 1/2^40 ≤ A) (A1 : A ≤ 2^10) (big : A ≤ 500*real v.hi) (Y0 : 0 < Y) (near : |dv v - Y| ≤ δ/2^48) :
    ∃ V, Nearest V (nearOut v a) ∧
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
  unfold nearOut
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
  have t3 : 0.96 ≤ dv t := by norm_num at *; linarith
  have vp : 0 < dv v := lt_of_lt_of_le (by positivity) vl
  have p1 : A/501*0.96 ≤ dv v*dv t := mul_le_mul vl t3 (by norm_num) vp.le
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

/-! ### From 8 on -/

/-- **The arithmetic from 8 on.** `T = √(2πx)*y` for the wanted `y`. -/
theorem wide_core {P : DF} {a : BitVec 32} {T : ℝ} (lo : 0x3f800000 ≤ a.toNat) (hi : a.toNat < 0x7f800000)
    (hP : Fit 1.021 P) (T0 : 0.93 ≤ T) (T1 : T ≤ 1.022) (near : |dv P - T| ≤ 4.5/2^48*T) :
    ∃ V, Nearest V (wideOut P a) ∧ |V - T/√(2*π*real a)| ≤ 28/2^48*(T/√(2*π*real a)) := by
  obtain ⟨k, k63, hk, fm, ek, m1, m4⟩ := split_real lo hi
  have root := far_root ek m1
  obtain ⟨K0, K1, ob, eb⟩ := base_near fm m1 m4
  unfold wideOut farBase
  generalize 1/√(real (mant a))*√(2/π) = K at *
  generalize asif_df_mul (asif_bessel_inv_sqrt_norm (mant a)) rootTwoPi = b at *
  obtain ⟨B, -, -, -, -, -, s3, z, pz⟩ := base_mul hP T0 near ob K0 K1 eb
  generalize asif_df_mul P b = q at *
  have Kp : 0 < K := by linarith
  have Tp : 0 < T := by linarith
  have p1 : 0.36 ≤ T*K := by
    calc (0.36:ℝ) ≤ 0.93*0.39 := by norm_num
      _ ≤ _ := by gcongr
  have p2 : T*K ≤ 0.82 := by
    calc T*K ≤ 1.022*0.8 := by gcongr
      _ ≤ _ := by norm_num
  have s4 := abs_le.mp (s3.trans (show 27.9/2^48*(T*K) ≤ 0.01 by
    calc 27.9/2^48*(T*K) ≤ 27.9/2^48*0.82 := by gcongr
      _ ≤ _ := by norm_num))
  have wi : ((-halfExpo a) - 1#32).toInt = -(k:ℤ) - 1 := by
    have h1 : (BitVec.ofNat 32 k).toInt = k := by rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]; split <;> omega
    rw [hk, BitVec.toInt_sub, BitVec.toInt_neg, h1, show (1#32).toInt = 1 from rfl]
    simp only [Int.bmod]; omega
  have N := pair_nearest (k := (-halfExpo a) - 1#32) pz (by linarith [s4.1, show (1:ℝ)/2^60 ≤ 0.1 by norm_num])
    (by linarith [s4.2, show (1:ℝ) ≤ 2^40 by norm_num]) (by rw [wi]; omega) (by rw [wi]; omega)
  refine ⟨_, N, ?_⟩
  rw [wi]
  have goal : T/√(2*π*real a) = T*K*(2:ℝ)^(-(k:ℤ) - 1) := by
    rw [div_eq_mul_one_div, root, show -(k:ℤ) - 1 = -(k:ℤ) + -1 by ring, zpow_add₀ (by norm_num), zpow_neg, zpow_neg, zpow_natCast]
    field_simp
  rw [goal, ← sub_mul, abs_mul, abs_of_pos (show (0:ℝ) < 2^(-(k:ℤ) - 1) by positivity), ← mul_assoc]
  gcongr
  exact s3.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

end AsIfReal.BesselI
