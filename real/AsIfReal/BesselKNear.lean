import AsIfReal.BesselKStar
import AsIfReal.BesselIScaledNear

/-!
The arithmetic of the C code for `K_n x` and `e^x*K_n x` from 2 on: the polynomial in `1/x`, then the products with `√(π/2)`,
`1/√x` and, for `K_n`, `e^(-x)`.
-/

namespace AsIfReal.BesselK
open Real AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIf.Erf AsIf.BesselK Softsign AsIfReal.Erf
open AsIf.BesselI (mant halfExpo shiftOf slope least argMax prodErr reachOk evalT)
open AsIfReal.BesselI (real_of_val ok_word addf_fit fit_mono fit_dv evalT_near slope_near least_le rat_le split_real inv_sqrt_real rel_mul
  rel_add mul_rel mul_pair fit_ok pair_nearest ok_of_exp code_real expo_spec)

set_option maxRecDepth 10000
set_option exponentiation.threshold 20000

/-! ### The argument and the polynomial -/

theorem starW_real (r : ℕ) : finite (starW r) ∧ real (starW r) = starC r := by
  unfold starW starC
  cases Nat.beq r 2
  · refine ⟨by unfold finite; decide +kernel, ?_⟩
    have := real_of_val (w := 0x41800000#32) (z := 16) (by decide +kernel); simp only [Bool.cond_false]; rw [this]; norm_num
  · refine ⟨by unfold finite; decide +kernel, ?_⟩
    have := real_of_val (w := 0x41000000#32) (z := 8) (by decide +kernel); simp only [Bool.cond_true]; rw [this]; norm_num

theorem starC_or (r : ℕ) : (8:ℝ) ≤ starC r ∧ (starC r : ℝ) ≤ 16 := by unfold starC; cases Nat.beq r 2 <;> norm_num

theorem far_arg {a : BitVec 32} (fa : finite a) {r : ℕ} (h : InRange r (real a)) (xh : real a ≤ 2^26) :
    Fit (1+1/2^17) (farArg r a) ∧ |dv (farArg r a) - (starC r/real a - starS r)| ≤ 27/2^48 := by
  obtain ⟨x2, cov⟩ := h.arg
  obtain ⟨fo, one⟩ := Hypot1.real_one
  obtain ⟨oa, da⟩ := ok_word fa
  obtain ⟨o1, d1⟩ := ok_word fo
  obtain ⟨oD, eD⟩ := df_div_real (z := 0x00000000#32) fo o1.lo (by decide +kernel) oa (by change _ ≤ real a; linarith)
    (xh.trans (by norm_num)) (by rw [one]; norm_num) (by rw [one]; norm_num)
  rw [da, one, abs_one, mul_one] at eD
  obtain ⟨fc, rc⟩ := starW_real r
  obtain ⟨c8, c16⟩ := starC_or r
  unfold farArg
  generalize asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) (DF.mk a 0x00000000#32) = D at *
  -- The ranges of the quotient.
  have shift : (real (shiftOf (starS r)) = -(starS r : ℝ) ∧ finite (shiftOf (starS r))) ∧
      ((starS r = 3 ∧ (starC r : ℝ)/real a ≤ 4) ∨ (starS r = 1 ∧ (starC r : ℝ)/real a ≤ 2)) := by
    have x0 : 0 < real a := by linarith
    have r3 : real (shiftOf 3) = -((3:ℕ):ℝ) := by
      have := real_of_val (w := shiftOf 3) (z := -3) (by decide +kernel); rw [this]; norm_num
    have r1 : real (shiftOf 1) = -((1:ℕ):ℝ) := by
      have := real_of_val (w := shiftOf 1) (z := -1) (by decide +kernel); rw [this]; norm_num
    have up := (abs_le.mp cov).2
    rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact ⟨⟨r1, by unfold finite; decide +kernel⟩, .inr ⟨rfl, by simp only [starC, starS] at up ⊢; norm_num at up ⊢; linarith⟩⟩
    · exact ⟨⟨r3, by unfold finite; decide +kernel⟩, .inl ⟨rfl, by simp only [starC, starS] at up ⊢; norm_num at up ⊢; linarith⟩⟩
    · exact ⟨⟨r3, by unfold finite; decide +kernel⟩, .inl ⟨rfl, by simp only [starC, starS] at up ⊢; norm_num at up ⊢; linarith⟩⟩
  obtain ⟨⟨rs, fs⟩, vh⟩ := shift
  generalize real a = x at *
  generalize shiftOf (starS r) = q at *
  generalize starW r = w at *
  generalize (starC r : ℝ) = c at *
  generalize starS r = s at *
  have x0 : 0 < x := by linarith
  obtain ⟨i, hi⟩ : ∃ i, i = 1/x := ⟨_, rfl⟩
  have i0 : 0 < i := by rw [hi]; positivity
  have ix : i*x = 1 := by rw [hi]; field_simp
  obtain ⟨v, hv⟩ : ∃ v, v = c/x := ⟨_, rfl⟩
  have vi : v = i*c := by rw [hv, hi]; ring
  have eD : |dv D - i| ≤ 3.02/2^48*i := by
    have : dv D - i = (x*dv D - 1)*i := by linear_combination (-dv D)*ix
    rw [this, abs_mul, abs_of_pos i0]
    gcongr; exact eD.trans (by norm_num)
  have il : 1/2^26 ≤ i := by rw [hi]; exact one_div_le_one_div_of_le x0 xh
  have ih : i ≤ 1/2 := by rw [hi]; exact one_div_le_one_div_of_le (by norm_num) x2
  have eD' := abs_le.mp eD
  have Dp : 0 < dv D := by norm_num at *; linarith
  obtain ⟨k1, k2, -⟩ := Rsqrt1p.ok_parts oD
  have Hp := Rsqrt1p.hi_pos oD Dp
  rw [abs_of_pos Dp, abs_of_pos Hp] at k1 k2
  have H1 : real D.hi ≤ 1.0001*i := by norm_num at *; linarith
  have H0 : 0.999*i ≤ real D.hi := by norm_num at *; linarith
  have c0 : 0 < c := by linarith
  have m : |real D.hi*real w| = real D.hi*c := by rw [rc, abs_of_pos (by positivity)]
  have M1 : real D.hi*c ≤ 1.0001*v := by rw [vi, ← mul_assoc]; gcongr
  have M0 : 0.999*v ≤ real D.hi*c := by rw [vi, ← mul_assoc]; gcongr
  have vl : 1/2^23 ≤ v := by
    rw [vi]
    calc (1:ℝ)/2^23 = 1/2^26*8 := by norm_num
      _ ≤ i*c := by gcongr
  have v8 : v ≤ 8 := by
    rw [vi]
    calc i*c ≤ 1/2*16 := by gcongr
      _ = _ := by norm_num
  have v0 : 0 < v := lt_of_lt_of_le (by positivity) vl
  obtain ⟨⟨z, pz⟩, -, eM⟩ := mulf_real oD fc (by rw [m]; norm_num at *; linarith) (by rw [m]; norm_num at *; linarith)
  have oM := (ok_of_pair pz).1
  rw [m, rc] at eM
  generalize asif_df_mul_f D w = M at *
  have eM : |dv M - v| ≤ 5.03/2^48*v := by
    have t := abs_add_le (dv M - dv D*c) ((dv D - i)*c)
    rw [show dv M - dv D*c + (dv D - i)*c = dv M - v by rw [vi]; ring, abs_mul (dv D - i), abs_of_pos c0] at t
    have t2 : |dv D - i| * c ≤ 3.02/2^48*v := by rw [vi, ← mul_assoc]; gcongr
    norm_num [-abs_nonneg] at *; linarith
  have nM := abs_near eM
  rw [abs_of_pos v0] at nM
  obtain ⟨j1, -, -⟩ := Rsqrt1p.ok_parts oM
  rw [← hv] at cov vh ⊢
  have go {A E : ℝ} (hA : v ≤ A) (A1 : 1 ≤ A) (A7 : A ≤ 7) (e1 : 1.0001 + 1.0001*A ≤ E) (e2 : 2*(s:ℝ) ≤ E) :
      Fit (1+1/2^17) (asif_df_add_f M q) ∧ |dv (asif_df_add_f M q) - (v - s)| ≤ (1+1/2^7)/2^48*E + 5.03/2^48*A := by
    obtain ⟨F, e⟩ := addf_fit (r := M) (q := q) (A := 1.0001*A) (C := 1+1/2^20) (E := E) oM
      (by norm_num [-abs_nonneg] at *; linarith) fs (by
        have t := abs_add_le (dv M - v) (v - s)
        rw [rs, show dv M + -(s:ℝ) = dv M - v + (v-s) by ring]
        norm_num [-abs_nonneg] at *; linarith) (by norm_num) (by norm_num) (by norm_num; linarith) (by norm_num at *; linarith)
      (by rw [rs, abs_neg, Nat.abs_cast]; exact e2)
    refine ⟨fit_mono F (by norm_num), ?_⟩
    have t := abs_add_le (dv (asif_df_add_f M q) - (dv M + real q)) (dv M - v)
    rw [show dv (asif_df_add_f M q) - (dv M + real q) + (dv M - v) = dv (asif_df_add_f M q) - (v - s) by rw [rs]; ring] at t
    norm_num [-abs_nonneg] at *; linarith
  rcases vh with ⟨rfl, v4⟩ | ⟨rfl, v2⟩
  · have r := go (A := 4) (E := 6) v4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact ⟨r.1, r.2.trans (by norm_num)⟩
  · have r := go (A := 2) (E := 3.01) v2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact ⟨r.1, r.2.trans (by norm_num)⟩

/-- What the products need to know about the polynomial: `P` has the size `A` and is near `T`. -/
structure Good (P : DF) (A T : ℝ) : Prop where
  fit : Fit A P
  least : 0.93 ≤ T
  most : T ≤ 1.2
  size : A ≤ 1.08*T
  low : 0.93 ≤ A
  near : |dv P - T| ≤ 5.1/2^48*T

/-- The polynomial in `1/x` of the C code. -/
theorem far_poly {n r : ℕ} (hn : n < 2) {a : BitVec 32} (fa : finite a) (h : InRange r (real a)) (xh : real a ≤ 2^26) :
    ∃ A, Good (farPart n r a) A (G n (real a)) := by
  obtain ⟨Fu, eu⟩ := far_arg fa h xh
  obtain ⟨-, t1⟩ := h.arg
  have r3 : r < 3 := by rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  obtain ⟨h1, hm, h3, hs, h2, h4⟩ := far_tabs n hn r r3
  have ne : farT n r ≠ [] := by interval_cases n <;> interval_cases r <;> decide
  have h5 := far_table hn h
  have Q : (argMax:ℝ) = 1+1/2^10 := by unfold argMax; push_cast; rfl
  have b := fit_dv Fu
  obtain ⟨F, e⟩ := evalT_near h1 ne Fu
  have l := (slope_near (T := farT n r) (x := dv (farArg r a)) (y := starC r/real a - starS r) (by rw [Q]; exact b.trans (by norm_num))
    (by rw [Q]; exact t1.trans (by norm_num))).2
  have w := least_le (T := farT n r) (x := starC r/real a - starS r) (by rw [Q]; exact t1.trans (by norm_num))
  have h2 := rat_le h2
  have h3 := rat_le h3
  have h4 := rat_le h4
  have hs := rat_le hs
  have hm := rat_le hm
  push_cast at h2 h3 h4 hs hm
  have s0 : (0:ℝ) ≤ ((slope (farT n r)).2:ℝ) := by
    have := (slope_near (T := farT n r) (x := 0) (y := 1) (by rw [Q]; norm_num) (by rw [Q]; norm_num)).2
    norm_num at this
    exact (abs_nonneg _).trans this
  have l' : ((slope (farT n r)).2:ℝ) * |dv (farArg r a) - (starC r/real a - starS r)| ≤ ((slope (farT n r)).2:ℝ)*(27/2^48) := by gcongr
  refine ⟨(farMax n r : ℝ), ?_⟩
  have f := fit_dv F
  unfold farPart
  generalize evalT (farT n r) (farArg r a) = P at *
  generalize Erf.poly (farT n r) (dv (farArg r a)) = p1 at *
  generalize Erf.poly (farT n r) (starC r/real a - starS r) = p2 at *
  generalize G n (real a) = T at *
  generalize ((slope (farT n r)).2:ℝ) = S at *
  generalize ((least (farT n r) : ℚ) : ℝ) = L at *
  generalize (farMax n r : ℝ) = A at *
  generalize (farErr n r : ℝ) = E at *
  have c1 := abs_le.mp e
  have c2 := abs_le.mp (l.trans l')
  have c3 := abs_le.mp h5
  have c4 := abs_le.mp f
  refine ⟨F, by norm_num at *; linarith, by norm_num at *; linarith, by norm_num at *; linarith, by norm_num at *; linarith, ?_⟩
  rw [abs_le]; constructor <;> norm_num at * <;> linarith

/-! ### The constant and the square root -/

/-- `√(π/2)` as the C code stores it. -/
theorem half_pi_near : Ok rootHalfPi ∧ |dv rootHalfPi - √(π/2)| ≤ 1/10/2^48*√(π/2) := by
  refine ⟨⟨by unfold finite; decide +kernel, by unfold finite; decide +kernel, by unfold real; exact natAbs_real (by decide +kernel)⟩, ?_⟩
  have P := pi_pos
  have h : |((val rootHalfPi.hi + val rootHalfPi.lo : ℤ) : ℚ)^2*2/piQ/2^298 - 1| ≤ 1/2^52 := by decide +kernel
  have h : |((val rootHalfPi.hi + val rootHalfPi.lo : ℤ) : ℝ)^2*2/piQ/2^298 - 1| ≤ 1/2^52 := by
    have := (Rat.cast_le (K := ℝ)).mpr h; push_cast at this ⊢; exact this
  obtain ⟨c, hc⟩ : ∃ c, c = dv rootHalfPi := ⟨_, rfl⟩
  have e : ((val rootHalfPi.hi + val rootHalfPi.lo : ℤ) : ℝ) = c*2^149 := by rw [hc]; exact ints_near _
  have c0 : 0 ≤ c := by
    have i : 0 ≤ val rootHalfPi.hi + val rootHalfPi.lo := by decide +kernel
    have i1 : (0:ℝ) ≤ ((val rootHalfPi.hi + val rootHalfPi.lo : ℤ) : ℝ) := by exact_mod_cast i
    rw [e] at i1
    exact nonneg_of_mul_nonneg_left i1 (by positivity)
  have p := pi_near
  have q3 : (3:ℝ) ≤ piQ := by have : (3:ℚ) ≤ piQ := by decide +kernel
                              exact_mod_cast this
  rw [e, show (c*2^149)^2*2/(piQ:ℝ)/2^298 = c^2*2/piQ by rw [show (2:ℝ)^298 = (2^149)^2 by rw [← pow_mul]]; field_simp] at h
  rw [← hc]
  refine Rsqrt1p.inverse_close (Z := 2/π) (E := 1/10/2^48) c0 (by positivity) (by rw [sq_sqrt (by positivity)]; field_simp) ?_
  have key : c^2*(2/π) - 1 = (c^2*2/piQ - 1)*(piQ/π) + (piQ - π)/π := by field_simp; ring
  rw [key]
  have r1 : (piQ:ℝ)/π ≤ 1.01 := by
    rw [div_le_iff₀ P]; have := (abs_le.mp p).1; have := pi_gt_three; norm_num at *; linarith
  have t1 : |(c^2*2/piQ - 1)*(piQ/π)| ≤ 1/2^52*1.01 := by
    rw [abs_mul, abs_of_pos (show 0 < (piQ:ℝ)/π by positivity)]; gcongr
  have t2 : |((piQ:ℝ) - π)/π| ≤ 1/2^100 := by
    rw [abs_div, abs_of_pos P, div_le_iff₀ P, abs_sub_comm]
    refine p.trans (le_mul_of_one_le_right (by positivity) (by linarith [pi_gt_three]))
  exact (abs_add_le _ _).trans ((add_le_add t1 t2).trans (by norm_num))

set_option maxHeartbeats 2000000 in
/-- The product of the constant with the root: `C*R` is `√(π/2)/√x` up to a power of two. -/
theorem base_near {P : DF} {A T : ℝ} (g : Good P A T) {a : BitVec 32} (lo : 0x3f800000 ≤ a.toNat) (hi : a.toNat < 0x7f800000) :
    ∃ (k : ℕ) (Z : ℝ) (B : ℝ), k ≤ 63 ∧ halfExpo a = BitVec.ofNat 32 k ∧ T*√(π/2)/√(real a) = Z*(2:ℝ)^(-(k:ℤ)) ∧ 0.58 ≤ Z ∧ Z ≤ 1.51 ∧
      Fit B (farBase P a) ∧ 0.58 ≤ real (farBase P a).hi ∧ B ≤ 1.08002*Z ∧ 0.57 ≤ B ∧ |dv (farBase P a) - Z| ≤ 28.5/2^48*Z ∧
      ∃ z, Pair z (farBase P a) := by
  obtain ⟨k, k63, hk, fm, ek, m1, m4⟩ := split_real lo hi
  have a0 : 0 < real a := by rw [ek]; positivity
  obtain ⟨oi, ei⟩ := inv_sqrt_real fm m1 m4
  obtain ⟨oc, ec⟩ := half_pi_near
  have C1 : √(π/2) ≤ 1.2534 := by rw [sqrt_le_left (by norm_num)]; norm_num; linarith [pi_lt_d4]
  have C0 : 1.2533 ≤ √(π/2) := le_sqrt_of_sq_le (by norm_num; linarith [pi_gt_d6])
  have R0 : 0.5 ≤ 1/√(real (mant a)) := by
    rw [le_div_iff₀ (sqrt_pos.mpr (by linarith))]
    have : √(real (mant a)) ≤ 2 := by rw [sqrt_le_left (by norm_num)]; linarith
    linarith
  have R1 : 1/√(real (mant a)) ≤ 1 := by
    rw [div_le_iff₀ (sqrt_pos.mpr (by linarith)), one_mul]; exact one_le_sqrt.mpr m1
  have root : √(π/2)/√(real a) = 1/√(real (mant a))*√(π/2)*(2:ℝ)^(-(k:ℤ)) := by
    rw [ek, sqrt_mul (by linarith), show (4:ℝ)^k = (2^k)^2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num, sqrt_sq (by positivity),
      zpow_neg, zpow_natCast]
    field_simp
  obtain ⟨gf, g0, g1, gs, gl, gn⟩ := g
  have A0 : A ≤ 1.3 := by linarith
  unfold farBase
  generalize asif_bessel_inv_sqrt_norm (mant a) = i at *
  generalize rootHalfPi = c at *
  obtain ⟨R, hR⟩ : ∃ R, R = 1/√(real (mant a)) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = √(π/2) := ⟨_, rfl⟩
  rw [← hR] at ei R0 R1 root
  rw [← hC] at ec C0 C1 root ⊢
  have RC0 : 0.6266 ≤ R*C := by nlinarith
  have RC1 : R*C ≤ 1.2534 := by nlinarith
  have s1 := rel_mul ei ec (by linarith) (by linarith) (by norm_num)
  have s1' := abs_le.mp s1
  obtain ⟨ob, eb⟩ := mul_rel oi oc (by norm_num at *; linarith) (by norm_num at *; linarith)
  generalize asif_df_mul i c = b at *
  have s2 : |dv b - R*C| ≤ 16.71/2^48*(R*C) := by
    have : |dv b - dv i*dv c| ≤ 6.002/2^48*(R*C) := by
      refine eb.trans ?_
      norm_num at *; linarith
    refine (rel_add s1 this).trans (mul_le_mul_of_nonneg_right (by norm_num) (by linarith))
  have s2' := abs_le.mp s2
  have b0 : 0 < dv b := by norm_num at *; linarith
  obtain ⟨b1, b2, -⟩ := Rsqrt1p.ok_parts ob
  have bh := Rsqrt1p.hi_pos ob b0
  rw [abs_of_pos b0, abs_of_pos bh] at b1 b2
  have fb := fit_ok ob
  rw [abs_of_pos bh] at fb
  have H1 : real b.hi ≤ 1.00001*(R*C) := by norm_num at *; linarith
  have H0 : 0.99999*(R*C) ≤ real b.hi := by norm_num at *; linarith
  have near' := abs_le.mp gn
  have Plo := abs_le.mp gf.small
  have dP : dv P = real P.hi + real P.lo := rfl
  have Phi : 0.9299 ≤ real P.hi := by norm_num at *; linarith
  have B0 : 0.62 ≤ real b.hi := by norm_num at *; linarith
  have B1 : real b.hi ≤ 1.2535 := by norm_num at *; linarith
  have AB0 : 0.93*0.62 ≤ A*real b.hi := by gcongr
  have AB1 : A*real b.hi ≤ 1.3*1.2535 := by gcongr
  obtain ⟨z, pz⟩ := mul_pair gf fb (by norm_num at *; linarith) (by norm_num at *; linarith) (by
    rw [abs_of_pos (by positivity)]
    have : 0.9299*real b.hi ≤ real P.hi*real b.hi := by gcongr
    have : A*real b.hi ≤ 1.3*real b.hi := by gcongr
    linarith)
  obtain ⟨Fq, eq⟩ := mul_fit gf fb (by norm_num at *; linarith) (by norm_num at *; linarith)
  generalize asif_df_mul P b = q at *
  have Z0 : 0.93*0.6266 ≤ T*(R*C) := by gcongr
  have Z1 : T*(R*C) ≤ 1.2*1.2534 := by gcongr
  have AZ : A*real b.hi ≤ 1.08*1.00001*(T*(R*C)) := by
    calc A*real b.hi ≤ 1.08*T*(1.00001*(R*C)) := by gcongr
      _ = _ := by ring
  have s3 : |dv q - T*(R*C)| ≤ 28.5/2^48*(T*(R*C)) := by
    have t1 := rel_mul gn s2 (by linarith) (by linarith) (by norm_num)
    have t2 : |dv q - dv P*dv b| ≤ 6.6/2^48*(T*(R*C)) := by
      refine eq.trans ?_
      norm_num at *; linarith
    exact (rel_add t1 t2).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  have s3' := abs_le.mp s3
  have qs := abs_le.mp Fq.small
  have dq : dv q = real q.hi + real q.lo := rfl
  refine ⟨k, T*(R*C), _, k63, hk, ?_, by norm_num at *; linarith, by norm_num at *; linarith, Fq, by norm_num at *; linarith,
    by norm_num at *; linarith, by norm_num at *; linarith, s3, z, pz⟩
  rw [mul_div_assoc, root]; ring

/-- **The arithmetic for `e^x*K_n x`.** -/
theorem wide_core {P : DF} {A T : ℝ} (g : Good P A T) {a : BitVec 32} (lo : 0x3f800000 ≤ a.toNat) (hi : a.toNat < 0x7f800000) :
    ∃ V, Nearest V (wideOut P a) ∧ |V - T*√(π/2)/√(real a)| ≤ 28.5/2^48*(T*√(π/2)/√(real a)) := by
  obtain ⟨k, Z, B, k63, hk, e, Z0, Z1, -, -, -, -, near, z, pz⟩ := base_near g lo hi
  unfold wideOut
  generalize farBase P a = q at *
  have near' := abs_le.mp near
  have wi : (-halfExpo a).toInt = -(k:ℤ) := by
    have h1 : (BitVec.ofNat 32 k).toInt = k := by rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]; split <;> omega
    rw [hk, BitVec.toInt_neg, h1]
    simp only [Int.bmod]; omega
  have N := pair_nearest (k := -halfExpo a) pz (by norm_num at *; linarith) (by norm_num at *; linarith)
    (by rw [wi]; omega) (by rw [wi]; omega)
  refine ⟨_, N, ?_⟩
  rw [wi, e, ← sub_mul, abs_mul, abs_of_pos (show (0:ℝ) < 2^(-(k:ℤ)) by positivity), ← mul_assoc]
  gcongr

set_option maxHeartbeats 2000000 in
/-- **The arithmetic for `K_n x`.** -/
theorem far_core {P : DF} {A T : ℝ} (g : Good P A T) {a : BitVec 32} {e : ℕ} (lo : 0x3f800000 ≤ a.toNat) (hi : a.toNat < 0x7f800000)
    (xe : real a ≤ 2^e) (e7 : e ≤ 7) : ∃ V, Nearest V (farOut P a) ∧
      |V - T*√(π/2)/√(real a)*exp (-real a)| ≤ (5*2^e+53)/2^48*(T*√(π/2)/√(real a)*exp (-real a)) := by
  obtain ⟨k, Z, B, k63, hk, eZ, Z0, Z1, FB, Bh, BZ, B0, near, -⟩ := base_near g lo hi
  have fa : finite a := by unfold finite; rw [F_sign, F_inf]; omega
  have x0 : 0 < real a := by
    obtain ⟨j, -, -, -, ek, m1, -⟩ := split_real lo hi
    rw [ek]; positivity
  have fb : finite (fneg a) := finite_neg fa
  have rb : real (fneg a) = -real a := real_neg a
  have size : (val (fneg a)).natAbs ≤ 2^(149+e) := by
    have : |real (fneg a)| ≤ 2^e := by rw [rb, abs_neg, abs_of_pos x0]; exact xe
    unfold real at this
    rw [abs_div, abs_int, abs_of_pos (show (0:ℝ) < 2^149 by positivity), div_le_iff₀ (by positivity), ← pow_add, add_comm] at this
    exact_mod_cast this
  have X := exp_core (AsIf.Exp.Valid.word fb e7 size)
  have ra : realPair ⟨fneg a, 0#32⟩ = -real a := by rw [← rb]; exact (ok_word fb).2
  rw [ra] at X
  unfold farOut
  generalize asif_exp_df_scaled (DF.mk (fneg a) 0x00000000#32) = r at *
  obtain ⟨v, w⟩ := r
  dsimp only at X ⊢
  obtain ⟨pv, w1, ev, v0, v1⟩ := X
  change |dv v - _| ≤ _ at ev
  have ov : Ok v := ok_of_exp pv
  obtain ⟨Y, hY⟩ : ∃ Y, Y = exp (-real a)*(2:ℝ)^(-w.toInt) := ⟨_, rfl⟩
  rw [← hY] at ev v0 v1
  have e2 : (2:ℝ)^e ≤ 128 := by
    calc (2:ℝ)^e ≤ 2^7 := by gcongr; norm_num
      _ = _ := by norm_num
  have e1 : (1:ℝ) ≤ 2^e := one_le_pow₀ (by norm_num)
  generalize farBase P a = q at *
  have near' := abs_le.mp near
  have Y0 : 0 < Y := by linarith
  have ev2 : (17+5*2^e)/2^48*Y ≤ (657:ℝ)/2^48*Y := by gcongr; linarith
  have ev' := abs_le.mp (ev.trans ev2)
  have vp : 0 < dv v := by norm_num at *; linarith
  have vh := Rsqrt1p.hi_pos ov vp
  obtain ⟨v2, v3, -⟩ := Rsqrt1p.ok_parts ov
  rw [abs_of_pos vp, abs_of_pos vh] at v2 v3
  have fv := fit_ok ov
  rw [abs_of_pos vh] at fv
  have vh0 : 0.97 ≤ real v.hi := by norm_num at *; linarith
  have vh1 : real v.hi ≤ 1.0001*Y := by norm_num at *; linarith
  have vh2 : real v.hi ≤ 2.03 := by norm_num at *; linarith
  have Bh1 : B ≤ 1.64 := by norm_num at *; linarith
  have BV0 : 0.57*0.97 ≤ B*real v.hi := by gcongr
  have BV1 : B*real v.hi ≤ 1.64*2.03 := by gcongr
  obtain ⟨z, pz⟩ := mul_pair FB fv (by norm_num at *; linarith) (by norm_num at *; linarith) (by
    rw [abs_of_pos (by positivity)]
    have : 0.58*real v.hi ≤ real q.hi*real v.hi := by gcongr
    have : B*real v.hi ≤ 1.64*real v.hi := by gcongr
    linarith)
  obtain ⟨-, eo⟩ := mul_fit FB fv (by norm_num at *; linarith) (by norm_num at *; linarith)
  generalize asif_df_mul q v = o at *
  have Zp : 0 < Z := by linarith
  have BY : B*real v.hi ≤ 1.0802*(Z*Y) := by
    calc B*real v.hi ≤ 1.08002*Z*(1.0001*Y) := by gcongr
      _ = 1.08002*1.0001*(Z*Y) := by ring
      _ ≤ _ := by gcongr; norm_num
  have W0 : 0 < Z*Y := by positivity
  have s4 : |dv o - Z*Y| ≤ (5*2^e+53)/2^48*(Z*Y) := by
    have t1 := rel_mul near ev (by linarith) (by linarith) (by norm_num)
    have t2 : |dv o - dv q*dv v| ≤ 6.6/2^48*(Z*Y) := by
      refine eo.trans ?_
      norm_num at *; linarith
    refine (rel_add t1 t2).trans (mul_le_mul_of_nonneg_right ?_ W0.le)
    have : 28.5/2^48*((17+5*2^e)/2^48) ≤ (0.0001:ℝ)/2^48 := by
      calc 28.5/2^48*((17+5*2^e)/2^48) ≤ 28.5/2^48*((17+5*128:ℝ)/2^48) := by gcongr
        _ ≤ _ := by norm_num
    rw [show ((5*2^e+53)/2^48:ℝ) = 28.5/2^48 + (17+5*2^e)/2^48 + 7.5/2^48 by ring]
    norm_num at *; linarith
  have ZY0 : 0.5 ≤ Z*Y := by nlinarith
  have ZY1 : Z*Y ≤ 4 := by nlinarith
  have small : (5*2^e+53)/2^48*(Z*Y) ≤ 1/2^30 := by
    calc (5*2^e+53)/2^48*(Z*Y) ≤ (5*128+53)/2^48*4 := by gcongr
      _ ≤ _ := by norm_num
  have s4' := abs_le.mp s4
  have wi : (w - halfExpo a).toInt = w.toInt - k := by
    have h1 : (BitVec.ofNat 32 k).toInt = k := by rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]; split <;> omega
    rw [hk, BitVec.toInt_sub, h1]
    simp only [Int.bmod]; omega
  have N := pair_nearest (k := w - halfExpo a) pz (by norm_num at *; linarith) (by norm_num at *; linarith)
    (by rw [wi]; omega) (by rw [wi]; omega)
  refine ⟨_, N, ?_⟩
  have goal : T*√(π/2)/√(real a)*exp (-real a) = Z*Y*(2:ℝ)^(w.toInt - k) := by
    rw [eZ, hY, sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_neg _ w.toInt]
    field_simp
  rw [wi, goal, ← sub_mul, abs_mul, abs_of_pos (show (0:ℝ) < 2^(w.toInt - k) by positivity), ← mul_assoc]
  gcongr

end AsIfReal.BesselK
