import AsIfReal.LambertWOps
import AsIfReal.LambertWFun
import AsIf.MathCore.LambertWStep

/-!
One pass of the loop of `lambert_w0f`: the computed pair against the exact step of Halley's iteration.
-/

namespace AsIfReal.LambertW
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIfReal.Softsign Real

set_option maxRecDepth 10000
set_option exponentiation.threshold 600
set_option maxHeartbeats 4000000

theorem two_word : finite 0x40000000#32 ∧ real 0x40000000#32 = 2 := by
  have : val 0x40000000#32 = 2*2^149 := by decide +kernel
  exact ⟨by unfold finite; decide, by unfold real; rw [this]; norm_num⟩

theorem half_word : finite (fneg 0x3f000000#32) ∧ real (fneg 0x3f000000#32) = -(1/2) := by
  have : val (fneg 0x3f000000#32) = -2^148 := by decide +kernel
  exact ⟨by unfold finite; decide, by unfold real; rw [this]; norm_num⟩

/-- `w + 1` and `w + 2`. -/
theorem shifted {w : DF} {q : W} {c u : ℝ} (ow : Ok w) (fq : finite q) (eq : real q = c) (c1 : 1 ≤ c)
    (c2 : c ≤ 2) (hu : u = dv w + c) (u0 : 1/2^12 ≤ u) (top : |dv w| ≤ 2^8) :
    Ok (asif_df_add_f w q) ∧ |dv (asif_df_add_f w q) - u| ≤ 1/2^33*u := by
  obtain ⟨w1, w2, w3⟩ := top_of ow
  have ws := ow.small
  have h0 := abs_nonneg (real w.hi)
  have big : |dv w| ≤ 2^13*u := by
    rcases le_total 0 (dv w) with p | n
    · rw [abs_of_nonneg p]; crunch
    · rw [abs_of_nonpos n]; crunch
  have near : |real w.hi + real q - u| ≤ 1/2^10*u := by
    rw [eq, hu, show real w.hi + c - (dv w + c) = real w.hi - dv w by ring, ← hu]
    crunch
  have nb := abs_le.mp near
  have s : |real w.hi + real q| ≤ (1 + 1/2^10)*u ∧ (1 - 1/2^10)*u ≤ |real w.hi + real q| := by
    constructor
    · rw [abs_le]; constructor <;> crunch
    · exact le_trans (by crunch) (le_abs_self _)
  obtain ⟨o, t, t1, t2, t3, e⟩ := addf_real ow.hi ow.lo (by crunch) fq (by
    rw [eq, abs_of_nonneg (by linarith : 0 ≤ c)]; crunch) (by crunch)
  refine ⟨o, ?_⟩
  rw [eq, ← hu] at e
  crunch

/-- **The denominator**, for a residual `φ` with `(w+2)|φ| ≤ 0.75 (1+w)^2`. -/
theorem denominator {w eu f : DF} {G u : ℝ} (ow : Ok w) (oe : Ok eu) (of : Ok f) (G1 : 0.98 ≤ G)
    (G2 : G ≤ 2.02) (ge : |dv eu - G| ≤ 1/2^34*G) (hu : u = 1 + dv w) (u0 : 1/2^12 ≤ u)
    (top : |dv w| ≤ 200) (small : (u+1)*|dv f| ≤ 0.75*u^2) :
    let den := asif_df_add (asif_df_mul eu (asif_df_add_f w 0x3f800000#32))
      (asif_df_mul_f (asif_df_div (asif_df_mul (asif_df_add_f w 0x40000000#32) f)
        (asif_df_add_f w 0x3f800000#32)) (fneg 0x3f000000#32))
    Base den ∧ 0.6*u ≤ G*u - (u+1)*dv f/(2*u) ∧
      |dv den - (G*u - (u+1)*dv f/(2*u))| ≤ 1/2^29*(G*u - (u+1)*dv f/(2*u)) := by
  dsimp only
  have up : 0 < u := lt_of_lt_of_le (by positivity) u0
  have ut : u ≤ 201 := by have := (abs_le.mp top).2; linarith
  have top : |dv w| ≤ 2^8 := top.trans (by norm_num)
  obtain ⟨o1, d1⟩ := shifted ow Hypot1.real_one.1 Hypot1.real_one.2 le_rfl (by norm_num) (by rw [hu]; ring) u0 top
  obtain ⟨o2, d2⟩ := shifted (u := u+1) ow two_word.1 two_word.2 (by norm_num) le_rfl (by rw [hu]; ring)
    (by linarith) top
  generalize asif_df_add_f w 0x3f800000#32 = p at *
  generalize asif_df_add_f w 0x40000000#32 = q at *
  -- Sizes of the high words.
  obtain ⟨p1, p2, p3⟩ := top_of o1
  obtain ⟨q1, q2, q3⟩ := top_of o2
  obtain ⟨f1, f2, f3⟩ := top_of of
  obtain ⟨e1, e2, e3⟩ := top_of oe
  have db := abs_le.mp d1
  have pv : |dv p| = dv p := abs_of_pos (by crunch)
  rw [pv] at p1 p2 p3
  have ph := abs_le.mp p2
  have hp1 : (1 - 1/2^20)*u ≤ real p.hi := by crunch
  have hp2 : real p.hi ≤ (1 + 1/2^20)*u := by crunch
  have hp3 : |real p.hi| ≤ (1 + 1/2^20)*u := by rw [abs_of_pos (by crunch)]; exact hp2
  have dq := abs_near d2
  rw [abs_of_pos (by linarith : 0 < u+1)] at dq
  have hq : |real q.hi| ≤ (1 + 1/2^20)*(u+1) := by crunch
  have ge' := abs_le.mp ge
  have he : |real eu.hi| ≤ 2.03 := by
    have : |dv eu| ≤ 2.021 := by rw [abs_le]; constructor <;> crunch
    crunch
  have base : Base p := ⟨o1.hi, o1.lo, by crunch, by crunch, by
    have := o1.small
    rw [abs_of_pos (by crunch : 0 < real p.hi)] at this
    crunch⟩
  have a0 := abs_nonneg (dv f)
  -- The product with the residual.
  have uu : 1/2^24 ≤ u^2 := by
    calc (1:ℝ)/2^24 = (1/2^12)^2 := by norm_num
      _ ≤ u^2 := by gcongr
  have uh : u^2 ≤ 2^16 := by
    calc u^2 ≤ 201^2 := by gcongr
      _ ≤ _ := by norm_num
  obtain ⟨P, hP⟩ : ∃ P, P = (1 + 1/2^20)*(u+1)*((1 + 1/2^20)*|dv f| + 1/2^70) := ⟨_, rfl⟩
  have P0 : 1/2^70 ≤ P := by
    rw [hP]
    calc (1:ℝ)/2^70 = 1*1*(0 + 1/2^70) := by ring
      _ ≤ _ := by gcongr <;> linarith
  have PU : P ≤ 0.76*u^2 := by
    have e : P = (1 + 1/2^20)*(1 + 1/2^20)*((u+1)*|dv f|) + (1 + 1/2^20)*(1/2^70)*(u+1) := by rw [hP]; ring
    have : (u+1)*(1/2^70) ≤ 1/2^36*u^2 := by crunch
    rw [e]; crunch
  obtain ⟨F1, m1⟩ := (fair_of_ok o2 hq).mul (fair_of_ok (M := (1 + 1/2^20)*|dv f| + 1/2^70) of
    (by crunch)) hP.symm.le (by crunch) (by crunch)
  generalize asif_df_mul q f = m at *
  have m2 : |dv m - (u+1)*dv f| ≤ 1/2^32*u^2 := by
    have t := abs_add_le (dv m - dv q*dv f) ((dv q - (u+1))*dv f)
    rw [show dv m - dv q*dv f + (dv q - (u+1))*dv f = dv m - (u+1)*dv f by ring, abs_mul] at t
    have : |dv q - (u+1)| * |dv f| ≤ 1/2^33*((u+1)*|dv f|) := by
      calc _ ≤ 1/2^33*(u+1)*|dv f| := by gcongr
        _ = _ := by ring
    crunch
  -- The quotient by `w + 1`.
  obtain ⟨N, hN⟩ : ∃ N, N = (1 + 1/2^15)*P := ⟨_, rfl⟩
  rw [← hN] at F1
  have NU : N ≤ 0.77*u^2 := by rw [hN]; crunch
  have N0 : 1/2^70 ≤ N := by rw [hN]; crunch
  obtain ⟨g1, g2, g3, g4⟩ := base.div F1 (by crunch) (by crunch)
  generalize asif_df_div m p = g at *
  obtain ⟨Y, hY⟩ : ∃ Y, Y = N/real p.hi := ⟨_, rfl⟩
  rw [← hY] at g4
  have pp : 0 < real p.hi := by crunch
  have Y1 : Y ≤ 0.78*u := by
    rw [hY, div_le_iff₀ pp]
    calc N ≤ 0.77*u^2 := NU
      _ ≤ 0.78*u*((1 - 1/2^20)*u) := by
        rw [show 0.78*u*((1 - 1/2^20)*u) = 0.78*(1 - 1/2^20)*u^2 by ring]
        gcongr; norm_num
      _ ≤ _ := by gcongr
  have Y0 : 1/2^90 ≤ Y := by
    rw [hY, le_div_iff₀ pp]
    calc 1/2^90*real p.hi ≤ 1/2^90*2^10 := by gcongr; crunch
      _ ≤ 1/2^70 := by norm_num
      _ ≤ _ := N0
  have gs := g4.size
  have g5 : |u*dv g - (u+1)*dv f| ≤ 1/2^30*u^2 := by
    have t1 := abs_add_le (dv p*dv g - dv m) (dv m - (u+1)*dv f)
    rw [sub_add_sub_cancel] at t1
    have t2 := abs_sub (dv p*dv g - (u+1)*dv f) ((dv p - u)*dv g)
    rw [show dv p*dv g - (u+1)*dv f - (dv p - u)*dv g = u*dv g - (u+1)*dv f by ring, abs_mul] at t2
    have : |dv p - u| * |dv g| ≤ 1/2^31*u^2 := by
      calc _ ≤ 1/2^33*u*((1 + 1/2^18)*(4*(0.78*u))) := by
            gcongr; exact gs.trans (by gcongr)
        _ = 1/2^33*((1 + 1/2^18)*(4*0.78))*u^2 := by ring
        _ ≤ _ := by gcongr; norm_num
    crunch
  -- Times `-1/2`.
  obtain ⟨F2, h1⟩ := g4.mulw (P := 2*Y) half_word.1 (by
    rw [half_word.2, abs_neg, abs_of_pos (by norm_num)]; linarith) (by crunch) (by crunch)
  rw [half_word.2] at h1
  generalize asif_df_mul_f g (fneg 0x3f000000#32) = h at *
  -- The product of the exponential.
  obtain ⟨F3, k1⟩ := (fair_of_ok oe he).mul (fair_of_ok o1 hp3) (P := 2.04*u) (by crunch) (by crunch)
    (by crunch)
  generalize asif_df_mul eu p = k at *
  have k2 : |dv k - G*u| ≤ 1.02/2^31*u := by
    have t1 := abs_add_le (dv k - dv eu*dv p) (dv eu*(dv p - u))
    have t2 := abs_add_le (dv k - dv eu*dv p + dv eu*(dv p - u)) ((dv eu - G)*u)
    rw [show dv k - dv eu*dv p + dv eu*(dv p - u) + (dv eu - G)*u = dv k - G*u by ring, abs_mul,
      abs_of_pos up] at t2
    rw [abs_mul] at t1
    have s1 : |dv eu| * |dv p - u| ≤ 2.03*(1/2^33*u) := by
      gcongr; rw [abs_le]; constructor <;> crunch
    have s2 : |dv eu - G| * u ≤ 1/2^34*2.02*u := by
      gcongr; exact ge.trans (by gcongr)
    crunch
  obtain ⟨n1, n2, n3, n4⟩ := (F3.mono (P := 2.05*u) (by crunch)).add (F2.mono (by crunch)) (by crunch)
  generalize asif_df_add k h = den at *
  -- The exact denominator.
  obtain ⟨R, hR⟩ : ∃ R, R = (u+1)*dv f/(2*u) := ⟨_, rfl⟩
  have uR : 2*u*R = (u+1)*dv f := by rw [hR]; field_simp
  have R1 : |R| ≤ 0.375*u := by
    rw [hR, abs_div, abs_mul, abs_of_pos (by linarith : 0 < u+1), abs_of_pos (by linarith : 0 < 2*u),
      div_le_iff₀ (by linarith)]
    calc _ ≤ 0.75*u^2 := small
      _ = _ := by ring
  have gR : |dv g/2 - R| ≤ 1/2^31*u := by
    have : u*dv g - (u+1)*dv f = 2*u*(dv g/2 - R) := by rw [← uR]; ring
    rw [this, abs_mul, abs_of_pos (by linarith : 0 < 2*u)] at g5
    have : 2*u*|dv g/2 - R| ≤ 2*u*(1/2^31*u) := by
      calc _ ≤ 1/2^30*u^2 := g5
        _ = _ := by ring
    exact le_of_mul_le_mul_left this (by linarith)
  rw [← hR]
  have Rb := abs_le.mp R1
  have low : 0.6*u ≤ G*u - R := by
    have : 0.98*u ≤ G*u := by gcongr
    linarith
  have GU : G*u ≤ 2.02*u := by gcongr
  have total : |dv den - (G*u - R)| ≤ 1/2^29*(0.6*u) := by
    have t1 := abs_add_le (dv den - (dv k + dv h)) (dv k - G*u)
    have t2 := abs_add_le (dv den - (dv k + dv h) + (dv k - G*u)) (dv h - dv g*(-(1/2)))
    have t3 := abs_sub (dv den - (dv k + dv h) + (dv k - G*u) + (dv h - dv g*(-(1/2)))) (dv g/2 - R)
    rw [show dv den - (dv k + dv h) + (dv k - G*u) + (dv h - dv g*(-(1/2))) - (dv g/2 - R) =
      dv den - (G*u - R) by ring] at t3
    crunch
  -- The high word of the computed one.
  have tb := abs_le.mp total
  have sumb : |dv k + dv h| ≤ 2.5*u := by
    have t1 := abs_sub (dv den) (dv den - (dv k + dv h))
    rw [sub_sub_cancel] at t1
    have : |dv den| ≤ 2.45*u := by rw [abs_le]; constructor <;> crunch
    crunch
  have lo := abs_le.mp (n4.trans (show _ ≤ 1/2^19*u by crunch))
  have dd : dv den = real den.hi + real den.lo := rfl
  have h1 : 0.59*u ≤ real den.hi := by crunch
  have h2 : real den.hi ≤ 2.5*u := by crunch
  refine ⟨⟨n1, n2, by crunch, by crunch, by rw [abs_le]; constructor <;> crunch⟩, low, ?_⟩
  exact total.trans (by gcongr)

/-- **The correction** `f/den`. -/
theorem correction {f den : DF} {φ D E : ℝ} (of : Ok f) (hφ : dv f = φ) (hd : Base den) (D1 : 1/2^13 ≤ D)
    (near : |dv den - D| ≤ 1/2^29*D) (small : |φ| ≤ 2^20) (hE : E = φ/D) :
    finite (asif_df_div f den).hi ∧ finite (asif_df_div f den).lo ∧
      |real (asif_df_div f den).hi| ≤ 4.1*|E| + 1/2^50 ∧
      |real (asif_df_div f den).lo| ≤ 1/2^18*(4.1*|E| + 1/2^50) ∧
      |dv (asif_df_div f den) - E| ≤ 1/2^28*|E| + 1/2^90 := by
  have D0 : 0 < D := lt_of_lt_of_le (by positivity) D1
  obtain ⟨f1, f2, f3⟩ := top_of of
  rw [hφ] at f1 f2 f3
  have a0 := abs_nonneg φ
  obtain ⟨M, hM⟩ : ∃ M, M = (1 + 1/2^23)*|φ| + 1/2^78 := ⟨_, rfl⟩
  obtain ⟨g1, g2, g3, g4⟩ := hd.div (fair_of_ok (M := M) of (by rw [hM]; crunch)) (by rw [hM]; crunch)
    (by rw [hM]; crunch)
  rw [hφ] at g3
  generalize asif_df_div f den = t at *
  have nb := abs_le.mp near
  have hh := abs_le.mp hd.low
  have least := hd.least
  have dh : 0.99*D ≤ real den.hi := by
    have dd : dv den = real den.hi + real den.lo := rfl
    crunch
  have ED : |φ| = |E| * D := by
    rw [hE, abs_div, abs_of_pos D0]; field_simp
  have E0 := abs_nonneg E
  have size : 4*(M/real den.hi) ≤ 4.1*|E| + 1/2^50 := by
    rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
    have : 4*M ≤ (4.1*|E| + 1/2^50)*(0.99*D) := by
      have k : (4.1*|E| + 1/2^50)*(0.99*D) = 4.059*(|E| * D) + 0.99/2^50*D := by ring
      rw [k, hM, ← ED]; crunch
    exact this.trans (by gcongr)
  refine ⟨g1, g2, g4.top.trans size, g4.low.trans (by gcongr), ?_⟩
  -- Multiply by `D`.
  have key : D*(dv t - E) = (dv den*dv t - φ) - (dv den - D)*dv t := by
    have : φ = E*D := by rw [hE]; field_simp
    rw [this]; ring
  have t1 := abs_sub (dv den*dv t - φ) ((dv den - D)*dv t)
  rw [← key, abs_mul, abs_mul, abs_of_pos D0] at t1
  have t2 : |dv den - D| * |dv t| ≤ 1/2^29*(D*|dv t|) := by
    calc _ ≤ 1/2^29*D*|dv t| := by gcongr
      _ = _ := by ring
  have t3 : D*|dv t| ≤ D*|dv t - E| + |φ| := by
    have := abs_near (x := dv t) (y := E) le_rfl
    calc D*|dv t| ≤ D*(|E| + |dv t - E|) := by gcongr
      _ = _ := by rw [ED]; ring
  have t4 : D*|dv t - E| ≤ 1/2^28*|φ| + 1/2^109 := by
    have := mul_nonneg D0.le (abs_nonneg (dv t - E))
    rw [hM] at g3
    crunch
  have t5 : D*|dv t - E| ≤ D*(1/2^28*|E| + 1/2^90) := by
    refine t4.trans ?_
    rw [ED]
    have : D*(1/2^28*|E| + 1/2^90) = 1/2^28*(|E| * D) + 1/2^90*D := by ring
    rw [this]
    crunch
  exact le_of_mul_le_mul_left t5 D0

end AsIfReal.LambertW
