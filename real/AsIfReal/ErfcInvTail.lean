import AsIfReal.ErfInvStep
import AsIfReal.ErfcInvWalk
import AsIfReal.LambertWLibrary
import AsIf.MathCore.ErfcInvAll

/-! The tail of the inverse error functions: `erfcInv q` for `0 < q ≤ 1/4`. -/

namespace AsIfReal
open Real Set
namespace ErfInv
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.Mills AsIf.ErfInv
open Softsign (dv Ok abs_near)
open Erf (Fit mills mills_pos mills_low tailAt erfcx_mills erfcx_ge factor_pos factor_ge factor_le kappa_near)
open Sincos (splitOf)

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 20000

theorem erfc_split (x : ℝ) : erfc x = 2/√π*exp (-x^2)*mills 2 x := by
  rw [Erf.erfc_mills, show -(2*x^2)/2 = -x^2 by ring]; ring

theorem mills_ge {x : ℝ} (hx : 0 < x) : x ≤ (2*x^2+1)*mills 2 x := by
  have h := erfcx_ge hx
  rw [erfcx_mills] at h
  have h := le_of_mul_le_mul_left h factor_pos
  rw [div_le_iff₀ (by positivity)] at h
  linarith

/-! ### The value of the tail -/

/-- The error budget for the second branch. -/
theorem far_room {g : ℝ} {E : ℕ} (he : E ≤ 7) (g0 : 0 ≤ g) (g1 : g ≤ 102/10) (h : g^2 ≤ 2^E) :
    1.00713*(52+5*2^E) + 1.0021*(2*g^2+1) + 1.0001*((4*g^2+2*g+1)*g^2*(2*g^2+1))/2^15 ≤ 59.7+9*2^E := by
  have key {Y : ℝ} (hY : g ≤ Y) : (4*g^2+2*g+1)*g^2*(2*g^2+1) ≤ (4*Y^2+2*Y+1)*Y^2*(2*Y^2+1) := by
    have : 0 ≤ Y := g0.trans hY
    gcongr
  have root {Y : ℝ} (Y0 : 0 ≤ Y) (hY : (2:ℝ)^E ≤ Y^2) : g ≤ Y := abs_le_of_sq_le_sq' (h.trans hY) Y0 |>.2
  interval_cases E
  · have k := key (root (Y := 1) (by norm_num) (by norm_num)); linarith
  · have k := key (root (Y := 1.5) (by norm_num) (by norm_num)); linarith
  · have k := key (root (Y := 2) (by norm_num) (by norm_num)); linarith
  · have k := key (root (Y := 2.9) (by norm_num) (by norm_num)); linarith
  · have k := key (root (Y := 4) (by norm_num) (by norm_num)); linarith
  · have k := key (root (Y := 5.7) (by norm_num) (by norm_num)); linarith
  · have k := key (root (Y := 8) (by norm_num) (by norm_num)); linarith
  · have k := key g1
    have : g^2 ≤ (102/10)^2 := by gcongr
    linarith

theorem word_three_halves : finite 0x3fc00000#32 ∧ real 0x3fc00000#32 = 3/2 := by
  refine ⟨by unfold finite; decide +kernel, ?_⟩
  unfold real; rw [show val 0x3fc00000#32 = 3*2^148 by decide +kernel]; push_cast; norm_num

/-- The step in real numbers. -/
theorem tail_step {y G q : ℝ} (hG : erfc G = q) (G0 : 3/4 ≤ G) (G1 : G ≤ 102/10) (near : |G - y| ≤ G/2^20) :
    0.7499 ≤ y ∧ y ≤ 103/10 ∧ corr y G = √π/2*exp (y^2)*(erfc y - q) ∧ corr y G = √π/2*(erfcx y - q*exp (y^2)) ∧
    |corr y G| ≤ (1+1/2^9)* |G - y| ∧ |G - (y + (corr y G + y*corr y G^2))| ≤ 1.0001*((4*G^2+2*G+1)* |G - y|^3) := by
  have n1 := abs_le.mp near
  have x0 : 0.7499 ≤ y := by norm_num at n1 ⊢; linarith
  have x1 : y ≤ 103/10 := by norm_num at n1 ⊢; linarith
  have ce : corr y G = √π/2*exp (y^2)*(erfc y - q) := by unfold corr; rw [← hG]; unfold erfc; ring
  have ce' : corr y G = √π/2*(erfcx y - q*exp (y^2)) := by rw [ce]; unfold erfcx; ring
  obtain ⟨H1, H2⟩ := halley_near (y := y) (z := G) (by linarith) (by
    calc |G - y| *(2*y+1) ≤ (102/10/2^20)*(2*(103/10)+1) := by gcongr; exact near.trans (by gcongr)
      _ ≤ _ := by norm_num)
  have h1 := abs_near H2
  have h : y ≤ 1.000001*G := by norm_num at n1 ⊢; linarith
  have δ0 := abs_nonneg (G - y)
  refine ⟨x0, x1, ce, ce', by linarith, H1.trans ?_⟩
  have h2 : y^2 ≤ (1.000001*G)^2 := by gcongr
  have : 4*y^2+2*y+1 ≤ 1.0001*(4*G^2+2*G+1) := by linarith [sq_nonneg G]
  calc _ ≤ 1.0001*(4*G^2+2*G+1)* |G - y|^3 := by gcongr
    _ = _ := by ring

/-- The error of the first branch. -/
theorem first_sum {y G c v S S' δ : ℝ} (G0 : 0 ≤ G) (G2 : G ≤ 1.5001) (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1.5001/2^20)
    (H : |G - (y + (c + y*c^2))| ≤ 1.0001*((4*G^2+2*G+1)*δ^3)) (V : |v - (y + (c + y*c^2))| ≤ 1.007*(7.3/2^48*S) + 1.002/2^48*y)
    (s0 : 0.886 ≤ S) (s1 : 1.772*y ≤ S) (s2 : S ≤ (1+1/2^14)*S') : |v - G| ≤ 8/2^48*S' := by
  have T := abs_add_le (v - (y + (c + y*c^2))) (-(G - (y + (c + y*c^2))))
  rw [abs_neg, show v - (y + (c + y*c^2)) + -(G - (y + (c + y*c^2))) = v - G by ring] at T
  have d3 : (4*G^2+2*G+1)*δ^3 ≤ (4*1.5001^2+2*1.5001+1)*(1.5001/2^20)^3 := by gcongr
  generalize (4*G^2+2*G+1)*δ^3 = D at *
  generalize |G - (y + (c + y*c^2))| = a at *
  generalize |v - (y + (c + y*c^2))| = b at *
  norm_num at d3 H V s0 s1 s2 ⊢; linarith

/-- The error of the second branch. -/
theorem second_sum {y G c v M M' δ : ℝ} {E : ℕ} (E7 : E ≤ 7) (G2 : 149/100 ≤ G) (G1 : G ≤ 102/10) (hE : G^2*(1+1/2^16) ≤ 2^E)
    (δ0 : 0 ≤ δ) (near : δ ≤ G/2^21) (yG : y ≤ (1+1/2^20)*G) (H : |G - (y + (c + y*c^2))| ≤ 1.0001*((4*G^2+2*G+1)*δ^3))
    (V : |v - (y + (c + y*c^2))| ≤ 1.007*((52+5*2^E)/2^48*M) + 1.002/2^48*y) (M0 : 1/23 ≤ M') (Mg : G ≤ (2*G^2+1)*M') (My : M ≤ M' + δ) :
    |v - G| ≤ (59.7+9*2^E)/2^48*M' := by
  have T := abs_add_le (v - (y + (c + y*c^2))) (-(G - (y + (c + y*c^2))))
  rw [abs_neg, show v - (y + (c + y*c^2)) + -(G - (y + (c + y*c^2))) = v - G by ring] at T
  have My : M ≤ (1+1/2^13)*M' := by
    have : δ ≤ 1/2^13*(1/23) := near.trans (by linarith)
    have : 1/2^13*(1/23) ≤ 1/2^13*M' := by gcongr
    linarith
  have t0 : (0:ℝ) ≤ 2^E := by positivity
  have M1 : 0 < M' := by linarith
  have room := far_room E7 (by linarith) G1 (by have : 0 ≤ G^2 := sq_nonneg _; linarith)
  have d3 : (4*G^2+2*G+1)*δ^3 ≤ (4*G^2+2*G+1)*(G^2*((2*G^2+1)*M'))/2^63 := by
    calc (4*G^2+2*G+1)*δ^3 ≤ (4*G^2+2*G+1)*(G/2^21)^3 := by gcongr
      _ = (4*G^2+2*G+1)*(G^2*G)/2^63 := by ring
      _ ≤ _ := by gcongr
  have rm := mul_le_mul_of_nonneg_right room M1.le
  have a1 : 1.007*((52+5*2^E)/2^48*M) ≤ 1.007*((52+5*2^E)/2^48*((1+1/2^13)*M')) := by gcongr
  have a2 : 1.002/2^48*y ≤ 1.0021/2^48*((2*G^2+1)*M') := by
    calc 1.002/2^48*y ≤ 1.002/2^48*((1+1/2^20)*G) := by gcongr
      _ ≤ 1.0021/2^48*G := by norm_num; linarith
      _ ≤ _ := by gcongr
  refine T.trans ((add_le_add V H).trans ?_)
  have e1 : (1.00713*(52+5*2^E) + 1.0021*(2*G^2+1) + 1.0001*((4*G^2+2*G+1)*G^2*(2*G^2+1))/2^15)*M'/2^48 ≤ (59.7+9*2^E)/2^48*M' := by
    rw [div_mul_eq_mul_div]; gcongr
  have e2 : (1.00713*(52+5*2^E) + 1.0021*(2*G^2+1) + 1.0001*((4*G^2+2*G+1)*G^2*(2*G^2+1))/2^15)*M'/2^48 =
    1.00713*((52+5*2^E)/2^48*M') + 1.0021/2^48*((2*G^2+1)*M') +
      1.0001*((4*G^2+2*G+1)*(G^2*((2*G^2+1)*M'))/2^63) := by ring
  have e3 : 1.007*((52+5*2^E)/2^48*((1+1/2^13)*M')) ≤ 1.00713*((52+5*2^E)/2^48*M') := by
    rw [show 1.007*((52+5*2^E)/2^48*((1+1/2^13)*M')) = 1.007*(1+1/2^13)*((52+5*2^E)/2^48*M') by ring]
    gcongr; norm_num
  rw [e2] at e1
  linarith

theorem neg_int {n : ℕ} (hn : n < 150) : (BitVec.ofInt 32 (-(n:ℤ))).toInt = -n := by rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le] <;> omega

/-- `exp (y^2)` next to `exp (G^2)`. -/
theorem exp_next {y G : ℝ} (G0 : 0 ≤ G) (h : y - G ≤ 1.51/2^20) (s : y + G ≤ 3.01) (y0 : 0 ≤ y) : exp (y^2) ≤ (1+1/2^14)*exp (G^2) := by
  have k : y^2 - G^2 ≤ 1/2^16 := by
    rcases le_total y G with c | c
    · have : y^2 ≤ G^2 := by gcongr
      linarith [show (0:ℝ) ≤ 1/2^16 by positivity]
    · calc y^2 - G^2 = (y-G)*(y+G) := by ring
        _ ≤ 1.51/2^20*3.01 := by gcongr
        _ ≤ _ := by norm_num
  rw [show y^2 = (y^2-G^2) + G^2 by ring, exp_add]
  gcongr
  exact (exp_le_exp.mpr k).trans ((exp_small (by positivity) (by norm_num)).trans (by norm_num))

/-- The branch below 3/2. -/
theorem tail_first {m y : W} (fm : finite m) (m1 : 1 ≤ real m) (m2 : real m < 2) {n : ℕ} (hn : n < 150) {G q : ℝ} (hG : erfc G = q)
    (hq : q = real m/2^n) (q1 : q ≤ 1/4) (fy : finite y) (G0 : 3/4 ≤ G) (G1 : G ≤ 102/10) (near : |G - real y| ≤ G/2^20) (t : real y < 3/2) :
    Nearest (dv (halley (nearD y m (BitVec.ofInt 32 (-(n:ℤ)))) y))
      (fadd (halley (nearD y m (BitVec.ofInt 32 (-(n:ℤ)))) y).hi (halley (nearD y m (BitVec.ofInt 32 (-(n:ℤ)))) y).lo) ∧
    Ok (halley (nearD y m (BitVec.ofInt 32 (-(n:ℤ)))) y) ∧ G ≤ 1.5001 ∧
    |dv (halley (nearD y m (BitVec.ofInt 32 (-(n:ℤ)))) y) - G| ≤ 8/2^48*(√π/2*exp (G^2)) := by
  obtain ⟨x0, x1, ce, -, ca, H⟩ := tail_step hG G0 G1 near
  have en := neg_int hn
  have hq' : q = real m*2^(BitVec.ofInt 32 (-(n:ℤ))).toInt := by rw [en, hq, zpow_neg, zpow_natCast]; rfl
  obtain ⟨-, -, -, -, s1, s2⟩ := half_near
  have n1 := abs_le.mp near
  have G2 : G ≤ 1.5001 := by norm_num at n1 ⊢; linarith
  have δ1 : |G - real y| ≤ 1.5001/2^20 := near.trans (by gcongr)
  have z1 : 1 ≤ exp (real y^2) := one_le_exp (sq_nonneg _)
  have hD : exp (real y^2)* |erfc (real y) - q| ≤ 1/2^18 := by
    have e : |corr (real y) G| = √π/2*(exp (real y^2)* |erfc (real y) - q|) := by
      rw [ce, abs_mul, abs_of_pos (by positivity)]; ring
    have p : 0.886*(exp (real y^2)* |erfc (real y) - q|) ≤ |corr (real y) G| := by rw [e]; gcongr
    generalize exp (real y^2)* |erfc (real y) - q| = u at *
    generalize |corr (real y) G| = v at *
    generalize |G - real y| = δ at *
    norm_num at p ca δ1 ⊢; linarith
  have dq : |erfc (real y) - q| ≤ 1/2^18 := le_trans (by nlinarith [abs_nonneg (erfc (real y) - q)]) hD
  have n6 : n ≤ 70 := by
    by_contra n6
    have a : real m/2^n ≤ 2/2^71 := by
      have : (2:ℝ)^71 ≤ 2^n := pow_le_pow_right₀ (by norm_num) (by omega)
      gcongr
    have b : erf (real y) ≤ 0.9662 := (Erf.erf_strictMono.monotone t.le).trans (Erfcx.erf_three'.trans (by norm_num))
    have c := abs_le.mp dq
    have d : erfc (real y) = 1 - erf (real y) := rfl
    rw [← hq] at a
    norm_num at a b c; linarith
  have y45 : 4/5 ≤ real y := by
    have a : 0.8001 ≤ G := by
      by_contra g
      have g := not_le.mp g
      have m := Erf.erf_strictMono.monotone g.le
      have k := erfc_move (a := 51/64) (b := 0.8001) (by norm_num) (by norm_num)
      have k2 : 2/√π*exp (-(51/64:ℝ)^2)*(0.8001-51/64) ≤ 1.15*1*(0.8001-51/64) := by
        have : exp (-(51/64:ℝ)^2) ≤ 1 := exp_le_one_iff.mpr (by norm_num)
        have := factor_le
        have := (exp_pos (-(51/64:ℝ)^2)).le
        gcongr
      have k3 := erf_mid.2
      unfold erfc at hG k
      linarith
    norm_num at n1 a δ1 ⊢; linarith
  obtain ⟨F, D⟩ := near_near fy y45 t fm m1 m2 (by rw [en]; omega) (by rw [en]; omega) hq' hD le_rfl
  rw [← ce] at D
  obtain ⟨N, o, V⟩ := halley_code (F.mono (by norm_num at y45 ⊢; linarith)) fy (by norm_num at y45 ⊢; linarith) x1 D (by
    refine ca.trans ?_
    generalize |G - real y| = δ at *
    norm_num at δ1 y45 ⊢; linarith)
  refine ⟨N, o, G2, first_sum (by linarith) G2 (abs_nonneg _) δ1 H V ?_ ?_ ?_⟩
  · calc (0.886:ℝ) = 0.886*1 := by ring
      _ ≤ _ := by gcongr
  · have yx : 2*real y ≤ exp (real y^2) := by nlinarith [add_one_le_exp (real y^2), sq_nonneg (real y - 1)]
    calc 1.772*real y = 0.886*(2*real y) := by ring
      _ ≤ _ := by gcongr
  · calc √π/2*exp (real y^2) ≤ √π/2*((1+1/2^14)*exp (G^2)) := by
          gcongr
          exact exp_next (by linarith) (by norm_num at n1 ⊢; linarith) (by linarith) (by linarith)
      _ = _ := by ring

/-- The branch from 3/2 on. -/
theorem tail_second {m y : W} (fm : finite m) (m1 : 1 ≤ real m) (m2 : real m < 2) {n : ℕ} (hn : n < 150) {G q : ℝ} (hG : erfc G = q)
    (hq : q = real m/2^n) (fy : finite y) (G0 : 149/100 ≤ G) (G1 : G ≤ 102/10) (near : |G - real y| ≤ G/2^21) (t : 3/2 ≤ real y) :
    Nearest (dv (halley (farD y m (BitVec.ofInt 32 (-(n:ℤ)))) y))
      (fadd (halley (farD y m (BitVec.ofInt 32 (-(n:ℤ)))) y).hi (halley (farD y m (BitVec.ofInt 32 (-(n:ℤ)))) y).lo) ∧
    Ok (halley (farD y m (BitVec.ofInt 32 (-(n:ℤ)))) y) ∧
    ∃ E ≤ 7, G^2*(1+1/2^16) ≤ 2^E ∧ (∀ e, G^2*(1+1/2^16) ≤ 2^e → E ≤ e) ∧
      |dv (halley (farD y m (BitVec.ofInt 32 (-(n:ℤ)))) y) - G| ≤ (59.7+9*2^E)/2^48*mills 2 G := by
  obtain ⟨x0, x1, -, ce, ca, H⟩ := tail_step hG (by linarith) G1 (near.trans (by gcongr <;> norm_num))
  have en := neg_int hn
  have hq' : q = real m*2^(BitVec.ofInt 32 (-(n:ℤ))).toInt := by rw [en, hq, zpow_neg, zpow_natCast]; rfl
  obtain ⟨-, -, -, -, s1, s2⟩ := half_near
  have n1 := abs_le.mp near
  have g2 : G^2 ≤ (102/10)^2 := by gcongr
  have ex : ∃ e : ℕ, G^2*(1+1/2^16) ≤ 2^e := ⟨7, by norm_num at g2 ⊢; linarith⟩
  obtain ⟨E, E7, hE, least⟩ : ∃ E ≤ 7, G^2*(1+1/2^16) ≤ 2^E ∧ ∀ e, G^2*(1+1/2^16) ≤ 2^e → E ≤ e := by
    classical
    exact ⟨Nat.find ex, Nat.find_min' ex (by norm_num at g2 ⊢; linarith), Nat.find_spec ex, fun e he => Nat.find_min' ex he⟩
  have yG : real y ≤ (1+1/2^20)*G := by norm_num at n1 ⊢; linarith
  have hs : real y^2 ≤ 2^E*(1-1/2^24) := by
    have a : real y^2 ≤ ((1+1/2^20)*G)^2 := by gcongr
    have b := mul_le_mul_of_nonneg_right hE (show (0:ℝ) ≤ 1-1/2^24 by norm_num)
    have c : 0 ≤ G^2 := sq_nonneg _
    rw [_root_.mul_pow] at a
    generalize G^2 = g at *
    generalize (2:ℝ)^E = T at *
    norm_num at a b ⊢; linarith
  have hD : |erfcx (real y) - q*exp (real y^2)| ≤ real y/2^20 := by
    have e : |corr (real y) G| = √π/2* |erfcx (real y) - q*exp (real y^2)| := by rw [ce, abs_mul, abs_of_pos (by linarith)]
    have p : 0.886* |erfcx (real y) - q*exp (real y^2)| ≤ |corr (real y) G| := by rw [e]; gcongr
    generalize |erfcx (real y) - q*exp (real y^2)| = u at *
    generalize |corr (real y) G| = v at *
    generalize |G - real y| = δ at *
    norm_num at p ca near n1 ⊢; linarith
  obtain ⟨F, D⟩ := far_near fy t x1 E7 hs fm m1 m2 (by rw [en]; omega) (by rw [en]; omega) hq' hD (by norm_num at x1 ⊢; linarith)
  have half : √π/2*(2/√π) = 1 := by
    have : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
    field_simp
  rw [← ce, show √π/2*erfcx (real y) = mills 2 (real y) by rw [erfcx_mills, ← mul_assoc, half, one_mul]] at D
  obtain ⟨N, o, V⟩ := halley_code (F.mono (by norm_num at t ⊢; linarith)) fy (by norm_num at t ⊢; linarith) x1 D (by
    refine ca.trans ?_
    generalize |G - real y| = δ at *
    norm_num at near n1 ⊢; linarith)
  refine ⟨N, o, E, E7, hE, least, second_sum E7 G0 G1 hE (abs_nonneg _) near yG H V (mills_low (by linarith) (by linarith)) (mills_ge (by linarith)) ?_⟩
  have := abs_le.mp (mills_shift (y := G) (ω := real y - G) (η := |G - real y|) (by rw [abs_sub_comm]) (near.trans (by norm_num; linarith)))
  rw [show G + (real y - G) = real y by ring] at this
  linarith

/-- **The value of the tail** is close to `erfcInv q` in the scale of `erfc`. -/
theorem tail_code {m : W} (fm : finite m) (m1 : 1 ≤ real m) (m2 : real m < 2) {n : ℕ} (hn : n < 150) {G q : ℝ} (hG : erfc G = q)
    (hq : q = real m/2^n) (q1 : q ≤ 1/4) :
    let r := tail m (BitVec.ofInt 32 (-(n:ℤ)))
    Nearest (dv r) (fadd r.hi r.lo) ∧ Ok r ∧ 3/4 ≤ G ∧ G ≤ 102/10 ∧
      ((G ≤ 1.5001 ∧ |dv r - G| ≤ 8/2^48*(√π/2*exp (G^2))) ∨
        (149/100 ≤ G ∧ ∃ E ≤ 7, G^2*(1+1/2^16) ≤ 2^E ∧ (∀ e, G^2*(1+1/2^16) ≤ 2^e → E ≤ e) ∧
          |dv r - G| ≤ (59.7+9*2^E)/2^48*mills 2 G)) := by
  intro r
  obtain ⟨fy, G0, G1, near, near'⟩ := start_tail fm m1 m2 hn (hG.trans hq) (hq ▸ q1) rfl
  have hr : r = halley (tailD (startOf (rootOf (as_if_logf_cr m) (BitVec.ofInt 32 (-(n:ℤ))))) m (BitVec.ofInt 32 (-(n:ℤ))))
    (startOf (rootOf (as_if_logf_cr m) (BitVec.ofInt 32 (-(n:ℤ))))) := rfl
  rw [hr]
  clear hr r
  generalize startOf (rootOf (as_if_logf_cr m) (BitVec.ofInt 32 (-(n:ℤ)))) = y at *
  have b := lt_real fy word_three_halves.1
  rw [word_three_halves.2] at b
  rw [abs_sub_comm] at near near'
  unfold tailD
  rcases lt_or_ge (real y) (3/2) with t | t
  · rw [b, decide_eq_true t, Bool.cond_true]
    obtain ⟨N, o, G2, V⟩ := tail_first fm m1 m2 hn hG hq q1 fy G0 G1 near t
    exact ⟨N, o, G0, G1, .inl ⟨G2, V⟩⟩
  · rw [b, decide_eq_false (by linarith), Bool.cond_false]
    have G2 : 149/100 ≤ G := by
      have n1 := abs_le.mp near
      norm_num at n1 ⊢; linarith
    obtain ⟨N, o, V⟩ := tail_second fm m1 m2 hn hG hq fy G2 G1 (near' G2) t
    exact ⟨N, o, G0, G1, .inr ⟨G2, V⟩⟩

/-! ### The walk -/

/-- `split_spec` for all words below 1. -/
theorem split_word {q : W} (pos : 0 < q.toNat) (lt : q.toNat < 0x3f800000) : ∃ M K : ℕ, 2^23 ≤ M ∧ M < 2^24 ∧ K ≤ 149 ∧
    (splitOf q).1.toNat = 0x3f800000 + (M - 2^23) ∧ (splitOf q).2.toInt = -(K:ℤ) ∧ value F.n q.toNat*2^K = M*2^126 := by
  rcases Nat.lt_or_ge q.toNat 0x33000000 with c | c
  · obtain ⟨M, K, m1, m2, -, k, r⟩ := Sincos.split_spec pos c
    exact ⟨M, K, m1, m2, k, r⟩
  have hf := frac_eq q
  have u : BitVec.ult q 0x800000#32 = false := AsIf.Atan.ult_f (by change 0x800000 ≤ _; omega)
  refine ⟨2^23 + q.toNat%2^23, 127 - q.toNat/2^23, by omega, by omega, by omega, ?_, ?_, ?_⟩
  · unfold splitOf
    rw [u, Bool.cond_false, show 2^23 + q.toNat%2^23 - 2^23 = q.toNat%2^23 by omega, ← hf]
    exact Sincos.one_or (by rw [hf]; omega)
  · unfold splitOf
    rw [u, Bool.cond_false]
    dsimp only
    have : ((q >>> 23) - 127#32).toNat = 2^32 - (127 - q.toNat/2^23) := by
      rw [BitVec.toNat_sub, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      change (2^32 - 127 + q.toNat/2^23) % 2^32 = _
      omega
    rw [BitVec.toInt_eq_toNat_cond, this]
    split <;> omega
  · rw [value_fields (by omega), Nat.mul_assoc, ← Nat.pow_add]
    congr 2; omega

/-- The significand and the exponent of a word below 1. -/
theorem split_any {q : W} (pos : 0 < q.toNat) (lt : q.toNat < 0x3f800000) : ∃ n : ℕ, n < 150 ∧ (splitOf q).2 = BitVec.ofInt 32 (-(n:ℤ)) ∧
    finite (splitOf q).1 ∧ 1 ≤ real (splitOf q).1 ∧ real (splitOf q).1 < 2 ∧ real q = real (splitOf q).1/2^n := by
  obtain ⟨M, K, m1, m2, k2, e1, e2, v⟩ := split_word pos lt
  obtain ⟨r, f⟩ := Erff.code_real (a := (splitOf q).1) (g := 23) (m := M) (by norm_num) (by norm_num) m1 m2 (by rw [e1]; omega)
  have a : (2:ℝ)^23 ≤ M := by exact_mod_cast m1
  have b : (M:ℝ) < 2^24 := by exact_mod_cast m2
  refine ⟨K, by omega, ?_, f, ?_, ?_, ?_⟩
  · rw [← e2, BitVec.ofInt_toInt]
  · rw [r, le_div_iff₀ (by positivity)]; linarith
  · rw [r, div_lt_iff₀ (by positivity)]; linarith
  · have w : val q = (value F.n q.toNat : ℤ) := by rw [val_signed, ite_eq_right (by omega), Nat.mod_eq_of_lt (by omega)]
    have v : (value F.n q.toNat : ℝ)*2^K = M*2^126 := by exact_mod_cast v
    unfold real at r ⊢
    rw [r, w, div_div, div_eq_div_iff (by positivity) (by positivity)]
    push_cast
    rw [show (2:ℝ)^149 = 2^126*2^23 by norm_num]
    linear_combination 2^23*v

theorem logs : Logs := fun _ _ fx h => LambertW.log_word fx h

/-- The two sides of a single result. -/
theorem exact_sides {w : Side} {κ : ℝ} {s : Strip} (F : Factor w κ) {z : ℕ} (h : s.exact w z = true) :
    z/2^s.H < tailAt w.c κ (spotAt s s.band.lo) ∧ tailAt w.c κ (spotAt s (s.band.lo+1)) < z/2^s.H := by
  obtain ⟨pl, n2, a, b⟩ := Strip.exact_spec h
  obtain ⟨g1, g2, -, -, -, -, n1, n3, -, H1, hE, h1, -⟩ := place_spec pl
  have U1 : 318 ≤ tailScale s.g := by unfold tailScale; omega
  have A := abs_le.mp (strip_value F pl (n := s.band.lo) le_rfl (by omega))
  have B := abs_le.mp (strip_value F pl (n := s.band.lo+1) (by omega) (by omega))
  have a := (Int.cast_lt (R := ℝ)).mpr a
  have b := (Int.cast_lt (R := ℝ)).mpr b
  have T0 : (0:ℝ) < 2^(tailScale s.g+(gaussAt w.c s.i).2) := by positivity
  have sp : (2:ℝ)^(tailScale s.g+(gaussAt w.c s.i).2) = 2^s.H*2^(tailScale s.g+(gaussAt w.c s.i).2-s.H) := by
    rw [← pow_add]; congr 1; omega
  have zv : (z:ℝ)/2^s.H*2^(tailScale s.g+(gaussAt w.c s.i).2) = z*2^(tailScale s.g+(gaussAt w.c s.i).2-s.H) := by
    rw [sp]; field_simp
  push_cast at a b A B
  rw [← zv] at a b
  constructor
  · exact lt_of_mul_lt_mul_right (by linarith) T0.le
  · exact lt_of_mul_lt_mul_right (by linarith) T0.le

open ErfcInv

theorem side_factor : Factor side (2/√π) where
  c := .inr rfl
  near := kappa_near
  pos := factor_pos.le
  two := Erfcf.factor_two
  top := .inr rfl
  base := by decide
  mid := by decide

theorem side_eq (x : ℝ) : tailAt side.c (2/√π) x = erfc x := Erfcf.tail_eq x

/-- `exp (G^2)` on the first branch. -/
theorem exp_ten {G : ℝ} (G0 : 3/4 ≤ G) (g : G ≤ 1.5001) : exp (G^2) ≤ 10 := by
  have q7 := add_one_le_exp (-(0.0313:ℝ))
  have q8 : exp (0.0313:ℝ)*exp (-0.0313) = 1 := by rw [← exp_add]; simp
  have q9 : exp (0.0313:ℝ) ≤ 1.0324 := by
    by_contra r
    have r := not_le.mp r
    have := mul_lt_mul r q7 (by norm_num) (exp_pos _).le
    rw [q8] at this
    norm_num at this
  have c := exp_one_lt_d9
  calc exp (G^2) ≤ exp (2.2504) := exp_le_exp.mpr (by nlinarith)
    _ = exp 1^2*exp 0.0313^8 := by rw [← exp_natCast_mul, ← exp_natCast_mul, ← exp_add]; norm_num
    _ ≤ 2.7182818286^2*1.0324^8 := by gcongr
    _ ≤ 10 := by norm_num

/-- **The tail of the inverse of `erfc` is correctly rounded**, except for the inputs of the table. -/
theorem tail_nearest {q : W} (pos : 0 < q.toNat) (le : q.toNat ≤ 0x3e800000) (tab : ∀ w ∈ hard, w ≠ q) {G : ℝ} (hG : erfc G = real q) :
    Nearest G (fadd (AsIf.ErfInv.tailAt q).hi (AsIf.ErfInv.tailAt q).lo) := by
  obtain ⟨n, n1, en, fm, m1, m2, hq⟩ := split_any pos (by omega)
  have quart : real q ≤ 1/4 := by
    have : real 0x3e800000#32 = 1/4 := by unfold real; rw [show val 0x3e800000#32 = 2^147 by decide +kernel]; norm_num
    rw [← this]
    have k (a : W) (ha : a.toNat < 2^31) : val a = (value F.n a.toNat : ℤ) := by
      rw [val_signed, ite_eq_right (by omega), Nat.mod_eq_of_lt (by omega)]
    unfold real
    rw [k q (by omega), k 0x3e800000#32 (by decide)]
    have := value_le.mpr le
    gcongr
    exact this
  have C := tail_code fm m1 m2 n1 hG hq quart
  rw [← en] at C
  change Nearest (dv (AsIf.ErfInv.tailAt q)) _ ∧ _ at C
  change Nearest (dv (AsIf.ErfInv.tailAt q)) (fadd (AsIf.ErfInv.tailAt q).hi (AsIf.ErfInv.tailAt q).lo) ∧ Ok (AsIf.ErfInv.tailAt q) ∧ _ at C
  obtain ⟨N, -, G0, G1, alt⟩ := C
  change (_ ∧ |dv (AsIf.ErfInv.tailAt q) - G| ≤ _) ∨ (_ ∧ ∃ E ≤ 7, _ ∧ _ ∧ |dv (AsIf.ErfInv.tailAt q) - G| ≤ _) at alt
  have f1 := factor_pos
  have half : 2/√π*(√π/2) = 1 := by
    have : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
    field_simp
  obtain ⟨-, -, -, -, s1, s2⟩ := half_near
  -- One bound of the error for both branches.
  obtain ⟨E, hV, E1, tol⟩ : ∃ E, |dv (AsIf.ErfInv.tailAt q) - G| ≤ E ∧ E ≤ 1/2^30 ∧ ∀ s ∈ tailStrips, ∀ n, s.band.lo ≤ n → n < s.band.lo+s.band.n →
      |spotAt s n - G| ≤ E → s.kind ≤ 1 ∧ |erfc (spotAt s n) - erfc G| ≤ tolR side s.kind s.e (erfc (spotAt s n)) := by
    have kinds {s : Strip} (hs : s ∈ tailStrips) {n : ℕ} (lo : s.band.lo ≤ n) (hi : n < s.band.lo+s.band.n) :
        (s.kind = 1 ∧ spotAt s n ≤ 1.52) ∨ (s.kind = 0 ∧ 1.51 ≤ spotAt s n) := by
      have k := List.all_eq_true.mp tail_kinds s hs
      have P : (0:ℝ) < 2^s.g := by positivity
      unfold spotAt
      by_cases c : s.kind = 1
      · rw [Nat.beq_eq.mpr c, Bool.cond_true, Nat.ble_eq] at k
        refine .inl ⟨c, ?_⟩
        have k : (2*n+1)*50 ≤ 76*2^s.g := le_trans (Nat.mul_le_mul_right _ (by omega)) k
        have k : (((2*n+1 : ℕ) : ℝ))*50 ≤ 76*2^s.g := by exact_mod_cast k
        rw [div_le_iff₀ P]; linarith
      · rw [Bool.eq_false_iff.mpr (fun e => c (Nat.beq_eq.mp e)), Bool.cond_false, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at k
        refine .inr ⟨k.1, ?_⟩
        have k : 151*2^s.g ≤ (2*n+1)*100 := le_trans k.2 (Nat.mul_le_mul_right _ (by omega))
        have k : (151:ℝ)*2^s.g ≤ ((2*n+1 : ℕ) : ℝ)*100 := by exact_mod_cast k
        rw [le_div_iff₀ P]; linarith
    rcases alt with ⟨g, hV⟩ | ⟨g, E, E7, hE, least, hV⟩
    · have ex := exp_ten G0 g
      have E30 : 8/2^48*(√π/2*exp (G^2)) ≤ 1/2^30 := by
        calc 8/2^48*(√π/2*exp (G^2)) ≤ 8/2^48*(0.8863*10) := by gcongr
          _ ≤ _ := by norm_num
      refine ⟨_, hV, E30, fun s hs n lo hi h => ?_⟩
      have h' := abs_le.mp h
      rcases kinds hs lo hi with ⟨k, sp⟩ | ⟨k, sp⟩
      · refine ⟨by omega, ?_⟩
        have mv := (tail_move (s := spotAt s n) (by linarith) (by linarith) (by linarith) (by linarith) h
          (E30.trans (by norm_num))).2
        have e : exp (-G^2)*exp (G^2) = 1 := by rw [← exp_add]; simp
        rw [show (1+1/2^20)*(2/√π*exp (-G^2))*(8/2^48*(√π/2*exp (G^2))) = (1+1/2^20)*8/2^48*((2/√π*(√π/2))*(exp (-G^2)*exp (G^2))) by ring,
          half, e] at mv
        rw [k]
        refine mv.trans ?_
        change _ ≤ ((10:ℕ):ℝ)/2^48
        norm_num
      · linarith
    · have Mh : mills 2 G ≤ 1/(2*G) := Erf.mills_le (c := 2) (by norm_num) (show 0 < G by linarith)
      have M1 : mills 2 G ≤ 0.336 := Mh.trans (by rw [div_le_iff₀ (by linarith)]; linarith)
      have M0 := mills_low (show 0 < G by linarith) (by linarith)
      have t7 : (2:ℝ)^E ≤ 2^7 := pow_le_pow_right₀ (by norm_num) E7
      have E30 : (59.7+9*2^E)/2^48*mills 2 G ≤ 1/2^37 := by
        calc (59.7+9*2^E)/2^48*mills 2 G ≤ (59.7+9*2^7)/2^48*0.336 := by gcongr
          _ ≤ _ := by norm_num
      refine ⟨_, hV, E30.trans (by norm_num), fun s hs n lo hi h => ?_⟩
      have h30 := h.trans E30
      have h' := abs_le.mp h30
      have mv := (tail_move (s := spotAt s n) (by linarith) (by linarith) (by linarith) (by linarith) h
        (E30.trans (by norm_num))).1
      have S0 : 0 < spotAt s n := by linarith
      have Ms : mills 2 G ≤ (1+1/2^20)*mills 2 (spotAt s n) := by
        have a := abs_le.mp (mills_shift (y := G) (ω := spotAt s n - G) (η := 1/2^37) h30 (by linarith))
        rw [show G + (spotAt s n - G) = spotAt s n by ring] at a
        linarith
      -- The step in the scale of `erfc`.
      have key : |erfc (spotAt s n) - erfc G| ≤ (59.8+9.0001*2^E)/2^48*erfc (spotAt s n) := by
        refine mv.trans ?_
        rw [erfc_split (spotAt s n)]
        have e0 := exp_pos (-(spotAt s n)^2)
        have Mp := mills_pos (c := 2) (by norm_num) (spotAt s n)
        calc (1+1/2^20)*(2/√π*exp (-(spotAt s n)^2))*((59.7+9*2^E)/2^48*mills 2 G)
            ≤ (1+1/2^20)*(2/√π*exp (-(spotAt s n)^2))*((59.7+9*2^E)/2^48*((1+1/2^20)*mills 2 (spotAt s n))) := by gcongr
          _ = ((1+1/2^20)^2*59.7+(1+1/2^20)^2*9*2^E)/2^48*(2/√π*exp (-(spotAt s n)^2)*mills 2 (spotAt s n)) := by ring
          _ ≤ _ := by gcongr <;> norm_num
      have pos' := Erf.erfc_pos (spotAt s n)
      rcases kinds hs lo hi with ⟨k, sp⟩ | ⟨k, sp⟩
      · refine ⟨by omega, ?_⟩
        rw [k]
        change _ ≤ ((10:ℕ):ℝ)/2^48
        have E2 : E ≤ 2 := least 2 (by
          have : G ≤ 1.53 := by linarith
          have : G^2 ≤ 1.53^2 := by gcongr
          linarith)
        have t2 : (2:ℝ)^E ≤ 2^2 := pow_le_pow_right₀ (by norm_num) E2
        have small : erfc (spotAt s n) ≤ 1/16 := by
          have a : 1.48 ≤ spotAt s n := by linarith
          have b := Erf.mills_le (c := 2) (by norm_num) S0
          have b : mills 2 (spotAt s n) ≤ 0.34 := b.trans (by rw [div_le_iff₀ (by positivity)]; push_cast; linarith)
          have b0 := mills_pos (c := 2) (by norm_num) (spotAt s n)
          have k := Erf.factor_le
          have c : 1+1+0.19 ≤ (spotAt s n)^2 := by nlinarith
          have d := exp_le_exp.mpr c
          rw [exp_add, exp_add] at d
          have f := exp_one_gt_d9
          have g := add_one_le_exp (0.19:ℝ)
          have h8 : 8 ≤ exp 1*exp 1*exp 0.19 := by
            calc (8:ℝ) ≤ 2.7182818283*2.7182818283*(0.19+1) := by norm_num
              _ ≤ _ := by gcongr
          have e8 : exp (-(spotAt s n)^2) ≤ 1/8 := by
            rw [exp_neg, inv_eq_one_div]
            exact one_div_le_one_div_of_le (by norm_num) (h8.trans d)
          rw [erfc_split]
          calc 2/√π*exp (-(spotAt s n)^2)*mills 2 (spotAt s n) ≤ 1.15*(1/8)*0.34 := by gcongr
            _ ≤ _ := by norm_num
        calc |erfc (spotAt s n) - erfc G| ≤ (59.8+9.0001*2^E)/2^48*erfc (spotAt s n) := key
          _ ≤ (59.8+9.0001*2^2)/2^48*(1/16) := by gcongr
          _ ≤ _ := by norm_num
      · refine ⟨by omega, ?_⟩
        rw [k]
        change _ ≤ (((60:ℕ):ℝ)+((9:ℕ):ℝ)*2^s.e)/2^48*_
        have pl := (Strip.clear_spec (tail_clear s hs)).1
        obtain ⟨-, -, -, sq, -⟩ := place_spec pl
        have sq : 2*(2*(s.band.lo+s.band.n))^2*1025 ≤ 1024*2^(s.e+1+2*s.g) := sq
        have le : E ≤ s.e := least s.e (by
          have a : (2*((2*(s.band.lo+s.band.n) : ℕ):ℝ)^2*1025) ≤ 1024*2^(s.e+1+2*s.g) := by exact_mod_cast sq
          have b : ((2*n+1 : ℕ):ℝ) ≤ ((2*(s.band.lo+s.band.n) : ℕ):ℝ) := by exact_mod_cast (by omega)
          have c : ((2*n+1 : ℕ):ℝ) = spotAt s n*2^s.g := by unfold spotAt; field_simp
          rw [c] at b
          have b2 : (spotAt s n*2^s.g)^2 ≤ ((2*(s.band.lo+s.band.n) : ℕ):ℝ)^2 := by gcongr
          have p : (2:ℝ)^(s.e+1+2*s.g) = 2*2^s.e*(2^s.g)^2 := by rw [pow_add, pow_add, mul_comm 2 s.g, pow_mul]; ring
          rw [p] at a
          have P : (0:ℝ) < (2^s.g)^2 := by positivity
          have d : spotAt s n^2*1025 ≤ 1024*2^s.e := by
            refine le_of_mul_le_mul_right ?_ P
            rw [_root_.mul_pow] at b2
            linarith
          have e : G ≤ (1+1/2^30)*spotAt s n := by linarith
          have e : G^2 ≤ ((1+1/2^30)*spotAt s n)^2 := by gcongr
          have : 0 ≤ spotAt s n^2 := sq_nonneg _
          linarith)
        have t : (2:ℝ)^E ≤ 2^s.e := pow_le_pow_right₀ (by norm_num) le
        have t1 : (1:ℝ) ≤ 2^s.e := one_le_pow₀ (by norm_num)
        have t2 : 59.8+9.0001*2^E ≤ 60+9*(2:ℝ)^s.e := by
          have : (2:ℝ)^E ≤ 128 := t7.trans (by norm_num)
          linarith
        refine key.trans ?_
        push_cast
        gcongr
  obtain ⟨a1, -⟩ := exact_sides side_factor quarter_exact
  obtain ⟨-, a2⟩ := exact_sides side_factor least_exact
  rw [side_eq] at a1 a2
  have qpos : 1/2^149 ≤ real q := by
    unfold real
    rw [val_signed, ite_eq_right (by omega), Nat.mod_eq_of_lt (by omega)]
    have a := value_le.mpr (show 1 ≤ q.toNat from pos)
    rw [value_low (by norm_num)] at a
    have : (1:ℝ) ≤ (value F.n q.toNat : ℤ) := by exact_mod_cast a
    gcongr
  have low : spotAt quarter.2 quarter.2.band.lo < G := by
    refine erfc_strictAnti.lt_iff_gt.mp (lt_of_le_of_lt (hG.le.trans quart) (lt_of_le_of_lt ?_ a1))
    change (1:ℝ)/4 ≤ ((8388608:ℕ):ℝ)/2^25; norm_num
  have high : G < spotAt least.2 (least.2.band.lo+1) := by
    refine erfc_strictAnti.lt_iff_gt.mp (lt_of_lt_of_le a2 (le_trans ?_ (qpos.trans hG.ge)))
    change ((1:ℕ):ℝ)/2^149 ≤ 1/2^149; norm_num
  have low : (27293839:ℝ)/2^25 < G := by
    refine lt_of_le_of_lt (le_of_eq ?_) low
    unfold spotAt quarter; norm_num
  have high : G < (21013117:ℝ)/2^21 := by
    refine lt_of_lt_of_le high (le_of_eq ?_)
    unfold spotAt least; norm_num
  have c1 := cut_spot (g := 25) (n := 13646917) (.inl (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
  have c2 := cut_spot (g := 21) (n := 10517217) (.inr (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
  refine walk_nearest side_factor tail_clear tail_runs tail_cover (by norm_num) N hV ?_ ?_ (fun s hs n lo hi h => ?_)
    (fun a b h => by rw [side_eq, side_eq]; exact erfc_strictAnti h)
  · rw [show 1062222918 - 1 = (150-25)*2^23+13646917 by norm_num, c1]; linarith
  · rw [show 1092647649 = (150-21)*2^23+10517217 by norm_num, c2]; linarith
  · obtain ⟨k, t⟩ := tol s hs n lo hi h
    rw [side_eq, side_eq]
    refine ⟨t, ?_⟩
    have L := (strip_low side_factor (tail_clear s hs) lo hi (p := real q) (by rw [side_eq, ← hG]; exact t)).1 k
    obtain ⟨-, -, -, -, -, -, -, -, -, H1, -⟩ := place_spec (Strip.clear_spec (tail_clear s hs)).1
    obtain ⟨z, e1, e2⟩ := float_grid (by omega) H1 L
    exact ⟨z, hG.trans e1, fun k hk => tailCode_sound logs hk (by omega) e2 tab⟩

end ErfInv
end AsIfReal
