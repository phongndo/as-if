import AsIfReal.Erfcx
import AsIfReal.ErfcInvStart
import AsIf.MathCore.ErfInvFast

/-! One step of the correction with all rounding errors, for the three inverse functions. -/

namespace AsIfReal
open Real Set
namespace ErfInv
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.ErfInv
open Softsign (mul_real add_real two_real fast_real real_neg abs_near abs_int dv Ok ok_of_pair)
open Erf (Fit parts_of fast_any mul_fit mulf_fit add_fit addf_any erfcx_pos erfcx_mills mills_pos mills_low ok_norm real_one factor_pos)
open AsIf.Erf (segSum segNo headSum)
open AsIf.Poly (eval)
open AsIf.Arc (lineFrom)

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 20000

variable {r s d : DF} {y : W}

/-! ### Steps of `erfc` -/

theorem erfc_move {a b : ℝ} (a0 : 0 ≤ a) (h : a ≤ b) : erfc a - erfc b ≤ 2/√π*exp (-a^2)*(b-a) := by
  have d (t : ℝ) : HasDerivAt (fun t => 2/√π*exp (-a^2)*t + erfc t) (2/√π*exp (-a^2) + -(2/√π*exp (-t^2))) t := by
    refine (((hasDerivAt_id t).const_mul (2/√π*exp (-a^2))).add (Erf.hasDerivAt_erfc t)).congr_deriv ?_
    rw [mul_one]
  have m : MonotoneOn (fun t => 2/√π*exp (-a^2)*t + erfc t) (Ici a) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici a) (fun t _ => (d t).continuousAt.continuousWithinAt)
      (fun t _ => (d t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Ici] at ht
    have ht : a < t := ht
    rw [(d t).deriv]
    have : exp (-t^2) ≤ exp (-a^2) := exp_le_exp.mpr (by nlinarith)
    have := mul_le_mul_of_nonneg_left this factor_pos.le
    linarith
  have := m (mem_Ici.mpr le_rfl) (mem_Ici.mpr h) h
  dsimp only at this
  linarith

/-- `exp` of a small number. -/
theorem exp_small {z : ℝ} (z0 : 0 ≤ z) (z1 : z ≤ 1/2) : exp z ≤ 1+2*z := by
  have a := add_one_le_exp (-z)
  have b : exp z*exp (-z) = 1 := by rw [← exp_add]; simp
  have c := exp_pos z
  nlinarith

theorem exp_ratio {a b E : ℝ} (h : a ≤ b) (b1 : b ≤ 11) (hE : b-a ≤ E) (E1 : E ≤ 1/2^17) :
    exp (-a^2) ≤ (1+44*E)*exp (-b^2) ∧ exp (b^2) ≤ (1+44*E)*exp (a^2) := by
  have E0 : 0 ≤ E := by linarith
  have s : b^2-a^2 ≤ 22*E := by nlinarith
  have k : exp (b^2-a^2) ≤ 1+44*E := (exp_le_exp.mpr s).trans ((exp_small (by linarith) (by linarith)).trans (by linarith))
  constructor
  · rw [show -a^2 = (b^2-a^2) + -b^2 by ring, exp_add]; gcongr
  · rw [show b^2 = (b^2-a^2) + a^2 by ring, exp_add]; gcongr

/-- A step of `erfc`, measured at either end. -/
theorem tail_move {s G E : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 11) (G0 : 0 ≤ G) (G1 : G ≤ 11) (h : |s-G| ≤ E) (E1 : E ≤ 1/2^26) :
    |erfc s - erfc G| ≤ (1+1/2^20)*(2/√π*exp (-s^2))*E ∧ |erfc s - erfc G| ≤ (1+1/2^20)*(2/√π*exp (-G^2))*E := by
  have E0 := (abs_nonneg _).trans h
  have h' := abs_le.mp h
  have f := factor_pos
  have e44 : 1+44*E ≤ 1+1/2^20 := by linarith
  have one : (1:ℝ) ≤ 1+1/2^20 := by norm_num
  rcases le_total s G with c | c
  · have m := erfc_move s0 c
    have p : erfc G ≤ erfc s := erfc_strictAnti.antitone c
    rw [abs_of_nonneg (by linarith)]
    have r := (exp_ratio c G1 (show G-s ≤ E by linarith) (E1.trans (by norm_num))).1.trans (mul_le_mul_of_nonneg_right e44 (exp_pos _).le)
    have k : 2/√π*exp (-s^2)*(G-s) ≤ 2/√π*exp (-s^2)*E := by gcongr; linarith
    refine ⟨m.trans (k.trans ?_), m.trans (k.trans ?_)⟩
    · have : 0 ≤ 2/√π*exp (-s^2)*E := by positivity
      nlinarith
    · calc 2/√π*exp (-s^2)*E ≤ 2/√π*((1+1/2^20)*exp (-G^2))*E := by gcongr
        _ = _ := by ring
  · have m := erfc_move G0 c
    have p : erfc s ≤ erfc G := erfc_strictAnti.antitone c
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    have r := (exp_ratio c s1 (show s-G ≤ E by linarith) (E1.trans (by norm_num))).1.trans (mul_le_mul_of_nonneg_right e44 (exp_pos _).le)
    have k : 2/√π*exp (-G^2)*(s-G) ≤ 2/√π*exp (-G^2)*E := by gcongr; linarith
    refine ⟨m.trans (k.trans ?_), m.trans (k.trans ?_)⟩
    · calc 2/√π*exp (-G^2)*E ≤ 2/√π*((1+1/2^20)*exp (-s^2))*E := by gcongr
        _ = _ := by ring
    · have : 0 ≤ 2/√π*exp (-G^2)*E := by positivity
      nlinarith

/-- The same step from below. -/
theorem erfc_move_low {a b : ℝ} (a0 : 0 ≤ a) (h : a ≤ b) : 2/√π*exp (-b^2)*(b-a) ≤ erfc a - erfc b := by
  have d (t : ℝ) : HasDerivAt (fun t => 2/√π*exp (-b^2)*t + erfc t) (2/√π*exp (-b^2) + -(2/√π*exp (-t^2))) t := by
    refine (((hasDerivAt_id t).const_mul (2/√π*exp (-b^2))).add (Erf.hasDerivAt_erfc t)).congr_deriv ?_
    rw [mul_one]
  have m : AntitoneOn (fun t => 2/√π*exp (-b^2)*t + erfc t) (Icc 0 b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 b) (fun t _ => (d t).continuousAt.continuousWithinAt)
      (fun t _ => (d t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(d t).deriv]
    have : exp (-b^2) ≤ exp (-t^2) := exp_le_exp.mpr (by nlinarith [ht.1, ht.2])
    have := mul_le_mul_of_nonneg_left this factor_pos.le
    linarith
  have := m (show a ∈ Icc 0 b from ⟨a0, h⟩) (show b ∈ Icc 0 b from ⟨a0.trans h, le_rfl⟩) h
  dsimp only at this
  linarith

/-! ### Sums -/

/-- A sum that cancels is a small pair. -/
theorem add_small {A B V : ℝ} (h : Fit A r) (g : Fit B s) (hi : A+B ≤ 2^60) (d : |real r.hi + real s.hi| ≤ V) :
    Fit (4.2*(V+(A+B)/2^23)) (asif_df_add r s) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨g1, g2, g3, g4⟩ := g
  have r0 := abs_nonneg (real r.hi)
  have s0 := abs_nonneg (real s.hi)
  have T1 := abs_add_le (real r.hi) (real s.hi)
  have T2 := abs_add_le (real r.lo) (real s.lo)
  obtain ⟨o1, e1⟩ := two_real h1 g1 (by crunch)
  obtain ⟨o2, e2⟩ := two_real h2 g2 (by crunch)
  unfold asif_df_add
  dsimp only
  have H1 : |dv (asif_df_2sum r.hi s.hi)| ≤ V := by rw [e1]; exact d
  have H1' : |dv (asif_df_2sum r.hi s.hi)| ≤ A+B := by rw [e1]; linarith
  have H2 : |dv (asif_df_2sum r.lo s.lo)| ≤ (1+1/2^9)/2^24*(A+B) := by rw [e2]; linarith
  clear e1 e2 T1 T2 r0 s0 h3 h4 g3 g4 d
  generalize asif_df_2sum r.hi s.hi = S at *
  generalize asif_df_2sum r.lo s.lo = T at *
  generalize A+B = X at *
  have p1 := parts_of o1
  have p2 := parts_of o2
  have V0 := (abs_nonneg _).trans H1
  have X0 := (abs_nonneg _).trans H1'
  have t3 := abs_add_le (real S.lo) (real T.hi)
  have Sh : |real S.hi| ≤ (1+1/2^23)*V := p1.1.trans (by gcongr)
  have Sh' : |real S.hi| ≤ (1+1/2^23)*X := p1.1.trans (by gcongr)
  have Sl : |real S.lo| ≤ 1/2^23*V := p1.2.trans (by gcongr)
  have Sl' : |real S.lo| ≤ 1/2^23*X := p1.2.trans (by gcongr)
  have Th : |real T.hi| ≤ (1+1/2^23)*((1+1/2^9)/2^24*X) := p2.1.trans (by gcongr)
  have Tl : |real T.lo| ≤ 1/2^23*((1+1/2^9)/2^24*X) := p2.2.trans (by gcongr)
  have f1' := o1.hi
  have f2' := o2.lo
  obtain ⟨f1, d1⟩ := add_real o1.lo o2.hi (by crunch)
  have n1 := abs_near d1
  clear d1 p1 p2 H1 H1' H2 o1 o2
  generalize fadd S.lo T.hi = U at *
  have Uh : |real U| ≤ 1/2^22*V + (1+1/2^8)/2^24*X := by crunch
  have Uh' : |real U| ≤ 1/2^21*X := by crunch
  obtain ⟨g1, g2, -, a, b⟩ := fast_any f1' f1 (by crunch)
  generalize asif_df_fast2sum S.hi U = Z at *
  have Zh : |real Z.hi| ≤ (1+1/2^20)*V + (1+1/2^7)/2^24*X := by crunch
  have Zl : |real Z.lo| ≤ 1/2^21*V + 1/2^45*X := by crunch
  have Zh' : |real Z.hi| ≤ 2*X := by crunch
  have Zl' : |real Z.lo| ≤ X := by crunch
  have t4 := abs_add_le (real Z.lo) (real T.lo)
  obtain ⟨f3, d3⟩ := add_real g2 f2' (by crunch)
  have n3 := abs_near d3
  clear d3 a b
  generalize fadd Z.lo T.lo = L at *
  have Lh : |real L| ≤ 1/2^20*V + 1/2^43*X := by crunch
  have Lh' : |real L| ≤ 2*X := by crunch
  obtain ⟨k1, k2, -, a, b⟩ := fast_any g1 f3 (by crunch)
  exact ⟨k1, k2, by crunch, by crunch⟩

/-- A small pair is added to a word. -/
theorem addf_big {q : W} {A : ℝ} (h : Fit A r) (fq : finite q) (q1 : |real q| ≤ 2^20) (A1 : A ≤ |real q|/2^5) :
    Ok (asif_df_add_f r q) ∧ |dv (asif_df_add_f r q) - (dv r + real q)| ≤ 1.001/2^48*(|real q|+3*A) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have A0 := (abs_nonneg _).trans h3
  have q0 := abs_nonneg (real q)
  obtain ⟨o1, e1⟩ := two_real h1 fq (by crunch)
  have d0 : dv r + real q = (real r.hi + real q) + real r.lo := by unfold dv; ring
  rw [d0, ← e1]
  have t0 := abs_add_le (real r.hi) (real q)
  have t1 := abs_add_le (real r.hi + real q) (-real r.hi)
  rw [show real r.hi + real q + -real r.hi = real q by ring, abs_neg] at t1
  rw [← e1] at t0 t1
  unfold asif_df_add_f
  dsimp only
  clear e1 d0
  generalize asif_df_2sum r.hi q = S at *
  have p := parts_of o1
  have sm := o1.small
  have dS : dv S = real S.hi + real S.lo := rfl
  have t2 := abs_add_le (real S.hi) (real S.lo)
  rw [← dS] at t2
  have t3 := abs_add_le (real S.lo) (real r.lo)
  obtain ⟨f1, e⟩ := add_real o1.lo h2 (by crunch)
  have n1 := abs_near e
  generalize fadd S.lo r.lo = L at *
  have Sh : |real S.hi| ≤ (1+1/2^22)*(|real q|+A) := by crunch
  have Sl : |real S.lo| ≤ (1+1/2^21)/2^24*(|real q|+A) := by crunch
  have Lh : |real L| ≤ (1+1/2^20)/2^24*(|real q|+A) + (1+1/2^8)/2^24*A := by crunch
  have t4 := abs_add_le (real S.hi) (real L)
  obtain ⟨o2, e2⟩ := fast_real o1.hi f1 (by crunch) (by crunch)
  refine ⟨o2, ?_⟩
  rw [e2, show real S.hi + real L - (dv S + real r.lo) = real L - (real S.lo + real r.lo) by rw [dS]; ring]
  crunch

/-! ### Powers of two -/

theorem pow_word {e : W} (e1 : -70 ≤ e.toInt) (e2 : e.toInt ≤ 70) :
    finite (powWord e) ∧ val (powWord e) = 2^(149+e.toInt).toNat := by
  have all : ((List.range 141).all fun i => decide ((powWord (BitVec.ofInt 32 ((i:ℤ)-70))).toNat % 2^31 < F.inf ∧
      val (powWord (BitVec.ofInt 32 ((i:ℤ)-70))) = 2^(149+((i:ℤ)-70)).toNat)) = true := by decide +kernel
  have h := of_decide_eq_true (List.all_eq_true.mp all (e.toInt+70).toNat (List.mem_range.mpr (by omega)))
  rwa [show (((e.toInt+70).toNat : ℕ) : ℤ)-70 = e.toInt by omega, BitVec.ofInt_toInt] at h

/-- A product with a power of two. It is exact unless both factors are small. -/
theorem mul_pow {a w : W} {k : ℤ} (fa : finite a) (fw : finite w) (vw : val w = 2^(149+k).toNat) (hi : |real a| ≤ 2^20)
    (k1 : -70 ≤ k) (k2 : k ≤ 70) : finite (fmul a w) ∧ |real (fmul a w) - real a*2^k| ≤ 1/2^79 ∧
      (1/2^55 ≤ |real a| → real (fmul a w) = real a*2^k) := by
  have T : (0:ℝ) < 2^149 := by positivity
  have r : |real a| = ((val a).natAbs : ℝ)/2^149 := by unfold real; rw [abs_div, abs_of_pos T, abs_int]
  obtain ⟨m, s, e, m1, m2, s1⟩ := mantissa fa
  by_cases h : 0 ≤ (s:ℤ)+k
  · have s3 : s ≤ 146 := by
      apply Nat.le_of_not_lt
      intro lt
      have : 2^23*2^147 ≤ m*2^s := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
      rw [r, div_le_iff₀ T] at hi
      have : ((val a).natAbs : ℝ) ≤ ((2^169 : ℕ) : ℝ) := hi.trans (by norm_num)
      have : (val a).natAbs ≤ 2^169 := by exact_mod_cast this
      omega
    obtain ⟨c, hc, cm⟩ : ∃ c : ℤ, val a = c*2^s ∧ c.natAbs = m := by
      have e' : ((m*2^s : ℕ) : ℤ) = (m:ℤ)*2^s := by push_cast; rfl
      rcases Int.natAbs_eq (val a) with h | h
      · exact ⟨m, by rw [h, e, e'], Int.natAbs_natCast m⟩
      · exact ⟨-m, by rw [h, e, e']; ring, by rw [Int.natAbs_neg, Int.natAbs_natCast]⟩
    have split : (2:ℤ)^s*2^(149+k).toNat = 2^((s:ℤ)+k).toNat*2^149 := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    obtain ⟨f, v⟩ := mul_exact (y := c*2^((s:ℤ)+k).toNat) fa fw (by rw [hc, vw, mul_assoc, split]; ring)
      (fits_of m ((s:ℤ)+k).toNat (by rw [Int.natAbs_mul, cm, Int.natAbs_pow]; rfl) (by omega) (by omega))
    have g : real (fmul a w) = real a*2^k := by
      change real (mul a w) = _
      unfold real
      rw [v, hc]
      push_cast
      have z : (2:ℝ)^((s:ℤ)+k).toNat = 2^s*2^k := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; omega
      rw [z]; ring
    exact ⟨f, by rw [g, _root_.sub_self, abs_zero]; positivity, fun _ => g⟩
  · have small : (val a).natAbs ≤ 2^93 := by
      rw [e]
      calc m*2^s ≤ 2^24*2^69 := Nat.mul_le_mul m1.le (Nat.pow_le_pow_right (by decide) (by omega))
        _ = _ := by norm_num
    have small : |real a| ≤ 1/2^56 := by
      rw [r, div_le_iff₀ T]
      have : ((val a).natAbs : ℝ) ≤ ((2^93 : ℕ) : ℝ) := by exact_mod_cast small
      exact this.trans (by norm_num)
    have rw' : real w = 2^k := by
      unfold real
      rw [vw, div_eq_iff T.ne']
      push_cast
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; omega
    have w1 : (2:ℝ)^k ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    have p : |real a*2^k| ≤ 1/2^56 := by
      rw [abs_mul, abs_of_pos (show (0:ℝ) < 2^k by positivity)]
      exact (mul_le_mul small w1 (by positivity) (by positivity)).trans (by norm_num)
    obtain ⟨f, g⟩ := mul_real fa fw (by rw [rw']; exact p.trans (by norm_num))
    rw [rw'] at g
    refine ⟨f, by crunch, fun h => absurd (h.trans small) (by norm_num)⟩

/-- A pair times a power of two. -/
theorem lift_fit {e : W} {A K : ℝ} (h : Fit A r) (A1 : A ≤ 2^20) (e1 : -70 ≤ e.toInt) (e2 : e.toInt ≤ 70) (hK : (2:ℝ)^e.toInt = K) :
    Fit (A*K+1/2^54) (lift r e) ∧ |dv (lift r e) - dv r*K| ≤ 1/2^78 := by
  obtain ⟨fw, vw⟩ := pow_word e1 e2
  have K0 : 0 < K := by rw [← hK]; positivity
  have A0 := (abs_nonneg _).trans h.big
  have lo1 : |real r.lo| ≤ 2^20 := h.small.trans (by linarith)
  obtain ⟨f1, a1, -⟩ := mul_pow h.hi fw vw (h.big.trans A1) e1 e2
  obtain ⟨f2, a2, -⟩ := mul_pow h.lo fw vw lo1 e1 e2
  rw [hK] at a1 a2
  have b1 : |real r.hi*K| ≤ A*K := by rw [abs_mul, abs_of_pos K0]; exact mul_le_mul_of_nonneg_right h.big K0.le
  have b2 : |real r.lo*K| ≤ (1+1/2^9)/2^24*(A*K) := by
    rw [abs_mul, abs_of_pos K0, ← mul_assoc]; exact mul_le_mul_of_nonneg_right h.small K0.le
  have n1 := abs_near a1
  have n2 := abs_near a2
  refine ⟨⟨f1, f2, ?_, ?_⟩, ?_⟩
  · change |real (fmul r.hi (powWord e))| ≤ _
    norm_num [-abs_mul] at *; linarith
  · change |real (fmul r.lo (powWord e))| ≤ _
    norm_num [-abs_mul] at *; linarith
  · have t := abs_add_le (real (fmul r.hi (powWord e)) - real r.hi*K) (real (fmul r.lo (powWord e)) - real r.lo*K)
    rw [show real (fmul r.hi (powWord e)) - real r.hi*K + (real (fmul r.lo (powWord e)) - real r.lo*K) = dv (lift r e) - dv r*K by
      unfold lift dv; ring] at t
    norm_num [-abs_mul] at *; linarith

/-- The exponent of a power of two between two others. -/
theorem pow_range {k a b : ℤ} (lo : (2:ℝ)^a < 2^k) (hi : (2:ℝ)^k < 2^b) : a < k ∧ k < b :=
  ⟨(zpow_lt_zpow_iff_right₀ (by norm_num)).mp lo, (zpow_lt_zpow_iff_right₀ (by norm_num)).mp hi⟩

/-! ### Constants and the exponential -/

theorem half_near : finite halfSpi.hi ∧ finite halfSpi.lo ∧ Fit 0.8863 halfSpi ∧ |dv halfSpi - √π/2| ≤ 1/2^50 ∧ 0.886 ≤ √π/2 ∧ √π/2 ≤ 0.8863 := by
  have v1 : val halfSpi.hi = 14868421*2^125 := by decide +kernel
  have v2 : val halfSpi.lo = -(14987529*2^100) := by decide +kernel
  have r1 : real halfSpi.hi = 14868421/2^24 := by unfold real; rw [v1]; push_cast; norm_num
  have r2 : real halfSpi.lo = -(14987529/2^49) := by unfold real; rw [v2]; push_cast; norm_num
  have p1 := pi_gt_d20
  have p2 := pi_lt_d20
  have d : dv halfSpi = 14868421/2^24 - 14987529/2^49 := by unfold dv; rw [r1, r2]; ring
  have lo : 2*(dv halfSpi - 1/2^50) ≤ √π := le_sqrt_of_sq_le (by rw [d]; linarith)
  have hi : √π ≤ 2*(dv halfSpi + 1/2^50) := sqrt_le_iff.mpr ⟨by rw [d]; norm_num, by rw [d]; linarith⟩
  have f1 : finite halfSpi.hi := by unfold finite; decide +kernel
  have f2 : finite halfSpi.lo := by unfold finite; decide +kernel
  refine ⟨f1, f2, ⟨f1, f2, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [r1, abs_of_pos (by norm_num)]; norm_num
  · rw [r2, abs_neg, abs_of_pos (by norm_num)]; norm_num
  · rw [abs_le]; constructor <;> linarith
  · rw [d] at lo; linarith
  · rw [d] at hi; linarith

/-- `exp_core` for the pair of results. -/
theorem core_pair {a : DF} {e : ℕ} {t : ℝ} (va : Exp.Valid a e) (ve : dv a = t) :
    Ok (asif_exp_df_scaled a).1 ∧ (asif_exp_df_scaled a).2.toInt.natAbs ≤ 512 ∧
    |dv (asif_exp_df_scaled a).1 - exp t*(2:ℝ)^(-(asif_exp_df_scaled a).2.toInt)| ≤
      (17 + 5*2^e)/2^48*(exp t*(2:ℝ)^(-(asif_exp_df_scaled a).2.toInt)) ∧
    0.98 ≤ exp t*(2:ℝ)^(-(asif_exp_df_scaled a).2.toInt) ∧ exp t*(2:ℝ)^(-(asif_exp_df_scaled a).2.toInt) ≤ 2.02 := by
  have core := exp_core va
  rw [← ve]
  generalize asif_exp_df_scaled a = r at *
  obtain ⟨w, k⟩ := r
  dsimp only at core ⊢
  exact ⟨ok_norm core.1, core.2⟩

/-- `exp (y^2)` as `G*2^k`. -/
theorem exp_sq {e : ℕ} (fy : finite y) (y0 : 1/2^30 ≤ real y) (he : e ≤ 7) (h : real y^2 ≤ 2^e*(1-1/2^24)) :
    ∃ G : ℝ, Ok (expSq y).1 ∧ exp (real y^2) = G*2^(expSq y).2.toInt ∧ 0.98 ≤ G ∧ G ≤ 2.02 ∧
      |dv (expSq y).1 - G| ≤ (17+5*2^e)/2^48*G ∧ (expSq y).2.toInt.natAbs ≤ 512 := by
  obtain ⟨va, ve⟩ := Erfcx.sq_valid fy y0 he h
  obtain ⟨o, k1, ew, g0, g1⟩ := core_pair va ve
  unfold expSq
  refine ⟨exp (real y^2)*(2:ℝ)^(-(asif_exp_df_scaled (asif_df_2prod y y)).2.toInt), o, ?_, g0, g1, ew, k1⟩
  rw [mul_assoc, ← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero, mul_one]

/-! ### Halley's step in double words -/

theorem halley_code {c κ : ℝ} (h : Fit (real y/2^15) d) (fy : finite y) (y0 : 1/2^16 ≤ real y) (y1 : real y ≤ 103/10)
    (hd : |dv d - c| ≤ κ) (hc : |c| ≤ real y/2^15) :
    Nearest (dv (halley d y)) (fadd (halley d y).hi (halley d y).lo) ∧ Ok (halley d y) ∧
      |dv (halley d y) - (real y + (c + real y*c^2))| ≤ 1.007*κ + 1.002/2^48*real y := by
  have one : real 0x3f800000#32 = 1 := real_one
  have f1 : finite 0x3f800000#32 := by unfold finite; decide +kernel
  have sz := h.size.1
  unfold halley
  have hx : |real y| = real y := abs_of_pos (by linarith [show (0:ℝ) < 1/2^16 by positivity])
  generalize hy : real y = x at *
  have x0 : 0 < x := by linarith [show (0:ℝ) < 1/2^16 by positivity]
  have xx : 1/2^32 ≤ x*x := by
    calc (1:ℝ)/2^32 = 1/2^16*(1/2^16) := by norm_num
      _ ≤ _ := mul_le_mul y0 y0 (by positivity) x0.le
  have xx' : x*x ≤ 10.3*x := by gcongr; linarith
  have Ax : x/2^15*x = x*x/2^15 := by ring
  obtain ⟨F1, E1⟩ := mulf_fit (Q := x) h fy (by rw [hy]; exact hx.le) (by rw [Ax]; linarith) (by rw [Ax]; linarith)
  rw [Ax] at F1
  rw [Ax, hy] at E1
  generalize asif_df_mul_f d y = t1 at *
  obtain ⟨o2, E2⟩ := addf_big F1 f1 (by rw [one]; norm_num) (by rw [one, abs_one]; linarith)
  rw [one, abs_one] at E2
  generalize asif_df_add_f t1 0x3f800000#32 = t2 at *
  -- The factor `1 + d*y`.
  have dx : |dv d*x| ≤ (1+1/2^23)*(x*x/2^15) := by
    rw [abs_mul, abs_of_pos x0]
    calc |dv d| *x ≤ (1+1/2^23)*(x/2^15)*x := by gcongr
      _ = _ := by ring
  have a1 := abs_add_le (dv t2 - (dv t1 + 1)) (dv t1 - dv d*x)
  rw [show dv t2 - (dv t1 + 1) + (dv t1 - dv d*x) = dv t2 - (1 + dv d*x) by ring] at a1
  have a2 : |dv t2 - (1 + dv d*x)| ≤ 1.02/2^48 := by crunch
  have a3 := abs_add_le (dv t2 - (1 + dv d*x)) (1 + dv d*x)
  have a4 := abs_add_le 1 (dv d*x)
  rw [sub_add_cancel] at a3
  rw [abs_one] at a4
  have p2 := (parts_of o2).1
  have F2 : Fit 1.01 t2 := (Erf.Ok.fit o2).mono (by crunch)
  obtain ⟨F3, E3⟩ := mul_fit h F2 (by linarith) (by linarith)
  generalize asif_df_mul d t2 = t3 at *
  obtain ⟨o4, E4⟩ := addf_big F3 fy (by rw [hy, hx]; linarith) (by rw [hy, hx]; linarith)
  rw [hy, hx] at E4
  generalize asif_df_add_f t3 y = V at *
  -- The error of the product and of the argument.
  have b1 : |dv d*(dv t2 - (1 + dv d*x))| ≤ (1+1/2^23)*(x/2^15)*(1.02/2^48) := by
    rw [abs_mul]; exact mul_le_mul sz a2 (abs_nonneg _) (by positivity)
  have b2 : |x*((dv d - c)*(dv d + c))| ≤ 0.0067*κ := by
    have s1 := abs_add_le (dv d) c
    have s2 : |dv d + c| ≤ 2.001*(x/2^15) := by linarith
    have k0 := (abs_nonneg _).trans hd
    rw [abs_mul, abs_mul, abs_of_pos x0]
    calc x*(|dv d - c| * |dv d + c|) ≤ x*(κ*(2.001*(x/2^15))) := by gcongr
      _ = κ*(2.001/2^15*(x*x)) := by ring
      _ ≤ κ*(2.001/2^15*(10.3*10.3)) := by gcongr <;> linarith
      _ ≤ κ*0.0067 := by gcongr; norm_num
      _ = _ := by ring
  have key : dv V - (x + (c + x*c^2)) = (dv V - (dv t3 + x)) + (dv t3 - dv d*dv t2) + dv d*(dv t2 - (1 + dv d*x)) + (dv d - c) +
      x*((dv d - c)*(dv d + c)) := by ring
  have t := abs_add_le (dv V - (dv t3 + x) + (dv t3 - dv d*dv t2) + dv d*(dv t2 - (1 + dv d*x)) + (dv d - c)) (x*((dv d - c)*(dv d + c)))
  have t' := abs_add_le (dv V - (dv t3 + x) + (dv t3 - dv d*dv t2) + dv d*(dv t2 - (1 + dv d*x))) (dv d - c)
  have t'' := abs_add_le (dv V - (dv t3 + x) + (dv t3 - dv d*dv t2)) (dv d*(dv t2 - (1 + dv d*x)))
  have t''' := abs_add_le (dv V - (dv t3 + x)) (dv t3 - dv d*dv t2)
  rw [← key] at t
  have fin : |dv V - (x + (c + x*c^2))| ≤ 1.007*κ + 1.002/2^48*x := by
    have k0 := (abs_nonneg _).trans hd
    clear key a1 a2 a3 a4 dx p2 xx xx' Ax E1 E2 F1 F2 F3 h hc sz
    generalize x*((dv d - c)*(dv d + c)) = P1 at *
    generalize dv d*(dv t2 - (1 + dv d*x)) = P2 at *
    generalize dv t3 - dv d*dv t2 = P3 at *
    generalize dv V - (dv t3 + x) = P4 at *
    generalize dv V - (x + (c + x*c^2)) = P5 at *
    generalize dv d - c = P6 at *
    linarith
  refine ⟨Erff.sum_nearest o4.hi o4.lo ?_, o4, fin⟩
  -- The sum is positive.
  have t3s := F3.size.1
  have E4 := abs_le.mp E4
  have t3s := abs_le.mp t3s
  norm_num [-abs_mul, -abs_nonneg] at *; linarith

/-! ### The correction of the tail -/

/-- `2/√π*mills 2 y` is `erfcx y`. This is its lower bound. -/
theorem erfcx_low {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 83/8) : 1/21 ≤ erfcx x := by
  rw [erfcx_mills]
  have a := Erf.factor_ge
  have b := mills_low h0 h1
  have := mul_le_mul a b (by norm_num) (by linarith)
  linarith

attribute [local irreducible] fadd fsub fmul fmaf fneg fdiv flt ofInt asif_df_add asif_df_add_f asif_df_mul asif_df_mul_f
  asif_df_2prod asif_df_2sum asif_df_div in
theorem erfcx_frac (h : flt y 0x41200000#32 = false) : asif_eval_erfcx_pos_df y = AsIf.Erfcx.fracPair y := by
  unfold asif_eval_erfcx_pos_df
  rw [h, Bool.cond_false]
  rfl

theorem ten : finite 0x41200000#32 ∧ real 0x41200000#32 = 10 := by
  refine ⟨by unfold finite; decide +kernel, ?_⟩
  unfold real; rw [show val 0x41200000#32 = 10*2^149 by decide +kernel]; norm_num

/-- The approximation of `erfcx` in the code. -/
theorem erfcx_code (fy : finite y) (y0 : 3/2 ≤ real y) (y1 : real y ≤ 103/10) : Ok (asif_eval_erfcx_pos_df y) ∧
    |dv (asif_eval_erfcx_pos_df y) - erfcx (real y)| ≤ 26.5/2^48*erfcx (real y) ∧ erfcx (real y) ≤ 4/10 := by
  obtain ⟨-, -, -, le⟩ := Erfcx.ratio_value fy y0 (by linarith)
  have pos := erfcx_pos (real y)
  have b := lt_real fy ten.1
  rw [ten.2] at b
  rcases lt_or_ge (real y) 10 with c | c
  · obtain ⟨o, e, -, -⟩ := Erfcx.ratio_value fy y0 (by linarith)
    rw [erfcx_ratio (by rw [b]; exact decide_eq_true c)]
    exact ⟨o, e.trans (le_of_eq (by ring)), le⟩
  · obtain ⟨o, e, -, -⟩ := Erfcx.frac_value fy c (by linarith)
    rw [erfcx_frac (by rw [b]; exact decide_eq_false (by linarith))]
    refine ⟨o, e.trans ?_, le⟩
    push_cast; gcongr; norm_num

theorem neg_fit {A : ℝ} (h : Fit A r) : Fit A (neg2 r) ∧ dv (neg2 r) = -dv r := by
  refine ⟨⟨(fneg_finite _).mpr h.hi, (fneg_finite _).mpr h.lo, ?_, ?_⟩, ?_⟩
  · change |real (fneg r.hi)| ≤ _; rw [real_neg, abs_neg]; exact h.big
  · change |real (fneg r.lo)| ≤ _; rw [real_neg, abs_neg]; exact h.small
  · change real (fneg r.hi) + real (fneg r.lo) = _; rw [real_neg, real_neg]; unfold dv; ring

/-- A product with `√π/2`. -/
theorem half_mul {A D ε : ℝ} (h : Fit A d) (hd : |dv d - D| ≤ ε) (A0 : 1/2^50 ≤ A) (A1 : A ≤ 2^20) :
    Fit (0.88631*A) (asif_df_mul halfSpi d) ∧ |dv (asif_df_mul halfSpi d) - √π/2*D| ≤ √π/2*ε + 8/2^48*A := by
  obtain ⟨-, -, hf, he, h1, h2⟩ := half_near
  obtain ⟨g, e⟩ := mul_fit hf h (by linarith) (by linarith)
  refine ⟨g.mono (by linarith), ?_⟩
  have sz := h.size.1
  have t := abs_add_le (dv (asif_df_mul halfSpi d) - dv halfSpi*dv d) ((dv halfSpi - √π/2)*dv d)
  have t' := abs_add_le (dv (asif_df_mul halfSpi d) - dv halfSpi*dv d + (dv halfSpi - √π/2)*dv d) (√π/2*(dv d - D))
  rw [show dv (asif_df_mul halfSpi d) - dv halfSpi*dv d + (dv halfSpi - √π/2)*dv d + √π/2*(dv d - D) =
    dv (asif_df_mul halfSpi d) - √π/2*D by ring] at t'
  have a : |(dv halfSpi - √π/2)*dv d| ≤ 1/2^50*((1+1/2^23)*A) := by
    rw [abs_mul]; exact mul_le_mul he sz (abs_nonneg _) (by positivity)
  have b : |√π/2*(dv d - D)| ≤ √π/2*ε := by
    rw [abs_mul, abs_of_nonneg (by linarith)]; gcongr
  generalize √π/2 = S at *
  norm_num [-abs_mul] at *; linarith

/-- **The correction from `3/2` on.** -/
theorem far_near {m e : W} {q Δ : ℝ} {E : ℕ} (fy : finite y) (y0 : 3/2 ≤ real y) (y1 : real y ≤ 103/10) (he : E ≤ 7)
    (hs : real y^2 ≤ 2^E*(1-1/2^24)) (fm : finite m) (m1 : 1 ≤ real m) (m2 : real m < 2) (e1 : -200 ≤ e.toInt) (e2 : e.toInt ≤ 0)
    (hq : q = real m*2^e.toInt) (hD : |erfcx (real y) - q*exp (real y^2)| ≤ Δ) (Δ1 : Δ ≤ 1/2^16) :
    Fit (3.8*(Δ+1/2^22)) (farD y m e) ∧
      |dv (farD y m e) - √π/2*(erfcx (real y) - q*exp (real y^2))| ≤ (52+5*2^E)/2^48*(√π/2*erfcx (real y)) := by
  obtain ⟨oR, eR, hX⟩ := erfcx_code fy y0 y1
  have X0 := erfcx_low (show 0 < real y by linarith) (by linarith)
  obtain ⟨G, oG, hG, g1, g2, eG, k1⟩ := exp_sq fy (le_trans (by norm_num) y0) he hs
  have t7 : (2:ℝ)^E ≤ 2^7 := pow_le_pow_right₀ (by norm_num) he
  have t0 : (0:ℝ) ≤ 2^E := by positivity
  unfold farD
  generalize asif_eval_erfcx_pos_df y = R at *
  generalize (expSq y).1 = w at *
  generalize (expSq y).2 = k at *
  generalize erfcx (real y) = X at *
  have sum : (e+k).toInt = e.toInt + k.toInt := by rw [BitVec.toInt_add, Int.bmod_eq_of_le] <;> omega
  obtain ⟨Y, hY⟩ : ∃ Y, Y = q*exp (real y^2) := ⟨_, rfl⟩
  have Y2 : Y = real m*G*2^(e+k).toInt := by
    rw [hY, hq, hG, sum, zpow_add₀ (by norm_num)]; ring
  rw [← hY] at hD ⊢
  have D' := abs_le.mp hD
  have mG0 : 0.98 ≤ real m*G := by nlinarith
  have mG1 : real m*G ≤ 4.04 := by
    calc real m*G ≤ 2*2.02 := by gcongr
      _ = _ := by norm_num
  have K0 : (0:ℝ) < 2^(e+k).toInt := by positivity
  obtain ⟨lo, hi⟩ : (-8:ℤ) < (e+k).toInt ∧ (e+k).toInt < 1 := by
    refine pow_range ?_ ?_
    · by_contra n
      have : real m*G*2^(e+k).toInt ≤ 4.04*2^(-8:ℤ) := mul_le_mul mG1 (not_lt.mp n) K0.le (by norm_num)
      rw [← Y2] at this
      linarith
    · by_contra n
      have : 0.98*2^(1:ℤ) ≤ real m*G*2^(e+k).toInt := mul_le_mul mG0 (not_lt.mp n) (by positivity) (by linarith)
      rw [← Y2] at this
      linarith
  have K1 : (2:ℝ)^(e+k).toInt ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  obtain ⟨K, hK⟩ : ∃ K, (2:ℝ)^(e+k).toInt = K := ⟨_, rfl⟩
  rw [hK] at Y2 K0 K1
  -- The product `exp (y^2)*m`.
  have G0 : 0 < G := by linarith
  have eG' : |dv w - G| ≤ 1/2^38*G := by
    refine eG.trans (mul_le_mul_of_nonneg_right ?_ G0.le)
    rw [div_le_iff₀ (by positivity)]; norm_num at t7 ⊢; linarith
  have wG : |dv w| ≤ (1+1/2^38)*G := by have := abs_near eG'; rw [abs_of_pos G0] at this; linarith
  have Fw : Fit ((1+1/2^20)*G) w := (Erf.Ok.fit oG).mono (by have := (parts_of oG).1; linarith)
  have m0 : 0 < real m := by linarith
  have sz : (1+1/2^20)*G*real m = (1+1/2^20)*(real m*G) := by ring
  obtain ⟨F1, E1⟩ := mulf_fit (Q := real m) Fw fm (abs_of_pos m0).le (by rw [sz]; linarith) (by rw [sz]; linarith)
  rw [sz] at F1 E1
  have E1' : |dv (asif_df_mul_f w m) - G*real m| ≤ (19.02+5*2^E)/2^48*(real m*G) := by
    have t := abs_add_le (dv (asif_df_mul_f w m) - dv w*real m) ((dv w - G)*real m)
    rw [show dv (asif_df_mul_f w m) - dv w*real m + (dv w - G)*real m = dv (asif_df_mul_f w m) - G*real m by ring] at t
    have a : |(dv w - G)*real m| ≤ (17+5*2^E)/2^48*(real m*G) := by
      rw [abs_mul, abs_of_pos m0]
      calc |dv w - G| *real m ≤ (17+5*2^E)/2^48*G*real m := by gcongr
        _ = _ := by ring
    refine t.trans ((add_le_add E1 a).trans ?_)
    rw [← sub_nonneg, show (19.02+5*2^E)/2^48*(real m*G) - ((2+1/2^6)/2^48*((1+1/2^20)*(real m*G)) + (17+5*2^E)/2^48*(real m*G)) =
      (0.02-1/2^6-(2+1/2^6)/2^20)/2^48*(real m*G) by ring]
    have : 0 ≤ real m*G := by linarith
    have : (0:ℝ) ≤ (0.02-1/2^6-(2+1/2^6)/2^20)/2^48 := by norm_num
    positivity
  generalize asif_df_mul_f w m = P1 at *
  obtain ⟨F2, E2⟩ := lift_fit F1 (by linarith) (by omega) (by omega) hK
  have Yb : real m*G*K = Y := Y2.symm
  have F2 : Fit ((1+1/2^18)*Y+1/2^54) (lift P1 (e+k)) := F2.mono (by
    rw [show (1+1/2^20)*(real m*G)*(1+1/2^19)*K = (1+1/2^20)*(1+1/2^19)*(real m*G*K) by ring, Yb]
    have : 0 ≤ Y := by linarith
    linarith)
  have E2' : |dv (lift P1 (e+k)) - Y| ≤ (19.02+5*2^E)/2^48*Y + 1/2^78 := by
    have t := abs_add_le (dv (lift P1 (e+k)) - dv P1*K) ((dv P1 - G*real m)*K)
    rw [show dv (lift P1 (e+k)) - dv P1*K + (dv P1 - G*real m)*K = dv (lift P1 (e+k)) - Y by rw [← Yb]; ring] at t
    have a : |(dv P1 - G*real m)*K| ≤ (19.02+5*2^E)/2^48*Y := by
      rw [abs_mul, abs_of_pos K0, ← Yb, ← mul_assoc]; gcongr
    linarith
  generalize lift P1 (e+k) = P at *
  -- The difference.
  obtain ⟨F3, v3⟩ := neg_fit F2
  have FR : Fit ((1+1/2^20)*X) R := (Erf.Ok.fit oR).mono (by
    have a := (parts_of oR).1
    have b := abs_near eR
    rw [abs_of_pos (show 0 < X by linarith)] at b
    linarith)
  have Rl := FR.small
  have Pl := F3.small
  have tY : (2:ℝ)^E*Y ≤ 2^E*X + 1/2^9 := by
    have a : (2:ℝ)^E*(Y-X) ≤ 2^7*(1/2^16) :=
      (mul_le_mul_of_nonneg_left (show Y-X ≤ 1/2^16 by linarith) t0).trans (by gcongr)
    linarith
  have tX : (2:ℝ)^E*X ≤ 2^7*(4/10) := by gcongr
  have Ye : (19.02+5*2^E)/2^48*Y = (19.02*Y+5*(2^E*Y))/2^48 := by ring
  rw [Ye] at E2'
  have w1 : |real R.hi + real (neg2 P).hi| ≤ Δ + 1/2^23 := by
    have a := abs_add_le (dv R - X) (-(dv P - Y))
    have b := abs_add_le (dv R - X + -(dv P - Y)) (X - Y)
    have c := abs_add_le (dv R - X + -(dv P - Y) + (X - Y)) (-real R.lo)
    have d := abs_add_le (dv R - X + -(dv P - Y) + (X - Y) + -real R.lo) (-real (neg2 P).lo)
    have v3' : real (neg2 P).hi + real (neg2 P).lo = -dv P := v3
    rw [show dv R - X + -(dv P - Y) + (X - Y) + -real R.lo + -real (neg2 P).lo = real R.hi + real (neg2 P).hi by
      have : dv R = real R.hi + real R.lo := rfl
      linarith] at d
    rw [abs_neg] at a c d
    linarith
  have F4 := add_small FR F3 (by linarith) w1
  obtain ⟨-, E4⟩ := add_fit FR F3 (by linarith) (by linarith)
  rw [v3] at E4
  generalize asif_df_add R (neg2 P) = d at *
  have E5 : |dv d - (X - Y)| ≤ (51.8+5*2^E)/2^48*X := by
    have a := abs_add_le (dv d - (dv R + -dv P)) (dv R - X)
    have b := abs_add_le (dv d - (dv R + -dv P) + (dv R - X)) (-(dv P - Y))
    rw [abs_neg, show dv d - (dv R + -dv P) + (dv R - X) + -(dv P - Y) = dv d - (X - Y) by ring] at b
    rw [show (51.8+5*2^E)/2^48*X = (51.8*X+5*(2^E*X))/2^48 by ring]
    clear w1 F4 F3 F2 FR F1 E1 E1' Rl Pl
    norm_num [-abs_nonneg] at *; linarith
  have D0 := (abs_nonneg _).trans hD
  have F5 : Fit (4.2*(Δ+1/2^22)) d := F4.mono (by linarith)
  obtain ⟨F6, E6⟩ := half_mul F5 E5 (by linarith) (by linarith)
  refine ⟨F6.mono (by linarith), E6.trans ?_⟩
  have s1 := half_near.2.2.2.2.1
  have : 8/2^48*(4.2*(Δ+1/2^22)) ≤ 0.2/2^48*(√π/2*X) := by
    have : 0.886*(1/21) ≤ √π/2*X := by gcongr
    linarith
  rw [show (52+5*2^E)/2^48*(√π/2*X) = √π/2*((51.8+5*2^E)/2^48*X) + 0.2/2^48*(√π/2*X) by ring]
  linarith

/-! ### `erf` in the code -/

/-- Below 1/2. -/
theorem erf_head (fy : finite y) (y0 : 1/2^26 ≤ real y) (y1 : real y < 1/2) : Fit (125/100*real y) (erfOf y) ∧
    |dv (erfOf y) - erf (real y)| ≤ 7.5/2^48*real y ∧ 1.02*real y ≤ erf (real y) ∧ erf (real y) ≤ 1.15*real y := by
  have half : finite 0x3f000000#32 ∧ real 0x3f000000#32 = 1/2 := by
    refine ⟨by unfold finite; decide +kernel, ?_⟩
    unfold real; rw [show val 0x3f000000#32 = 2^148 by decide +kernel]; norm_num
  have b := lt_real fy half.1
  rw [half.2, decide_eq_true y1] at b
  unfold erfOf
  rw [b, Bool.cond_true]
  have top : real y ≤ 1/2*(1-1/2^24) := by
    have v1 := y1
    unfold real at v1 ⊢
    rw [div_lt_iff₀ (by positivity)] at v1
    have v : val y < 2^148 := by
      have : (val y : ℝ) < ((2^148 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    obtain ⟨m, s, e, m1, m2, -⟩ := mantissa fy
    have pos : 0 < val y := by
      have : 0 < real y := lt_of_lt_of_le (by positivity) y0
      unfold real at this
      have := (div_pos_iff_of_pos_right (show (0:ℝ) < 2^149 by positivity)).mp this
      exact_mod_cast this
    have k : (val y).natAbs ≤ (2^24-1)*2^124 := by
      rw [e]
      rcases Nat.lt_or_ge s 125 with c | c
      · exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
      · have : 2^23*2^125 ≤ m*2^s := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) c)
        omega
    have k : val y ≤ (2^24-1)*2^124 := by omega
    have k : (val y : ℝ) ≤ (2^24-1)*2^124 := by exact_mod_cast k
    rw [div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨F, e, l, u⟩ := Erfcx.head_near' (neg := false) fy fy rfl y0 top
  refine ⟨F, ?_, l, u⟩
  have e : |dv (AsIf.Erfc.headProd y y) - erf (real y)| ≤ real y*(30635/2^60) := by
    simpa [Erfcf.sg, sub_eq_add_neg] using e
  change |dv (headSum y) - erf (real y)| ≤ _ at e
  linarith

/-- From 1/2 to 3/2. -/
theorem erf_seg (fy : finite y) (y0 : 1/2 ≤ real y) (y1 : real y < 3/2) : Ok (erfOf y) ∧
    |dv (erfOf y) - erf (real y)| ≤ 5.1/2^48 ∧ 0.52 ≤ erf (real y) ∧ erf (real y) ≤ 0.9662 := by
  have half : finite 0x3f000000#32 ∧ real 0x3f000000#32 = 1/2 := by
    refine ⟨by unfold finite; decide +kernel, ?_⟩
    unfold real; rw [show val 0x3f000000#32 = 2^148 by decide +kernel]; norm_num
  have b := lt_real fy half.1
  rw [half.2, decide_eq_false (by linarith)] at b
  unfold erfOf
  rw [b, Bool.cond_false]
  obtain ⟨s, hs, a1, a2⟩ : ∃ s : ℕ, s ≤ 1 ∧ ((s:ℝ)+1)/2 ≤ real y ∧ real y < ((s:ℝ)+2)/2 := by
    rcases lt_or_ge (real y) 1 with c | c
    · exact ⟨0, by omega, by push_cast; linarith, by push_cast; linarith⟩
    · exact ⟨1, by omega, by push_cast; linarith, by push_cast; linarith⟩
  have s6 : s ≤ 6 := by omega
  obtain ⟨lo, hi⟩ := Erfcx.seg_range a1 a2
  obtain ⟨-, -, sum⟩ := Erff.seg_sum s6 fy lo hi
  have fit := AsIf.Erf.seg_ok s s6
  have len := AsIf.Erf.seg_length s s6
  obtain ⟨w1, -, -⟩ := Erff.seg_room s s6
  have w1 : ((AsIf.Erf.segGap.getD s 0 : ℕ) : ℝ) + 2^36 ≤ (Erff.segGap'.getD s 0 : ℕ)*2^68 := by exact_mod_cast w1
  have near := Erf.seg_near fit s6 len (u := real y - (2*s+3)/4) (by rw [abs_le]; constructor <;> linarith)
  rw [show ((2*s+3)/4 + (real y - (2*s+3)/4) : ℝ) = real y by ring] at near
  have near : |Erf.poly (AsIf.Erf.segT s) (real y - (2*s+3)/4) - erf (real y)| ≤ (Erff.segGap'.getD s 0 : ℕ)/2^60 := by
    refine near.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc (((AsIf.Erf.segGap.getD s 0 : ℕ) : ℝ) + 2^36)*2^60 ≤ ((Erff.segGap'.getD s 0 : ℕ)*2^68)*2^60 := by gcongr
      _ = _ := by ring
  have errs : Erff.segGap'.getD s 0 + AsIf.Erf.segErr.getD s 0 ≤ 20849 := by interval_cases s <;> decide
  have errs : ((Erff.segGap'.getD s 0 : ℕ) : ℝ) + (AsIf.Erf.segErr.getD s 0 : ℕ) ≤ 20849 := by exact_mod_cast errs
  have low : 0.52 ≤ erf (real y) := le_trans (by norm_num) (Erfcf.erf_half.trans (Erf.erf_strictMono.monotone y0))
  have high : erf (real y) ≤ 0.9662 := (Erf.erf_strictMono.monotone y1.le).trans (Erfcx.erf_three'.trans (by norm_num))
  have t1 := abs_add_le (dv (segSum (segNo y) y) - Erf.poly (AsIf.Erf.segT s) (real y - (2*s+3)/4))
    (Erf.poly (AsIf.Erf.segT s) (real y - (2*s+3)/4) - erf (real y))
  rw [sub_add_sub_cancel] at t1
  have t1 : |dv (segSum (segNo y) y) - erf (real y)| ≤ 5.1/2^48 := by
    refine t1.trans ((add_le_add sum near).trans ?_)
    rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have near' := abs_le.mp near
  have k1 : ((Erff.segGap'.getD s 0 : ℕ) : ℝ)/2^60 ≤ 20849/2^60 := by
    have : (0:ℝ) ≤ (AsIf.Erf.segErr.getD s 0 : ℕ) := Nat.cast_nonneg _
    gcongr; linarith
  obtain ⟨z, pz⟩ := Erfcf.seg_pair s6 fy lo hi (by refine le_trans ?_ (le_abs_self _); linarith)
  exact ⟨(ok_of_pair pz).1, t1, low, high⟩

set_option linter.constructorNameAsVariable false in
/-- `erf (51/64) = 0.7402…` -/
theorem erf_mid : 0.74 ≤ erf (51/64) ∧ erf (51/64) ≤ 0.741 := by
  obtain ⟨a, b⟩ := abs_le.mp (AsIfReal.Erff.exact_near (g := 6) (m := 51) (by norm_num))
  have k : 740*((2^(AsIf.Erf.exactT 6) : ℕ) : ℤ) + 1000*((51*2^(AsIf.Erf.exactT 6-6-96) : ℕ) : ℤ) ≤
      1000*(((51 : ℕ) : ℤ)*eval (lineFrom (2*(6+2)) 89 AsIf.Erf.erfList) ((51*51 : ℕ) : ℤ)) := by decide +kernel
  have l : 1000*(((51 : ℕ) : ℤ)*eval (lineFrom (2*(6+2)) 89 AsIf.Erf.erfList) ((51*51 : ℕ) : ℤ)) +
      1000*((51*2^(AsIf.Erf.exactT 6-6-96) : ℕ) : ℤ) ≤ 741*((2^(AsIf.Erf.exactT 6) : ℕ) : ℤ) := by decide +kernel
  have k := (Int.cast_le (R := ℝ)).mpr k
  have l := (Int.cast_le (R := ℝ)).mpr l
  generalize ((51 : ℕ) : ℤ)*eval (lineFrom (2*(6+2)) 89 AsIf.Erf.erfList) ((51*51 : ℕ) : ℤ) = S at *
  generalize ((51*2^(AsIf.Erf.exactT 6-6-96) : ℕ) : ℤ) = R at *
  have P : (0:ℝ) < 2^(AsIf.Erf.exactT 6) := by positivity
  push_cast at k l a b
  generalize (2:ℝ)^(AsIf.Erf.exactT 6) = T at *
  have c : 0.74 ≤ (S:ℝ)/T - R/T := by rw [← sub_div, le_div_iff₀ P]; linarith
  have d : (S:ℝ)/T + R/T ≤ 0.741 := by rw [← add_div, div_le_iff₀ P]; linarith
  constructor
  · norm_num at a c ⊢; linarith
  · norm_num at b d ⊢; linarith

/-- `1 - P` in the code. -/
theorem one_less {P : DF} (o : Ok P) (p0 : 1/2 ≤ dv P) (p1 : dv P ≤ 0.98) : Ok (asif_df_add_f (neg2 P) 0x3f800000#32) ∧
    |dv (asif_df_add_f (neg2 P) 0x3f800000#32) - (1 - dv P)| ≤ 6100/2^60 := by
  have h := Erfcf.seg_last (neg := false) o p0 (by rw [Bool.cond_false]; exact p1)
  simp only [Bool.cond_false, Erfcf.sg, Erfcf.lastErr] at h
  obtain ⟨a, b⟩ := h
  refine ⟨a, ?_⟩
  rw [show 1 - dv P = 1 + -1*dv P by ring]
  have n : ((6100:ℕ):ℝ) = 6100 := by norm_num
  rw [n] at b
  exact b

/-- **The correction below `3/2`.** -/
theorem near_near {m e : W} {q Δ : ℝ} (fy : finite y) (y0 : 4/5 ≤ real y) (y1 : real y < 3/2) (fm : finite m) (m1 : 1 ≤ real m)
    (m2 : real m < 2) (e1 : -70 ≤ e.toInt) (e2 : e.toInt ≤ 0) (hq : q = real m*2^e.toInt)
    (hD : exp (real y^2)*|erfc (real y) - q| ≤ Δ) (Δ1 : Δ ≤ 1/2^18) :
    Fit (1/2^16) (nearD y m e) ∧
      |dv (nearD y m e) - √π/2*exp (real y^2)*(erfc (real y) - q)| ≤ 7.3/2^48*(√π/2*exp (real y^2)) := by
  obtain ⟨oE, eE, l1, l2⟩ := erf_seg fy (by linarith) y1
  have ysq : real y^2 ≤ 2^2*(1-1/2^24) := by nlinarith
  obtain ⟨G, oG, hG, g1, g2, eG, k1⟩ := exp_sq (e := 2) fy (le_trans (by norm_num) y0) (by norm_num) ysq
  have one : real 0x3f800000#32 = 1 := real_one
  have f1 : finite 0x3f800000#32 := by unfold finite; decide +kernel
  obtain ⟨fp, vp⟩ := pow_word e1 (by omega)
  obtain ⟨fq, -, eq⟩ := mul_pow fm fp vp (by rw [abs_of_pos (by linarith)]; linarith) e1 (by omega)
  have eq := eq (by rw [abs_of_pos (by linarith)]; linarith)
  rw [← hq] at eq
  have z1 : 1 ≤ exp (real y^2) := one_le_exp (sq_nonneg _)
  have z2 : exp (real y^2) ≤ 9.6 := by
    have s : real y^2 ≤ (3/2)^2 := pow_le_pow_left₀ (by linarith) y1.le 2
    have a : exp (real y^2) ≤ exp (9/4) := exp_le_exp.mpr (s.trans (by norm_num))
    have b : exp (9/4:ℝ) = exp 1*exp 1*exp (1/4) := by rw [← exp_add, ← exp_add]; norm_num
    have c := exp_one_lt_d9
    have d : exp (1/4:ℝ) ≤ 1.2985 := by
      have h := exp_one_lt_d9
      by_contra n
      have n := not_le.mp n
      have e : exp (1/4:ℝ)^4 = exp 1 := by rw [← exp_natCast_mul]; norm_num
      have : (1.2985:ℝ)^4 ≤ exp (1/4:ℝ)^4 := by gcongr
      linarith
    have p := exp_pos (1:ℝ)
    calc exp (real y^2) ≤ exp 1*exp 1*exp (1/4) := a.trans b.le
      _ ≤ 2.7182818286*2.7182818286*1.2985 := by gcongr
      _ ≤ _ := by norm_num
  unfold nearD
  have ec : erfc (real y) = 1 - erf (real y) := rfl
  -- `1 - erf y`
  have eE' := abs_le.mp eE
  obtain ⟨oC, eC⟩ := one_less oE (by linarith) (by linarith)
  generalize asif_df_add_f (neg2 (erfOf y)) 0x3f800000#32 = C at *
  generalize erfOf y = P at *
  have eC' : |dv C - erfc (real y)| ≤ 6.6/2^48 := by
    have t := abs_add_le (dv C - (1 - dv P)) (-(dv P - erf (real y)))
    rw [abs_neg, show dv C - (1 - dv P) + -(dv P - erf (real y)) = dv C - erfc (real y) by rw [ec]; ring] at t
    linarith
  generalize fmul m (powWord e) = q' at *
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = |erfc (real y) - q| := ⟨_, rfl⟩
  rw [← hδ] at hD
  have δ0 : 0 ≤ δ := by rw [hδ]; exact abs_nonneg _
  have δ1 : δ ≤ Δ := le_trans (le_mul_of_one_le_left δ0 z1) hD
  have c1 : erfc (real y) ≤ 0.26 := by
    rw [ec]
    have := erf_mid.1.trans (Erf.erf_strictMono.monotone (show (51:ℝ)/64 ≤ real y by linarith))
    linarith
  have c0 : 0 < erfc (real y) := Erf.erfc_pos _
  have Cp := parts_of oC
  have Cn := abs_near eC'
  rw [abs_of_pos c0] at Cn
  have D1 : |real C.hi + real (fneg q')| ≤ δ + 1/2^24 := by
    rw [real_neg, eq]
    have a := abs_add_le (dv C - erfc (real y)) (erfc (real y) - q)
    have b := abs_add_le (dv C - erfc (real y) + (erfc (real y) - q)) (-real C.lo)
    rw [abs_neg, show dv C - erfc (real y) + (erfc (real y) - q) + -real C.lo = real C.hi + -q by unfold dv; ring] at b
    rw [← hδ] at a
    linarith
  have q1 : |real (fneg q')| ≤ 1 := by
    rw [real_neg, abs_neg, eq]
    have a := abs_add_le (-(erfc (real y) - q)) (erfc (real y))
    rw [abs_neg, ← hδ, abs_of_pos c0, show -(erfc (real y) - q) + erfc (real y) = q by ring] at a
    linarith
  obtain ⟨F1, E1⟩ := addf_any (B := 0.2605) oC ((fneg_finite _).mpr fq) (by linarith) (by norm_num) D1
    (by linarith) (by linarith)
  rw [real_neg, eq] at E1
  generalize asif_df_add_f C (fneg q') = D at *
  have E1' : |dv D - (erfc (real y) - q)| ≤ 7.2/2^48 := by
    have t := abs_add_le (dv D - (dv C + -q)) (dv C - erfc (real y))
    rw [show dv D - (dv C + -q) + (dv C - erfc (real y)) = dv D - (erfc (real y) - q) by ring] at t
    linarith
  have F1 : Fit (δ+1/2^20) D := F1.mono (by linarith)
  -- The products.
  generalize (expSq y).1 = w at *
  generalize (expSq y).2 = k at *
  have G0 : 0 < G := by linarith
  have eG' : |dv w - G| ≤ 37/2^48*G := eG.trans (by gcongr; norm_num)
  have Fw : Fit (1.001*G) w := (Erf.Ok.fit oG).mono (by
    have := (parts_of oG).1
    have := abs_near eG'
    rw [abs_of_pos G0] at this
    linarith)
  obtain ⟨A, hA⟩ : ∃ A, A = δ+1/2^20 := ⟨_, rfl⟩
  rw [← hA] at F1
  have A0 : 1/2^20 ≤ A := by rw [hA]; linarith
  have A1 : A ≤ 1/2^17 := by rw [hA]; linarith
  have GA0 : 0.98*(1/2^20) ≤ G*A := mul_le_mul g1 A0 (by positivity) G0.le
  have GA1 : G*A ≤ 2.02*(1/2^17) := mul_le_mul g2 A1 (by linarith [show (0:ℝ) < 1/2^20 by positivity]) (by norm_num)
  have sz : 1.001*G*A = 1.001*(G*A) := by ring
  obtain ⟨F2, E2⟩ := mul_fit Fw F1 (by rw [sz]; linarith) (by rw [sz]; linarith)
  rw [sz] at F2 E2
  have E2' : |dv (asif_df_mul w D) - G*(erfc (real y) - q)| ≤ 7.2/2^48*G + 45/2^48*(G*A) := by
    have a := abs_add_le (dv (asif_df_mul w D) - dv w*dv D) ((dv w - G)*dv D)
    have b := abs_add_le (dv (asif_df_mul w D) - dv w*dv D + (dv w - G)*dv D) (G*(dv D - (erfc (real y) - q)))
    rw [show dv (asif_df_mul w D) - dv w*dv D + (dv w - G)*dv D + G*(dv D - (erfc (real y) - q)) =
      dv (asif_df_mul w D) - G*(erfc (real y) - q) by ring] at b
    have c : |(dv w - G)*dv D| ≤ 37/2^48*G*((1+1/2^23)*A) := by
      rw [abs_mul]; exact mul_le_mul eG' F1.size.1 (abs_nonneg _) (by positivity)
    have d : |G*(dv D - (erfc (real y) - q))| ≤ G*(7.2/2^48) := by
      rw [abs_mul, abs_of_pos G0]; gcongr
    rw [show 37/2^48*G*((1+1/2^23)*A) = 37/2^48*(1+1/2^23)*(G*A) by ring] at c
    norm_num [-abs_mul, -abs_nonneg] at *; linarith
  obtain ⟨F3, E3⟩ := half_mul (F2.mono (show _ ≤ 1.002*(G*A) by linarith)) E2' (by linarith)
    (by linarith)
  generalize asif_df_mul halfSpi (asif_df_mul w D) = d at *
  have K0 : (0:ℝ) < 2^k.toInt := by positivity
  obtain ⟨lo, hi⟩ : (-2:ℤ) < k.toInt ∧ k.toInt < 4 := by
    refine pow_range ?_ ?_
    · by_contra n
      have : G*2^k.toInt ≤ 2.02*2^(-2:ℤ) := mul_le_mul g2 (not_lt.mp n) K0.le (by norm_num)
      rw [← hG] at this
      linarith
    · by_contra n
      have : 0.98*2^(4:ℤ) ≤ G*2^k.toInt := mul_le_mul g1 (not_lt.mp n) (by positivity) G0.le
      rw [← hG] at this
      linarith
  obtain ⟨K, hK⟩ : ∃ K, (2:ℝ)^k.toInt = K := ⟨_, rfl⟩
  rw [hK] at hG K0
  obtain ⟨F4, E4⟩ := lift_fit F3 (by linarith) (by omega) (by omega) hK
  have ZA : exp (real y^2)*A ≤ 1/2^18 + 9.6/2^20 := by
    rw [hA, mul_add]
    have : exp (real y^2)*(1/2^20) ≤ 9.6*(1/2^20) := by gcongr
    linarith
  have eZ : G*A*K = exp (real y^2)*A := by rw [hG]; ring
  have s1 := half_near.2.2.2.2.1
  have s2 := half_near.2.2.2.2.2
  refine ⟨F4.mono ?_, ?_⟩
  · rw [show 0.88631*(1.002*(G*A))*K = 0.88631*1.002*(G*A*K) by ring, eZ]
    linarith
  · have t := abs_add_le (dv (lift d k) - dv d*K) ((dv d - √π/2*(G*(erfc (real y) - q)))*K)
    rw [show dv (lift d k) - dv d*K + (dv d - √π/2*(G*(erfc (real y) - q)))*K = dv (lift d k) - √π/2*exp (real y^2)*(erfc (real y) - q) by
      rw [hG]; ring] at t
    have a : |(dv d - √π/2*(G*(erfc (real y) - q)))*K| ≤ (√π/2*(7.2/2^48*G + 45/2^48*(G*A)) + 8/2^48*(1.002*(G*A)))*K := by
      rw [abs_mul, abs_of_pos K0]; gcongr
    rw [show (√π/2*(7.2/2^48*G + 45/2^48*(G*A)) + 8/2^48*(1.002*(G*A)))*K =
      7.2/2^48*(√π/2*(G*K)) + (√π/2*45+8*1.002)/2^48*(G*A*K) by ring, eZ, ← hG] at a
    have b : (√π/2*45+8*1.002)/2^48*(exp (real y^2)*A) ≤ (0.8863*45+8*1.002)/2^48*(1/2^18+9.6/2^20) := by gcongr
    have c : 0.886*1 ≤ √π/2*exp (real y^2) := mul_le_mul s1 z1 (by norm_num) (by linarith)
    generalize √π/2*exp (real y^2) = S at *
    norm_num [-abs_mul, -abs_nonneg] at *; linarith

end ErfInv
end AsIfReal
