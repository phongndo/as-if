import AsIfReal.LgammaLarge
import AsIfReal.LgammaFar

/-! The error of `asif_lgamma_pos_df` from `2^70` on, up to results next to the largest word. -/

namespace AsIfReal.Lgamma
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIf.Lgamma AsIfReal.Softsign AsIfReal.Stirling
open Real (log)
open scoped Real

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

variable {a b x : AsIf.MathCore.W} {r m : DF} {X : ℝ}

/-! ### Operations up to the largest word -/

theorem largest : value F.n 0x7f7fffff = (2^24-1)*2^253 := by decide +kernel

theorem add_top (ha : finite a) (hb : finite b) (h : |real a + real b| ≤ (2^24-1)*2^104) :
    finite (fadd a b) ∧ |real (fadd a b) - (real a + real b)| ≤ 1/2^24 * |real (fadd a b)| := by
  have sum : real a + real b = ((val a + val b : ℤ) : ℝ)/2^149 := by
    unfold real; push_cast; ring
  have fin : finite (fadd a b) := by
    refine (add_result ha hb).iff.mpr ?_
    rw [sum, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^149), div_le_iff₀ (by positivity), abs_int] at h
    have h : ((val a + val b).natAbs : ℝ) ≤ (((2^24-1)*2^253 : ℕ) : ℝ) := h.trans (le_of_eq (by push_cast; norm_num))
    have h : (val a + val b).natAbs ≤ (2^24-1)*2^253 := by exact_mod_cast h
    have m := round_mono F (d := 1) (e := 1) (a := (val a + val b).natAbs) (b := value F.n 0x7f7fffff) (by decide)
      (by decide) (by rw [largest]; omega)
    have e := round_exact F (d := 1) (by decide) (show 0x7f7fffff ≤ F.inf by decide)
    rw [Nat.one_mul] at e
    rw [e] at m
    unfold Overflow
    exact Nat.ne_of_lt (Nat.lt_of_le_of_lt m (by decide))
  refine ⟨fin, ?_⟩
  have e := rn_error (fadd_rn ha hb fin)
  have e : (2^24 * (val a + val b - val (fadd a b)).natAbs : ℝ) ≤ (val (fadd a b)).natAbs := by
    exact_mod_cast e
  rw [← abs_int, ← abs_int] at e
  rw [sum, abs_sub_comm]
  unfold real
  rw [← sub_div, abs_div, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^149)]
  push_cast at e ⊢
  rw [div_le_iff₀ (by positivity)]
  have p : (0:ℝ) < 2^149 := by positivity
  field_simp
  linarith

theorem mul_top (ha : finite a) (hb : finite b) (h : |real a * real b| ≤ (2^24-1)*2^104) :
    finite (fmul a b) ∧ |real (fmul a b) - real a * real b| ≤ 8388609/2^47 * |real a * real b| + 1/2^149 := by
  have unit : (Product.scale F : ℕ) = 2^149 := by decide +kernel
  have eq : ((val a * val b : ℤ) : ℚ)/2^298 = Real32.rv a * Real32.rv b := by
    unfold Real32.rv; push_cast; field_simp
  have eqR : ((val a * val b : ℤ) : ℝ) = real a * real b*2^298 := by
    unfold real; push_cast; field_simp
  have q := mul_result ha hb
  have fin : finite (fmul a b) := by
    refine q.iff.mpr ?_
    have h' := congrArg abs eqR
    rw [abs_int, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^298)] at h'
    have h'' : ((val a * val b).natAbs : ℝ) ≤ ((2^149*((2^24-1)*2^253) : ℕ) : ℝ) := by
      rw [h']
      refine (mul_le_mul_of_nonneg_right h (by positivity)).trans (le_of_eq ?_)
      push_cast; ring
    have h'' : (val a * val b).natAbs ≤ 2^149*((2^24-1)*2^253) := by exact_mod_cast h''
    have m := round_mono F (Product.positive F) (Product.positive F)
      (Nat.mul_le_mul_left (Product.scale F) (show (val a * val b).natAbs ≤ Product.scale F * value F.n 0x7f7fffff by rw [largest, unit]; exact h''))
    rw [round_exact F (Product.positive F) (by decide)] at m
    exact Nat.lt_of_le_of_lt m (show 0x7f7fffff < F.inf by decide)
  refine ⟨fin, ?_⟩
  have := close_abs (Real32.rounded_close (q.spec fin) (neg_abs_le _) (le_abs_self _))
  rw [eq] at this
  push_cast at this
  rw [AsIfReal.real_rv, AsIfReal.real_rv] at this
  unfold real at this ⊢
  exact this

theorem fast_top (ha : finite a) (hb : finite b) (h : |real a + real b| ≤ (2^24-1)*2^104) (order : |real b| ≤ |real a|) :
    Ok (asif_df_fast2sum a b) ∧ dv (asif_df_fast2sum a b) = real a + real b := by
  have := ok_of_pair (pair_fast ha hb (add_top ha hb h).1 (.inl (real_le_iff.mp order)))
  refine ⟨this.1, this.2.trans ?_⟩
  unfold real; push_cast; ring

theorem two_top (ha : finite a) (hb : finite b) (h : |real a + real b| ≤ (2^24-1)*2^104) (small : |real b| ≤ 2^100) :
    Ok (asif_df_2sum a b) ∧ dv (asif_df_2sum a b) = real a + real b := by
  obtain ⟨f, e⟩ := add_top ha hb h
  have g := add_real f (finite_neg ha) (by
    change |real (fadd a b) + real (fneg a)| ≤ _
    rw [real_neg]
    have s := abs_near e
    have t := abs_add_le (real (fadd a b) - (real a + real b)) (real b)
    rw [show real (fadd a b) - (real a + real b) + real b = real (fadd a b) + -real a by ring] at t
    have u : |real (fadd a b)| ≤ 2^129 := by
      have := abs_sub_abs_le_abs_sub (real (fadd a b)) (real a + real b)
      norm_num [-abs_nonneg] at *; linarith
    norm_num [-abs_nonneg] at *; linarith)
  have := ok_of_pair (pair_2sum ha hb f g.1)
  refine ⟨this.1, this.2.trans ?_⟩
  unfold real; push_cast; ring

/-! ### The product, and sums with small pairs -/

/-- The product with a word. -/
theorem prod_top (fx : finite x) (om : Ok m) (x0 : 2^70 ≤ real x) (m0 : 1 ≤ real m.hi)
    (top : real x*real m.hi ≤ (1 - 1/2^21)*2^128) :
    Ok (asif_df_mul ⟨x, 0x00000000#32⟩ m) ∧
      |dv (asif_df_mul ⟨x, 0x00000000#32⟩ m) - real x*dv m| ≤ 5/2^48*(real x*real m.hi) := by
  obtain ⟨f0, r0⟩ : finite (0x00000000#32 : AsIf.MathCore.W) ∧ real 0x00000000#32 = 0 := by
    have : finite (0x00000000#32 : AsIf.MathCore.W) ∧ val 0x00000000#32 = 0*2^149 := by unfold finite; decide +kernel
    exact ⟨this.1, by simpa using real_int this.2⟩
  have xp : 0 < real x := lt_of_lt_of_le (by positivity) x0
  have big : 2^70 ≤ real x*real m.hi := by nlinarith
  have s := om.small
  rw [abs_of_pos (by linarith : 0 < real m.hi)] at s
  have ab : |real x*real m.hi| = real x*real m.hi := abs_of_pos (by linarith)
  obtain ⟨g1, e1⟩ := mul_top fx om.hi (by rw [ab]; norm_num at *; linarith)
  have sl : |real x*real m.lo| ≤ 1/2^24*(real x*real m.hi) := by
    rw [abs_mul, abs_of_pos xp]
    calc _ ≤ real x*(1/2^24*real m.hi) := by gcongr
      _ = _ := by ring
  rw [ab] at e1
  unfold asif_df_mul asif_df_2prod
  dsimp only
  generalize fmul x m.hi = p at *
  have n1 : real (fneg p) = -real p := real_neg p
  obtain ⟨g2, e2⟩ := fma_real fx om.hi (finite_neg g1) (by
    change |real x*real m.hi + real (fneg p)| ≤ _
    rw [n1, ← sub_eq_add_neg, abs_sub_comm]; norm_num at *; linarith)
  change |real (fmaf x m.hi (fneg p)) - (real x*real m.hi + real (fneg p))| ≤ 8388609/2^47 * |real x*real m.hi + real (fneg p)| + 1/2^149 at e2
  rw [n1, ← sub_eq_add_neg, abs_sub_comm (real x*real m.hi)] at e2
  replace g2 : finite (fmaf x m.hi (fneg p)) := g2
  generalize fmaf x m.hi (fneg p) = q at *
  have q1 : |real q| ≤ 101/100/2^24*(real x*real m.hi) := by
    have := abs_add_le (real q - (real x*real m.hi - real p)) (real x*real m.hi - real p)
    rw [sub_add_cancel, abs_sub_comm (real x*real m.hi)] at this
    norm_num [-abs_nonneg, -abs_mul] at *; linarith
  obtain ⟨g3, e3⟩ := fma_real f0 om.hi g2 (by rw [r0, zero_mul, zero_add]; norm_num [-abs_nonneg] at *; linarith)
  rw [r0, zero_mul, zero_add] at e3
  generalize fmaf 0x00000000#32 m.hi q = q' at *
  have q2 := abs_near e3
  have sm : |real x*real m.lo + real q'| ≤ 203/100/2^24*(real x*real m.hi) := by
    have := abs_add_le (real x*real m.lo) (real q')
    norm_num [-abs_nonneg, -abs_mul] at *; linarith
  obtain ⟨g4, e4⟩ := fma_real fx om.lo g3 (sm.trans (by norm_num [-abs_nonneg] at *; linarith))
  generalize fmaf x m.lo q' = l at *
  have l1 := abs_near e4
  have pn := abs_le.mp e1
  have p0 : 0 < real p := by norm_num at *; linarith [pn.1]
  obtain ⟨o, d⟩ := fast_top g1 g4 (by
    have := abs_add_le (real p) (real l)
    rw [abs_of_pos p0] at this
    norm_num [-abs_nonneg, -abs_mul] at *; linarith [pn.2]) (by
    rw [abs_of_pos p0]; norm_num [-abs_nonneg, -abs_mul] at *; linarith [pn.1])
  refine ⟨o, ?_⟩
  rw [d]
  have t1 := abs_add_le (real l - (real x*real m.lo + real q')) (real q' - real q)
  have t2 := abs_add_le (real l - (real x*real m.lo + real q') + (real q' - real q)) (real q - (real x*real m.hi - real p))
  rw [show real l - (real x*real m.lo + real q') + (real q' - real q) + (real q - (real x*real m.hi - real p)) =
    real p + real l - real x*dv m by unfold dv; ring] at t2
  norm_num [-abs_nonneg, -abs_mul] at *; linarith

/-- A small pair is added to a large one. -/
theorem plus_top {s : DF} (o : Ok r) (r0 : 2^70 ≤ real r.hi) (r1 : real r.hi ≤ (1 - 1/2^21)*2^128) (f1 : finite s.hi) (f2 : finite s.lo)
    (s1 : |real s.hi| ≤ 2^8) (s2 : |real s.lo| ≤ 2^8) :
    Ok (asif_df_add r s) ∧ |dv (asif_df_add r s) - (dv r + dv s)| ≤ 33/10/2^48*real r.hi ∧
      |real (asif_df_add r s).hi - real r.hi| ≤ 61/10/2^24*real r.hi := by
  have p : 0 < real r.hi := lt_of_lt_of_le (by positivity) r0
  have sm := o.small
  rw [abs_of_pos p] at sm
  obtain ⟨o1, d1⟩ := two_top o.hi f1 (by
    have := abs_add_le (real r.hi) (real s.hi)
    rw [abs_of_pos p] at this; norm_num [-abs_nonneg] at *; linarith) (s1.trans (by norm_num))
  obtain ⟨o2, d2⟩ := Softsign.ok_of_pair (two_pair o.lo f2 (by norm_num [-abs_nonneg] at *; linarith))
  have d2 : dv (asif_df_2sum r.lo s.lo) = real r.lo + real s.lo := by rw [d2]; unfold real; push_cast; ring
  unfold asif_df_add
  dsimp only
  generalize asif_df_2sum r.hi s.hi = S at *
  generalize asif_df_2sum r.lo s.lo = T at *
  have k1 := o1.small
  have k2 := o2.small
  unfold dv at d1 d2
  have S1 : |real S.hi - real r.hi| ≤ 101/100/2^24*real r.hi := by
    have e : real S.hi - real r.hi = real s.hi - real S.lo := by linarith
    have := abs_sub (real s.hi) (real S.lo)
    have t := abs_sub_abs_le_abs_sub (real S.hi) (real r.hi)
    rw [e] at t ⊢
    rw [abs_of_pos p] at t
    norm_num [-abs_nonneg] at *; linarith
  have T1 : |real T.hi| ≤ 101/100/2^24*real r.hi := by
    have e : real T.hi = real r.lo + real s.lo - real T.lo := by linarith
    have a := abs_sub (real r.lo + real s.lo) (real T.lo)
    have b := abs_add_le (real r.lo) (real s.lo)
    rw [← e] at a
    norm_num [-abs_nonneg] at *; linarith
  have S2 := abs_le.mp S1
  have Sp : 0 < real S.hi := by norm_num at *; linarith [S2.1]
  rw [abs_of_pos Sp] at k1
  have U := abs_add_le (real S.lo) (real T.hi)
  obtain ⟨g3, e3⟩ := add_real o1.lo o2.hi (by norm_num [-abs_nonneg] at *; linarith [S2.2])
  generalize fadd S.lo T.hi = u at *
  have u1 : |real u| ≤ 203/100/2^24*real r.hi := by
    have := abs_near e3
    norm_num [-abs_nonneg] at *; linarith [S2.2]
  obtain ⟨o4, d4⟩ := fast_top o1.hi g3 (by
    have := abs_add_le (real S.hi) (real u)
    rw [abs_of_pos Sp] at this; norm_num [-abs_nonneg] at *; linarith [S2.2]) (by rw [abs_of_pos Sp]; norm_num [-abs_nonneg] at *; linarith [S2.1])
  generalize asif_df_fast2sum S.hi u = Q at *
  have k4 := o4.small
  unfold dv at d4
  have Q1 : |real Q.hi - real S.hi| ≤ 304/100/2^24*real r.hi := by
    have e : real Q.hi - real S.hi = real u - real Q.lo := by linarith
    have := abs_sub (real u) (real Q.lo)
    have t := abs_sub_abs_le_abs_sub (real Q.hi) (real S.hi)
    rw [e] at t ⊢
    rw [abs_of_pos Sp] at t
    norm_num [-abs_nonneg] at *; linarith [S2.2]
  have Q2 := abs_le.mp Q1
  have Qp : 0 < real Q.hi := by norm_num at *; linarith [S2.1, Q2.1]
  rw [abs_of_pos Qp] at k4
  have V := abs_add_le (real Q.lo) (real T.lo)
  obtain ⟨g5, e5⟩ := add_real o4.lo o2.lo (by norm_num [-abs_nonneg] at *; linarith [S2.2, Q2.2])
  generalize fadd Q.lo T.lo = v at *
  have v1 : |real v| ≤ 102/100/2^24*real r.hi := by
    have := abs_near e5
    norm_num [-abs_nonneg] at *; linarith [S2.2, Q2.2]
  obtain ⟨o6, d6⟩ := fast_top o4.hi g5 (by
    have := abs_add_le (real Q.hi) (real v)
    rw [abs_of_pos Qp] at this; norm_num [-abs_nonneg] at *; linarith [S2.2, Q2.2]) (by rw [abs_of_pos Qp]; norm_num [-abs_nonneg] at *; linarith [S2.1, Q2.1])
  refine ⟨o6, ?_, ?_⟩
  · rw [d6]
    have t := abs_add_le (real v - (real Q.lo + real T.lo)) (real u - (real S.lo + real T.hi))
    rw [show real v - (real Q.lo + real T.lo) + (real u - (real S.lo + real T.hi)) = real Q.hi + real v - (dv r + dv s) by unfold dv; linarith] at t
    norm_num [-abs_nonneg] at *; linarith
  · have e : real (asif_df_fast2sum Q.hi v).hi - real r.hi = real v - real (asif_df_fast2sum Q.hi v).lo + (real Q.hi - real S.hi) + (real S.hi - real r.hi) := by
      unfold dv at d6; linarith
    have k6 := o6.small
    generalize asif_df_fast2sum Q.hi v = Z at *
    have a := abs_add_le (real v - real Z.lo + (real Q.hi - real S.hi)) (real S.hi - real r.hi)
    have b := abs_add_le (real v - real Z.lo) (real Q.hi - real S.hi)
    have c := abs_sub (real v) (real Z.lo)
    have d := abs_sub_abs_le_abs_sub (real Z.hi) (real r.hi)
    rw [← e] at a
    rw [abs_of_pos p] at d
    norm_num [-abs_nonneg] at *; linarith

/-! ### Stirling's formula at a word -/

/-- **From `2^70` to results next to the largest word.** -/
theorem large_top (fx : finite x) (x0 : 2^70 ≤ real x) (x1 : real x ≤ 2^122) (top : lgam (real x) ≤ (1 - 1/2^19)*2^128) :
    Is (large ⟨x, 0x00000000#32⟩) (lgam (real x)) (28/2^48*lgam (real x)) ∧ 2^70 ≤ lgam (real x) := by
  have ix : Is ⟨x, 0x00000000#32⟩ (real x) 0 := is_word fx
  have near := ser_small (x := real x) (le_trans (by norm_num) x0)
  have Xp : 0 < real x := lt_of_lt_of_le (by positivity) x0
  have R : Softplus.Rel ⟨x, 0x00000000#32⟩ (real x) 0 := ⟨ix.1, by simpa using ix.2⟩
  have iL := ln_large R le_rfl (by norm_num) (le_trans (by norm_num) x0) x1
  have L0 : 485/10 ≤ log (real x) := by
    have a := Real.log_le_log (by positivity) x0
    rw [Real.log_pow] at a
    have := Real.log_two_gt_d9
    push_cast at a; linarith
  have L1 : log (real x) ≤ 85 := by
    have a := Real.log_le_log Xp x1
    rw [Real.log_pow] at a
    have := Real.log_two_lt_d9
    push_cast at a; linarith
  have rs := root_size
  have tiny : 1/(11*real x) ≤ 1 := by rw [div_le_one (by positivity)]; norm_num at *; linarith
  replace near := abs_le.mp (near.trans tiny)
  have w1 : finite (fneg 0x3f800000#32) ∧ real (fneg 0x3f800000#32) = -1 := by
    have : finite (fneg 0x3f800000#32) ∧ val (fneg 0x3f800000#32) = -1*2^149 := by unfold finite; decide +kernel
    exact ⟨this.1, by simpa using real_int this.2⟩
  have ir : finite 0x3f6b3f8e#32 ∧ finite 0x32864beb#32 ∧ |real 0x3f6b3f8e#32| ≤ 2^8 ∧ |real 0x32864beb#32| ≤ 2^8 ∧
      |dv ⟨0x3f6b3f8e#32, 0x32864beb#32⟩| ≤ 2 := by
    have r := root_word
    have s := (Rsqrt1p.ok_parts r.1).1
    have t := r.1.small
    have d : |dv ⟨0x3f6b3f8e#32, 0x32864beb#32⟩| ≤ 2 := by
      have := abs_le.mp r.2
      rw [abs_le]; constructor <;> norm_num at * <;> linarith [this.1, this.2]
    refine ⟨r.1.hi, r.1.lo, ?_, ?_, d⟩ <;> norm_num [-abs_nonneg] at * <;> linarith
  unfold large
  dsimp only
  generalize asif_lgamma_log_df_pos ⟨x, 0x00000000#32⟩ = L at *
  generalize hc : (⟨0x3f6b3f8e#32, 0x32864beb#32⟩ : DF) = c at *
  have hc1 : c.hi = 0x3f6b3f8e#32 := by rw [← hc]
  have hc2 : c.lo = 0x32864beb#32 := by rw [← hc]
  rw [← hc1, ← hc2] at ir
  clear hc
  have aΛ : |log (real x)| = log (real x) := abs_of_pos (by linarith)
  have a1 : |log (real x) + -1| = log (real x) - 1 := by rw [abs_of_pos (by linarith)]; ring
  have i1 := iL.addf (E := 1300/100/2^48*(log (real x)) + 1267/100/2^48) w1.1 (by rw [aΛ]; norm_num at *; linarith) (by rw [w1.2, a1, aΛ, abs_neg, abs_one]; linarith)
    (by rw [w1.2, aΛ, abs_neg, abs_one]; norm_num at *; linarith) (by rw [w1.2, a1, aΛ]; norm_num at *; linarith)
  rw [w1.2] at i1
  -- Half of the logarithm.
  have iH : Ok ⟨fmul (fneg 0x3f000000#32) L.hi, fmul (fneg 0x3f000000#32) L.lo⟩ ∧ |dv ⟨fmul (fneg 0x3f000000#32) L.hi, fmul (fneg 0x3f000000#32) L.lo⟩| ≤ 45 := by
    have hh := iL.high (by rw [aΛ]; norm_num at *; linarith)
    rw [aΛ] at hh
    have t := abs_sub_abs_le_abs_sub (log (real x)) (real L.hi)
    rw [abs_sub_comm, aΛ] at t
    obtain ⟨o, d⟩ := AsIfReal.Digamma.half_pair iL.1 (by norm_num [-abs_nonneg] at *; linarith)
    refine ⟨o, ?_⟩
    generalize dv ⟨fmul (fneg 0x3f000000#32) L.hi, fmul (fneg 0x3f000000#32) L.lo⟩ = z at *
    have a := abs_le.mp d
    have b := abs_le.mp iL.2
    rw [abs_le]; constructor <;> norm_num at * <;> linarith [a.1, a.2, b.1, b.2]
  generalize (⟨fmul (fneg 0x3f000000#32) L.hi, fmul (fneg 0x3f000000#32) L.lo⟩ : DF) = h at *
  generalize asif_df_add_f L (fneg 0x3f800000#32) = m at *
  obtain ⟨om, em⟩ := i1
  have sm := om.small
  replace em := abs_le.mp em
  -- The high part of `log x - 1`.
  have mb : 47 ≤ real m.hi ∧ real m.hi ≤ 85 ∧ real m.hi ≤ (log (real x) - 1)*(1 + 1/2^23) ∧ (log (real x) - 1)*(1 - 1/2^23) ≤ real m.hi := by
    unfold dv at em
    have p : 0 < real m.hi := by
      by_contra n
      rw [abs_of_nonpos (not_lt.mp n)] at sm
      have := abs_le.mp sm
      norm_num at *; linarith [em.1, em.2, this.1, this.2]
    rw [abs_of_pos p] at sm
    have := abs_le.mp sm
    refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num at * <;> linarith [em.1, em.2, this.1, this.2]
  obtain ⟨m0, m1, m2, m3⟩ := mb
  generalize hX : real x = X at *
  generalize hΛ : log X = Λ at *
  generalize log (2*π)/2 = C at *
  obtain ⟨Y, hY⟩ : ∃ Y, Y = X*Λ := ⟨_, rfl⟩
  have Y1 : X*(485/10) ≤ Y := by rw [hY]; gcongr
  have Y2 : Y ≤ X*85 := by rw [hY]; gcongr
  have e1 : (X - 1/2)*Λ - X + C = Y - X - Λ/2 + C := by rw [hY]; ring
  rw [e1] at near
  have big : 2^70 ≤ lgam X := by norm_num at *; linarith [near.1]
  refine ⟨?_, big⟩
  have t1 : X*real m.hi ≤ (Y - X)*(1 + 1/2^23) := by
    calc _ ≤ X*((Λ - 1)*(1 + 1/2^23)) := by gcongr
      _ = _ := by rw [hY]; ring
  have t2 : (Y - X)*(1 - 1/2^23) ≤ X*real m.hi := by
    calc _ = X*((Λ - 1)*(1 - 1/2^23)) := by rw [hY]; ring
      _ ≤ _ := by gcongr
  obtain ⟨op, ep⟩ := prod_top fx om (by rw [hX]; exact x0) (by linarith) (by
    rw [hX]; norm_num at *; linarith [near.1])
  rw [hX] at ep
  have dm : |X*dv m - (Y - X)| ≤ (1300/100*Y + 1267/100*X)/2^48 := by
    have q : |X*(dv m - (Λ + -1))| ≤ X*(1300/100/2^48*Λ + 1267/100/2^48) := by
      rw [abs_mul, abs_of_pos Xp]; gcongr; exact abs_le.mpr em
    calc _ = |X*(dv m - (Λ + -1))| := by congr 1; rw [hY]; ring
      _ ≤ _ := q
      _ = _ := by rw [hY]; ring
  generalize asif_df_mul ⟨x, 0x00000000#32⟩ m = p at *
  generalize X*real m.hi = T at *
  replace ep := abs_le.mp ep
  replace dm := abs_le.mp dm
  have sp := op.small
  have dp : dv p = real p.hi + real p.lo := rfl
  have pb : (Y - X)*(1 - 1/2^21) ≤ real p.hi ∧ real p.hi ≤ (Y - X)*(1 + 3/2^24) := by
    rw [dp] at ep
    have q : 0 < real p.hi := by
      by_contra n
      rw [abs_of_nonpos (not_lt.mp n)] at sp
      have := abs_le.mp sp
      norm_num at *; linarith [ep.1, ep.2, this.1, this.2, dm.1, dm.2]
    rw [abs_of_pos q] at sp
    have := abs_le.mp sp
    constructor <;> norm_num at * <;> linarith [ep.1, ep.2, this.1, this.2, dm.1, dm.2]
  have hp := (Rsqrt1p.ok_parts iH.1).1
  have hs := iH.1.small
  obtain ⟨o1, d1, h1⟩ := plus_top (s := h) op (by norm_num at *; linarith [pb.1]) (by norm_num at *; linarith [pb.2, near.1]) iH.1.hi iH.1.lo
    (by norm_num [-abs_nonneg] at *; linarith) (by norm_num [-abs_nonneg] at *; linarith)
  generalize asif_df_add p h = q at *
  replace h1 := abs_le.mp h1
  have q0 : 2^70 ≤ real q.hi := by norm_num at *; linarith [pb.1, h1.1]
  have q1 : real q.hi ≤ (1 - 1/2^21)*2^128 := by norm_num at *; linarith [pb.2, h1.2, near.1]
  obtain ⟨o2, d2, -⟩ := plus_top (s := c) o1 q0 q1 ir.1 ir.2.1 ir.2.2.1 ir.2.2.2.1
  refine ⟨o2, ?_⟩
  replace d1 := abs_le.mp d1
  replace d2 := abs_le.mp d2
  have dh := abs_le.mp iH.2
  have dc := abs_le.mp ir.2.2.2.2
  rw [abs_le]
  constructor <;> norm_num at * <;> linarith [d1.1, d1.2, d2.1, d2.2, dh.1, dh.2, dc.1, dc.2, h1.1, h1.2, pb.1, pb.2, ep.1, ep.2, dm.1, dm.2, near.1, near.2]

end AsIfReal.Lgamma
