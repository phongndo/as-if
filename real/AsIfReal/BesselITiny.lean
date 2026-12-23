import AsIfReal.BesselISmall
import AsIf.MathCore.BesselITiny

/-!
The code of `e^(-x)*I_1 x` for `x` from `2^-125` to `2^-27`. Every high word is known exactly, and the low words are too
small to matter, so that the result is the word of `x/2`.
-/

namespace AsIfReal.BesselI
open Real AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIf.Erf AsIf.BesselI Softsign AsIfReal.Erf

set_option maxRecDepth 10000
set_option exponentiation.threshold 20000

/-! ### Operations -/

theorem int_small {a b : BitVec 32} (h : 2^26*|real b| < |real a|) : 2^26*(val b).natAbs < (val a).natAbs := by
  unfold real at h
  have p : (0:ℝ) < 2^149 := by positivity
  rw [abs_div, abs_div, abs_of_pos p, ← mul_div_assoc, div_lt_div_iff_of_pos_right p, abs_int, abs_int] at h
  exact_mod_cast h

theorem hi_real {z : ℤ} {r : DF} {c : BitVec 32} (p : Pair z r) (fc : finite c) (h : 2^26*|dv r - real c| < |real c|) : r.hi = c := by
  refine hi_eq p fc ?_
  have q : (0:ℝ) < 2^149 := by positivity
  rw [(ok_of_pair p).2] at h
  unfold real at h
  rw [← sub_div, abs_div, abs_div, abs_of_pos q, ← mul_div_assoc, div_lt_div_iff_of_pos_right q, ← Int.cast_sub, abs_int, abs_int] at h
  exact_mod_cast h

/-- A product with a small sum, also below the normal numbers. -/
theorem fma_small {a b c : BitVec 32} {X : ℝ} (fa : finite a) (fb : finite b) (fc : finite c)
    (h : |real a*real b + real c| ≤ X) (X1 : X ≤ 2^100) :
    finite (fmaf a b c) ∧ |real (fmaf a b c)| ≤ (1+1/2^20)*X + 1/2^149 ∧ |real (fmaf a b c)| ≤ 3.01*X := by
  obtain ⟨f, e⟩ := fma_real fa fb fc (h.trans (X1.trans (by norm_num)))
  have n := abs_near e
  have s0 := abs_nonneg (real a*real b + real c)
  refine ⟨f, by norm_num [-abs_nonneg] at *; linarith, ?_⟩
  rcases lt_or_ge |real a*real b + real c| (1/2^150) with c1 | c1
  · have unit : ((Product.scale AsIf.EFT.Lane.F : ℕ) : ℝ) = 2^149 := by
      have : Product.scale AsIf.EFT.Lane.F = 2^149 := by decide +kernel
      rw [this]; norm_num
    have eq : (((val a * val b + val c * (Product.scale AsIf.EFT.Lane.F : ℤ) : ℤ) : ℝ)) = (real a * real b + real c)*2^298 := by
      unfold real
      rw [Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast, unit]
      field_simp
    have t : 2*(val a * val b + val c * (Product.scale AsIf.EFT.Lane.F : ℤ)).natAbs < Product.scale AsIf.EFT.Lane.F := by
      have k : (2:ℝ)*((val a * val b + val c * (Product.scale AsIf.EFT.Lane.F : ℤ)).natAbs : ℝ) < ((Product.scale AsIf.EFT.Lane.F : ℕ) : ℝ) := by
        rw [← abs_int, eq, abs_mul, abs_of_pos (show (0:ℝ) < 2^298 by positivity), unit]
        calc 2*(|real a*real b + real c| *2^298) < 2*(1/2^150*2^298) := by gcongr
          _ = 2^149 := by norm_num
      exact_mod_cast k
    have z : real (fmaf a b c) = 0 := by unfold real; rw [(fused_tiny fa fb fc t).2]; simp
    rw [z, abs_zero]; linarith
  · norm_num [-abs_nonneg] at *; linarith

theorem evalT_cons (c d : DF) (l : List DF) (u : DF) : evalT (c::d::l) u = asif_df_add c (asif_df_mul (evalT (d::l) u) u) := rfl

/-- The sum of two pairs is normalized unless it is much smaller than both. -/
theorem add_pair {r s : DF} {A B : ℝ} (h : Fit A r) (g : Fit B s) (hi : A+B ≤ 8) (big : 1/8 ≤ |dv r + dv s|) :
    ∃ z, Pair z (asif_df_add r s) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨g1, g2, g3, g4⟩ := g
  have r0 := abs_nonneg (real r.hi)
  have r1 := abs_nonneg (real s.hi)
  have T1 := abs_add_le (real r.hi) (real s.hi)
  have T2 := abs_add_le (real r.lo) (real s.lo)
  obtain ⟨o1, e1⟩ := two_real h1 g1 (by crunch)
  obtain ⟨o2, e2⟩ := two_real h2 g2 (by crunch)
  unfold asif_df_add
  dsimp only
  have d0 : dv r + dv s = (real r.hi + real s.hi) + (real r.lo + real s.lo) := by unfold dv; ring
  rw [d0, ← e1, ← e2] at big
  have H1 : |dv (asif_df_2sum r.hi s.hi)| ≤ 8 := by rw [e1]; linarith
  have H2 : |dv (asif_df_2sum r.lo s.lo)| ≤ 1/2^20 := by rw [e2]; crunch
  clear d0 e1 e2 T1 T2 r0 r1 h3 h4 g3 g4
  generalize asif_df_2sum r.hi s.hi = S at *
  generalize asif_df_2sum r.lo s.lo = T at *
  have t0 := abs_add_le (dv S) (dv T)
  have S0 : 0.12 ≤ |dv S| := by crunch
  obtain ⟨a1, a2⟩ := parts_of o1
  obtain ⟨b1, b2⟩ := parts_of o2
  have t1 := abs_add_le (real S.hi) (real S.lo)
  rw [show real S.hi + real S.lo = dv S from rfl] at t1
  have s1 : 0.11 ≤ |real S.hi| := by crunch
  have s2 : |real S.hi| ≤ 9 := by crunch
  have s3 : |real S.lo| ≤ 1/2^19 := by crunch
  have b3 : |real T.hi| ≤ 1/2^19 := by crunch
  have b4 : |real T.lo| ≤ 1/2^19 := by crunch
  clear a1 a2 b1 b2 t0 t1 H1 H2 big S0
  have t2 := abs_add_le (real S.lo) (real T.hi)
  obtain ⟨f1, d1⟩ := add_real o1.lo o2.hi (by crunch)
  have n1 := abs_near d1
  generalize fadd S.lo T.hi = U at *
  have u1 : |real U| ≤ 1/2^17 := by crunch
  have t3 := abs_add_le (real S.hi) (real U)
  have t4 := abs_add_le (real S.hi + real U) (-real U)
  rw [add_neg_cancel_right, abs_neg] at t4
  obtain ⟨o3, e3⟩ := fast_real o1.hi f1 (by crunch) (by crunch)
  generalize asif_df_fast2sum S.hi U = V at *
  rw [← e3] at t3 t4
  obtain ⟨c1, c2⟩ := parts_of o3
  have t5 := abs_add_le (real V.hi) (real V.lo)
  rw [show real V.hi + real V.lo = dv V from rfl] at t5
  have v1 : 0.1 ≤ |real V.hi| := by crunch
  have v2 : |real V.hi| ≤ 10 := by crunch
  have v3 : |real V.lo| ≤ 1/2^19 := by crunch
  clear c1 c2 t2 t3 t4 t5 d1 n1 e3
  have t6 := abs_add_le (real V.lo) (real T.lo)
  obtain ⟨f2, d2⟩ := add_real o3.lo o2.lo (by crunch)
  have n2 := abs_near d2
  generalize fadd V.lo T.lo = Q at *
  have t7 := abs_add_le (real V.hi) (real Q)
  exact ⟨_, fast_pair o3.hi f2 (by crunch) (by crunch)⟩

theorem fit_words {c : DF} (h : wordsOk c = true) : Fit |real c.hi| c := by
  simp only [wordsOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact fit_ok ⟨h.1.1, h.1.2, natAbs_real h.2⟩

theorem pair_of_exp {h l : BitVec 32} (p : Exp.Pair h l) : Pair (val h + val l) ⟨h, l⟩ := by
  have := fadd_rn p.hi p.lo (by rw [p.sum]; exact p.hi)
  rw [p.sum] at this
  exact ⟨p.hi, p.lo, rfl, this⟩

/-! ### The polynomial at `-1` -/

theorem near_arg_tiny {a : BitVec 32} (fa : finite a) (h : |real a| ≤ 1/2^27) :
    Fit (1+1/2^17) (nearArg a) ∧ |dv (nearArg a) - (-1)| ≤ 6/2^48 := by
  have sq : |real a*real a| ≤ 1/2^54 := by
    calc |real a*real a| = |real a| * |real a| := abs_mul _ _
      _ ≤ 1/2^27*(1/2^27) := by gcongr
      _ = _ := by norm_num
  obtain ⟨f1, f2, -, p1, p2⟩ := prod_real fa fa (sq.trans (by norm_num))
  have r8 : real (fneg 0x41000000#32) = -8 := by
    have := real_of_val (w := fneg 0x41000000#32) (z := -8) (by decide +kernel); rw [this]; norm_num
  have f8 : finite (fneg 0x41000000#32) := by unfold finite; decide +kernel
  have r1 : real 0x3e000000#32 = 1/8 := by
    have v : val 0x3e000000#32 = 2^146 := by decide +kernel
    unfold real; rw [v]; norm_num
  unfold nearArg
  generalize asif_df_2prod a a = t at *
  generalize real a*real a = z at *
  have T1 : |real t.hi| ≤ 1/2^50 := by have := abs_near p1; crunch
  have T2 : |real t.lo| ≤ 1/2^50 := by crunch
  clear p1 p2 sq h
  have m8 : |(-8:ℝ)| = 8 := by norm_num
  have st : Fit (8*(1+1/2^19)) (asif_df_add_f t (fneg 0x41000000#32)) ∧ |dv (asif_df_add_f t (fneg 0x41000000#32)) + 8| ≤ 1/2^44 := by
    unfold asif_df_add_f
    dsimp only
    obtain ⟨o, e⟩ := two_real f1 f8 (by rw [r8, m8]; crunch)
    rw [r8] at e
    generalize asif_df_2sum t.hi (fneg 0x41000000#32) = S at *
    obtain ⟨a1, a2⟩ := parts_of o
    have t0 := abs_add_le (real t.hi) (-8)
    have t1 := abs_add_le (real S.hi) (real S.lo)
    have t2 := abs_add_le (real t.hi + -8) (-real t.hi)
    rw [show real t.hi + -8 + -real t.hi = -8 by ring, m8, abs_neg] at t2
    rw [show real S.hi + real S.lo = dv S from rfl] at t1
    rw [m8] at t0
    rw [e] at a1 t1
    clear a2
    have a2 := o.small
    have s2 : |real S.hi| ≤ 8*(1+1/2^20) := by crunch
    have s3 : |real S.lo| ≤ 1/2^21*(1+1/2^10) := by crunch
    have s1 : 7.9 ≤ |real S.hi| := by crunch
    have t3 := abs_add_le (real S.lo) (real t.lo)
    obtain ⟨f3, d1⟩ := add_real o.lo f2 (by crunch)
    have n1 := abs_near d1
    generalize fadd S.lo t.lo = U at *
    have u1 : |real U| ≤ 1/2^21*(1+1/2^9) := by crunch
    have t4 := abs_add_le (real S.hi) (real U)
    obtain ⟨o3, e3⟩ := fast_real o.hi f3 (by crunch) (by crunch)
    generalize asif_df_fast2sum S.hi U = V at *
    have d2 : |dv V + 8| ≤ 1/2^44 := by
      rw [e3, show real S.hi + real U + 8 = (real U - (real S.lo + real t.lo)) + real t.lo + real t.hi by
        have : dv S = real S.hi + real S.lo := rfl
        linarith]
      have t5 := abs_add_le (real U - (real S.lo + real t.lo) + real t.lo) (real t.hi)
      have t6 := abs_add_le (real U - (real S.lo + real t.lo)) (real t.lo)
      crunch
    have c1 := (parts_of o3).1
    have t7 := abs_add_le (dv V + 8) (-8)
    rw [show dv V + 8 + -8 = dv V by ring, m8] at t7
    exact ⟨fit_mono (fit_ok o3) (by crunch), d2⟩
  obtain ⟨G1, e1⟩ := st
  generalize asif_df_add_f t (fneg 0x41000000#32) = w at *
  obtain ⟨G, e2⟩ := mulf_fit (q := 0x3e000000#32) (Q := 1/8) G1 (by unfold finite; decide +kernel) (by rw [r1]; norm_num)
    (by norm_num) (by norm_num)
  rw [r1] at e2
  refine ⟨fit_mono G (by norm_num), ?_⟩
  obtain ⟨a1, a2⟩ := abs_le.mp e1
  obtain ⟨b1, b2⟩ := abs_le.mp e2
  rw [abs_le]; constructor <;> norm_num at * <;> linarith

theorem tiny_big {S T X : ℝ} (h : |S - 1/2| ≤ 1/2^42) (e : |S - T| ≤ (3+1/2^6)/2^48*X) (hX : X ≤ 8) : 1/8 ≤ |T| := by
  have a1 := (abs_le.mp h).1
  have a2 := (abs_le.mp e).2
  refine le_trans ?_ (le_abs_self _)
  clear h e
  norm_num at *; linarith

theorem tiny_low {L a : ℝ} (h : L ≤ 3.01*(1/2^42*a)) (a0 : 0 < a) : 2^26*L < a/2 := by
  norm_num at *; linarith

theorem tiny_top {T a D : ℝ} (h : T ≤ D*(a+23/2^48)) (a1 : a ≤ 1/2^27) (D0 : 0 < D) : 2^26*T < D := by
  calc 2^26*T ≤ 2^26*(D*(1/2^27+23/2^48)) := by
        refine mul_le_mul_of_nonneg_left (h.trans ?_) (by positivity)
        gcongr
    _ = D*(2^26*(1/2^27+23/2^48)) := by ring
    _ < D*1 := mul_lt_mul_of_pos_left (by norm_num) D0
    _ = D := mul_one _

theorem tiny_exp {T E x D : ℝ} (ev : |T - E*D| ≤ (17+5*2^0)/2^48*(E*D)) (E1 : E ≤ 1) (E0 : 1-x ≤ E) (D0 : 0 < D) :
    |T - D| ≤ D*(x+23/2^48) := by
  have g1 : E*D ≤ D := mul_le_of_le_one_left D0.le E1
  have g2 : D - D*x ≤ E*D := by
    calc D - D*x = (1-x)*D := by ring
      _ ≤ E*D := by gcongr
  obtain ⟨a1, a2⟩ := abs_le.mp ev
  generalize E*D = P at *
  rw [show D*(x+23/2^48) = D*x + D*(23/2^48) by ring]
  generalize D*x = R at *
  clear ev E0 E1
  rw [abs_le]; constructor <;> norm_num at * <;> linarith

theorem tiny_power {Z E : ℝ} (h : E*Z ≤ 2.02) (e : 1-1/2^27 ≤ E) (z : 0 < Z) : Z ≤ 2.03 := by
  have : (1-1/2^27)*Z ≤ E*Z := by gcongr
  generalize E*Z = P at *
  clear e
  norm_num at *; linarith

theorem tiny_sum {A B y a : ℝ} (hA : A ≤ y/2*(a+23/2^48)) (hB : B ≤ 3.01*(3.01/2^42*y)) (y0 : 0 < y) :
    A + B ≤ y*(a/2+1/2^38) := by
  rw [show y/2*(a+23/2^48) = y*a/2 + y*(23/2^49) by ring] at hA
  rw [show y*(a/2+1/2^38) = y*a/2 + y*(1/2^38) by ring]
  generalize y*a = R at *
  norm_num at *; linarith

theorem tiny_room {N y a : ℝ} (b1 : N ≤ (1+1/2^20)*(y*(a/2+1/2^38)) + 1/2^149) (b2 : N ≤ 3.01*(y*(a/2+1/2^38)))
    (y0 : 0 < y) (ay : a ≤ y) (a1 : a ≤ 1/2^27) : 2^26*N < y/2 := by
  rcases le_total a (1/2^38) with c | c
  · have k : a/2 ≤ 1/2^39 := by linarith [show (1:ℝ)/2^38 = 2*(1/2^39) by norm_num]
    have z : y*(a/2+1/2^38) ≤ y*(1/2^39+1/2^38) := by gcongr
    generalize y*(a/2+1/2^38) = Z at *
    clear b1 ay a1 c k
    norm_num at *; linarith
  · have k : a/2 ≤ 1/2^28 := by linarith [show (1:ℝ)/2^27 = 2*(1/2^28) by norm_num]
    have z : y*(a/2+1/2^38) ≤ y*(1/2^28+1/2^38) := by gcongr
    have y1 := c.trans ay
    generalize y*(a/2+1/2^38) = Z at *
    clear b2 ay a1 c k
    norm_num at *; linarith

/-- `I_1 x/x` is a normalized pair near 1/2. -/
theorem half_value {a : BitVec 32} (fa : finite a) (h : |real a| ≤ 1/2^27) :
    ∃ z, Pair z (evalT U04 (nearArg a)) ∧ |dv (evalT U04 (nearArg a)) - 1/2| ≤ 1/2^42 := by
  obtain ⟨Fu, eu⟩ := near_arg_tiny fa h
  have Q : (argMax:ℝ) = 1+1/2^10 := by unfold argMax; push_cast; rfl
  obtain ⟨-, e1⟩ := evalT_near AsIf.BesselI.reach_near.2.2.2.1 (by decide) Fu
  have l1 : ((slope U04).2:ℝ) ≤ 17/10 := (rat_le AsIf.BesselI.slope_near.2).trans (by norm_num)
  have s1 := (slope_near (T := U04) (x := dv (nearArg a)) (y := -1) (by rw [Q]; exact (fit_dv Fu).trans (by norm_num))
    (by rw [Q]; norm_num)).2
  have s1 := s1.trans (show _ ≤ 17/10*(6/2^48) by gcongr)
  have t1 := (near_table (u := -1) (by norm_num)).2
  have f0 : BesselI.F 1 (2*(-1+1)) = 1 := by
    have := F_near 1 1 (z := 0) (by norm_num)
    rw [show (2:ℝ)*(-1+1) = 0 by norm_num]
    simpa [sub_eq_zero] using this
  rw [f0] at t1
  push_cast at e1
  have near : |dv (evalT U04 (nearArg a)) - 1/2| ≤ 1/2^42 := by
    obtain ⟨a1, a2⟩ := abs_le.mp e1
    obtain ⟨b1, b2⟩ := abs_le.mp s1
    obtain ⟨c1, c2⟩ := abs_le.mp t1
    rw [abs_le]; constructor <;> norm_num at * <;> linarith
  refine Exists.imp (fun _ h => ⟨h, near⟩) ?_
  clear e1 l1 s1 t1 f0 eu Q
  obtain ⟨c, d, l, e, w, c1, R⟩ := head_ok
  rw [e, evalT_cons] at near ⊢
  obtain ⟨Ft, -⟩ := evalT_near R (by simp) Fu
  push_cast at Ft
  obtain ⟨Fm, -⟩ := mul_fit Ft Fu (by norm_num) (by norm_num)
  have Fc := fit_words w
  have c2 : |real c.hi| ≤ 2 := by
    unfold real
    rw [abs_div, abs_int, abs_of_pos (show (0:ℝ) < 2^149 by positivity), div_le_iff₀ (by positivity)]
    have : ((val c.hi).natAbs : ℝ) ≤ 2^150 := by exact_mod_cast c1
    exact this.trans (by norm_num)
  have c0 := abs_nonneg (real c.hi)
  have hX : |real c.hi| + 2*(1+1/2^17)*(1+1/2^19) ≤ 8 :=
    (add_le_add c2 (show (2:ℝ)*(1+1/2^17)*(1+1/2^19) ≤ 3 by norm_num)).trans (by norm_num)
  obtain ⟨-, e2⟩ := add_fit Fc Fm (le_add_of_nonneg_of_le c0 (by norm_num)) (hX.trans (by norm_num))
  exact add_pair Fc Fm hX (tiny_big near e2 hX)

/-! ### The result -/

set_option maxHeartbeats 1000000 in
/-- **Up to `2^-27` the code returns `x/2`.** -/
theorem tiny_out {a : BitVec 32} (lo : 2*2^23 ≤ a.toNat) (hi : a.toNat < 0x32000000) :
    nearOut (asif_df_mul_f (evalT U04 (nearArg a)) a) a = BitVec.ofNat 32 (a.toNat - 2^23) ∧
      finite (BitVec.ofNat 32 (a.toNat - 2^23)) ∧ real (BitVec.ofNat 32 (a.toNat - 2^23)) = real a/2 ∧
      0 < real a ∧ real a ≤ 1/2^27 := by
  have small {b : BitVec 32} (h : b.toNat < 200*2^23) : finite b := by unfold finite; rw [F_sign, F_inf]; omega
  have fa : finite a := small (by omega)
  obtain ⟨hn, hv⟩ := half_word lo (by omega)
  obtain ⟨h, hh⟩ : ∃ h, h = BitVec.ofNat 32 (a.toNat - 2^23) := ⟨_, rfl⟩
  rw [← hh] at hn hv ⊢
  have fh : finite h := small (by omega)
  have rh : real h = real a/2 := by unfold real; rw [hv]; push_cast; ring
  have ch := val_code h
  rw [Nat.mod_eq_of_lt (by omega)] at ch
  have v1 : 2^23 ≤ (val h).natAbs := by
    rw [ch.1]
    calc 2^23 = value AsIf.EFT.Lane.F.n (2^23) := (value_low (by decide)).symm
      _ ≤ _ := value_le.mpr (by omega)
  have v0 := ch.2.1 (by omega)
  have x1 : real a ≤ 1/2^27 := by
    rw [Atan.real_of_code (by omega), div_le_iff₀ (by positivity)]
    have : value AsIf.EFT.Lane.F.n a.toNat ≤ value AsIf.EFT.Lane.F.n 0x32000000 := value_le.mpr hi.le
    rw [show value AsIf.EFT.Lane.F.n 0x32000000 = 2^122 by decide +kernel] at this
    have : (value AsIf.EFT.Lane.F.n a.toNat : ℝ) ≤ 2^122 := by exact_mod_cast this
    exact this.trans (by norm_num)
  have x0 : 0 < real a := by
    have : (0:ℝ) < val a := by exact_mod_cast (by omega : 0 < val a)
    unfold real; positivity
  refine ⟨?_, fh, rh, x0, x1⟩
  have hp : 0 < real h := by rw [rh]; positivity
  have nz : val h ≠ 0 := by omega
  -- The polynomial and the product with `x`.
  obtain ⟨z, pr, er⟩ := half_value fa (by rw [abs_of_pos x0]; exact x1)
  have vhalf : val 0x3f000000#32 = 2^148 := by decide +kernel
  have rhalf : real 0x3f000000#32 = 1/2 := by unfold real; rw [vhalf]; norm_num
  have fhalf : finite 0x3f000000#32 := by unfold finite; decide +kernel
  have top := hi_real pr fhalf (by
    rw [rhalf, abs_of_pos (show (0:ℝ) < 1/2 by norm_num)]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left er (by positivity)) (by norm_num))
  have fl := pr.lo
  generalize evalT U04 (nearArg a) = r at *
  obtain ⟨r1, r2⟩ := r
  dsimp only at top fl
  subst top
  have lr : |real r2| ≤ 1/2^42 := by
    have : dv ⟨0x3f000000#32, r2⟩ = 1/2 + real r2 := by unfold dv; rw [rhalf]
    rwa [this, add_sub_cancel_left] at er
  clear er pr
  obtain ⟨m1, m2⟩ := mul_exact fhalf fa (y := val h) (by rw [vhalf, hv]; ring) (fits fh)
  have m3 : fmul 0x3f000000#32 a = h := word_inj m2 nz
  obtain ⟨n1, n2⟩ := fused_exact fhalf fa (finite_neg fh) (y := 0)
    (by rw [neg_val h, vhalf, hv]; ring) (Fits.zero AsIf.EFT.Lane.F)
  obtain ⟨L, hL⟩ : ∃ L, L = fmaf r2 a (fmaf 0x3f000000#32 a (fneg h)) := ⟨_, rfl⟩
  have n3 : real (fmaf 0x3f000000#32 a (fneg h)) = 0 := by unfold real; rw [show val (fmaf 0x3f000000#32 a (fneg h)) = 0 from n2]; simp
  obtain ⟨fL, -, bL⟩ := fma_small (X := 1/2^42*real a) fl fa n1 (by
    rw [show real (fused 0x3f000000#32 a (AsIf.EFT.Lane.neg h)) = 0 from n3, add_zero, abs_mul, abs_of_pos x0]; gcongr)
    ((mul_le_of_le_one_left x0.le (by norm_num)).trans (x1.trans (by norm_num)))
  change finite (fmaf r2 a (fmaf 0x3f000000#32 a (fneg h))) at fL
  change |real (fmaf r2 a (fmaf 0x3f000000#32 a (fneg h)))| ≤ _ at bL
  rw [← hL] at fL bL
  have s1 : asif_df_mul_f ⟨0x3f000000#32, r2⟩ a = ⟨h, L⟩ := by
    unfold asif_df_mul_f asif_df_2prod
    dsimp only
    rw [m3, ← hL]
    exact fast2sum_id fh fL (Coshm1.absorb fh fL (int_small (by rw [abs_of_pos hp, rh]; exact tiny_low bL x0)))
  rw [s1]
  clear s1 hL m1 m2 m3 n1 n2 n3 fl lr
  -- The exponential.
  have fb : finite (fneg a) := finite_neg fa
  have rb : real (fneg a) = -real a := real_neg a
  have size : (val (fneg a)).natAbs ≤ 2^(149+0) := by
    have : |real (fneg a)| ≤ 1 := by rw [rb, abs_neg, abs_of_pos x0]; exact x1.trans (by norm_num)
    unfold real at this
    rw [abs_div, abs_int, abs_of_pos (show (0:ℝ) < 2^149 by positivity), div_le_iff₀ (by positivity), one_mul] at this
    exact_mod_cast this
  have X := exp_core (AsIf.Exp.Valid.word fb (by norm_num) size)
  have ra : realPair ⟨fneg a, 0#32⟩ = -real a := by rw [← rb]; exact (ok_word fb).2
  rw [ra] at X
  unfold nearOut
  generalize asif_exp_df_scaled (DF.mk (fneg a) 0x00000000#32) = q at *
  obtain ⟨t, w⟩ := q
  dsimp only at X ⊢
  obtain ⟨pv, -, ev, E0, E1⟩ := X
  change |dv t - _| ≤ _ at ev
  have x2 : exp (-real a) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have x3 : 1 - real a ≤ exp (-real a) := by linarith [add_one_le_exp (-real a)]
  have w1 : -w.toInt = 0 ∨ -w.toInt = 1 := by
    have p : (0:ℝ) < (2:ℝ)^(-w.toInt) := by positivity
    have u0 : (0.98:ℝ) ≤ (2:ℝ)^(-w.toInt) := E0.trans (mul_le_of_le_one_left p.le x2)
    have u1 : (2:ℝ)^(-w.toInt) ≤ 2.03 := tiny_power E1 (by linarith) p
    have l0 : 0 ≤ -w.toInt := by
      by_contra n
      have := zpow_le_zpow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show -w.toInt ≤ -1 by omega)
      exact absurd (u0.trans this) (by norm_num)
    have l1 : -w.toInt ≤ 1 := by
      by_contra n
      have := zpow_le_zpow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show 2 ≤ -w.toInt by omega)
      exact absurd (this.trans u1) (by norm_num)
    omega
  obtain ⟨d, d1, hd⟩ : ∃ d : ℕ, d < 2 ∧ -w.toInt = d := by
    rcases w1 with e | e
    · exact ⟨0, by norm_num, by rw [e]; rfl⟩
    · exact ⟨1, by norm_num, by rw [e]; rfl⟩
  have hw : w = -(BitVec.ofNat 32 d) := by
    apply BitVec.eq_of_toInt_eq
    rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
    · rw [show (-(BitVec.ofNat 32 0)).toInt = 0 by decide]; omega
    · rw [show (-(BitVec.ofNat 32 1)).toInt = -1 by decide]; omega
  obtain ⟨c, fc, vc⟩ : ∃ c : BitVec 32, finite c ∧ val c = 2^d*2^149 := by
    rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
    · exact ⟨0x3f800000#32, by unfold finite; decide +kernel, by decide +kernel⟩
    · exact ⟨0x40000000#32, by unfold finite; decide +kernel, by decide +kernel⟩
  have rc : real c = 2^d := by unfold real; rw [vc]; push_cast; field_simp; norm_num
  rw [hd, zpow_natCast] at ev E0 E1
  have D1 : (1:ℝ) ≤ 2^d := one_le_pow₀ (by norm_num)
  have D2 : (2:ℝ)^d ≤ 2 := by
    calc (2:ℝ)^d ≤ 2^1 := by gcongr <;> [norm_num; omega]
      _ = 2 := by norm_num
  have Dp : (0:ℝ) < 2^d := by positivity
  have et : |dv t - 2^d| ≤ 2^d*(real a + 23/2^48) := tiny_exp ev x2 x3 Dp
  have ht := hi_real (pair_of_exp pv) fc (by rw [rc, abs_of_pos Dp]; exact tiny_top et x1 Dp)
  have ft := pv.lo
  obtain ⟨t1, t2⟩ := t
  dsimp only at ht ft
  rw [← ht] at fc vc rc
  have lt : |real t2| ≤ 2^d*(real a + 23/2^48) := by
    have : dv ⟨t1, t2⟩ = 2^d + real t2 := by unfold dv; rw [rc]
    rwa [this, add_sub_cancel_left] at et
  clear et ev E0 E1 pv w1 x2 x3 hd ra size
  -- The product.
  obtain ⟨P, hP⟩ : ∃ P, P = BitVec.ofNat 32 (h.toNat + d*2^23) := ⟨_, rfl⟩
  have Pn : P.toNat = h.toNat + d*2^23 := by rw [hP, toNat_small (by omega)]
  have h23 : 2^23 ≤ h.toNat := by rw [hn]; clear * - lo; omega
  have pl : (d+1)*2^23 ≤ P.toNat := by
    rw [Pn, Nat.add_mul, Nat.one_mul, Nat.add_comm (d*2^23)]; exact Nat.add_le_add_right h23 _
  have ph : P.toNat < 150*2^23 := by
    rw [Pn, hn]
    exact lt_of_le_of_lt (Nat.add_le_add (Nat.sub_le _ _) (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ d1)))
      (lt_of_lt_of_le (Nat.add_lt_add_right hi _) (by norm_num))
  have fP : finite P := small (lt_trans ph (by norm_num))
  have cP := val_code P
  rw [Nat.mod_eq_of_lt (lt_trans ph (by norm_num))] at cP
  have vP : val P = val h*2^d := by
    have p := cP.2.1 (lt_trans ph (by norm_num))
    have dbl := value_double h23
    rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
    · rw [Nat.zero_mul, Nat.add_zero] at Pn
      rw [Pn] at cP
      omega
    · rw [Nat.one_mul] at Pn
      rw [Pn, dbl] at cP
      omega
  have rP : real P = real a/2*2^d := by unfold real; rw [vP, hv]; push_cast; ring
  have Pp : 0 < real P := by rw [rP]; positivity
  have nP : val P ≠ 0 := by rw [vP]; exact mul_ne_zero nz (by positivity)
  obtain ⟨m1, m2⟩ := mul_exact fh fc (y := val P) (by rw [vc, vP]; ring) (fits fP)
  have m3 : fmul h t1 = P := word_inj m2 nP
  obtain ⟨n1, n2⟩ := fused_exact fh fc (finite_neg fP) (y := 0)
    (by rw [show val (AsIf.EFT.Lane.neg P) = -val P from neg_val P, vc, vP]; ring) (Fits.zero AsIf.EFT.Lane.F)
  have n3 : real (fmaf h t1 (fneg P)) = 0 := by unfold real; rw [show val (fmaf h t1 (fneg P)) = 0 from n2]; simp
  change finite (fmaf h t1 (fneg P)) at n1
  generalize ho : fmaf h t1 (fneg P) = o at *
  obtain ⟨y, hy⟩ : ∃ y, y = real a*2^d := ⟨_, rfl⟩
  have yp : 0 < y := by rw [hy]; positivity
  have y1 : y ≤ 1/2^26 := by
    rw [hy]
    calc real a*2^d ≤ 1/2^27*2 := by gcongr
      _ = _ := by norm_num
  have xy : real a ≤ y := by rw [hy]; exact le_mul_of_one_le_right x0.le D1
  obtain ⟨fM, -, bM⟩ := fma_small (X := 3.01/2^42*y) fL fc n1 (by
    rw [n3, add_zero, abs_mul, rc, abs_of_pos Dp, hy]
    calc |real L| *2^d ≤ 3.01*(1/2^42*real a)*2^d := by gcongr
      _ = _ := by ring) ((mul_le_of_le_one_left yp.le (by norm_num)).trans (y1.trans (by norm_num)))
  generalize hM : fmaf L t1 o = M at *
  have cross : |real h*real t2| ≤ y/2*(real a + 23/2^48) := by
    rw [abs_mul, abs_of_pos hp, rh, hy]
    calc real a/2*|real t2| ≤ real a/2*(2^d*(real a + 23/2^48)) := by gcongr
      _ = _ := by ring
  have sum : |real h*real t2 + real M| ≤ y*(real a/2 + 1/2^38) := (abs_add_le _ _).trans (tiny_sum cross bM yp)
  have top : y*(real a/2 + 1/2^38) ≤ 2^100 := by
    calc y*(real a/2 + 1/2^38) ≤ 1*(1+1) := by
          gcongr
          · exact y1.trans (by norm_num)
          · exact (half_le_self x0.le).trans (x1.trans (by norm_num))
          · norm_num
      _ ≤ _ := by norm_num
  obtain ⟨fN, b1, b2⟩ := fma_small fh ft fM sum top
  generalize hN : fmaf h t2 M = N at *
  have room : 2^26*|real N| < |real P| := by
    rw [abs_of_pos Pp, rP, show real a/2*2^d = y/2 by rw [hy]; ring]
    exact tiny_room b1 b2 yp xy x1
  have s2 : asif_df_mul ⟨h, L⟩ ⟨t1, t2⟩ = ⟨P, N⟩ := by
    unfold asif_df_mul asif_df_2prod
    dsimp only
    rw [m3, ho, hM, hN]
    exact fast2sum_id fP fN (Coshm1.absorb fP fN (int_small room))
  rw [s2, hw]
  apply BitVec.eq_of_toNat_eq
  rw [scale_near fP fN d1 pl ph (int_small room), Pn, Nat.add_sub_cancel]

end AsIfReal.BesselI
