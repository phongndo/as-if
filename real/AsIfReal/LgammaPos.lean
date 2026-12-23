import AsIfReal.LgammaTwo
import AsIfReal.LgammaLog
import AsIfReal.LgammaSlope
import AsIfReal.E1Log
import AsIfReal.DigammaPairs
import AsIfReal.StirlingRound
import AsIf.MathCore.LgammaMain

/-! The error of `asif_lgamma_pos_df` below 10, and of the code next to 0. -/

namespace AsIfReal.Lgamma
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Lgamma AsIfReal.Softsign AsIfReal.Stirling
open AsIfReal.Digamma (Arg shift nat_le le_nat)
open AsIfReal.Erf (mul_le_abs)
open Real (log)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

variable {r s t y : DF} {x : W} {X T a b A B E l m : ℝ}

/-- Finite words within `E` of `a`, and the second one is at most `l`. -/
structure Loose (r : DF) (a E l : ℝ) : Prop where
  hi : finite r.hi
  lo : finite r.lo
  near : |dv r - a| ≤ E
  small : |real r.lo| ≤ l

theorem Loose.of (h : Is r a E) (e : E ≤ |a|/2^20) : Loose r a E (1/2^24*(1+1/2^18) * |a|) := by
  refine ⟨h.1.hi, h.1.lo, h.2, h.1.small.trans ?_⟩
  have := abs_near (h.high e)
  rw [mul_assoc]; gcongr
  refine this.trans ?_
  norm_num [-abs_nonneg] at *; linarith [abs_nonneg a]

theorem Loose.minus (h : Loose r a E l) : Loose (minus r) (-a) E l := by
  refine ⟨finite_neg h.hi, finite_neg h.lo, ?_, by unfold AsIf.Lgamma.minus; dsimp only; rw [real_neg, abs_neg]; exact h.small⟩
  have : dv (AsIf.Lgamma.minus r) - -a = -(dv r - a) := by unfold dv AsIf.Lgamma.minus; dsimp only; rw [real_neg, real_neg]; ring
  rw [this, abs_neg]; exact h.near

/-- A sum that keeps most bits. -/
theorem Loose.add (h : Loose r a A l) (g : Loose s b B m) (keep : l + m + A + B ≤ 1/2^14 * |a+b|) (big : |a| + |b| ≤ 2^80)
    (e : A + B + 101/100/2^48*(2 * |a+b| + 2^24*(l+m)) ≤ E) : Is (asif_df_add r s) (a+b) E := by
  have l0 := (abs_nonneg _).trans h.small
  have m0 := (abs_nonneg _).trans g.small
  have A0 := (abs_nonneg _).trans h.near
  have B0 := (abs_nonneg _).trans g.near
  have p {r : DF} {a A l : ℝ} (h : Loose r a A l) : |real r.hi - a| ≤ A + l := by
    have := abs_sub (dv r - a) (real r.lo)
    rw [show dv r - a - real r.lo = real r.hi - a by unfold dv; ring] at this
    exact this.trans (add_le_add h.near h.small)
  have d : |real r.hi + real s.hi - (a+b)| ≤ 1/2^14 * |a+b| := by
    have := abs_add_le (real r.hi - a) (real s.hi - b)
    rw [show real r.hi - a + (real s.hi - b) = real r.hi + real s.hi - (a+b) by ring] at this
    linarith [p h, p g]
  have up := abs_near d
  have dn := abs_near (x := a+b) (y := real r.hi + real s.hi) (le_of_eq_of_le (abs_sub_comm _ _) d)
  have w := abs_add_le a b
  have u1 := abs_near (p h)
  have u2 := abs_near (p g)
  obtain ⟨o, q⟩ := Asin.df_add_real (L := l+m) h.hi h.lo g.hi g.lo (add_le_add h.small g.small)
    (by norm_num [-abs_nonneg] at *; linarith) (by norm_num [-abs_nonneg] at *; linarith)
  refine ⟨o, ?_⟩
  have t := abs_add_le (dv (asif_df_add r s) - (dv r + dv s)) ((dv r - a) + (dv s - b))
  rw [show dv (asif_df_add r s) - (dv r + dv s) + (dv r - a + (dv s - b)) = dv (asif_df_add r s) - (a+b) by ring] at t
  have t2 := abs_add_le (dv r - a) (dv s - b)
  have n1 := h.near
  have n2 := g.near
  have q2 : |dv (asif_df_add r s) - (dv r + dv s)| ≤ 101/100/2^48*(2 * |a+b| + 2^24*(l+m)) := by
    refine q.trans ?_
    norm_num [-abs_nonneg] at *; linarith
  linarith

/-! ### Moving the argument -/

theorem real_int {w : W} {n : ℤ} (h : val w = n*2^149) : real w = n := by
  unfold real; rw [h, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]; field_simp

theorem one_real : finite (0x3f800000#32 : W) ∧ real 0x3f800000#32 = 1 :=
  ⟨by unfold finite; decide +kernel, (real_int (n := 1) (by decide +kernel)).trans (by norm_num)⟩

theorem value_pos {i : ℕ} (h : 0 < i) : 0 < AsIf.Grid.value AsIf.EFT.Lane.F.n i :=
  Nat.pos_of_ne_zero fun z => absurd (value_inj (z.trans (show 0 = AsIf.Grid.value AsIf.EFT.Lane.F.n 0 by decide +kernel))) (by omega)

/-- The difference with a small integer is exact. -/
theorem moved (h : Arg X y) {q : W} {n : ℤ} (fq : finite q) (hq : val q = -n*2^149) (y0 : 2^148 ≤ val y.hi) (y1 : val y.hi ≤ 2^153)
    (n0 : 0 ≤ n) (n1 : n*2^149 ≤ 2*val y.hi) : Ok (asif_df_add_f y q) ∧ dv (asif_df_add_f y q) = X - n := by
  obtain ⟨t, t0, t1, a, b⟩ : ∃ t : ℕ, 125 ≤ t ∧ t ≤ 129 ∧ 2^(t+23) ≤ (val y.hi).natAbs ∧ (val y.hi).natAbs ≤ 2^(t+24) := by
    rcases le_total (val y.hi) (2^149) with c | c
    · exact ⟨125, by omega, by omega, by omega, by omega⟩
    rcases le_total (val y.hi) (2^150) with c | c
    · exact ⟨126, by omega, by omega, by omega, by omega⟩
    rcases le_total (val y.hi) (2^151) with c | c
    · exact ⟨127, by omega, by omega, by omega, by omega⟩
    rcases le_total (val y.hi) (2^152) with c | c
    · exact ⟨128, by omega, by omega, by omega, by omega⟩
    · exact ⟨129, by omega, by omega, by omega, by omega⟩
  have rq : real q = -n := by have := real_int hq; push_cast at this; exact this
  have big : |real y.hi| + |real q| ≤ 2^100 := by
    have h1 : |real y.hi| ≤ 16 := (nat_le (n := 2^153)).mpr (by omega) |>.trans (by push_cast; norm_num)
    have h2 : |real q| ≤ 32 := (nat_le (n := 2^154)).mpr (by omega) |>.trans (by push_cast; norm_num)
    linarith [show (48:ℝ) ≤ 2^100 by norm_num]
  obtain ⟨p, e⟩ := shift t h.ok fq a b (by rw [hq]; exact (pow_dvd_pow 2 (by omega : t ≤ 149)).mul_left _) (by omega) (by omega) big
  exact ⟨(ok_of_pair p).1, by rw [e, h.value, rq]; ring⟩

/-! ### Next to 2 -/

/-- What is known about `log |Gamma (2+t)|`. -/
structure Size (T low high : ℝ) : Prop where
  up : |lgam (2+T)| ≤ high * |T| + 1/2^77
  down : low * |T| ≤ |lgam (2+T)| + 1/2^77
  pos : 0 ≤ T → low*T - 1/2^77 ≤ lgam (2+T) ∧ lgam (2+T) ≤ high*T + 1/2^77
  neg : T ≤ 0 → low*(-T) - 1/2^77 ≤ -lgam (2+T) ∧ -lgam (2+T) ≤ high*(-T) + 1/2^77

theorem size_of {p low high : ℝ} (g : |T*p - lgam (2+T)| ≤ 1000/2^60 * |T| + 1/2^78) (h : low + 1/1000 ≤ p) (h' : p ≤ high - 1/1000) (l0 : 0 ≤ low) :
    Size T low high := by
  have e := abs_le.mp g
  rcases le_total 0 T with s | s
  · rw [abs_of_nonneg s] at e
    have a : (low+1/1000)*T ≤ T*p := by rw [mul_comm T]; gcongr
    have b : T*p ≤ (high-1/1000)*T := by rw [mul_comm T]; gcongr
    have m : 0 ≤ low*T := by positivity
    have P : low*T - 1/2^77 ≤ lgam (2+T) ∧ lgam (2+T) ≤ high*T + 1/2^77 := by constructor <;> norm_num at e a b ⊢ <;> linarith [e.1, e.2]
    refine ⟨?_, ?_, fun _ => P, fun n => ?_⟩
    · rw [abs_le, abs_of_nonneg s]; constructor <;> linarith [P.1, P.2]
    · rw [abs_of_nonneg s]; linarith [P.1, le_abs_self (lgam (2+T))]
    · obtain rfl : T = 0 := le_antisymm n s
      have := P.1; have := P.2
      norm_num at *; constructor <;> linarith
  · rw [abs_of_nonpos s] at e
    have a : (low+1/1000)*(-T) ≤ -T*p := by rw [mul_comm (-T)]; gcongr; linarith
    have b : -T*p ≤ (high-1/1000)*(-T) := by rw [mul_comm (-T)]; gcongr; linarith
    have m : 0 ≤ low*(-T) := mul_nonneg l0 (by linarith)
    have P : low*(-T) - 1/2^77 ≤ -lgam (2+T) ∧ -lgam (2+T) ≤ high*(-T) + 1/2^77 := by constructor <;> norm_num at e a b ⊢ <;> linarith [e.1, e.2]
    refine ⟨?_, ?_, fun n => ?_, fun _ => P⟩
    · rw [abs_le, abs_of_nonpos s]; constructor <;> linarith [P.1, P.2]
    · rw [abs_of_nonpos s]; linarith [P.1, neg_abs_le (lgam (2+T))]
    · obtain rfl : T = 0 := le_antisymm s n
      have := P.1; have := P.2
      norm_num at *; constructor <;> linarith

theorem size_two (o : Ok t) (b : |dv t| ≤ 1/2+1/2^20) : Size (dv t) (24/100) (579/1000) := by
  obtain ⟨-, l, h⟩ := two_near o b
  exact size_of (two_gap b) (by linarith) (by linarith) (by norm_num)

theorem size_zero (o : Ok t) (b : |dv t| ≤ 1/60) : Size (dv t) (414/1000) (432/1000) := by
  obtain ⟨-, l, h⟩ := two_on o (b.trans (by norm_num)) AsIf.Lgamma.steady_zero (by push_cast; rw [_root_.sub_zero]; exact b)
  push_cast at l h
  exact size_of (two_gap (b.trans (by norm_num))) (by linarith) (by linarith) (by norm_num)

/-- `t` times the polynomial is `log |Gamma (2+t)|`. -/
theorem lg2_is (o : Ok t) (b : |dv t| ≤ 1/2+1/2^20) (lo : 1/2^100 ≤ |dv t|) :
    Is (asif_df_mul t (asif_lgamma_2_div_t t)) (lgam (2+dv t)) ((82/10 * |dv t| + 1/2^29)/2^48) := by
  obtain ⟨i, l, h⟩ := two_near o b
  have g := two_gap b
  have T0 := abs_nonneg (dv t)
  have ti : Is t (dv t) 0 := ⟨o, by simp⟩
  generalize dv t = T at *
  generalize P2 T = P at *
  have P0 : |P| = P := abs_of_pos (by linarith)
  have TP : |T| * |P| ≤ 578/1000 * |T| := by rw [P0, mul_comm]; gcongr
  have TP' : 241/1000 * |T| ≤ |T| * |P| := by rw [P0, mul_comm]; gcongr
  have m := ti.mul i (by positivity) (by rw [P0]; norm_num; linarith) (by norm_num at lo ⊢; linarith) (by norm_num at b ⊢; linarith) le_rfl
  refine ⟨m.1, ?_⟩
  have a := abs_add_le (dv (asif_df_mul t (asif_lgamma_2_div_t t)) - T*P) (T*P - lgam (2+T))
  rw [sub_add_sub_cancel] at a
  have q := m.2
  norm_num [-abs_nonneg] at q g a TP ⊢; linarith

theorem lg2_loose (o : Ok t) (b : |dv t| ≤ 1/2+1/2^20) :
    Loose (asif_df_mul t (asif_lgamma_2_div_t t)) (lgam (2+dv t)) ((82/10 * |dv t| + 1/2^29)/2^48) (1/2^24*(6/10 * |dv t| + 1/2^40)) := by
  obtain ⟨i, l, h⟩ := two_near o b
  have g := two_gap b
  have T0 := abs_nonneg (dv t)
  have f1 : Erf.Fit ((1+1/2^22) * |dv t| + 1/2^40) t := Erf.Fit.of_ok o le_rfl (by norm_num; linarith) T0
  have w : |dv (asif_lgamma_2_div_t t)| ≤ 5782/10000 := by
    have := abs_le.mp i.2
    rw [abs_le]; constructor <;> norm_num at this ⊢ <;> linarith [this.1, this.2]
  have f2 : Erf.Fit (5785/10000) (asif_lgamma_2_div_t t) := Erf.Fit.of_ok i.1 w (by norm_num) (by norm_num)
  obtain ⟨F, e⟩ := Erf.mul_fit f1 f2 (by norm_num; linarith) (by norm_num at b ⊢; linarith)
  refine ⟨F.hi, F.lo, ?_, F.small.trans (by norm_num; linarith)⟩
  have p := mul_le_abs (le_refl |dv t|) i.2
  generalize dv t = T at *
  generalize P2 T = P at *
  generalize asif_df_mul t (asif_lgamma_2_div_t t) = r at *
  generalize dv (asif_lgamma_2_div_t t) = d at *
  have a := abs_add_le (dv r - T*d + T*(d - P)) (T*P - lgam (2+T))
  have a2 := abs_add_le (dv r - T*d) (T*(d - P))
  rw [show dv r - T*d + T*(d - P) + (T*P - lgam (2+T)) = dv r - lgam (2+T) by ring] at a
  norm_num [-abs_nonneg] at e g a a2 p ⊢; linarith

/-- From 3/2 to 5/2, relative to the result. -/
theorem near_two (o : Ok t) (b : |dv t| ≤ 1/2+1/2^20) (lo : 1/2^25 ≤ |dv t|) :
    Is (asif_df_mul t (asif_lgamma_2_div_t t)) (lgam (2+dv t)) (26/2^48 * |lgam (2+dv t)|) := by
  obtain ⟨i, l, h⟩ := two_near o b
  have g := two_gap b
  have T0 := abs_nonneg (dv t)
  have ti : Is t (dv t) 0 := ⟨o, by simp⟩
  generalize dv t = T at *
  generalize P2 T = P at *
  have P0 : |P| = P := abs_of_pos (by linarith)
  have TP : |T| * |P| ≤ 578/1000 * |T| := by rw [P0, mul_comm]; gcongr
  have TP' : 241/1000 * |T| ≤ |T| * |P| := by rw [P0, mul_comm]; gcongr
  have m := ti.mul i (by positivity) (by rw [P0]; norm_num; linarith) (by norm_num at lo ⊢; linarith) (by norm_num at b ⊢; linarith) le_rfl
  refine ⟨m.1, ?_⟩
  have a := abs_add_le (dv (asif_df_mul t (asif_lgamma_2_div_t t)) - T*P) (T*P - lgam (2+T))
  rw [sub_add_sub_cancel] at a
  have q := m.2
  have c := abs_sub_abs_le_abs_sub (T*P) (lgam (2+T))
  rw [abs_mul] at c
  norm_num [-abs_nonneg] at q g a TP TP' lo c ⊢; linarith

/-! ### The logarithm of `1+t` -/

theorem ln1p_eq (o : Ok t) : asif_lgamma_log1p_df t = if |real t.hi| < 1/2^6 then asif_df_mul (AsIf.Invsoftplus.slope t) t
    else asif_lgamma_log_df_pos (asif_df_add_f t 0x3f800000#32) := by
  rw [AsIf.Invsoftplus.log1p_eq]
  unfold AsIf.Invsoftplus.logPart
  rw [AsIfReal.Invsoftplus.mag_test o.hi]
  by_cases c : |real t.hi| < 1/2^6
  · rw [decide_eq_true c, Bool.cond_true, ite_eq_left c]
  · rw [decide_eq_false c, Bool.cond_false, ite_eq_right c]

theorem self (o : Ok t) : Softplus.Rel t (dv t) 0 := ⟨o, by simp⟩

/-- `log (1+t)` from 1/64 on. The bound `L` depends on the binade of `1+t`. -/
theorem ln1p_far (o : Ok t) (b : |dv t| ≤ 1/2+1/2^20) (c : 1/2^6 ≤ |real t.hi|) {L : ℝ}
    (hL : 0 < dv t ∧ L = 152/10 ∨ dv t < 0 ∧ 5005/10000 ≤ 1 + dv t ∧ L = 233/10 ∨ dv t < 0 ∧ L = 309/10) :
    Loose (asif_lgamma_log1p_df t) (log (1+dv t)) (L/2^48) (1/2^24*(1+1/2^18) * |log (1+dv t)|) := by
  rw [ln1p_eq o, ite_eq_right (not_lt.mpr c)]
  have p := (Rsqrt1p.ok_parts o).1
  have T1 : 1/65 ≤ |dv t| := by norm_num [-abs_nonneg] at p c ⊢; linarith
  have ti : Is t (dv t) 0 := ⟨o, by simp⟩
  obtain ⟨f1, r1⟩ := one_real
  have bb := abs_le.mp b
  have Z0 : 4999/10000 ≤ 1 + dv t := by norm_num at bb ⊢; linarith [bb.1]
  have j := ti.addf (q := 0x3f800000#32) f1 (by positivity) (by rw [r1, abs_one, abs_of_pos (by linarith : 0 < dv t + 1)]; norm_num at b ⊢; linarith [bb.1])
    (by rw [r1, abs_one]; norm_num at b ⊢; linarith) le_rfl
  rw [r1, abs_of_pos (by linarith : 0 < dv t + 1)] at j
  generalize asif_df_add_f t 0x3f800000#32 = y at *
  generalize dv t = T at *
  have R {δ : ℝ} (h : 101/100*(T + 1 + |T|) ≤ δ*(1+T)) : Softplus.Rel y (1+T) δ := by
    refine ⟨j.1, ?_⟩
    rw [abs_of_pos (by linarith : 0 < 1+T), add_comm 1 T]
    refine j.2.trans ?_
    calc _ = 101/100*(T + 1 + |T|)/2^48 := by ring
      _ ≤ δ*(1+T)/2^48 := div_le_div_of_nonneg_right h (by positivity)
      _ = _ := by ring
  have size : 1/100 ≤ |log (1+T)| := by
    rcases le_total 0 T with s | s
    · rw [abs_of_nonneg s] at T1 b
      have l := Real.one_sub_inv_le_log_of_pos (show 0 < 1+T by linarith)
      have e : 1 - (1+T)⁻¹ = T/(1+T) := by field_simp; ring
      have : 1/100 ≤ T/(1+T) := by rw [le_div_iff₀ (by linarith)]; norm_num at b ⊢; linarith
      rw [e] at l
      exact (this.trans l).trans (le_abs_self _)
    · rw [abs_of_nonpos s] at T1
      have := Real.log_le_sub_one_of_pos (show 0 < 1+T by linarith)
      exact le_trans (by linarith) (neg_le_abs _)
  have done {δ : ℝ} {k j n : ℕ} (R : Softplus.Rel y (1+T) δ) (δ0 : 0 ≤ δ) (δ1 : δ ≤ 10) (k1 : k ≤ 60) (lo : 1.001/2^k ≤ 1+T) (hi : 1+T ≤ 0.999*2^j)
      (j5 : j ≤ 5) (kn : k + 1 ≤ n) (jn : j ≤ n) (e : 7.5*n + 6.16 + 1.0001*δ ≤ L) (L1 : L ≤ 100) :
      Loose (asif_lgamma_log_df_pos y) (log (1+T)) (L/2^48) (1/2^24*(1+1/2^18) * |log (1+T)|) := by
    obtain ⟨-, -, ok, near⟩ := AsIfReal.Cloglog.ln_any R δ0 (δ1.trans (by norm_num)) k1 lo hi j5 kn jn
    have near : |dv (asif_lgamma_log_df_pos y) - log (1+T)| ≤ L/2^48 := near.trans (div_le_div_of_nonneg_right e (by positivity))
    have L2 : L/2^48 ≤ 1/2^41 := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num; linarith
    refine Loose.of ⟨ok ?_, near⟩ (by norm_num at L2 size ⊢; linarith)
    have := abs_sub_abs_le_abs_sub (log (1+T)) (dv (asif_lgamma_log_df_pos y))
    rw [abs_sub_comm] at this
    norm_num at L2 size ⊢; linarith
  rcases hL with ⟨s, rfl⟩ | ⟨s, d, rfl⟩ | ⟨s, rfl⟩
  · rw [abs_of_pos s] at T1 b R
    exact done (k := 0) (j := 1) (n := 1) (δ := 1.35) (R (by norm_num at b ⊢; linarith)) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num; linarith) (by norm_num at b ⊢; linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [abs_of_neg s] at T1 b R
    exact done (k := 1) (j := 0) (n := 2) (δ := 2.03) (R (by norm_num; linarith)) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num at d ⊢; linarith) (by norm_num; linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [abs_of_neg s] at T1 b R
    exact done (k := 2) (j := 0) (n := 3) (δ := 2.03) (R (by norm_num; linarith)) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num; linarith) (by norm_num; linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- `log (1+t)` below 1/64, relative to the result. -/
theorem ln1p_low (o : Ok t) (c : |real t.hi| < 1/2^6) (lo : 1/2^55 ≤ |dv t|) :
    Is (asif_lgamma_log1p_df t) (log (1+dv t)) (174/10/2^48 * |log (1+dv t)|) := by
  have r := log1p_small (self o) lo le_rfl (by norm_num) c
  refine ⟨r.ok, r.err.trans ?_⟩
  gcongr; unfold slopeGap; norm_num

/-- The same with an absolute error, for all small arguments. -/
theorem ln1p_tiny (o : Ok t) (c : |real t.hi| < 1/2^6) :
    Loose (asif_lgamma_log1p_df t) (log (1+dv t)) (51/100/2^48) (1/2^29) := by
  rw [ln1p_eq o, ite_eq_left c]
  obtain ⟨a, b, -, d, e⟩ := AsIfReal.Invsoftplus.slope_value (self o) le_rfl (by norm_num) c.le
  exact ⟨a, b, e.trans (by norm_num), d⟩

/-- `|log (1+t)|` between multiples of `|t|`, from -1/2 to 1/2. -/
theorem ln1p_size (b : |T| ≤ 1/2+1/2^20) : (0 ≤ T → 66/100*T ≤ log (1+T) ∧ log (1+T) ≤ T) ∧
    (T ≤ 0 → -T ≤ -log (1+T) ∧ -log (1+T) ≤ 2001/1000*(-T)) := by
  have bb := abs_le.mp b
  have Z0 : 4999/10000 ≤ 1 + T := by norm_num at bb ⊢; linarith [bb.1]
  have u := Real.log_le_sub_one_of_pos (show 0 < 1+T by linarith)
  have l := Real.one_sub_inv_le_log_of_pos (show 0 < 1+T by linarith)
  have e : 1 - (1+T)⁻¹ = T/(1+T) := by field_simp; ring
  rw [e] at l
  constructor <;> intro s
  · have : 66/100*T ≤ T/(1+T) := by
      rw [le_div_iff₀ (by linarith), mul_assoc, mul_left_comm]
      have : 66/100*(1+T) ≤ 1 := by norm_num at bb ⊢; linarith [bb.2]
      calc _ ≤ T*1 := by gcongr
        _ = T := by ring
    constructor <;> linarith
  · have : -T/(1+T) ≤ 2001/1000*(-T) := by
      rw [div_le_iff₀ (by linarith)]
      have : 1 ≤ 2001/1000*(1+T) := by linarith
      calc -T = -T*1 := by ring
        _ ≤ -T*(2001/1000*(1+T)) := mul_le_mul_of_nonneg_left this (by linarith)
        _ = _ := by ring
    rw [neg_div] at this
    constructor <;> linarith

/-! ### From 1/2 to 3/2 -/

theorem lgam_middle (h : -1 < T) : lgam (1+T) = lgam (2+T) + -log (1+T) := by
  have := lgam_add_one (show 0 < 1+T by linarith)
  rw [show 1+T+1 = 2+T by ring] at this
  linarith

/-- Next to 1, relative to the result. -/
theorem middle_low (o : Ok t) (c : |real t.hi| < 1/2^6) (lo : 1/2^25 ≤ |dv t|) :
    Is (middle t) (lgam (1+dv t)) (53/2^48 * |lgam (1+dv t)|) := by
  have p := (Rsqrt1p.ok_parts o).2.1
  have T1 : |dv t| ≤ 1/60 := by norm_num [-abs_nonneg] at p c ⊢; linarith
  have b : |dv t| ≤ 1/2+1/2^20 := T1.trans (by norm_num)
  have i := lg2_loose o b
  have j := ln1p_low o c (le_trans (by norm_num) lo)
  have s := size_zero o T1
  have g := log_size T1
  have q := ln1p_size b
  have bb := abs_le.mp T1
  unfold middle
  rw [lgam_middle (by linarith [bb.1])]
  generalize dv t = T at *
  have far : 55/100 * |T| ≤ |lgam (2+T) + -log (1+T)| := by
    rcases le_total 0 T with n | n
    · have u := (s.pos n).2
      have v := g.1
      rw [abs_of_nonneg n] at v lo ⊢
      rw [abs_of_nonneg (le_trans (by positivity) (q.1 n).1)] at v
      have := neg_le_abs (lgam (2+T) + -log (1+T))
      norm_num at u v lo ⊢; linarith
    · have u := (s.neg n).2
      have v := (q.2 n).1
      rw [abs_of_nonpos n] at lo ⊢
      have := le_abs_self (lgam (2+T) + -log (1+T))
      norm_num at u v lo ⊢; linarith
  have w := s.up
  have j := (Loose.of j (by have := abs_nonneg (log (1+T)); norm_num [-abs_nonneg] at this ⊢; linarith)).minus
  refine i.add j ?_ ?_ ?_
  all_goals
    have g2 := g.2
    try rw [abs_neg]
    norm_num [-abs_nonneg] at *; linarith

/-- Farther from 1. -/
theorem middle_far (o : Ok t) (b : |dv t| ≤ 1/2+1/2^20) (c : 1/2^6 ≤ |real t.hi|) {L : ℝ}
    (hL : 0 < dv t ∧ L = 152/10 ∨ dv t < 0 ∧ 5005/10000 ≤ 1 + dv t ∧ L = 233/10 ∨ dv t < 0 ∧ L = 309/10) :
    Is (middle t) (lgam (1+dv t)) ((L + 15 * |dv t|)/2^48) := by
  have i := lg2_loose o b
  have j := (ln1p_far o b c hL).minus
  have s := size_two o b
  have q := ln1p_size b
  have p := (Rsqrt1p.ok_parts o).1
  have T1 : 1/65 ≤ |dv t| := by norm_num [-abs_nonneg] at p c ⊢; linarith
  have bb := abs_le.mp b
  unfold middle
  rw [lgam_middle (by linarith [bb.1])]
  have L1 : L ≤ 309/10 := by rcases hL with h | h | h <;> linarith [h.2]
  have L0 : 0 ≤ L := by rcases hL with h | h | h <;> linarith [h.2]
  have L1 := hL
  generalize dv t = T at *
  have far : 8/100 * |T| ≤ |lgam (2+T) + -log (1+T)| ∧ |log (1+T)| ≤ 2001/1000 * |T| ∧
      2 * |lgam (2+T) + -log (1+T)| + |log (1+T)| ≤ 553/100 * |T| := by
    rcases le_total 0 T with n | n
    · have u := s.pos n
      have v := q.1 n
      rw [abs_of_nonneg n] at T1 ⊢
      rw [abs_of_nonneg (le_trans (by positivity) v.1), abs_of_nonpos (by norm_num at u ⊢; linarith [u.2, v.1])]
      norm_num at u v ⊢; refine ⟨?_, ?_, ?_⟩ <;> linarith [u.1, u.2, v.1, v.2]
    · have u := s.neg n
      have v := q.2 n
      rw [abs_of_nonpos n] at T1 ⊢
      rw [abs_of_nonpos (by linarith [v.1] : log (1+T) ≤ 0), abs_of_nonneg (by norm_num at u ⊢; linarith [u.2, v.1])]
      norm_num at u v ⊢; refine ⟨?_, ?_, ?_⟩ <;> linarith [u.1, u.2, v.1, v.2]
  obtain ⟨f1, f2, f3⟩ := far
  have w := s.up
  have L2 : L/2^48 ≤ 1/2^43 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    rcases hL with h | h | h <;> norm_num <;> linarith [h.2]
  clear hL L1
  refine i.add j ?_ ?_ ?_
  · norm_num [-abs_nonneg] at *; linarith
  · rw [abs_neg]; norm_num [-abs_nonneg] at *; linarith
  · rw [show (L + 15 * |T|)/2^48 = L/2^48 + 15/2^48 * |T| by ring]
    norm_num [-abs_nonneg] at *; linarith

/-! ### Below 1/2 -/

theorem lgam_small (h : -1 < X) (h0 : X ≠ 0) : lgam X = lgam (2+X) + -log |X| + -log (1+X) := by
  have p : 0 < 1+X := by linarith
  have n : Real.Gamma X ≠ 0 := by
    refine Real.Gamma_ne_zero fun m e => ?_
    rcases Nat.eq_zero_or_pos m with rfl | k
    · simp at e; exact h0 e
    · have : (1:ℝ) ≤ m := by exact_mod_cast k
      linarith
  have a := lgam_add_one p
  have b : lgam (1+X) = log |X| + lgam X := by
    unfold lgam
    rw [add_comm, Real.Gamma_add_one h0, abs_mul, Real.log_mul (abs_ne_zero.mpr h0) (abs_ne_zero.mpr n)]
  rw [show 1+X+1 = 2+X by ring] at a
  linarith

/-- The logarithm of a word below 1. -/
theorem ln_word {w : W} (w0 : 0 < w.toNat) (w1 : w.toNat ≤ 0x3f000000) (hw : real w ≤ 1/2) :
    Loose (asif_lgamma_log_df_pos ⟨w, 0x00000000#32⟩) (log (real w)) ((73/10*(-log (real w)) + 73/10)/2^48)
      (1/2^24*((1 + 1/2^10)*(-log (real w)) + 1/2^3)) ∧ 69/100 ≤ -log (real w) := by
  obtain ⟨a, b, c, d⟩ := AsIfReal.E1.log_near w0 (w1.trans (by decide))
  have p : 0 < real w := by
    have : 0 < val w := by rw [AsIf.Log2.val_pos (x := w) (by omega)]; exact_mod_cast value_pos w0
    unfold real; positivity
  have l := Real.log_le_log p hw
  rw [one_div, Real.log_inv] at l
  have t := Real.log_two_gt_d9
  have s : |log (real w)| = -log (real w) := abs_of_nonpos (by linarith)
  rw [s] at c d
  exact ⟨⟨a, b, c.trans (le_of_eq (by norm_num)), d.trans (le_of_eq (by ring))⟩, by linarith⟩

/-- The first sum. -/
theorem small_sum (o : Ok t) (b : |dv t| ≤ 1/2) {w : W} (hw : real w = |dv t|) (w0 : 0 < w.toNat) (w1 : w.toNat ≤ 0x3f000000) :
    ∃ g : ℝ, g = -log |dv t| ∧ 69/100 ≤ g ∧ g ≤ 104 ∧ 2/5 ≤ lgam (2+dv t) + g ∧
    Is (asif_df_add (asif_df_mul t (asif_lgamma_2_div_t t)) (minus (asif_lgamma_log_df_pos ⟨w, 0x00000000#32⟩))) (lgam (2+dv t) + g)
      ((82/10 * |dv t| + 73/10*g + 744/100 + 101/100*(2*(lgam (2+dv t) + g) + 6/10 * |dv t| + (1+1/2^10)*g))/2^48) := by
  obtain ⟨l, l0⟩ := ln_word w0 w1 (hw.trans_le b)
  have l := l.minus
  rw [hw] at l l0
  have i := lg2_loose o (b.trans (by norm_num))
  have s := (size_two o (b.trans (by norm_num))).up
  have T0 := abs_nonneg (dv t)
  -- The word is at least the smallest one.
  have p : 1/2^149 ≤ real w := by
    have : 1 ≤ val w := by rw [AsIf.Log2.val_pos (x := w) (by omega)]; exact_mod_cast value_pos w0
    unfold real; gcongr; exact_mod_cast this
  have := Real.log_le_log (by positivity) p
  rw [hw, one_div, Real.log_inv, Real.log_pow] at this
  have tl := Real.log_two_lt_d9
  push_cast at this
  have g1 : -log |dv t| ≤ 104 := by linarith
  generalize -log |dv t| = g at *
  generalize dv t = T at *
  have low : 2/5 ≤ lgam (2+T) + g := by have := (abs_le.mp s).1; norm_num at this b ⊢; linarith
  have low2 : 2/5*g ≤ lgam (2+T) + g := by have := (abs_le.mp s).1; norm_num at this b ⊢; linarith
  refine ⟨_, rfl, l0, g1, low, i.add l ?_ ?_ ?_⟩
  · rw [abs_of_pos (by linarith : 0 < lgam (2+T) + g)]; norm_num at *; linarith
  · rw [abs_of_pos (by linarith : 0 < g)]; norm_num at *; linarith
  · rw [abs_of_pos (by linarith : 0 < lgam (2+T) + g)]; norm_num at *; linarith

/-- **Below 1/64.** -/
theorem small_low (o : Ok t) (c : |real t.hi| < 1/2^6) {w : W} (hw : real w = |dv t|) (w0 : 0 < w.toNat) (w1 : w.toNat ≤ 0x3f000000) :
    Is (small t ⟨w, 0x00000000#32⟩) (lgam (dv t)) ((134/10*lgam (dv t) + 86/10)/2^48) ∧ 3 ≤ lgam (dv t) := by
  have p := (Rsqrt1p.ok_parts o).2.1
  have T1 : |dv t| ≤ 1/60 := by norm_num [-abs_nonneg] at p c ⊢; linarith
  have T2 : |dv t| ≤ 1/63 := by norm_num [-abs_nonneg] at p c ⊢; linarith
  have T3 : 0 < |dv t| := by
    rw [← hw]
    have : 0 < val w := by rw [AsIf.Log2.val_pos (x := w) (by omega)]; exact_mod_cast value_pos w0
    unfold real; positivity
  obtain ⟨g, hg, g0, g9, s0, i⟩ := small_sum o (T1.trans (by norm_num)) hw w0 w1
  have j := (ln1p_tiny o c).minus
  have s := abs_le.mp (size_two o (T1.trans (by norm_num))).up
  have q := abs_le.mp (log_size T1).2
  have bb := abs_le.mp T1
  have g3 : 346/100 ≤ g := by
    have a := Real.log_le_log T3 (T2.trans (by norm_num : (1:ℝ)/63 ≤ 1/2^5))
    rw [one_div, Real.log_inv, Real.log_pow] at a
    have := Real.log_two_gt_d9
    push_cast at a; rw [hg]; linarith
  have T0 : dv t ≠ 0 := fun h => by rw [h, abs_zero] at T3; exact lt_irrefl _ T3
  unfold small
  rw [lgam_small (by linarith [bb.1]) T0, ← hg]
  generalize dv t = T at *
  have V3 : 3 ≤ lgam (2+T) + g + -log (1+T) := by norm_num at s q T2 ⊢; linarith [s.1, q.2]
  refine ⟨(Loose.of i ?_).add j ?_ ?_ ?_, V3⟩
  · rw [abs_of_pos (by linarith : 0 < lgam (2+T) + g)]; norm_num at *; linarith [s.1]
  · rw [abs_of_pos (by linarith : 0 < lgam (2+T) + g), abs_of_pos (by linarith : 0 < lgam (2+T) + g + -log (1+T))]
    norm_num at *; linarith [s.1, s.2, q.1, q.2]
  · rw [abs_of_pos (by linarith : 0 < lgam (2+T) + g), abs_neg]; have := abs_le.mpr q; norm_num at *; linarith [s.2]
  · rw [abs_of_pos (by linarith : 0 < lgam (2+T) + g), abs_of_pos (by linarith : 0 < lgam (2+T) + g + -log (1+T))]
    norm_num at *; linarith [s.1, s.2, q.1, q.2]

/-- **From 1/64 to 1/2.** -/
theorem small_far (o : Ok t) (b : |dv t| ≤ 1/2) (c : 1/2^6 ≤ |real t.hi|) {w : W} (hw : real w = |dv t|) (w0 : 0 < w.toNat)
    (w1 : w.toNat ≤ 0x3f000000) {L : ℝ}
    (hL : 0 < dv t ∧ L = 152/10 ∨ dv t < 0 ∧ 5005/10000 ≤ 1 + dv t ∧ L = 233/10 ∨ dv t < 0 ∧ L = 309/10) :
    Is (small t ⟨w, 0x00000000#32⟩) (lgam (dv t)) ((134/10*lgam (dv t) + L + 8 + 22 * |dv t|)/2^48) ∧ 1/10 ≤ lgam (dv t) := by
  have b' : |dv t| ≤ 1/2+1/2^20 := b.trans (by norm_num)
  obtain ⟨g, hg, g0, g9, s0, i⟩ := small_sum o b hw w0 w1
  have j := (ln1p_far o b' c hL).minus
  have s := size_two o b'
  have q := ln1p_size b'
  have bb := abs_le.mp b
  have T0 : dv t ≠ 0 := by rcases hL with h | h | h <;> [exact h.1.ne'; exact h.1.ne; exact h.1.ne]
  have T1 : 1/65 ≤ |dv t| := by have p := (Rsqrt1p.ok_parts o).1; norm_num [-abs_nonneg] at p c ⊢; linarith
  unfold small
  rw [lgam_small (by linarith [bb.1]) T0, ← hg]
  have L0 : 152/10 ≤ L ∧ L ≤ 309/10 := by rcases hL with h | h | h <;> constructor <;> linarith [h.2]
  clear hL
  generalize dv t = T at *
  have key : 1/10 ≤ lgam (2+T) + g + -log (1+T) ∧ g ≤ lgam (2+T) + g + -log (1+T) + |T| ∧
      lgam (2+T) + g ≤ lgam (2+T) + g + -log (1+T) + |T| ∧ |log (1+T)| ≤ 2001/1000 * |T| := by
    rcases le_total 0 T with n | n
    · have u := s.pos n
      have v := q.1 n
      rw [abs_of_nonneg n] at *
      rw [abs_of_nonneg (le_trans (by positivity) v.1)]
      norm_num at u v ⊢; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [u.1, u.2, v.1, v.2]
    · have u := s.neg n
      have v := q.2 n
      rw [abs_of_nonpos n] at *
      rw [abs_of_nonpos (by linarith [v.1] : log (1+T) ≤ 0)]
      norm_num at u v ⊢; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [u.1, u.2, v.1, v.2]
  obtain ⟨V0, k1, k2, k3⟩ := key
  have Lt : L/2^48 ≤ 1/2^43 := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num; linarith [L0.2]
  have k4 := (abs_le.mp s.up).2
  have sm := i
  refine ⟨(Loose.of i ?_).add j ?_ ?_ ?_, V0⟩
  · rw [abs_of_pos (by linarith : 0 < lgam (2+T) + g)]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    norm_num at *; linarith
  · rw [abs_of_pos (by linarith : 0 < lgam (2+T) + g), abs_of_pos (by linarith : 0 < lgam (2+T) + g + -log (1+T))]
    norm_num at *; linarith
  · rw [abs_of_pos (by linarith : 0 < lgam (2+T) + g), abs_neg]; norm_num at *; linarith
  · rw [abs_of_pos (by linarith : 0 < lgam (2+T) + g), abs_of_pos (by linarith : 0 < lgam (2+T) + g + -log (1+T))]
    rw [show (134/10*(lgam (2+T) + g + -log (1+T)) + L + 8 + 22 * |T|)/2^48 =
      L/2^48 + (134/10*(lgam (2+T) + g + -log (1+T)) + 8 + 22 * |T|)/2^48 by ring]
    norm_num at *; linarith

/-! ### From 5/2 to 10 -/

theorem down_words : ∀ j : ℕ, j < 10 → finite (fneg (ofInt (1#32 + BitVec.ofNat 32 j))) ∧
    val (fneg (ofInt (1#32 + BitVec.ofNat 32 j))) = -((j:ℤ)+1)*2^149 := by unfold finite; decide +kernel
theorem next_words : ∀ j : ℕ, j < 9 → fneg (ofInt (BitVec.ofInt 32 (j:ℤ) + 2#32)) = fneg (ofInt (1#32 + BitVec.ofNat 32 (j+1))) ∧
    stepsTo 1#32 (BitVec.ofInt 32 (j:ℤ)) = j := by decide +kernel

/-- `(X-1)*...*(X-n)`. -/
noncomputable def fallR (X : ℝ) (n : ℕ) : ℝ := ∏ j ∈ Finset.range n, (X - (j+1))

theorem fallR_succ (X : ℝ) (n : ℕ) : fallR X (n+1) = fallR X n*(X - (n+1)) := by unfold fallR; rw [Finset.prod_range_succ]

theorem fallR_ge {n : ℕ} (h : n + 14999/10000 ≤ X) : 1 ≤ fallR X n ∧ (0 < n → 14999/10000 ≤ fallR X n) := by
  induction n with
  | zero => simp [fallR]
  | succ n ih =>
    push_cast at h
    have i := (ih (by linarith)).1
    have : 14999/10000 ≤ fallR X (n+1) := by
      rw [fallR_succ]
      calc (14999/10000:ℝ) = 1*(14999/10000) := by ring
        _ ≤ _ := by gcongr; linarith
    exact ⟨by linarith, fun _ => this⟩

theorem fallR_le {n : ℕ} (h : n + 14999/10000 ≤ X) (h' : X ≤ 11) : fallR X n ≤ 11^n := by
  induction n with
  | zero => simp [fallR]
  | succ n ih =>
    push_cast at h
    have i := ih (by linarith)
    rw [fallR_succ, pow_succ]
    have : (0:ℝ) ≤ n := by positivity
    gcongr <;> linarith

theorem lgam_fall {n : ℕ} (h : n + 14999/10000 ≤ X) : lgam X = lgam (X - n) + log (fallR X n) := by
  induction n with
  | zero => simp [fallR]
  | succ n ih =>
    push_cast at h
    have p := (fallR_ge (X := X) (n := n) (by linarith)).1
    have a := lgam_add_one (show 0 < X - (n+1) by linarith)
    rw [show X - (n+1) + 1 = X - n by ring] at a
    have e := fallR_succ X n
    rw [ih (by linarith), e, Real.log_mul (by linarith) (by linarith), a]; push_cast; ring

/-- The product. -/
theorem fall_near (h : Arg X y) (y0 : 2^150 ≤ val y.hi) (y1 : val y.hi ≤ 2^153) (X1 : X ≤ 11) {n : ℕ} (n8 : n ≤ 8) (hn : n + 14999/10000 ≤ X)
    (hv : (n:ℤ)*2^149 ≤ val y.hi) : Is (fall y n) (fallR X n) (602/100*n/2^48*fallR X n) := by
  induction n with
  | zero =>
    have := is_word (w := 0x3f800000#32) (by unfold finite; decide +kernel)
    rw [one_real.2] at this
    simpa [fallR, fall, loop] using this
  | succ n ih =>
    push_cast at hn hv
    have i := ih (by omega) (by linarith) (by omega)
    obtain ⟨f, e⟩ := down_words n (by omega)
    obtain ⟨o, d⟩ := moved h (n := (n:ℤ)+1) f e (by omega) y1 (by omega) (by omega)
    have p := (fallR_ge (X := X) (n := n) (by linarith)).1
    have z : Is (asif_df_add_f y (fneg (ofInt (1#32 + BitVec.ofNat 32 n)))) (X - (n+1)) 0 := ⟨o, by rw [d]; push_cast; simp⟩
    have e := fallR_succ X n
    have up : fallR X n ≤ 11^8 := (fallR_le (by linarith) X1).trans (pow_le_pow_right₀ (by norm_num) (by omega))
    have nr : (n:ℝ) ≤ 7 := by exact_mod_cast (by omega : n ≤ 7)
    have n0 : (0:ℝ) ≤ n := by positivity
    have q0 : 14/10 ≤ X - (n+1) := by linarith
    have q1 : X - (n+1) ≤ 11 := by linarith
    change Is (asif_df_mul (fall y n) (asif_df_add_f y (fneg (ofInt (1#32 + BitVec.ofNat 32 n))))) _ _
    rw [e]
    generalize fallR X n = P at *
    generalize X - ((n:ℝ)+1) = Q at *
    have PQ : 1 ≤ P*Q := by nlinarith
    refine i.mul z ?_ ?_ ?_ ?_ ?_
    · rw [abs_of_pos (by linarith : 0 < P), le_div_iff₀ (by positivity)]
      have : 602/100*(n:ℝ)/2^48*2^20 ≤ 1 := by norm_num; linarith
      calc _ = 602/100*(n:ℝ)/2^48*2^20*P := by ring
        _ ≤ 1*P := by gcongr
        _ = P := one_mul P
    · positivity
    · rw [abs_of_pos (by linarith : 0 < P), abs_of_pos (by linarith : 0 < Q)]; exact le_trans (by norm_num) PQ
    · rw [abs_of_pos (by linarith : 0 < P), abs_of_pos (by linarith : 0 < Q)]
      calc P*Q ≤ 11^8*11 := by gcongr
        _ ≤ _ := by norm_num
    · rw [abs_of_pos (by linarith : 0 < P), abs_of_pos (by linarith : 0 < Q)]
      have a : 602/100*(n:ℝ)/2^48*(P*Q)*(1/2^21) ≤ 5/1000/2^48*(P*Q) := by
        have : 602/100*(n:ℝ)/2^48*(1/2^21) ≤ 5/1000/2^48 := by norm_num; linarith
        calc _ = 602/100*(n:ℝ)/2^48*(1/2^21)*(P*Q) := by ring
          _ ≤ _ := by gcongr
      have b : (1:ℝ)/2^145 ≤ 5/1000/2^48*(P*Q) := le_trans (by norm_num) (mul_le_mul_of_nonneg_left PQ (by positivity))
      push_cast
      calc _ = 602/100*(n:ℝ)/2^48*(P*Q) + 602/100*(n:ℝ)/2^48*(P*Q)*(1/2^21) + 601/100/2^48*(P*Q) + 1/2^145 := by ring
        _ ≤ 602/100*(n:ℝ)/2^48*(P*Q) + 5/1000/2^48*(P*Q) + 601/100/2^48*(P*Q) + 5/1000/2^48*(P*Q) := by gcongr
        _ = _ := by ring

/-- The logarithm from 1.4 on. -/
theorem ln_mid {Z δ : ℝ} (R : Softplus.Rel y Z δ) (δ0 : 0 ≤ δ) (δ1 : δ ≤ 10^4) (lo : 14/10 ≤ Z) (hi : Z ≤ 2^122) :
    Is (asif_lgamma_log_df_pos y) (log Z) ((1083/100*log Z + 137/10 + 10001/10000*δ)/2^48) := by
  by_cases c : 801/100 ≤ Z
  · exact (ln_large R δ0 δ1 (by norm_num at c ⊢; linarith) hi).mono (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  have c := not_le.mp c
  have Z0 : 0 < Z := by linarith
  have t0 := Real.log_two_gt_d9
  have far : 1/4 ≤ log Z := by
    have := Real.one_sub_inv_le_log_of_pos Z0
    have : Z⁻¹ ≤ 1/14*10 := by rw [inv_le_comm₀ Z0 (by norm_num)]; norm_num; linarith
    linarith
  have use {j : ℕ} (hi : Z ≤ 999/1000*2^(j+1)) (j5 : j + 1 ≤ 5) (lz : 0 < j → 999/1000*2^j ≤ Z) :
      Is (asif_lgamma_log_df_pos y) (log Z) ((1083/100*log Z + 137/10 + 10001/10000*δ)/2^48) := by
    obtain ⟨-, -, ok, near⟩ := AsIfReal.Cloglog.ln_any R δ0 δ1 (k := 0) (j := j+1) (n := j+1) (by norm_num) (by norm_num; linarith)
      (by norm_num at hi ⊢; exact hi) j5 (by omega) (by omega)
    have low : (j:ℝ)*(693147/10^6) - 101/10^5 ≤ log Z := by
      rcases Nat.eq_zero_or_pos j with rfl | p
      · push_cast; linarith
      have a := Real.log_le_log (by positivity) (lz p)
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at a
      have b := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 999/1000 by norm_num)
      have c : (j:ℝ)*(693147/10^6) ≤ j*log 2 := by gcongr; linarith
      norm_num at a b c ⊢; linarith
    have near : |dv (asif_lgamma_log_df_pos y) - log Z| ≤ (1083/100*log Z + 137/10 + 10001/10000*δ)/2^48 := by
      refine near.trans (div_le_div_of_nonneg_right ?_ (by positivity))
      push_cast; norm_num at low ⊢; linarith
    refine ⟨ok ?_, near⟩
    have top : log Z ≤ 10 := by have := Real.log_le_sub_one_of_pos Z0; linarith
    have := abs_sub_abs_le_abs_sub (log Z) (dv (asif_lgamma_log_df_pos y))
    rw [abs_sub_comm, abs_of_pos (by linarith : 0 < log Z)] at this
    have e : (1083/100*log Z + 137/10 + 10001/10000*δ)/2^48 ≤ 1/2^30 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num at δ1 ⊢; linarith
    norm_num at e ⊢; linarith
  rcases le_total Z (999/1000*2) with a | a
  · exact use (j := 0) (by norm_num at a ⊢; linarith) (by norm_num) (fun h => absurd h (lt_irrefl _))
  rcases le_total Z (999/1000*4) with a' | a'
  · exact use (j := 1) (by norm_num at a' ⊢; linarith) (by norm_num) (fun _ => by norm_num at a ⊢; linarith)
  rcases le_total Z (999/1000*8) with a | a
  · exact use (j := 2) (by norm_num at a ⊢; linarith) (by norm_num) (fun _ => by norm_num at a' ⊢; linarith)
  · exact use (j := 3) (by norm_num; linarith) (by norm_num) (fun _ => by norm_num at a ⊢; linarith)

/-- **From 5/2 to 10.** -/
theorem upper_near (h : Arg X y) {n : ℕ} (n1 : 1 ≤ n) (n8 : n ≤ 8) (l : (2*n+3)*2^148 ≤ val y.hi) (u : val y.hi < (2*n+5)*2^148) :
    Is (upper y (BitVec.ofInt 32 (n:ℤ))) (lgam X) ((139/10*lgam X + 603/100*n + 22)/2^48) ∧ 1/25 ≤ lgam X := by
  have S0 : (0:ℝ) < 2^149 := by positivity
  have n1R : (1:ℝ) ≤ n := by exact_mod_cast n1
  have n8R : (n:ℝ) ≤ 8 := by exact_mod_cast n8
  have rl : (n:ℝ) + 3/2 ≤ real y.hi := by
    unfold real; rw [le_div_iff₀ S0]
    have : (((2*n+3)*2^148 : ℤ) : ℝ) ≤ val y.hi := by exact_mod_cast l
    push_cast at this; linarith
  have ru : real y.hi ≤ n + 5/2 := by
    unfold real; rw [div_le_iff₀ S0]
    have : (val y.hi : ℝ) ≤ (((2*n+5)*2^148 : ℤ) : ℝ) := by exact_mod_cast u.le
    push_cast at this; linarith
  have near := abs_le.mp h.near
  rw [abs_of_pos (by linarith)] at near
  have Xl : (n:ℝ) + 14999/10000 ≤ X := by norm_num at near ⊢; linarith [near.1]
  obtain ⟨w, e⟩ := next_words n (by omega)
  obtain ⟨f, v⟩ := down_words (n+1) (by omega)
  obtain ⟨o, d⟩ := moved h (n := (n:ℤ)+2) f (by rw [v]; push_cast; ring) (by omega) (by omega) (by omega) (by omega)
  have F := fall_near h (by omega) (by omega) (by norm_num at near ⊢; linarith [near.2]) n8 Xl (by omega)
  obtain ⟨-, F1⟩ := fallR_ge Xl
  have F1 := F1 (by omega)
  have F2 : fallR X n ≤ 11^8 := (fallR_le Xl (by norm_num at near ⊢; linarith [near.2])).trans (pow_le_pow_right₀ (by norm_num) n8)
  have lf := lgam_fall Xl
  unfold upper
  rw [w, e]
  dsimp only
  generalize asif_df_add_f y (fneg (ofInt (1#32 + BitVec.ofNat 32 (n+1)))) = t at *
  push_cast at d
  have b : |dv t| ≤ 1/2+1/2^20 := by rw [d, abs_le]; constructor <;> norm_num at near ⊢ <;> linarith [near.1, near.2]
  have R : Softplus.Rel (fall y n) (fallR X n) (602/100*n) := ⟨F.1, by rw [abs_of_pos (by linarith : 0 < fallR X n)]; exact F.2⟩
  have g := ln_mid R (by positivity) (by norm_num; linarith) (by linarith) (F2.trans (by norm_num))
  have i := lg2_loose o b
  have s := abs_le.mp (size_two o b).up
  rw [show 2 + dv t = X - n by rw [d]; ring] at i s
  rw [lf]
  have T0 := abs_nonneg (dv t)
  have z0 : 1/3 - 1/10^4 ≤ log (fallR X n) := by
    have a := Real.one_sub_inv_le_log_of_pos (show 0 < fallR X n by linarith)
    have : (fallR X n)⁻¹ ≤ 10000/14999 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; linarith
    norm_num at this ⊢; linarith
  have z1 : log (fallR X n) ≤ 23 := by
    have a := Real.log_le_log (by linarith) (F2.trans (by norm_num : (11:ℝ)^8 ≤ 2^32))
    rw [Real.log_pow] at a
    have := Real.log_two_lt_d9
    push_cast at a; linarith
  generalize log (fallR X n) = z at *
  generalize lgam (X - n) = a at *
  generalize |dv t| = T at *
  have V0 : 1/25 ≤ a + z := by norm_num at s b z0 ⊢; linarith [s.1]
  have q0 : 0 ≤ 602/100*(n:ℝ) := by positivity
  have q1 : 602/100*(n:ℝ) ≤ 4816/100 := by linarith [n8R]
  generalize hq : 602/100*(n:ℝ) = q at *
  refine ⟨i.add (Loose.of g ?_) ?_ ?_ ?_, V0⟩
  · rw [abs_of_pos (by linarith : 0 < z)]; norm_num at *; linarith
  · rw [abs_of_pos (by linarith : 0 < z), abs_of_pos (by linarith : 0 < a + z)]; norm_num at *; linarith [s.1, s.2]
  · rw [abs_of_pos (by linarith : 0 < z)]
    have : |a| ≤ 1 := by rw [abs_le]; norm_num at s b ⊢; constructor <;> linarith [s.1, s.2]
    norm_num at *; linarith
  · rw [abs_of_pos (by linarith : 0 < z), abs_of_pos (by linarith : 0 < a + z)]; norm_num at *; linarith [s.1, s.2]

end AsIfReal.Lgamma
