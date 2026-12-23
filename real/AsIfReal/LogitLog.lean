import AsIfReal.LogitWalk
import AsIf.MathCore.LogitMain

/-! Error bounds of the logarithms of `logitf`, `log1mexpf` and `cloglogf`. -/

namespace AsIfReal.Logit
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real AsIfReal.Expm1 AsIfReal.Sigmoid1
open AsIf.EFT AsIf.Alg AsIfReal.Softsign AsIfReal.Rsqrt1p
open AsIfReal.Softplus hiding tailR
open AsIf.Invsoftplus (logPart slope total)
open AsIf.Logit (first)
open AsIfReal.Invsoftplus (Parts ln_real total_le exponent_low real_value binadeOf log_rel mag_test slope_value)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

/-- The logarithm of a pair near `Z`, which is at least `2^-k`. -/
theorem ln_rel {y : DF} {Z δ : ℝ} (R : Rel y Z δ) (δ0 : 0 ≤ δ) (δ1 : δ ≤ 10^4) {k : ℕ} (k1 : k ≤ 60) (lo : 1.001/2^k ≤ Z) (hi : Z ≤ 0.99) :
    finite (asif_lgamma_log_df_pos y).hi ∧ finite (asif_lgamma_log_df_pos y).lo ∧
      (1/2^8 ≤ |dv (asif_lgamma_log_df_pos y)| → Ok (asif_lgamma_log_df_pos y)) ∧
      |dv (asif_lgamma_log_df_pos y) - log Z| ≤ (7.5*(1 + k) + 6.06 + 1.0001*δ)/2^48 := by
  have p : (0:ℝ) < 2^k := by positivity
  have Z0 : 0 < Z := lt_of_lt_of_le (by positivity) lo
  obtain ⟨h1, h2⟩ := R.hi (δ1.trans (by norm_num))
  have er := R.err
  have s := R.ok.small
  rw [abs_of_pos Z0] at h1 h2 er
  obtain ⟨t, ht⟩ : ∃ t, t = δ/2^48 := ⟨_, rfl⟩
  have t0 : 0 ≤ t := by rw [ht]; positivity
  have t1 : t ≤ 1/2^34 := by rw [ht, div_le_iff₀ (by positivity)]; norm_num at δ1 ⊢; linarith
  rw [← ht] at er
  have tZ : t*Z ≤ 1/2^34*Z := by gcongr
  have hp : 0 < real y.hi := by
    by_contra n
    have n := not_lt.mp n
    rw [abs_of_nonpos n] at s
    have a := (abs_le.mp s).2
    have b := (abs_le.mp er).1
    unfold dv at b
    norm_num at tZ a b; linarith
  rw [abs_of_pos hp] at h1 h2
  have low : 1/2^k < real y.hi := by
    have : (1.001:ℝ)/2^k = 1.001*(1/2^k) := by ring
    have q : (0:ℝ) < 1/2^k := by positivity
    rw [this] at lo
    norm_num at h1 lo q ⊢; linarith
  have T : (0:ℝ) < 2^149 := by positivity
  have normal : 2^23 ≤ y.hi.toNat := by
    by_contra n
    have a : value F.n y.hi.toNat ≤ value F.n (2^23) := value_le.mpr (by omega)
    rw [show value F.n (2^23) = 2^23 by decide +kernel] at a
    have a : (value F.n y.hi.toNat : ℝ) ≤ 2^23 := by exact_mod_cast a
    have b : (1:ℝ)/2^60 ≤ 1/2^k := one_div_le_one_div_of_le p (pow_le_pow_right₀ (by norm_num) k1)
    have c := b.trans low.le
    rw [real_value ((real_sign y.hi).1 hp), le_div_iff₀ T] at c
    generalize (value F.n y.hi.toNat : ℝ) = V at a c
    norm_num at a c; linarith
  obtain ⟨e, m, P, f1, f2, ok, near⟩ := ln_real R.ok hp (by norm_num at h2 ⊢; linarith) (fun c => absurd c (by omega))
  refine ⟨f1, f2, ok, ?_⟩
  have hm : (m:ℝ) < 2^23 := by exact_mod_cast P.bound
  have M2 : 1 + (m:ℝ)/2^23 < 2 := by have : (m:ℝ)/2^23 < 1 := by rw [div_lt_one (by positivity)]; exact hm
                                     linarith
  have ek : -(k:ℤ) ≤ e := by
    by_contra c
    have pw : (2:ℝ)^e ≤ 2^(-(k:ℤ) - 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [zpow_sub₀ (by norm_num), zpow_neg, zpow_natCast, zpow_one, ← one_div] at pw
    have pe : (0:ℝ) < 2^e := by positivity
    have : (1 + (m:ℝ)/2^23)*2^e < 2*2^e := by gcongr
    rw [P.head] at low; linarith
  have ek : -(k:ℝ) ≤ e := by exact_mod_cast ek
  have tot := total_le P.high
  have arg := (log_rel Z0 t0 t1 er).2
  have a := abs_sub_le (dv (asif_lgamma_log_df_pos y)) (log (dv y)) (log Z)
  refine a.trans ((add_le_add near arg).trans ?_)
  have e1 : 1.0001*t = 1.0001*δ/2^48 := by rw [ht]; ring
  have e2 : (7.5*(1 - (e:ℝ)) + 0.76)/2^48 ≤ (7.5*(1 + k) + 0.76)/2^48 := by gcongr; linarith
  rw [e1]
  refine (add_le_add (add_le_add (tot.trans e2) le_rfl) le_rfl).trans (le_of_eq ?_)
  ring

/-- The logarithm of an input below 1/4. `E` is 1 minus the exponent of the input. -/
theorem ln_word {x : W} (fx : finite x) (x0 : 0 < real x) (h : x.toNat < 0x3e800000) :
    ∃ E : ℝ, 1 ≤ E ∧ E ≤ ((cond (Nat.beq (binadeOf x) 0) 150 (127 - binadeOf x) : ℕ) : ℝ) ∧ -log (real x) ≤ 0.6932*(E - 1) ∧
      1.386 ≤ -log (real x) ∧ Ok (first x) ∧ |dv (first x) - log (real x)| ≤ (7.5*E + 6.06)/2^48 := by
  obtain ⟨i124, b1, -⟩ := binade_bounds x0 h
  have x4 := quarter h
  have w := rel_word fx
  have dx : dv (⟨x, 0#32⟩ : DF) = real x := by
    have := w.err
    rw [zero_div, zero_mul] at this
    linarith [abs_nonpos_iff.mp this]
  obtain ⟨e, m, P, -, -, ok, near⟩ := ln_real w.ok x0 (by dsimp only; linarith) (fun _ => rfl)
  rw [dx] at near
  have hd := P.head
  dsimp only at hd
  have hm : (m:ℝ) < 2^23 := by exact_mod_cast P.bound
  have M2 : 1 + (m:ℝ)/2^23 < 2 := by have : (m:ℝ)/2^23 < 1 := by rw [div_lt_one (by positivity)]; exact hm
                                     linarith
  have M1 : 1 ≤ 1 + (m:ℝ)/2^23 := by linarith [show (0:ℝ) ≤ (m:ℝ)/2^23 by positivity]
  have ex := exponent_low x0 h M2 P.low (by rw [← hd]; exact b1)
  have e0 := P.high
  have tot := total_le e0
  have l2 := ln2_bounds
  have pe : (0:ℝ) < 2^e := by positivity
  have lx : log (real x) = log (1 + (m:ℝ)/2^23) + e*log 2 := by rw [hd, log_mul (by linarith) pe.ne', log_zpow]
  have lm := log_nonneg M1
  have e0' : (e:ℝ) ≤ -1 := by exact_mod_cast (by omega : e ≤ -1)
  have low : e*0.6932 ≤ log (real x) := by
    have : (e:ℝ)*0.6932 ≤ e*log 2 := mul_le_mul_of_nonpos_left l2.2.le (by linarith)
    linarith
  have top : log (real x) ≤ -1.386 := by
    have a := log_le_log x0 x4.le
    rw [show (1:ℝ)/4 = (2^2)⁻¹ by norm_num, log_inv, log_pow] at a
    norm_num at a l2 ⊢; linarith [l2.1]
  have near : |dv (first x) - log (real x)| ≤ (7.5*(1 - e) + 6.06)/2^48 := by
    refine near.trans ((add_le_add tot le_rfl).trans (le_of_eq ?_)); ring
  have ge : 1 - (e:ℝ) ≤ 150 := by
    have : 1 - e ≤ 150 := by have := P.low; omega
    exact_mod_cast this
  have near1 : |dv (first x) - log (real x)| ≤ 1/2^30 := by
    refine near.trans ?_
    rw [div_le_iff₀ (by positivity)]; norm_num; linarith
  have n1 := abs_le.mp near1
  refine ⟨1 - e, by linarith, by exact_mod_cast ex, by linarith, by linarith, ?_, near⟩
  refine ok ?_
  change _ ≤ |dv (first x)|
  rw [abs_of_neg (by norm_num at n1 top ⊢; linarith [n1.2])]; norm_num at n1 top ⊢; linarith [n1.2]

/-- The logarithm of `1 - x`. -/
theorem less_value {x : W} (fx : finite x) (x0 : 0 < real x) (x4 : real x < 1/4) : ∃ s : ℝ, s ≤ 22.5 ∧ (real x < 1/2^6 → s ≤ 0.51) ∧
    finite (logPart ⟨fneg x, 0#32⟩).hi ∧ finite (logPart ⟨fneg x, 0#32⟩).lo ∧ |real (logPart ⟨fneg x, 0#32⟩).hi| ≤ 0.34 ∧
    |real (logPart ⟨fneg x, 0#32⟩).lo| ≤ 0.34/2^24 ∧ |dv (logPart ⟨fneg x, 0#32⟩) - log (1 - real x)| ≤ s/2^48 := by
  have fn : finite (fneg x) := finite_neg fx
  have R := rel_word fn
  rw [real_neg] at R
  have ax : |real (fneg x)| = real x := by rw [real_neg, abs_neg, abs_of_pos x0]
  unfold logPart
  dsimp only
  rw [mag_test fn, ax]
  by_cases c : real x < 1/2^6
  · rw [decide_eq_true c, cond_t]
    obtain ⟨f1, f2, b1, b2, e⟩ := slope_value R le_rfl (by norm_num) (by dsimp only; rw [ax]; exact c.le)
    refine ⟨0.51, by norm_num, fun _ => le_rfl, f1, f2, b1.trans (by norm_num), b2.trans (by norm_num), ?_⟩
    rw [show 1 - real x = 1 + -real x by ring]
    exact e.trans (le_of_eq (by ring))
  · rw [decide_eq_false c, cond_f]
    have c := not_lt.mp c
    obtain ⟨f1, r1⟩ := one_word
    have V0 : |-real x + 1| = 1 - real x := by rw [abs_of_pos (by linarith)]; ring
    have A := R.addf f1 (by norm_num) (τ := 1.35) (by rw [r1, V0, abs_neg, abs_of_pos x0]; norm_num; linarith)
      (by rw [r1, abs_one, abs_neg, abs_of_pos x0]; norm_num; linarith)
      (by rw [r1, V0, abs_neg, abs_of_pos x0]; norm_num at x4 ⊢; linarith)
    rw [r1, show -real x + 1 = 1 - real x by ring] at A
    obtain ⟨g1, g2, ok, near⟩ := ln_rel A (by norm_num) (by norm_num) (k := 1) (by norm_num) (by norm_num at x4 ⊢; linarith)
      (by norm_num at c ⊢; linarith)
    generalize asif_lgamma_log_df_pos (asif_df_add_f ⟨fneg x, 0#32⟩ 0x3f800000#32) = r at *
    have p : 0 < 1 - real x := by linarith
    have u := log_le_sub_one_of_pos p
    have l : -(1/3) ≤ log (1 - real x) := by
      have a := one_sub_inv_le_log_of_pos p
      have : (1 - real x)⁻¹ ≤ 4/3 := by rw [inv_le_comm₀ p (by norm_num)]; norm_num; linarith
      linarith
    have near' : |dv r - log (1 - real x)| ≤ 22.5/2^48 := near.trans (by push_cast; norm_num)
    have n := abs_le.mp near'
    have neg : dv r < 0 := by norm_num at n c ⊢; linarith [n.2]
    have o := ok (by rw [abs_of_neg neg]; norm_num at n c ⊢; linarith [n.2])
    have parts := ok_parts o
    have ad : |dv r| ≤ 0.3334 := by rw [abs_of_neg neg]; norm_num at n l ⊢; linarith [n.1]
    have sm := o.small
    refine ⟨22.5, le_rfl, fun h => absurd h (not_lt.mpr c), g1, g2, ?_, ?_, near'⟩
    · norm_num [-abs_nonneg] at parts ad ⊢; linarith [parts.2]
    · norm_num [-abs_nonneg] at parts ad sm ⊢; linarith [parts.2]

/-- The logarithm of an input below 1/4 plus a small pair `r` near `U`. -/
theorem ln_add {x : W} {r : DF} {Λ E U σ : ℝ} (o : Ok (first x)) (hΛ : Λ = -log (real x)) (L1 : Λ ≤ 0.6932*(E - 1)) (L2 : 1.386 ≤ Λ)
    (E2 : E ≤ 150) (near : |dv (first x) - log (real x)| ≤ (7.5*E + 6.06)/2^48) (f1 : finite r.hi) (f2 : finite r.lo)
    (b1 : |real r.hi| ≤ 0.34) (b2 : |real r.lo| ≤ 0.34/2^24) (e : |dv r - U| ≤ σ/2^48) :
    Ok (asif_df_add (first x) r) ∧ |dv (asif_df_add (first x) r) - (log (real x) + U)| ≤ (9.6*E + 5 + σ)/2^48 := by
  have Λ1 : Λ ≤ 104 := by linarith
  have near1 : |dv (first x) - log (real x)| ≤ 1/2^30 := by
    refine near.trans ?_
    rw [div_le_iff₀ (by positivity)]; norm_num; linarith
  have parts := ok_parts o
  have sm := o.small
  have n1 := abs_le.mp near1
  have an : |dv (first x)| = -dv (first x) := abs_of_neg (by norm_num at n1 ⊢; linarith [n1.2])
  have ad : |dv (first x)| ≤ Λ + 1/2^30 := by rw [an]; linarith [n1.1]
  have ad' : Λ - 1/2^30 ≤ |dv (first x)| := by rw [an]; linarith [n1.2]
  have ah : Λ - 1/2^10 ≤ |real (first x).hi| ∧ |real (first x).hi| ≤ Λ*(1 + 1/2^22) + 1/2^29 := by
    constructor <;> norm_num [-abs_nonneg] at parts ad ad' ⊢ <;> linarith [parts.1, parts.2]
  obtain ⟨H, hH⟩ : ∃ H, H = |real (first x).hi + real r.hi| := ⟨_, rfl⟩
  have H1 : 1 ≤ H ∧ H ≤ Λ*(1 + 1/2^22) + 0.35 := by
    have t1 := abs_add_le (real (first x).hi) (real r.hi)
    have t2 := abs_add_le (real (first x).hi + real r.hi) (-real r.hi)
    rw [abs_neg, add_neg_cancel_right] at t2
    rw [← hH] at t1 t2
    constructor <;> norm_num [-abs_nonneg] at ah b1 t1 t2 ⊢ <;> linarith [ah.1, ah.2]
  obtain ⟨A, err⟩ := Asin.df_add_real (r := first x) (s := r) (L := 1/2^24*(Λ*(1 + 1/2^22) + 0.35)) o.hi o.lo f1 f2
    (by norm_num [-abs_nonneg] at sm ah b2 ⊢; linarith [ah.2])
    (by rw [← hH]; norm_num at H1 ⊢; linarith [H1.1])
    (by norm_num [-abs_nonneg] at ah b1 ⊢; linarith [ah.2])
  rw [← hH] at err
  refine ⟨A, ?_⟩
  generalize asif_df_add (first x) r = o' at *
  have a := abs_add_le (dv o' - (dv (first x) + dv r)) (dv (first x) - log (real x))
  have b := abs_add_le (dv o' - (dv (first x) + dv r) + (dv (first x) - log (real x))) (dv r - U)
  rw [show dv o' - (dv (first x) + dv r) + (dv (first x) - log (real x)) + (dv r - U) = dv o' - (log (real x) + U) by ring] at b
  rw [le_div_iff₀ (by positivity)] at near e ⊢
  norm_num [-abs_nonneg] at near e err a b H1 L1 ⊢; linarith [H1.2]

/-- The coefficients 1/5 and 1/3. -/
theorem fifth : Rel ⟨0x3e4ccccd#32, 0xb14ccccd#32⟩ (1/5) 0.26 ∧ Rel ⟨0x3eaaaaab#32, 0xb22aaaab#32⟩ (1/3) 0.26 := by
  have a : real 0x3e4ccccd#32 = 13421773/2^26 := (real_const (q := 13421773/2^26) (by decide +kernel)).trans (by push_cast; norm_num)
  have b : real 0xb14ccccd#32 = -(13421773/2^52) := (real_const (q := -(13421773/2^52)) (by decide +kernel)).trans (by push_cast; norm_num)
  have c : real 0x3eaaaaab#32 = 11184811/2^25 := (real_const (q := 11184811/2^25) (by decide +kernel)).trans (by push_cast; norm_num)
  have d : real 0xb22aaaab#32 = -(11184811/2^50) := (real_const (q := -(11184811/2^50)) (by decide +kernel)).trans (by push_cast; norm_num)
  refine ⟨⟨⟨by unfold finite; decide, by unfold finite; decide, ?_⟩, ?_⟩, ⟨⟨by unfold finite; decide, by unfold finite; decide, ?_⟩, ?_⟩⟩
  · dsimp only; rw [a, b, abs_neg, abs_of_pos (by norm_num), abs_of_pos (by norm_num)]; norm_num
  · unfold dv; dsimp only; rw [a, b, abs_le]; constructor <;> norm_num
  · dsimp only; rw [c, d, abs_neg, abs_of_pos (by norm_num), abs_of_pos (by norm_num)]; norm_num
  · unfold dv; dsimp only; rw [c, d, abs_le]; constructor <;> norm_num

set_option maxHeartbeats 1000000 in
/-- `log(1 + t)` for a small negative `t`, relative to the result. -/
theorem slope_rel {t : DF} {T δ : ℝ} (R : Rel t T δ) (δ0 : 0 ≤ δ) (δ1 : δ ≤ 100) (T0 : T ≤ -(1/2^56)) (T1 : -T ≤ 1/63) :
    Rel (asif_df_mul (slope t) t) (log (1 + T)) (δ + 30) := by
  have aT : |T| = -T := abs_of_nonpos (by linarith [show (0:ℝ) ≤ 1/2^56 by positivity])
  have T00 : T < 0 := by linarith [show (0:ℝ) < 1/2^56 by positivity]
  -- The first coefficients, in single precision.
  obtain ⟨b1, b2⟩ := R.hi (by linarith)
  obtain ⟨S, hS⟩ : ∃ S, S = real t.hi := ⟨_, rfl⟩
  have herr : |S - T| ≤ 1/2^22*(-T) := by
    have a := R.err
    have b := R.lo (by linarith)
    rw [aT] at a b
    have c := abs_add_le (dv t - T) (-real t.lo)
    rw [abs_neg, show dv t - T + -real t.lo = S - T by rw [hS]; unfold dv; ring] at c
    have d : δ/2^48*(-T) ≤ 100/2^48*(-T) := by gcongr; linarith
    norm_num [-abs_nonneg] at a b c d ⊢; linarith
  have S0 : S < 0 := by have := (abs_le.mp herr).2; norm_num at this; linarith
  have S1 : -S ≤ 1/62 := by have := (abs_le.mp herr).1; norm_num at this ⊢; linarith
  have aS : |real t.hi| ≤ 1/62 := by rw [← hS, abs_of_neg S0]; exact S1
  have k7 : real 0x3e124925#32 = 9586981/2^26 := (real_const (q := 9586981/2^26) (by decide +kernel)).trans (by push_cast; norm_num)
  have k6 : real (fneg 0x3e2aaaab#32) = -(11184811/2^26) := by
    rw [real_neg, (real_const (q := 11184811/2^26) (by decide +kernel) : real 0x3e2aaaab#32 = _)]; push_cast; norm_num
  have k5 : real 0x3e4ccccd#32 = 13421773/2^26 := (real_const (q := 13421773/2^26) (by decide +kernel)).trans (by push_cast; norm_num)
  have k4 : real (fneg 0x3e800000#32) = -(1/4) := by
    rw [real_neg, (real_const (q := 1/4) (by decide +kernel) : real 0x3e800000#32 = _)]; push_cast; norm_num
  have k2 : real (fneg 0x3f000000#32) = -(1/2) := by
    rw [real_neg, (real_const (q := 1/2) (by decide +kernel) : real 0x3f000000#32 = _)]; push_cast; norm_num
  obtain ⟨f1, e1⟩ := Invsoftplus.fma_wide (T := 1/7) (C := -(1/6)) (ε := 1/10^8) (κ := 1/10^8) (M := 0.17) (η := 2.1/10^8) R.ok.hi
    (by unfold finite; decide : finite 0x3e124925#32) (by unfold finite; decide : finite (fneg 0x3e2aaaab#32)) aS
    (by rw [k7, abs_le]; constructor <;> norm_num) (by rw [k6, abs_le]; constructor <;> norm_num)
    (by rw [← hS, abs_le]; constructor <;> norm_num at S1 ⊢ <;> linarith) (by norm_num) (by norm_num)
  rw [← hS] at e1
  have m0 : 0 ≤ S*(-(1/6) + S*(1/7)) := mul_nonneg_of_nonpos_of_nonpos S0.le (by linarith)
  have m1 : S*(-(1/6) + S*(1/7)) ≤ 1/62*0.17 := by
    rw [show S*(-(1/6) + S*(1/7)) = -S*(1/6 + -S*(1/7)) by ring]
    refine mul_le_mul S1 ?_ (by linarith) (by norm_num)
    norm_num at S1 ⊢; linarith
  obtain ⟨f2, e2⟩ := Invsoftplus.fma_wide (T := -(1/6) + S*(1/7)) (C := 1/5) (κ := 1/10^8) (M := 0.203) (η := 2.5/10^8) R.ok.hi f1
    (by unfold finite; decide : finite 0x3e4ccccd#32) aS e1 (by rw [k5, abs_le]; constructor <;> norm_num)
    (by rw [← hS, abs_of_nonneg (by linarith)]; norm_num at m1 ⊢; linarith) (by norm_num) (by norm_num)
  rw [← hS] at e2
  unfold AsIf.Invsoftplus.slope
  dsimp only
  generalize fmaf t.hi (fmaf t.hi 0x3e124925#32 (fneg 0x3e2aaaab#32)) 0x3e4ccccd#32 = p at *
  obtain ⟨P, hP⟩ : ∃ P, P = real p := ⟨_, rfl⟩
  rw [← hP] at e2
  have e2 := abs_le.mp e2
  have P0 : 0.199 ≤ P := by norm_num at e2 ⊢; linarith [e2.1]
  have P1 : P ≤ 0.203 := by norm_num at e2 m1 ⊢; linarith [e2.2]
  obtain ⟨W, hW⟩ : ∃ W, W = P*S := ⟨_, rfl⟩
  have W0 : W < 0 := by rw [hW]; exact mul_neg_of_pos_of_neg (by linarith) S0
  have W1 : -W ≤ 0.0033 := by
    rw [hW, show -(P*S) = P*(-S) by ring]
    calc P*(-S) ≤ 0.203*(1/62) := by gcongr; linarith
      _ ≤ _ := by norm_num
  have WT : 0.198*(-T) ≤ -W := by
    rw [hW, show -(P*S) = P*(-S) by ring]
    have : 0.99999*(-T) ≤ -S := by have := (abs_le.mp herr).2; norm_num at this ⊢; linarith
    calc 0.198*(-T) ≤ 0.199*(0.99999*(-T)) := by norm_num; linarith
      _ ≤ P*(-S) := by gcongr; linarith
  have neg {A B : ℝ} (hA : 0 ≤ A) (hB : B ≤ 0) : |A*B| = A*(-B) := by rw [abs_mul, abs_of_nonneg hA, abs_of_nonpos hB]
  have tiny {A : ℝ} (hA : 0.19 ≤ A) : 1/2^59 ≤ A*(-T) := by
    calc (1:ℝ)/2^59 ≤ 0.19*(1/2^56) := by norm_num
      _ ≤ A*(-T) := by gcongr; linarith
  have R0 : Rel ⟨p, 0#32⟩ P 0 := by rw [hP]; exact rel_word f2
  have a1 := R0.mulf (Q := S) (ε := 0) (τ := 2.1) R.ok.hi (by rw [hS]; simp) (by norm_num) (by norm_num) (by norm_num)
    (by rw [← hW, abs_of_neg W0]; refine le_trans ?_ WT
        calc (1:ℝ)/2^59 ≤ 0.198*(1/2^56) := by norm_num
          _ ≤ _ := by gcongr; linarith)
    (by rw [← hW, abs_of_neg W0]; norm_num at W1 ⊢; linarith) (by norm_num)
  rw [← hW] at a1
  -- `-1/4 + ...`
  have v : |W + real (fneg 0x3e800000#32)| = 1/4 - W := by rw [k4, abs_of_neg (by linarith)]; ring
  have a2 := a1.addf (q := fneg 0x3e800000#32) (τ := 1.1) (by unfold finite; decide) (by norm_num) (by rw [v, abs_of_neg W0]; linarith)
    (by rw [k4, abs_of_neg W0]; norm_num at W1 ⊢; linarith) (by rw [v, abs_of_neg W0]; norm_num at W1 ⊢; linarith)
  rw [k4] at a2
  obtain ⟨B, hB⟩ : ∃ B, B = W + -(1/4) := ⟨_, rfl⟩
  rw [← hB] at a2
  have B0 : B ≤ -(1/4) := by linarith
  have B1 : -B ≤ 0.2533 := by rw [hB]; norm_num at W1 ⊢; linarith
  have BT : |B*T| = -B*(-T) := by rw [show B*T = -B*(-T) by ring, abs_of_nonneg (mul_nonneg (by linarith) (by linarith))]
  have BT1 : -B*(-T) ≤ 0.2533*(1/63) := by gcongr; linarith
  have BT0 : 0 ≤ -B*(-T) := mul_nonneg (by linarith) (by linarith)
  have a3 := a2.mul (τ := δ + 7.11) R (by norm_num) (by linarith) (by norm_num; linarith) (by rw [BT]; exact tiny (by linarith))
    (by rw [BT]; norm_num at BT1 ⊢; linarith) (by linarith)
  -- `1/3 + ...`
  obtain ⟨-, c3⟩ := fifth
  have pBT : B*T = -B*(-T) := by ring
  have dBT : (δ + 7.11)*(-B*(-T)) ≤ 107.11*(0.2533*(1/63)) := by gcongr; linarith
  have a4 := a3.add (τ := 5.5) c3 (by linarith) (by norm_num) (by rw [BT, pBT, abs_of_pos (by norm_num), abs_of_pos (by linarith)]; linarith)
    (by rw [BT, abs_of_pos (by norm_num)]; norm_num at BT1 ⊢; linarith)
    (by rw [BT, pBT, abs_of_pos (show (0:ℝ) < 1/3 by norm_num), abs_of_pos (by linarith)]; norm_num at BT1 dBT BT0 ⊢; linarith)
  obtain ⟨C, hC⟩ : ∃ C, C = B*T + 1/3 := ⟨_, rfl⟩
  rw [← hC] at a4
  have C0 : 0.333 ≤ C := by rw [hC, pBT]; norm_num at BT0 ⊢; linarith
  have C1 : C ≤ 0.338 := by rw [hC, pBT]; norm_num at BT1 ⊢; linarith
  have CT := neg (A := C) (B := T) (by linarith) T00.le
  have CT1 : C*(-T) ≤ 0.338*(1/63) := by gcongr; linarith
  have CT0 : 0 ≤ C*(-T) := mul_nonneg (by linarith) (by linarith)
  have a5 := a4.mul (τ := δ + 11.51) R (by norm_num) (by linarith) (by norm_num; linarith) (by rw [CT]; exact tiny (by linarith))
    (by rw [CT]; norm_num at CT1 ⊢; linarith) (by linarith)
  -- `-1/2 + ...`
  have pCT : C*T = -(C*(-T)) := by ring
  have v : |C*T + real (fneg 0x3f000000#32)| = 1/2 + C*(-T) := by rw [k2, abs_of_neg (by linarith)]; ring
  have dCT : (δ + 11.51)*(C*(-T)) ≤ 111.51*(0.338*(1/63)) := by gcongr; linarith
  have a6 := a5.addf (q := fneg 0x3f000000#32) (τ := 2.3) (by unfold finite; decide) (by linarith) (by rw [v, CT]; linarith)
    (by rw [k2, CT]; norm_num at CT1 ⊢; linarith) (by rw [v, CT]; norm_num at CT1 dCT CT0 ⊢; linarith)
  rw [k2] at a6
  obtain ⟨D, hD⟩ : ∃ D, D = C*T + -(1/2) := ⟨_, rfl⟩
  rw [← hD] at a6
  have D0 : D ≤ -(1/2) := by linarith
  have D1 : -D ≤ 0.506 := by rw [hD, pCT]; norm_num at CT1 ⊢; linarith
  have DT : |D*T| = -D*(-T) := by rw [show D*T = -D*(-T) by ring, abs_of_nonneg (mul_nonneg (by linarith) (by linarith))]
  have DT1 : -D*(-T) ≤ 0.506*(1/63) := by gcongr; linarith
  have DT0 : 0 ≤ -D*(-T) := mul_nonneg (by linarith) (by linarith)
  have a7 := a6.mul (τ := δ + 8.31) R (by norm_num) (by linarith) (by norm_num; linarith) (by rw [DT]; exact tiny (by linarith))
    (by rw [DT]; norm_num at DT1 ⊢; linarith) (by linarith)
  -- `1 + ...`
  obtain ⟨fo, ro⟩ := one_word
  have pDT : D*T = -D*(-T) := by ring
  have dDT : (δ + 8.31)*(-D*(-T)) ≤ 108.31*(0.506*(1/63)) := by gcongr; linarith
  have v : |D*T + real 0x3f800000#32| = 1 + -D*(-T) := by rw [ro, pDT, abs_of_pos (by linarith)]; ring
  have a8 := a7.addf (q := 0x3f800000#32) (τ := 1.95) fo (by linarith) (by rw [v, DT]; linarith)
    (by rw [ro, DT, abs_one]; norm_num at DT1 ⊢; linarith) (by rw [v, DT]; norm_num at DT1 dDT DT0 ⊢; linarith)
  rw [ro] at a8
  obtain ⟨G, hG⟩ : ∃ G, G = D*T + 1 := ⟨_, rfl⟩
  rw [← hG] at a8
  have G0 : 1 ≤ G := by rw [hG, pDT]; linarith
  have G1 : G ≤ 1.01 := by rw [hG, pDT]; norm_num at DT1 ⊢; linarith
  have GT := neg (A := G) (B := T) (by linarith) T00.le
  have GT1 : G*(-T) ≤ 1.01*(1/63) := by gcongr; linarith
  have a9 := a8.mul (τ := δ + 7.96) R (by norm_num) (by linarith) (by norm_num; linarith) (by rw [GT]; exact tiny (by linarith))
    (by rw [GT]; norm_num at GT1 ⊢; linarith) (by linarith)
  -- The series.
  have s := abs_log_sub_add_sum_range_le (x := -T) (by rw [abs_neg, aT]; linarith) 8
  rw [abs_neg, aT, sub_neg_eq_add] at s
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at s
  have T2 : 0 ≤ -T := by linarith
  have T8 : (-T)^8 ≤ (1/63)^8 := pow_le_pow_left₀ T2 T1 8
  have T7 : (-T)^7 ≤ (1/63)^7 := pow_le_pow_left₀ T2 T1 7
  have T3 : (-T)^3 ≤ (1/63)^3 := pow_le_pow_left₀ T2 T1 3
  have rem : (-T)^(8+1)/(1 + T) ≤ 1.02*(1/63)^8*(-T) := by
    rw [div_le_iff₀ (by linarith), pow_succ]
    have a : (-T)^8*(-T) ≤ (1/63)^8*(-T) := mul_le_mul_of_nonneg_right T8 T2
    have c : 0 ≤ (1/63:ℝ)^8*(-T) := mul_nonneg (by positivity) (by linarith)
    have d : (1/63:ℝ)^8*(-T)*(-T) ≤ (1/63:ℝ)^8*(-T)*(1/63) := by gcongr
    calc (-T)^8*(-T) ≤ (1/63)^8*(-T) := a
      _ ≤ _ := by norm_num at c d ⊢; linarith
  have s := abs_le.mp (s.trans rem)
  have t8 : (-T)^8/8 ≤ (1/63)^7/8*(-T) := by
    rw [show (-T)^8 = (-T)^7*(-T) by ring]
    have : (-T)^7*(-T) ≤ (1/63)^7*(-T) := mul_le_mul_of_nonneg_right T7 T2
    linarith
  have t80 : 0 ≤ (-T)^8 := by have : 0 ≤ -T := by linarith
                              positivity
  have mid : |W - T*(1/5 - T/6 + T^2/7)| ≤ 1/10^7*(-T) := by
    have a : W - T*(1/5 - T/6 + T^2/7) = (P - (1/5 + S*(-(1/6) + S*(1/7))))*S + (S - T)*(1/5 - (S + T)/6 + (S^2 + S*T + T^2)/7) := by
      rw [hW]; ring
    have b : |(P - (1/5 + S*(-(1/6) + S*(1/7))))*S| ≤ 2.5/10^8*(1.01*(-T)) := by
      rw [abs_mul]
      refine mul_le_mul (abs_le.mpr e2) ?_ (abs_nonneg _) (by positivity)
      rw [abs_of_neg S0]
      have := (abs_le.mp herr).1; norm_num at this ⊢; linarith
    have c : |(S - T)*(1/5 - (S + T)/6 + (S^2 + S*T + T^2)/7)| ≤ 1/2^22*(-T)*0.21 := by
      rw [abs_mul]
      refine mul_le_mul herr ?_ (abs_nonneg _) (mul_nonneg (by positivity) (by linarith))
      have s2 : S^2 ≤ 1/62*(1/62) := by rw [show S^2 = -S*(-S) by ring]; exact mul_le_mul S1 S1 (by linarith) (by norm_num)
      have t2 : T^2 ≤ 1/63*(1/63) := by rw [show T^2 = -T*(-T) by ring]; exact mul_le_mul T1 T1 (by linarith) (by norm_num)
      have st : S*T ≤ 1/62*(1/63) := by rw [show S*T = -S*(-T) by ring]; exact mul_le_mul S1 T1 (by linarith) (by norm_num)
      have st0 : 0 ≤ S*T := mul_nonneg_of_nonpos_of_nonpos S0.le T00.le
      have s20 := sq_nonneg S
      have t20 := sq_nonneg T
      rw [abs_of_nonneg (by linarith)]
      norm_num at s2 t2 st S1 T1 ⊢; linarith
    rw [a]
    refine (abs_add_le _ _).trans ((add_le_add b c).trans ?_)
    norm_num; linarith
  have mid' : |T^4*(W - T*(1/5 - T/6 + T^2/7))| ≤ (1/63)^3*(1/10^7)*(1/63)*(-T) := by
    have t3 : 0 ≤ (-T)^3 := pow_nonneg T2 3
    rw [show T^4 = (-T)^3*(-T) by ring, abs_mul, abs_of_nonneg (mul_nonneg t3 T2)]
    calc (-T)^3*(-T)*|W - T*(1/5 - T/6 + T^2/7)| ≤ (1/63)^3*(1/63)*(1/10^7*(-T)) := by
          refine mul_le_mul (mul_le_mul T3 T1 T2 (by positivity)) mid (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have mid' := abs_le.mp mid'
  have eq : G*T - log (1 + T) = T^4*(W - T*(1/5 - T/6 + T^2/7)) + (-T)^8/8
      - (log (1 + T) + (0 + (-T)^(0+1)/((0:ℕ)+1) + (-T)^(1+1)/((1:ℕ)+1) + (-T)^(2+1)/((2:ℕ)+1) + (-T)^(3+1)/((3:ℕ)+1) + (-T)^(4+1)/((4:ℕ)+1) +
        (-T)^(5+1)/((5:ℕ)+1) + (-T)^(6+1)/((6:ℕ)+1) + (-T)^(7+1)/((7:ℕ)+1))) := by
    rw [hG, hD, hC, hB]; push_cast; ring
  have e : |G*T - log (1 + T)| ≤ 11.9/2^48*(-T) := by
    rw [eq, abs_le]
    norm_num at s t8 mid' ⊢
    constructor <;> linarith [s.1, s.2, mid'.1, mid'.2]
  have big : 0.99999*(-T) ≤ |log (1 + T)| := by
    have a := log_le_sub_one_of_pos (show 0 < 1 + T by linarith)
    rw [abs_of_nonpos (by linarith)]; linarith
  exact AsIfReal.Exprel.Rel.near a9 e (by linarith) (by
    have a : (δ + 7.96)/2^48*(|log (1 + T)| + 11.9/2^48*(-T)) ≤ (δ + 7.96)/2^48*(1.001*|log (1 + T)|) := by
      gcongr; norm_num [-abs_nonneg] at big ⊢; linarith
    refine (add_le_add a le_rfl).trans ?_
    have b : 11.9/2^48*(-T) ≤ 11.91/2^48*|log (1 + T)| := by norm_num [-abs_nonneg] at big ⊢; linarith
    refine (add_le_add le_rfl b).trans ?_
    have c : δ*|log (1 + T)| ≤ 100*|log (1 + T)| := by gcongr
    have L := abs_nonneg (log (1 + T))
    rw [show (δ + 30)/2^48*|log (1 + T)| = (δ*|log (1 + T)| + 30*|log (1 + T)|)/2^48 by ring, show (δ + 7.96)/2^48*(1.001*|log (1 + T)|) +
      11.91/2^48*|log (1 + T)| = (1.001*(δ*|log (1 + T)|) + (7.96*1.001 + 11.91)*|log (1 + T)|)/2^48 by ring]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    norm_num [-abs_nonneg] at c L ⊢; linarith)

/-- Real order, from the words. -/
theorem code_le {x c : W} (hx : x.toNat < 2^31) (hc : c.toNat < 2^31) (l : x.toNat ≤ c.toNat) : real x ≤ real c := by
  rw [real_value hx, real_value hc]
  have : value F.n x.toNat ≤ value F.n c.toNat := value_le.mpr l
  gcongr

/-- `1 - x` is exact for `1/2 < x < 1`. -/
theorem less_exact {x : W} (h0 : 0x3f000000 < x.toNat) (h1 : x.toNat < 0x3f800000) : finite (fsub 0x3f800000#32 x) ∧
    real (fsub 0x3f800000#32 x) = 1 - real x ∧ 0 < real (fsub 0x3f800000#32 x) ∧ (fsub 0x3f800000#32 x).toNat < 0x3f000000 := by
  have fx : finite x := by unfold finite; change _ % 2^31 < 0x7f800000; omega
  have v : val x = (((2^23 + x.toNat % 2^23)*2^125 : ℕ) : ℤ) := by
    rw [val_signed, ite_eq_right (by omega), Nat.mod_eq_of_lt (by omega : x.toNat < 2^31), value_fields (by omega),
      show x.toNat/2^23 - 1 = 125 by omega]
  obtain ⟨m, hm⟩ : ∃ m, m = x.toNat % 2^23 := ⟨_, rfl⟩
  have m0 : 0 < m := by omega
  have m1 : m < 2^23 := by omega
  rw [← hm] at v
  have ex : val 0x3f800000#32 - val x = ((2^23 - m : ℕ) : ℤ)*2^125 := by
    rw [v, show val 0x3f800000#32 = 2^149 by decide +kernel, Nat.cast_sub m1.le]; push_cast; ring
  obtain ⟨f, w⟩ := fsub_exact one_word.1 fx (fits_of (2^23 - m) 125 (by
    rw [ex, Int.natAbs_mul, Int.natAbs_natCast]; rfl) (by omega) (by norm_num))
  have r : real (fsub 0x3f800000#32 x) = 1 - real x := by
    have r1 := one_word.2
    unfold real at r1 ⊢
    rw [w, ← r1]; push_cast; ring
  rw [ex] at w
  have pos : 0 < real (fsub 0x3f800000#32 x) := by
    unfold real; rw [w]
    have : (0:ℤ) < ((2^23 - m : ℕ) : ℤ) := by omega
    have : (0:ℝ) < (((2^23 - m : ℕ) : ℤ) : ℝ) := by exact_mod_cast this
    push_cast at this ⊢; positivity
  refine ⟨f, r, pos, ?_⟩
  have s := (real_sign _).1 pos
  by_contra n
  have a : value F.n 0x3f000000 ≤ value F.n (fsub 0x3f800000#32 x).toNat := value_le.mpr (by omega)
  rw [show value F.n 0x3f000000 = 2^23*2^125 by decide +kernel] at a
  have c := (val_code (fsub 0x3f800000#32 x)).1
  rw [Nat.mod_eq_of_lt s, w, Int.natAbs_mul, Int.natAbs_natCast, show ((2:ℤ)^125).natAbs = 2^125 by decide +kernel] at c
  rw [← c] at a
  have := Nat.le_of_mul_le_mul_right a (by positivity)
  omega

end AsIfReal.Logit
