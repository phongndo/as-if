import AsIfReal.InvsoftplusWalk
import AsIf.MathCore.InvsoftplusSlope

/-! Correct rounding of `as_if_invsoftplusf_cr`: `log(e^x - 1)`, the inverse of the softplus function. Below 1/4 the proof walks
over the midpoints of the results, from there on it sweeps over the inputs. -/

namespace AsIfReal.Invsoftplus
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real AsIfReal.Expm1 AsIfReal.Sigmoid1
open AsIf.EFT AsIf.Alg AsIfReal.Softsign AsIfReal.Rsqrt1p
open AsIfReal.Softplus hiding tailR
open AsIf.Sweep (forceNat_eq)
open AsIf.Sigmoid1 (const Near Make Span pointIs pointOk of_pointRange coverOk_sound)
open AsIf.Softplus (scaled softplusAt)
open AsIf.Invsoftplus (backAt sizeAt sizeOne Walk settled besideOk beside gapOk apart edgeAt backIs codeOf edges walks edges_below edges_above walks_cover
  walkFits walks_fit all_walks floorOf lossOf hardWords outcome outcomeF_sound pair closeLow closeHigh lessOne tiny low high)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

open AsIfReal.Exprel (tailR thirdR fourthR secondR ratio ratio_ne ratio_series coefficients Rel.near)

/-! ### The branches below 1/4 -/

open AsIf.Invsoftplus (total)

theorem total_le {e : ℤ} (h : e < 0) : (total e : ℝ)/2^160 ≤ (7.5*(1 - e) + 0.76)/2^48 := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n:ℤ) = 1 - e := ⟨(1 - e).toNat, by omega⟩
  have a : total e = n*(15*2^111) + 2^111 + 2^110 + 2^63 := by
    unfold total AsIf.Logf.gap AsIf.Logf.reach
    rw [ite_eq_right (show ¬(0 ≤ e) by omega), show (1 - e).toNat = n by omega]
  have a : (total e : ℝ) = n*(15*2^111) + 2^111 + 2^110 + 2^63 := by rw [a]; push_cast; ring
  have hn : (n:ℝ) = 1 - e := by exact_mod_cast hn
  rw [← hn, div_le_div_iff₀ (by positivity) (by positivity)]
  norm_num at a ⊢; linarith

/-- The rounded sum of a negative pair. -/
theorem negative_sum {r : DF} (f1 : finite r.hi) (f2 : finite r.lo) (neg : dv r < 0) :
    2^31 ≤ (fadd r.hi r.lo).toNat ∧ Nearest (-dv r) (fadd r.hi r.lo &&& 0x7fffffff#32) := by
  rcases nearest_sum f1 f2 neg.ne with N | N
  · exact absurd N.1 (not_lt.mpr neg.le)
  · exact N.2

/-- The binary exponent of an input below 1/4. -/
theorem exponent_low {x : W} (x0 : 0 < real x) (x1 : x.toNat < 0x3e800000) {M : ℝ} {e : ℤ} (hM : M < 2) (e1 : -149 ≤ e)
    (h : (floorOf (binadeOf x) : ℝ)/2^149 ≤ M*2^e) : 1 - e ≤ (cond (Nat.beq (binadeOf x) 0) 150 (127 - binadeOf x) : ℕ) := by
  obtain ⟨i124, -, -⟩ := binade_bounds x0 x1
  generalize binadeOf x = i at *
  unfold floorOf at h
  cases z : Nat.beq i 0
  · rw [z] at h; rw [cond_f] at h ⊢
    have i0 : i ≠ 0 := by intro c; rw [c] at z; exact absurd z (by decide)
    by_contra n
    have le : e ≤ (i:ℤ) - 127 := by omega
    have a : (2:ℝ)^e ≤ 2^((i:ℤ) - 127) := zpow_le_zpow_right₀ (by norm_num) le
    have b : (((2^(i+23) : ℕ) : ℝ))/2^149 = 2*2^((i:ℤ) - 127) := by
      rw [zpow_sub₀ (by norm_num), zpow_natCast]; push_cast; rw [pow_add]; norm_num; ring
    rw [b] at h
    have P : (0:ℝ) < 2^e := by positivity
    have : M*2^e < 2*2^e := by gcongr
    linarith
  · rw [cond_t]; omega

/-- `log(e^x - 1)` near 0. -/
theorem size_tiny {X : ℝ} (h0 : 0 < X) (h : X ≤ 1/2^26) : |size X - (log X + X/2)| ≤ 1/2^51 := by
  have R := AsIfReal.Exprel.ratio_pos X
  have b := AsIfReal.Exprel.ratio_series (X := X) (by rw [abs_of_pos h0]; exact h.trans (by norm_num)) 1
  have e : hor X 1 2 = 1 + X/2 := by simp only [hor]; norm_num
  rw [e, abs_of_pos h0, show (1+2 : ℕ).factorial = 6 by decide] at b
  have r : exp X - 1 = X*AsIfReal.Exprel.ratio X := by rw [AsIfReal.Exprel.ratio_ne h0.ne']; field_simp
  have s : size X = log X + log (AsIfReal.Exprel.ratio X) := by unfold size; rw [r, log_mul h0.ne' R.ne']
  rw [s]
  generalize AsIfReal.Exprel.ratio X = Q at *
  have sq : X^2 ≤ 1/2^52 := by
    calc X^2 ≤ (1/2^26)^2 := by gcongr
      _ = _ := by norm_num
  have b' := abs_le.mp b
  have u1 := log_le_sub_one_of_pos R
  have u2 := one_sub_inv_le_log_of_pos R
  have q1 : 1 ≤ Q := by norm_num at b' h ⊢; nlinarith [b'.1, sq_nonneg X]
  have inv : 1 - Q⁻¹ ≥ (Q - 1) - (Q - 1)^2 := by
    have : Q⁻¹ ≤ 1 - (Q - 1) + (Q - 1)^2 := by
      rw [inv_le_iff_one_le_mul₀ R]
      have : 0 ≤ (Q - 1)^3 := by have : 0 ≤ Q - 1 := by linarith
                                 positivity
      nlinarith
    linarith
  have q2 : Q - 1 ≤ X := by norm_num at b' h ⊢; nlinarith [b'.2, sq_nonneg X]
  have q3 : (Q - 1)^2 ≤ X^2 := by have : 0 ≤ Q - 1 := by linarith
                                  gcongr
  rw [abs_le]
  constructor <;> norm_num at b' sq ⊢ <;> linarith [b'.1, b'.2]

/-- **`x < 2^-26`.** -/
theorem tiny_value {x : W} (fx : finite x) (x0 : 0 < real x) (h : x.toNat < 0x32800000) :
    finite (tiny x).hi ∧ finite (tiny x).lo ∧ dv (tiny x) < 0 ∧
      |dv (tiny x) - size (real x)| ≤ (lossOf (binadeOf x) : ℝ)/2^48 := by
  have T : (0:ℝ) < 2^149 := by positivity
  obtain ⟨i124, b1, -⟩ := binade_bounds x0 (by omega)
  have x26 : real x ≤ 1/2^26 := by
    rw [real_value (by omega), div_le_iff₀ T]
    have a : value F.n x.toNat ≤ value F.n 0x32800000 := value_le.mpr (by omega)
    rw [show value F.n 0x32800000 = 2^123 by decide +kernel] at a
    have : (value F.n x.toNat : ℝ) ≤ ((2^123 : ℕ) : ℝ) := by exact_mod_cast a
    exact this.trans (le_of_eq (by norm_num))
  have w := rel_word fx
  have dx : dv (⟨x, 0#32⟩ : DF) = real x := by
    have := w.err
    rw [zero_div, zero_mul] at this
    linarith [abs_nonpos_iff.mp this]
  obtain ⟨e, m, P, f1, f2, ok, near⟩ := ln_real w.ok x0 (by dsimp only; linarith [show (1:ℝ)/2^26 < 1 by norm_num]) (fun _ => rfl)
  rw [dx] at near
  have hd := P.head
  dsimp only at hd
  have hm : (m:ℝ) < 2^23 := by exact_mod_cast P.bound
  have M2 : 1 + (m:ℝ)/2^23 < 2 := by have : (m:ℝ)/2^23 < 1 := by rw [div_lt_one (by positivity)]; exact hm
                                     linarith
  have M1 : 1 ≤ 1 + (m:ℝ)/2^23 := by linarith [show (0:ℝ) ≤ (m:ℝ)/2^23 by positivity]
  have ex := exponent_low x0 (by omega) M2 P.low (by rw [← hd]; exact b1)
  have e0 := P.high
  have tot := total_le e0
  -- The size of the logarithm.
  have l2 := ln2_bounds
  have pe : (0:ℝ) < 2^e := by positivity
  have lx : log (real x) = log (1 + (m:ℝ)/2^23) + e*log 2 := by rw [hd, log_mul (by linarith) pe.ne', log_zpow]
  have lm := log_nonneg M1
  have e0' : (e:ℝ) ≤ -1 := by exact_mod_cast (by omega : e ≤ -1)
  have low : e*0.6932 ≤ log (real x) := by
    have : (e:ℝ)*0.6932 ≤ e*log 2 := mul_le_mul_of_nonpos_left l2.2.le (by linarith)
    linarith
  have top : log (real x) ≤ -17 := by
    have a := log_le_log x0 x26
    rw [one_div, log_inv, log_pow] at a
    norm_num at a l2 ⊢; linarith [l2.1]
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 1 - e := ⟨_, rfl⟩
  have E1 : E ≤ 150 := by
    have : 1 - e ≤ 150 := by have := P.low; omega
    rw [hE]; exact_mod_cast this
  rw [← hE] at tot
  have near : |dv (asif_lgamma_log_df_pos ⟨x, 0#32⟩) - log (real x)| ≤ (7.5*E + 6.06)/2^48 := by
    refine near.trans ((add_le_add tot le_rfl).trans (le_of_eq ?_)); ring
  have near1 : |dv (asif_lgamma_log_df_pos ⟨x, 0#32⟩) - log (real x)| ≤ 1/2^30 := by
    refine near.trans ?_
    rw [div_le_iff₀ (by positivity)]; norm_num; linarith
  have n1 := abs_le.mp near1
  have okr := ok (by rw [abs_of_neg (by norm_num at n1 ⊢; linarith [n1.2])]; norm_num at n1 ⊢; linarith [n1.2])
  -- The half.
  obtain ⟨fh, rh⟩ : finite 0x3f000000#32 ∧ real 0x3f000000#32 = 1/2 :=
    ⟨by unfold finite; decide, (real_const (q := 1/2) (by decide +kernel)).trans (by norm_num)⟩
  have hx : |real 0x3f000000#32*real x| ≤ 1/2^27 := by
    rw [rh, abs_of_pos (by positivity)]; norm_num at x26 ⊢; linarith
  obtain ⟨fq, eq⟩ := mul_real fh fx (hx.trans (by norm_num))
  rw [rh] at eq hx
  have q0 : |real (fmul 0x3f000000#32 x) - 1/2*real x| ≤ 1/2^50 := by
    refine eq.trans ?_
    norm_num [-abs_nonneg] at hx ⊢; linarith
  unfold tiny
  generalize asif_lgamma_log_df_pos ⟨x, 0#32⟩ = r at *
  generalize fmul 0x3f000000#32 x = q at *
  have q1 := abs_le.mp q0
  have qr : |real q| ≤ 1/2^25 := by rw [abs_le]; constructor <;> norm_num at q1 x26 ⊢ <;> linarith [q1.1, q1.2]
  have qr' := abs_le.mp qr
  have aV : |log (real x)| = -log (real x) := abs_of_neg (by linarith)
  have aS : |log (real x) + real q| = -(log (real x) + real q) := abs_of_neg (by norm_num at qr' ⊢; linarith [qr'.2])
  obtain ⟨L, hL⟩ : ∃ L, L = -log (real x) := ⟨_, rfl⟩
  rw [← hL] at aV
  have L1 : 17 ≤ L := by linarith
  have L2 : L ≤ 0.6932*(E - 1) := by rw [hL, hE]; norm_num at low ⊢; linarith
  have E0 : 0 ≤ E := by norm_num at L2; linarith
  have R : Rel r (log (real x)) ((7.5*E + 6.06)/L) := ⟨okr, near.trans (le_of_eq (by rw [aV]; field_simp))⟩
  have S0 : 0 < L - real q := by norm_num at qr' ⊢; linarith [qr'.2]
  have aS : |log (real x) + real q| = L - real q := by rw [aS, hL]; ring
  have A := R.addf fq (by
      rw [div_le_iff₀ (by linarith)]; norm_num; linarith) (τ := (7.5*E + 6.06 + 1.01*(L - real q + L))/(L - real q))
    (by rw [aV, aS]; norm_num at qr' ⊢; linarith [qr'.2])
    (by rw [aV]; norm_num [-abs_nonneg] at qr L2 ⊢; linarith)
    (by rw [aV, aS]; refine le_of_eq ?_; field_simp)
  have err := A.err
  rw [aS, show (7.5*E + 6.06 + 1.01*(L - real q + L))/(L - real q)/2^48*(L - real q) = (7.5*E + 6.06 + 1.01*(L - real q + L))/2^48 by field_simp] at err
  have st := size_tiny x0 x26
  have t := abs_sub_le (dv (asif_df_add_f r q)) (log (real x) + real q) (size (real x))
  have t2 : |log (real x) + real q - size (real x)| ≤ 1/2^51 + 1/2^50 := by
    rw [show log (real x) + real q - size (real x) = -(size (real x) - (log (real x) + real x/2)) + (real q - 1/2*real x) by ring]
    exact (abs_add_le _ _).trans (add_le_add (by rwa [abs_neg]) q0)
  have loss : 8.9003*E + 5.7 ≤ lossOf (binadeOf x) := by
    have i99 : binadeOf x ≤ 99 := by unfold binadeOf; omega
    generalize binadeOf x = i at *
    unfold lossOf
    cases z : Nat.beq i 0
    · rw [z, cond_f] at ex
      rw [cond_f, Nat.ble_eq_true_of_le i99, cond_t]
      have ex : (1:ℝ) - e ≤ ((127 - i : ℕ) : ℝ) := by exact_mod_cast ex
      rw [← hE] at ex
      push_cast; norm_num at ex ⊢; linarith
    · rw [cond_t]; norm_num; linarith
  have fin : |dv (asif_df_add_f r q) - size (real x)| ≤ (lossOf (binadeOf x) : ℝ)/2^48 := by
    rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at err
    norm_num [-abs_nonneg] at err t t2 qr' L2 loss ⊢; linarith [qr'.1]
  refine ⟨A.ok.hi, A.ok.lo, ?_, fin⟩
  have a := (abs_le.mp err).2
  have : (7.5*E + 6.06 + 1.01*(L - real q + L))/2^48 ≤ 1 := by
    rw [div_le_one (by positivity)]; norm_num at qr' L2 ⊢; linarith [qr'.1]
  rw [hL] at L1; norm_num at qr' ⊢; linarith [qr'.2]

/-- The logarithm of `e^x - 1` when that is below 1. -/
theorem low_from {x : W} {δ : ℝ} (x0 : 0 < real x) (R : Rel (lessOne x) (exp (real x) - 1) δ) (δ0 : 0 ≤ δ) (δ1 : δ ≤ 10^4)
    (lo : 1/2^26 ≤ real x) (lt : real (lessOne x).hi < 1) :
    finite (low x).hi ∧ finite (low x).lo ∧ ∃ e m, Parts (lessOne x) e m ∧
      |dv (low x) - size (real x)| ≤ (total e : ℝ)/2^160 + (5.31 + 1.0001*δ)/2^48 := by
  have g : real x ≤ exp (real x) - 1 := by linarith [add_one_le_exp (real x)]
  have A : 0 < exp (real x) - 1 := by linarith
  have a1 : |exp (real x) - 1| = exp (real x) - 1 := abs_of_pos A
  obtain ⟨h1, h2⟩ := R.hi (δ1.trans (by norm_num))
  have er := R.err
  rw [a1] at h1 h2 er
  obtain ⟨t, ht⟩ : ∃ t, t = δ/2^48 := ⟨_, rfl⟩
  have t0 : 0 ≤ t := by rw [ht]; positivity
  have t1 : t ≤ 1/2^34 := by rw [ht, div_le_iff₀ (by positivity)]; norm_num; linarith
  rw [← ht] at er
  have small := R.ok.small
  have er' := abs_le.mp er
  have tE : t*(exp (real x) - 1) ≤ 1/2^34*(exp (real x) - 1) := by gcongr
  have dp : 0 < dv (lessOne x) := by norm_num at tE ⊢; linarith [er'.1]
  have hp : 0 < real (lessOne x).hi := by
    by_contra n
    have n := not_lt.mp n
    rw [abs_of_nonpos n] at small
    have := (abs_le.mp small).2
    have : dv (lessOne x) = real (lessOne x).hi + real (lessOne x).lo := rfl
    norm_num at *; linarith
  rw [abs_of_pos hp] at h1 h2
  have T : (0:ℝ) < 2^149 := by positivity
  have normal : 2^23 ≤ (lessOne x).hi.toNat := by
    by_contra n
    have s := (real_sign (lessOne x).hi).1 hp
    have a : value F.n (lessOne x).hi.toNat ≤ value F.n (2^23) := value_le.mpr (by omega)
    rw [show value F.n (2^23) = 2^23 by decide +kernel] at a
    have a : (value F.n (lessOne x).hi.toNat : ℝ) ≤ 2^23 := by exact_mod_cast a
    rw [real_value s, le_div_iff₀ T] at h1
    generalize (value F.n (lessOne x).hi.toNat : ℝ) = V at a h1
    norm_num at a h1 lo g; linarith
  obtain ⟨e, m, P, f1, f2, -, near⟩ := ln_real R.ok hp lt (fun c => absurd c (by omega))
  refine ⟨f1, f2, e, m, P, ?_⟩
  -- The error of the argument.
  have arg : |log (dv (lessOne x)) - size (real x)| ≤ 1.0001*t := by
    unfold size
    generalize dv (lessOne x) = Y at *
    generalize exp (real x) - 1 = Z at *
    have ρ1 : (1 - t)*Z ≤ Y := by linarith [er'.1]
    have q1 : Y/Z ≤ 1 + t := by rw [div_le_iff₀ A]; linarith [er'.2]
    have q2 : Z/Y ≤ 1 + 1.0001*t := by
      rw [div_le_iff₀ dp]
      have : 1 ≤ (1 + 1.0001*t)*(1 - t) := by
        have : t*t ≤ 1/2^34*t := by gcongr
        norm_num at this ⊢; linarith
      calc Z = 1*Z := (one_mul _).symm
        _ ≤ (1 + 1.0001*t)*(1 - t)*Z := by gcongr
        _ = (1 + 1.0001*t)*((1 - t)*Z) := by ring
        _ ≤ _ := by gcongr
    have a1 := log_le_sub_one_of_pos (div_pos dp A)
    have a2 := log_le_sub_one_of_pos (div_pos A dp)
    rw [log_div dp.ne' A.ne'] at a1
    rw [log_div A.ne' dp.ne'] at a2
    rw [abs_le]; constructor <;> linarith
  have a := abs_sub_le (dv (low x)) (log (dv (lessOne x))) (size (real x))
  change |dv (low x) - log (dv (lessOne x))| ≤ _ at near
  refine a.trans ((add_le_add near arg).trans ?_)
  rw [ht, add_div]
  have : (53:ℝ)/10/2^48 ≤ 5.31/2^48 := by norm_num
  have : 1.0001*(δ/2^48) = 1.0001*δ/2^48 := by ring
  linarith

/-- **`2^-26 ≤ x < 1/4`.** -/
theorem low_value {x : W} (fx : finite x) (x0 : 0 < real x) (h1 : 0x32800000 ≤ x.toNat) (h2 : x.toNat < 0x3e800000) :
    finite (low x).hi ∧ finite (low x).lo ∧ dv (low x) < 0 ∧
      |dv (low x) - size (real x)| ≤ (lossOf (binadeOf x) : ℝ)/2^48 := by
  have T : (0:ℝ) < 2^149 := by positivity
  obtain ⟨i124, b1, b2⟩ := binade_bounds x0 h2
  have lo : 1/2^26 ≤ real x := by
    rw [real_value (by omega), le_div_iff₀ T]
    have a : value F.n 0x32800000 ≤ value F.n x.toNat := value_le.mpr (by omega)
    rw [show value F.n 0x32800000 = 2^123 by decide +kernel] at a
    have : ((2^123 : ℕ) : ℝ) ≤ value F.n x.toNat := by exact_mod_cast a
    exact le_trans (le_of_eq (by norm_num)) this
  have hx : x.toNat/2^23 = binadeOf x + 1 := by unfold binadeOf; omega
  have i100 : 100 ≤ binadeOf x := by omega
  have ends : (floorOf (binadeOf x) : ℝ)/2^149 = 2^((binadeOf x : ℤ) - 126) ∧
      (floorOf (binadeOf x + 1) : ℝ)/2^149 = 2^((binadeOf x : ℤ) - 125) := by
    generalize binadeOf x = i at *
    unfold floorOf
    rw [show Nat.beq i 0 = false by rw [← Bool.not_eq_true, Nat.beq_eq]; omega, show Nat.beq (i+1) 0 = false by rw [← Bool.not_eq_true, Nat.beq_eq]; omega,
      cond_f, cond_f]
    constructor <;> rw [zpow_sub₀ (by norm_num), zpow_natCast] <;> push_cast <;> rw [pow_add] <;> norm_num <;> ring
  rw [ends.1] at b1
  rw [ends.2] at b2
  have x4 : real x ≤ 1/4 := b2.trans (by
    calc (2:ℝ)^((binadeOf x : ℤ) - 125) ≤ 2^(-2:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = 1/4 := by norm_num)
  have g : real x ≤ exp (real x) - 1 := by linarith [add_one_le_exp (real x)]
  have q := quadratic_le_exp_of_nonneg x0.le
  -- The error of `e^x - 1`.
  obtain ⟨δ, δ0, δ1, R, num⟩ : ∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ 500 ∧ Rel (lessOne x) (exp (real x) - 1) δ ∧
      7.5*((128:ℝ) - binadeOf x) + 0.76 + 5.31 + 1.0001*δ ≤ lossOf (binadeOf x) := by
    have ups {n : ℕ} (hn : (binadeOf x : ℤ) - 125 ≤ -(n:ℤ)) : real x ≤ 1/2^n := b2.trans (by
      calc (2:ℝ)^((binadeOf x : ℤ) - 125) ≤ 2^(-(n:ℤ)) := zpow_le_zpow_right₀ (by norm_num) hn
        _ = _ := by rw [zpow_neg, zpow_natCast, one_div])
    have downs {n : ℕ} (hn : -(n:ℤ) ≤ (binadeOf x : ℤ) - 126) : 1/2^n ≤ real x := le_trans (by
      calc (1:ℝ)/2^n = 2^(-(n:ℤ)) := by rw [zpow_neg, zpow_natCast, one_div]
        _ ≤ 2^((binadeOf x : ℤ) - 126) := zpow_le_zpow_right₀ (by norm_num) hn) b1
    have K {k : ℝ} (hk : 1 ≤ (k - 1)*(real x + real x^2/2)) (k1 : 1 ≤ k) : exp (real x) ≤ k*(exp (real x) - 1) := by
      have : (k - 1)*(real x + real x^2/2) ≤ (k - 1)*(exp (real x) - 1) := by gcongr; linarith
      linarith
    rcases (by omega : binadeOf x ≤ 118 ∨ binadeOf x = 119 ∨ binadeOf x = 120 ∨ binadeOf x = 121 ∨ binadeOf x = 122 ∨ binadeOf x = 123) with
      c | c | c | c | c | c
    · refine ⟨4.7, by norm_num, by norm_num, series_near (T := 1/2^7) (δ3 := 87502.5) (δ2 := 235.6) fx lo (ups (by omega)) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega), ?_⟩
      generalize binadeOf x = i at *
      unfold lossOf
      rw [show Nat.beq i 0 = false by rw [← Bool.not_eq_true, Nat.beq_eq]; omega, cond_f, show Nat.ble i 99 = false by
        rw [Bool.eq_false_iff]; intro t; have := Nat.le_of_ble_eq_true t; omega, cond_f, Nat.ble_eq_true_of_le c, cond_t]
      have a : (i:ℝ) ≤ 118 := by exact_mod_cast c
      push_cast [show i ≤ 128 by omega]
      norm_num; linarith
    · refine ⟨11.4, by norm_num, by norm_num, series_near (T := 1/2^6) (δ3 := 175002.5) (δ2 := 932.9) fx lo (ups (by omega)) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega), ?_⟩
      rw [c, show lossOf 119 = 90 by decide]; norm_num
    · refine ⟨64.3, by norm_num, by norm_num, series_near (T := 1/2^5) (δ3 := 350002.5) (δ2 := 3722) fx lo (ups (by omega)) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega), ?_⟩
      rw [c, show lossOf 120 = 135 by decide]; norm_num
    · refine ⟨487.5, by norm_num, by norm_num, series_near (T := 1/2^4) (δ3 := 700002.5) (δ2 := 14880) fx lo (ups (by omega)) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega), ?_⟩
      rw [c, show lossOf 121 = 550 by decide]; norm_num
    · have l := downs (n := 4) (by omega)
      have u := ups (n := 3) (by omega)
      have s : (1/2^4)^2 ≤ real x^2 := by gcongr
      refine ⟨303.1, by norm_num, by norm_num, (exp_less (K := 16.52) fx (by omega) l (u.trans (by norm_num)) (K (by norm_num at l s ⊢; linarith)
        (by norm_num)) (by norm_num)).mono (by norm_num at u ⊢; linarith), ?_⟩
      rw [c, show lossOf 122 = 358 by decide]; norm_num
    · have l := downs (n := 3) (by omega)
      have s : (1/2^3)^2 ≤ real x^2 := by gcongr
      refine ⟨159.4, by norm_num, by norm_num, (exp_less (K := 8.53) fx (by omega) (le_trans (by norm_num) l) (x4.trans (by norm_num)) (K (by norm_num at l s ⊢; linarith)
        (by norm_num)) (by norm_num)).mono (by norm_num at x4 ⊢; linarith), ?_⟩
      rw [c, show lossOf 123 = 206 by decide]; norm_num
  obtain ⟨r1, r2⟩ := R.hi (δ1.trans (by norm_num))
  rw [abs_of_pos (by linarith : 0 < exp (real x) - 1)] at r1 r2
  have E4 : exp (real x) ≤ 1.3 := by
    have a := exp_bound (x := real x) (by rw [abs_of_pos x0]; linarith) (show 0 < 3 by norm_num)
    rw [abs_of_pos x0] at a
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at a
    have a := (abs_le.mp a).2
    have s2 : real x^2 ≤ (1/4)^2 := by gcongr
    have s3 : real x^3 ≤ (1/4)^3 := by gcongr
    norm_num at a s2 s3 ⊢; linarith
  have lt : real (lessOne x).hi < 1 := lt_of_le_of_lt ((le_abs_self _).trans r2) (by norm_num at E4 ⊢; linarith)
  obtain ⟨f1, f2, e, m, P, near⟩ := low_from x0 R δ0 (δ1.trans (by norm_num)) lo lt
  -- The exponent.
  have hm : (m:ℝ) < 2^23 := by exact_mod_cast P.bound
  have M2 : 1 + (m:ℝ)/2^23 < 2 := by have : (m:ℝ)/2^23 < 1 := by rw [div_lt_one (by positivity)]; exact hm
                                     linarith
  have hp : 0 < real (lessOne x).hi := by rw [P.head]; positivity
  have ex := exponent_low x0 h2 (e := e+1) M2 (by have := P.low; omega) (by
    rw [ends.1, zpow_add₀ (by norm_num), zpow_one, ← mul_assoc, ← P.head]
    rw [abs_of_pos hp] at r1
    norm_num at r1 g b1 ⊢; linarith)
  rw [show Nat.beq (binadeOf x) 0 = false by rw [← Bool.not_eq_true, Nat.beq_eq]; omega, cond_f] at ex
  have ex : (1:ℝ) - e ≤ 128 - binadeOf x := by
    have : 1 - e ≤ 128 - (binadeOf x : ℤ) := by omega
    exact_mod_cast this
  have tot := total_le P.high
  have fin : |dv (low x) - size (real x)| ≤ (lossOf (binadeOf x) : ℝ)/2^48 := by
    refine near.trans ((add_le_add tot le_rfl).trans ?_)
    rw [← add_div]
    gcongr
    norm_num at num ex ⊢; linarith
  refine ⟨f1, f2, ?_, fin⟩
  have neg : size (real x) ≤ -1 := by
    unfold size
    have a := log_le_log (by linarith) (show exp (real x) - 1 ≤ exp (-1) by
      have := exp_table.1.1; norm_num at this E4 ⊢; linarith)
    rwa [log_exp] at a
  obtain ⟨-, l13⟩ := loss_range _ i124
  have l13 : (lossOf (binadeOf x) : ℝ) ≤ 2^13 := by exact_mod_cast l13
  have : (lossOf (binadeOf x) : ℝ)/2^48 ≤ 1/2 := by rw [div_le_iff₀ (by positivity)]; norm_num at l13 ⊢; linarith
  linarith [(abs_le.mp fin).2]

/-- **`0 < x < 1/4`**, outside the table. -/
theorem small_rounds {x : W} (fx : finite x) (x0 : 0 < real x) (h : x.toNat < 0x3e800000) (ordinary : x ∉ hardWords) :
    2^31 ≤ (outcome x).toNat ∧ Nearest (-size (real x)) (outcome x &&& 0x7fffffff#32) := by
  obtain ⟨f1, f2, neg, near⟩ : finite (pair x).hi ∧ finite (pair x).lo ∧ dv (pair x) < 0 ∧
      |dv (pair x) - size (real x)| ≤ (lossOf (binadeOf x) : ℝ)/2^48 := by
    unfold pair
    by_cases c : x.toNat < 0x32800000
    · rw [show BitVec.ult x 0x32800000#32 = true by rw [BitVec.ult, decide_eq_true_eq]; exact c, cond_t]
      exact tiny_value fx x0 c
    · rw [show BitVec.ult x 0x32800000#32 = false by rw [BitVec.ult, decide_eq_false_iff_not]; exact c, cond_f,
        show BitVec.ule x 0x3f317218#32 = true by
          rw [BitVec.ule, decide_eq_true_eq]; exact Nat.le_of_lt (Nat.lt_trans h (by decide)), cond_t]
      exact low_value fx x0 (by omega) h
  obtain ⟨s, N⟩ := negative_sum f1 f2 neg
  exact ⟨s, walk_rounds x0 h ordinary N (by rwa [show -dv (pair x) - -size (real x) = -(dv (pair x) - size (real x)) by ring, abs_neg])⟩

/-! ### From 1/4 on -/

open AsIf.Invsoftplus (opposed logPart slope slope_near)
open AsIf.Model (Within)

/-- A rational inequality between real numbers. -/
theorem rat_le {p q : ℚ} {P Q : ℝ} (h : p ≤ q) (hp : P ≤ (p:ℝ)) (hq : (q:ℝ) ≤ Q) : P ≤ Q :=
  hp.trans ((Rat.cast_le.mpr h).trans hq)

theorem mag_test {h : W} (fh : finite h) : flt (fabsf h) 0x3c800000#32 = decide (|real h| < 1/2^6) := by
  have T : (0:ℝ) < 2^149 := by positivity
  have fm : finite (h &&& 0x7fffffff#32) := by
    unfold finite at *
    rw [AsIf.MathCore.mag_eq]
    change h.toNat % 2^31 % 2^31 < F.inf
    rw [Nat.mod_mod]; exact fh
  have c : real 0x3c800000#32 = 1/2^6 := (real_const (q := 1/2^6) (by decide +kernel)).trans (by push_cast; norm_num)
  rw [Bool.eq_iff_iff, decide_eq_true_eq, ← Hypot1.real_mag, ← c]
  refine (AsIf.Exp.flt_iff fm (by unfold finite; decide)).trans ?_
  unfold real
  rw [div_lt_div_iff_of_pos_right T, Int.cast_lt]

set_option maxHeartbeats 1000000 in
/-- `-v*2^k` keeps the relative error. -/
theorem opposed_near {Y B : ℝ} {v : DF} {k : W} (I : Inline Y B v k) (B0 : 0 ≤ B) (B1 : B ≤ 2^20) (k1 : -70 ≤ k.toInt)
    (k2 : k.toInt ≤ 70) : Rel (opposed v k) (-Y) (B + 1/2^10) := by
  obtain ⟨Y0, h1, h2, hl, -⟩ := I.sizes B0 B1
  obtain ⟨fw, vw⟩ := scale_word k1 k2
  have rw' := scale_real k1 k2
  have P : (0:ℝ) < 2^k.toInt := by positivity
  have P1 : (1:ℝ)/2^70 ≤ 2^k.toInt := by
    rw [show (1:ℝ)/2^70 = 2^(-70:ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) k1
  have P2 : (2:ℝ)^k.toInt ≤ 2^70 := by
    rw [show (2:ℝ)^70 = 2^(70:ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) k2
  have L := I.low
  have err := I.err
  have inv : (2:ℝ)^(-k.toInt)*2^k.toInt = 1 := by rw [← zpow_add₀ (by norm_num)]; simp
  have nh := real_neg v.hi
  have nl := real_neg v.lo
  have fh : finite (fneg v.hi) := finite_neg I.pair.hi
  have fl : finite (fneg v.lo) := finite_neg I.pair.lo
  unfold opposed
  generalize fneg v.hi = p at *
  generalize fneg v.lo = q at *
  generalize hQ : (2:ℝ)^k.toInt = Q at *
  generalize (2:ℝ)^(-k.toInt) = Z at *
  obtain ⟨f1, e1⟩ := mul_two (k := k.toInt) fh fw vw (by rw [nh, abs_neg, abs_of_pos (by linarith)]; exact le_trans (by norm_num) h1)
    (by rw [nh, abs_neg, abs_of_pos (by linarith)]; exact h2.trans (by norm_num)) k1 k2
  rw [hQ, nh] at e1
  have Yq : 0.98*Q ≤ Y := by
    have := mul_le_mul_of_nonneg_right L P.le
    rwa [mul_assoc, inv, mul_one] at this
  have hl : |real q| ≤ real v.hi/2^24 := by rw [nl, abs_neg]; exact hl
  obtain ⟨f2, s2, e2⟩ : finite (fmul q (AsIf.Sigmoid1.scaleWord k)) ∧ |real (fmul q (AsIf.Sigmoid1.scaleWord k))| ≤ 1/2^24*(real v.hi*Q) ∧
      |real (fmul q (AsIf.Sigmoid1.scaleWord k)) - real q*Q| ≤ 1/2^62*Q := by
    by_cases c : 1/2^40 ≤ |real q|
    · obtain ⟨f, e⟩ := mul_two (k := k.toInt) fl fw vw c (hl.trans (by linarith [show real v.hi/2^24 ≤ 2.03/2^24 by gcongr, show (2.03:ℝ)/2^24 ≤ 2^20 by norm_num])) k1 k2
      rw [hQ] at e
      refine ⟨f, ?_, by rw [e, _root_.sub_self, abs_zero]; positivity⟩
      rw [e, abs_mul, abs_of_pos P]
      calc |real q| *Q ≤ real v.hi/2^24*Q := by gcongr
        _ = _ := by ring
    · have c := (not_le.mp c).le
      have t : |real q*real (AsIf.Sigmoid1.scaleWord k)| ≤ 1/2^40*Q := by rw [rw', abs_mul, abs_of_pos P]; gcongr
      obtain ⟨f, e⟩ := mul_real fl fw (t.trans (by
        calc 1/2^40*Q ≤ 1/2^40*2^70 := by gcongr
          _ ≤ _ := by norm_num))
      rw [rw'] at e t
      have n := abs_near e
      have q1 : (1:ℝ)/2^149 ≤ 1/2^70*Q := by
        calc (1:ℝ)/2^149 ≤ 1/2^70*(1/2^70) := by norm_num
          _ ≤ _ := by gcongr
      have q2 : 0.97*Q ≤ real v.hi*Q := by gcongr
      refine ⟨f, ?_, ?_⟩ <;> norm_num [-abs_nonneg, -abs_mul] at * <;> linarith
  have hp : 0 < real v.hi*Q := mul_pos (by linarith) P
  refine ⟨⟨f1, f2, ?_⟩, ?_⟩
  · change |real (fmul q (AsIf.Sigmoid1.scaleWord k))| ≤ 1/2^24*|real (fmul p (AsIf.Sigmoid1.scaleWord k))|
    rw [e1, abs_mul, abs_neg, ← abs_mul, abs_of_pos hp]; exact s2
  · change |real (fmul p (AsIf.Sigmoid1.scaleWord k)) + real (fmul q (AsIf.Sigmoid1.scaleWord k)) - -Y| ≤ _
    rw [e1, abs_neg, abs_of_pos Y0]
    rw [nl] at e2
    have a := abs_add_le (-((realPair v - Y*Z)*Q)) (real (fmul q (AsIf.Sigmoid1.scaleWord k)) - -real v.lo*Q)
    rw [show -((realPair v - Y*Z)*Q) + (real (fmul q (AsIf.Sigmoid1.scaleWord k)) - -real v.lo*Q) =
      -real v.hi*Q + real (fmul q (AsIf.Sigmoid1.scaleWord k)) - -(Y*(Z*Q)) by unfold realPair; ring, inv, mul_one, abs_neg] at a
    have b : |(realPair v - Y*Z)*Q| ≤ B/2^48*Y := by
      rw [abs_mul, abs_of_pos P]
      calc _ ≤ B/2^48*(Y*Z)*Q := by gcongr
        _ = B/2^48*Y*(Z*Q) := by ring
        _ = _ := by rw [inv, mul_one]
    have c : 1/2^62*Q ≤ 1/2^10/2^48*Y := by
      have : 1/2^62*Q ≤ 1/2^62*(Y/0.98) := by gcongr; rw [le_div_iff₀ (by norm_num)]; linarith
      refine this.trans ?_
      norm_num; linarith
    rw [add_div, add_mul]
    linarith

/-- `asif_df_add` when the sum cancels much. `H` is the sum of the high parts, and `L` bounds the low parts. -/
theorem df_add_cancel {r s : DF} {L : ℝ} (r1 : finite r.hi) (r2 : finite r.lo) (s1 : finite s.hi)
    (s2 : finite s.lo) (hl : |real r.lo| + |real s.lo| ≤ L)
    (small : L ≤ 1/2^3 * |real r.hi + real s.hi|) (big : |real r.hi| + |real s.hi| ≤ 2^90) :
    Ok (asif_df_add r s) ∧ |dv (asif_df_add r s) - (dv r + dv s)| ≤
      1/2^24*(1+1/2^10) * (22/10/2^24 * |real r.hi + real s.hi| + L) := by
  obtain ⟨H, hH⟩ : ∃ H, H = |real r.hi + real s.hi| := ⟨_, rfl⟩
  have H0 : 0 ≤ H := hH ▸ abs_nonneg _
  have t1 := abs_add_le (real r.hi) (real s.hi)
  have t2 := abs_add_le (real r.lo) (real s.lo)
  have l0 := abs_nonneg (real r.lo)
  have l1 := abs_nonneg (real s.lo)
  obtain ⟨o1, e1⟩ := two_real r1 s1 (by norm_num [-abs_nonneg] at *; linarith)
  obtain ⟨o2, e2⟩ := two_real r2 s2 (by norm_num [-abs_nonneg] at *; linarith)
  unfold asif_df_add
  dsimp only
  have p1 := ok_parts o1
  have p2 := ok_parts o2
  have q1 := o1.small
  have q2 := o2.small
  rw [e1, ← hH] at p1
  rw [e2] at p2
  rw [← hH] at small t1 ⊢
  generalize asif_df_2sum r.hi s.hi = S at *
  generalize asif_df_2sum r.lo s.lo = T at *
  have Hb : H ≤ 2^90 := by linarith
  have Sl : |real S.lo| ≤ 1/2^24*(1+1/2^23)*H := by norm_num [-abs_nonneg] at *; linarith
  have Th : |real T.hi| ≤ (1+1/2^23)*L := by norm_num [-abs_nonneg] at *; linarith
  have Tl : |real T.lo| ≤ 1/2^23*L := by norm_num [-abs_nonneg] at *; linarith
  have L0 : 0 ≤ L := by linarith
  clear p2 q1 q2 t1 t2 l0 l1 big hl
  have t4 := abs_add_le (real S.lo) (real T.hi)
  obtain ⟨f1, d1⟩ := add_real o1.lo o2.hi (by norm_num [-abs_nonneg] at *; linarith)
  have n1 := abs_near d1
  generalize fadd S.lo T.hi = U at *
  have Lb : |real U| ≤ (1+1/2^21)*(1/2^24*H + L) := by norm_num [-abs_nonneg] at *; linarith
  have t5 := abs_add_le (real S.hi) (real U)
  obtain ⟨o3, e3⟩ := fast_real o1.hi f1 (by norm_num [-abs_nonneg] at *; linarith)
    (by norm_num [-abs_nonneg] at *; linarith)
  have p3 := ok_parts o3
  rw [e3] at p3
  generalize asif_df_fast2sum S.hi U = V at *
  have Vh1 : 0.87*H ≤ |real V.hi| := by
    have t6 := abs_add_le (real S.hi + real U) (-real U)
    rw [abs_neg, add_neg_cancel_right] at t6
    norm_num [-abs_nonneg] at *; linarith
  have Vh2 : |real V.hi| ≤ 1.13*H := by norm_num [-abs_nonneg] at *; linarith
  have Vl : |real V.lo| ≤ 1/2^24*1.13*H := by
    have := o3.small
    norm_num [-abs_nonneg] at *; linarith
  have t7 := abs_add_le (real V.lo) (real T.lo)
  obtain ⟨f2, d2⟩ := add_real o3.lo o2.lo (by norm_num [-abs_nonneg] at *; linarith)
  have n2 := abs_near d2
  generalize fadd V.lo T.lo = X at *
  have Xb : |real X| ≤ (1+1/2^21)*(1/2^24*1.13*H + 1/2^23*L) := by norm_num [-abs_nonneg] at *; linarith
  have t8 := abs_add_le (real V.hi) (real X)
  obtain ⟨o4, e4⟩ := fast_real o3.hi f2 (by norm_num [-abs_nonneg] at *; linarith)
    (by norm_num [-abs_nonneg] at *; linarith)
  refine ⟨o4, ?_⟩
  rw [e4]
  have t9 := abs_add_le (real X - (real V.lo + real T.lo)) (real U - (real S.lo + real T.hi))
  have id : real V.hi + real X - (dv r + dv s) =
      (real X - (real V.lo + real T.lo)) + (real U - (real S.lo + real T.hi)) := by
    unfold dv at *
    linarith
  rw [id]
  norm_num [-abs_nonneg] at *; linarith

/-- The series of `log(1 + z)` up to `1/64`. -/
theorem wide_poly_near {z : ℝ} (h : |z| ≤ 1/2^6 + 1/2^30) : |log (1+z) - Log.poly AsIf.Logf.coeffs z| ≤ 1/2^70 := by
  have s := abs_log_sub_add_sum_range_le (show |-z| < 1 by rw [abs_neg]; exact h.trans_lt (by norm_num)) 11
  rw [abs_neg, sub_neg_eq_add] at s
  have t : |z|^(11+1)/(1-|z|) ≤ 1/2^71 := by
    calc _ ≤ (1/2^6 + 1/2^30:ℝ)^(11+1)/(1-(1/2^6 + 1/2^30)) := by gcongr
      _ ≤ _ := by norm_num
  have s := s.trans t
  have pow (i : ℕ) : |z^i| ≤ 1 := by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (h.trans (by norm_num))
  have term {c d : ℝ} (i : ℕ) (n : |c - d| ≤ 1/2^100) : |c*z^i - d*z^i| ≤ 1/2^100 := by
    rw [← sub_mul, abs_mul]
    calc |c - d| * |z^i| ≤ 1/2^100*1 := by gcongr; exact pow i
      _ = 1/2^100 := by ring
  have t1 := term 1 (c := (1/1)) (d := 1267650600228229401496703205376/2^100) (by norm_num [abs_le])
  have t2 := term 2 (c := -(1/2)) (d := -633825300114114700748351602688/2^100) (by norm_num [abs_le])
  have t3 := term 3 (c := (1/3)) (d := 422550200076076467165567735125/2^100) (by norm_num [abs_le])
  have t4 := term 4 (c := -(1/4)) (d := -316912650057057350374175801344/2^100) (by norm_num [abs_le])
  have t5 := term 5 (c := (1/5)) (d := 253530120045645880299340641075/2^100) (by norm_num [abs_le])
  have t6 := term 6 (c := -(1/6)) (d := -211275100038038233582783867563/2^100) (by norm_num [abs_le])
  have t7 := term 7 (c := (1/7)) (d := 181092942889747057356671886482/2^100) (by norm_num [abs_le])
  have t8 := term 8 (c := -(1/8)) (d := -158456325028528675187087900672/2^100) (by norm_num [abs_le])
  have t9 := term 9 (c := (1/9)) (d := 140850066692025489055189245042/2^100) (by norm_num [abs_le])
  have t10 := term 10 (c := -(1/10)) (d := -126765060022822940149670320538/2^100) (by norm_num [abs_le])
  have t11 := term 11 (c := (1/11)) (d := 115240963657111763772427564125/2^100) (by norm_num [abs_le])
  have e : ∑ i ∈ Finset.range 11, (-z)^(i+1)/((i:ℝ)+1) =
      -(z^1/1 - z^2/2 + z^3/3 - z^4/4 + z^5/5 - z^6/6 + z^7/7 - z^8/8 + z^9/9 - z^10/10 + z^11/11) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; push_cast; ring
  rw [e] at s
  have expand : Log.poly AsIf.Logf.coeffs z = 1267650600228229401496703205376/2^100*z^1 + (-633825300114114700748351602688)/2^100*z^2 +
      422550200076076467165567735125/2^100*z^3 + (-316912650057057350374175801344)/2^100*z^4 +
      253530120045645880299340641075/2^100*z^5 + (-211275100038038233582783867563)/2^100*z^6 +
      181092942889747057356671886482/2^100*z^7 + (-158456325028528675187087900672)/2^100*z^8 +
      140850066692025489055189245042/2^100*z^9 + (-126765060022822940149670320538)/2^100*z^10 +
      115240963657111763772427564125/2^100*z^11 := by
    simp only [AsIf.Logf.coeffs, Log.poly]; push_cast; ring
  rw [expand]
  have small : (1:ℝ)/2^71 + 11*(1/2^100) ≤ 1/2^70 := by norm_num
  clear expand h e t
  rw [abs_le] at *
  constructor <;> linarith [s.1, s.2, t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2, t5.1, t5.2, t6.1, t6.2, t7.1, t7.2, t8.1, t8.2, t9.1,
    t9.2, t10.1, t10.2, t11.1, t11.2]

/-- `log(1 + t)` for a small `t`. -/
theorem slope_value {t : DF} {T δ : ℝ} (R : Rel t T δ) (δ0 : 0 ≤ δ) (δ1 : δ ≤ 2^20) (h : |real t.hi| ≤ 1/2^6) :
    finite (asif_df_mul (slope t) t).hi ∧ finite (asif_df_mul (slope t) t).lo ∧ |real (asif_df_mul (slope t) t).hi| ≤ 1/2^5 ∧
      |real (asif_df_mul (slope t) t).lo| ≤ 1/2^29 ∧
      |dv (asif_df_mul (slope t) t) - log (1 + T)| ≤ (0.51 + 1.04*δ*|T|)/2^48 := by
  have go {w : W} {r : ℕ} (h : |real w| ≤ r/2^160) : Within (Real32.rv w*AsIf.Model.unit - ((0:ℤ) : ℚ)) (r : ℚ) := by
    rw [Softsign.real_rv, le_div_iff₀ (by positivity)] at h
    have h' : |Real32.rv w| * 2^160 ≤ (r:ℚ) := by exact_mod_cast h
    rw [Int.cast_zero, _root_.sub_zero, show AsIf.Model.unit = 2^160 from rfl]
    rw [← abs_of_pos (show (0:ℚ) < 2^160 by positivity), ← abs_mul] at h'
    exact abs_le.mp h'
  have small := R.ok.small
  have hl : |real t.lo| ≤ 1/2^30 := small.trans (by
    calc 1/2^24*|real t.hi| ≤ 1/2^24*(1/2^6) := by gcongr
      _ = _ := by norm_num)
  obtain ⟨f1, f2, w1, w2, wg⟩ := slope_near (z := t) ⟨⟨R.ok.hi, go (h.trans (by push_cast; norm_num))⟩,
    ⟨R.ok.lo, go (hl.trans (by push_cast; norm_num))⟩, trivial⟩
  have U : (0:ℝ) < 2^160 := by positivity
  have size {w : W} {n : ℕ} (h : Within (Real32.rv w*AsIf.Model.unit) (n : ℚ)) : |real w| ≤ n/2^160 := by
    have := within_real h
    rw [Rat.cast_mul, unit_real, ← Softsign.real_rv, abs_mul, abs_of_pos U, Rat.cast_natCast] at this
    rwa [le_div_iff₀ U]
  have b1 := size w1
  have b2 := size w2
  have near := within_real wg
  rw [Rat.cast_mul, unit_real, abs_mul, abs_of_pos U, Rat.cast_sub, Rat.cast_add, ← Softsign.real_rv,
    ← Softsign.real_rv, series_ln, Rat.cast_add, ← Softsign.real_rv, ← Softsign.real_rv, Rat.cast_natCast, ← le_div_iff₀ U] at near
  change |dv _ - Log.poly AsIf.Logf.coeffs (dv t)| ≤ _ at near
  refine ⟨f1, f2, b1.trans (by push_cast; norm_num), b2.trans (by push_cast; norm_num), ?_⟩
  generalize asif_df_mul (slope t) t = r at *
  have dt : |dv t| ≤ 1/2^6 + 1/2^30 := (abs_add_le _ _).trans (add_le_add h hl)
  have T1 : |T| ≤ 1/2^5 := by
    have a := (R.hi (δ1.trans (by norm_num))).1
    norm_num [-abs_nonneg] at a h ⊢; linarith
  have p : |log (1 + dv t) - Log.poly AsIf.Logf.coeffs (dv t)| ≤ 1/2^70 := wide_poly_near dt
  have err := R.err
  have small2 : δ/2^48*|T| ≤ 1/2^28*(1/2^5) := by
    have : δ/2^48 ≤ 1/2^28 := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num at δ1 ⊢; linarith
    gcongr
  have T1' := abs_le.mp T1
  have sh := Log.log_close (B := 0.968) (a := 1 + dv t) (b := 1 + T) (d := δ/2^48*|T|) (by norm_num)
    (by have := (abs_le.mp dt).1; norm_num at this ⊢; linarith) (by norm_num at T1' ⊢; linarith [T1'.1])
    (by rwa [add_sub_add_left_eq_sub])
  have a1 := abs_sub_le (dv r) (Log.poly AsIf.Logf.coeffs (dv t)) (log (1 + dv t))
  have a2 := abs_sub_le (dv r) (log (1 + dv t)) (log (1 + T))
  rw [abs_sub_comm (Log.poly AsIf.Logf.coeffs (dv t))] at a1
  have k : δ/2^48*|T|/0.968 ≤ 1.04*(δ/2^48*|T|) := by
    rw [div_le_iff₀ (by norm_num)]
    have : 0 ≤ δ/2^48*|T| := by positivity
    norm_num [-abs_nonneg, -abs_mul] at this ⊢; linarith
  rw [add_div, show 1.04*δ*|T|/2^48 = 1.04*(δ/2^48*|T|) by ring]
  push_cast at near
  norm_num [-abs_nonneg, -abs_mul] at *; linarith

/-- **The exponential of `-x`, with the other sign.** -/
theorem minus_exp {x : W} (fx : finite x) (x0 : 0 < real x) (x1 : real x ≤ 18) :
    Rel (opposed (asif_exp_df_scaled ⟨fneg x, 0#32⟩).1 (asif_exp_df_scaled ⟨fneg x, 0#32⟩).2) (-exp (-real x))
      (17.002 + 2.15*real x) := by
  have fn : finite (fneg x) := finite_neg fx
  have rn := real_neg x
  have I := core_word fn (by rw [rn, abs_neg, abs_of_pos x0]; linarith)
  rw [rn, abs_neg, abs_of_pos x0] at I
  obtain ⟨E0, E1⟩ := Exprel.exp_ends (X := -real x) (by rw [abs_neg, abs_of_pos x0]; linarith)
  obtain ⟨k1, k2⟩ := Exprel.power_exponent I (n := 44) (by norm_num) E0 E1
  exact (opposed_near I (by positivity) (by norm_num; linarith) k1 k2).mono (by norm_num; linarith)

/-- A small relative change of the argument of the logarithm. -/
theorem log_rel {Y Z t : ℝ} (A : 0 < Z) (t0 : 0 ≤ t) (t1 : t ≤ 1/2^34) (h : |Y - Z| ≤ t*Z) :
    0 < Y ∧ |log Y - log Z| ≤ 1.0001*t := by
  have h' := abs_le.mp h
  have tE : t*Z ≤ 1/2^34*Z := by gcongr
  have dp : 0 < Y := by norm_num at tE ⊢; linarith [h'.1]
  have ρ1 : (1 - t)*Z ≤ Y := by linarith [h'.1]
  have q1 : Y/Z ≤ 1 + t := by rw [div_le_iff₀ A]; linarith [h'.2]
  have q2 : Z/Y ≤ 1 + 1.0001*t := by
    rw [div_le_iff₀ dp]
    have : 1 ≤ (1 + 1.0001*t)*(1 - t) := by
      have : t*t ≤ 1/2^34*t := by gcongr
      norm_num at this ⊢; linarith
    calc Z = 1*Z := (one_mul _).symm
      _ ≤ (1 + 1.0001*t)*(1 - t)*Z := by gcongr
      _ = (1 + 1.0001*t)*((1 - t)*Z) := by ring
      _ ≤ _ := by gcongr
  have a1 := log_le_sub_one_of_pos (div_pos dp A)
  have a2 := log_le_sub_one_of_pos (div_pos A dp)
  rw [log_div dp.ne' A.ne'] at a1
  rw [log_div A.ne' dp.ne'] at a2
  exact ⟨dp, by rw [abs_le]; constructor <;> linarith⟩

set_option maxHeartbeats 2000000 in
/-- **The branch above `ln 2`.** `e1` is a lower bound of `e^x - 1`. -/
theorem high_value {x : W} {e1 b : ℝ} (fx : finite x) (x0 : 0 < real x) (hb : real x ≤ b) (b18 : b ≤ 18) (h1 : 1 + 1/2^17 ≤ e1)
    (h2 : e1 ≤ exp (real x) - 1) : finite (high x).hi ∧ finite (high x).lo ∧ 1/2^18 ≤ size (real x) ∧
      |dv (high x) - size (real x)| ≤ (21.8 + 1.0001*((17.002 + 2.15*b)/e1 + 1.01*(1 + 1/e1)) + 2.21*size (real x))/2^48 := by
  have x18 := hb.trans b18
  have R := minus_exp fx x0 x18
  obtain ⟨E, hE⟩ : ∃ E, E = exp (real x) - 1 := ⟨_, rfl⟩
  rw [← hE] at h2
  have e10 : 0 < e1 := by linarith [show (0:ℝ) < 1/2^17 by positivity]
  have E1 : 1 + 1/2^17 ≤ E := h1.trans h2
  have E0 : 0 < E := e10.trans_le h2
  obtain ⟨q, hq⟩ : ∃ q, q = exp (-real x) := ⟨_, rfl⟩
  have qE : q*(1 + E) = 1 := by rw [hq, hE, add_sub_cancel, ← exp_add]; simp
  have q0 : 0 < q := by rw [hq]; exact exp_pos _
  have q12 : q ≤ 1/2 - 1/2^20 := by
    have := mul_le_mul_of_nonneg_left E1 q0.le
    norm_num at this ⊢; nlinarith
  rw [← hq] at R
  have V : size (real x) = real x + log (1 - q) := by rw [size_flip x0, hq]
  have Vl : 2*(1/2^17)/(1/2^17 + 2) ≤ size (real x) := by
    have := log_lower (E := E - 1) (e := 1/2^17) (by positivity) (by linarith)
    unfold size; rwa [← hE, show E = 1 + (E - 1) by ring]
  have V18 : 1/2^18 ≤ size (real x) := le_trans (by norm_num) Vl
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 17.002 + 2.15*real x := ⟨_, rfl⟩
  have δ0 : 17 ≤ δ := by rw [hδ]; linarith
  have δ1 : δ ≤ 56 := by rw [hδ]; linarith
  rw [← hδ] at R
  have y0 : 1/2 ≤ 1 - q := by linarith [show (0:ℝ) < 1/2^20 by positivity]
  have Ly : -0.6932 ≤ log (1 - q) ∧ log (1 - q) ≤ -q := by
    constructor
    · have a := log_le_log (by norm_num) y0
      rw [one_div, log_inv] at a
      linarith [ln2_bounds.2]
    · linarith [log_le_sub_one_of_pos (show 0 < 1 - q by linarith)]
  have B0 : 0 ≤ (17.002 + 2.15*b)/e1 := div_nonneg (by linarith) e10.le
  have B1 : 0 ≤ 1/e1 := by positivity
  -- The last sum.
  have finish {l : DF} {A lo : ℝ} (f1 : finite l.hi) (f2 : finite l.lo) (bl : |real l.lo| ≤ lo/2^24) (l1 : lo ≤ 0.6935)
      (near : |dv l - log (1 - q)| ≤ A/2^48) (A0 : A ≤ 200)
      (num : A + 0.7 ≤ 21.8 + 1.0001*((17.002 + 2.15*b)/e1 + 1.01*(1 + 1/e1))) :
      finite (asif_df_add ⟨x, 0#32⟩ l).hi ∧ finite (asif_df_add ⟨x, 0#32⟩ l).lo ∧
        |dv (asif_df_add ⟨x, 0#32⟩ l) - size (real x)| ≤
          (21.8 + 1.0001*((17.002 + 2.15*b)/e1 + 1.01*(1 + 1/e1)) + 2.21*size (real x))/2^48 := by
    have w := rel_word fx
    have z : real (0#32) = 0 := by unfold real; rw [zero_word.2]; simp
    have dw : dv (⟨x, 0#32⟩ : DF) = real x := by unfold dv; dsimp only; rw [z, _root_.add_zero]
    have lo0 : 0 ≤ lo := by have := (abs_nonneg _).trans bl; rw [le_div_iff₀ (by positivity)] at this; linarith
    have A1 : A/2^48 ≤ 1/2^40 := by rw [div_le_iff₀ (by positivity)]; norm_num; linarith
    have bl2 : |real l.lo| ≤ 1/2^24 := bl.trans (by gcongr; linarith)
    have H : |real x + real l.hi - size (real x)| ≤ 1/2^23 := by
      have a := abs_add_le (dv l - log (1 - q)) (-real l.lo)
      rw [abs_neg, show dv l - log (1 - q) + -real l.lo = real x + real l.hi - size (real x) by rw [V]; unfold dv; ring] at a
      norm_num [-abs_nonneg] at *; linarith
    have H' := abs_le.mp H
    have Hp : 0 < real x + real l.hi := by norm_num at H' V18 ⊢; linarith [H'.1]
    have V19 : size (real x) ≤ 18 := by rw [V]; linarith [Ly.2]
    obtain ⟨o, e⟩ := df_add_cancel (r := ⟨x, 0#32⟩) (s := l) (L := 0.6935/2^24) fx zero_word.1 f1 f2
      (by dsimp only; rw [z, abs_zero, _root_.zero_add]; exact bl.trans (by gcongr))
      (by dsimp only; rw [abs_of_pos Hp]; norm_num at H' V18 ⊢; linarith [H'.1])
      (by
        dsimp only
        have a := abs_add_le (dv l - log (1 - q)) (log (1 - q) - real l.lo)
        rw [show dv l - log (1 - q) + (log (1 - q) - real l.lo) = real l.hi by unfold dv; ring] at a
        have c : |log (1 - q) - real l.lo| ≤ 1 := by
          have := abs_le.mp bl2
          rw [abs_le]; constructor <;> norm_num at this ⊢ <;> linarith [this.1, this.2, Ly.1, Ly.2]
        rw [abs_of_pos x0]
        norm_num [-abs_nonneg] at *; linarith)
    refine ⟨o.hi, o.lo, ?_⟩
    dsimp only at e
    rw [dw, abs_of_pos Hp] at e
    have a := abs_sub_le (dv (asif_df_add ⟨x, 0#32⟩ l)) (real x + dv l) (size (real x))
    rw [show real x + dv l - size (real x) = dv l - log (1 - q) by rw [V]; ring] at a
    refine a.trans ((add_le_add e near).trans ?_)
    rw [show (1:ℝ)/2^24*(1+1/2^10)*(22/10/2^24*(real x + real l.hi) + 0.6935/2^24) + A/2^48 =
      ((1+1/2^10)*(2.2*(real x + real l.hi) + 0.6935) + A)/2^48 by norm_num; ring]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    norm_num at H' num V18 ⊢; linarith [H'.2]
  unfold high logPart
  generalize opposed (asif_exp_df_scaled ⟨fneg x, 0#32⟩).1 (asif_exp_df_scaled ⟨fneg x, 0#32⟩).2 = t at *
  obtain ⟨r1, r2⟩ := R.hi (δ1.trans (by norm_num))
  rw [abs_neg, abs_of_pos q0] at r1 r2
  rw [mag_test R.ok.hi]
  by_cases c : |real t.hi| < 1/2^6
  · rw [decide_eq_true c, cond_t]
    obtain ⟨f1, f2, -, b2, near⟩ := slope_value R (by linarith) (δ1.trans (by norm_num)) c.le
    rw [abs_neg, abs_of_pos q0, ← sub_eq_add_neg] at near
    have q6 : q ≤ 0.0157 := by norm_num [-abs_nonneg] at r1 c ⊢; linarith
    have m : δ*q ≤ 56*0.0157 := by gcongr
    obtain ⟨g1, g2, g3⟩ := finish (lo := 1/2^5) (A := 0.51 + 1.04*δ*q) f1 f2 (b2.trans (by norm_num)) (by norm_num) near
      (by norm_num at m ⊢; linarith) (by norm_num at m B0 ⊢; linarith [inv_nonneg.mpr e10.le])
    exact ⟨g1, g2, V18, g3⟩
  · rw [decide_eq_false c, cond_f]
    have c := not_lt.mp c
    obtain ⟨g1, rr⟩ := one_word
    obtain ⟨τ, hτ⟩ : ∃ τ, τ = (δ*q + 1.01)/(1 - q) := ⟨_, rfl⟩
    have yp : 0 < 1 - q := by linarith
    have aS : |-q + 1| = 1 - q := by rw [neg_add_eq_sub]; exact abs_of_pos yp
    have R1 := R.addf g1 (by exact δ1.trans (by norm_num)) (τ := τ) (by rw [rr, aS, abs_neg, abs_of_pos q0]; linarith)
      (by rw [rr, abs_neg, abs_of_pos q0, abs_one]; norm_num; linarith)
      (by rw [rr, aS, abs_neg, abs_of_pos q0, hτ]; refine le_of_eq ?_; field_simp; ring)
    rw [rr, neg_add_eq_sub] at R1
    have m : δ*q ≤ 56*(1/2) := by gcongr; linarith [show (0:ℝ) < 1/2^20 by positivity]
    have τ0 : 0 ≤ τ := by rw [hτ]; positivity
    have τ1 : τ ≤ 60 := by rw [hτ, div_le_iff₀ yp]; norm_num at m ⊢; linarith
    obtain ⟨s1, s2⟩ := R1.hi (τ1.trans (by norm_num))
    rw [abs_of_pos yp] at s1 s2
    have err := R1.err
    rw [abs_of_pos yp] at err
    have small := R1.ok.small
    obtain ⟨yy, lg⟩ := log_rel yp (by positivity : 0 ≤ τ/2^48) (by rw [div_le_iff₀ (by positivity)]; norm_num; linarith) err
    generalize asif_df_add_f t 0x3f800000#32 = y at *
    have q64 : 1/2^6 ≤ (1 + 1/2^22)*q := c.trans r2
    have hp : 0 < real y.hi := by
      by_contra n
      have n := not_lt.mp n
      rw [abs_of_nonpos n] at small
      have u := (abs_le.mp small).2
      have v : dv y = real y.hi + real y.lo := rfl
      rw [v] at yy
      norm_num at u; linarith
    rw [abs_of_pos hp] at s1 s2
    have half : 1/2 < real y.hi := by
      have yq : (1 - q)*(1 + E) = E := by linarith
      have : (1/2 + 1/2^20)*(1 + E) ≤ E := by norm_num at E1 ⊢; linarith
      have : 1/2 + 1/2^20 ≤ 1 - q := le_of_mul_le_mul_right (a := 1 + E) (by rw [yq]; exact this) (by linarith)
      norm_num at s1 this ⊢; linarith
    have T : (0:ℝ) < 2^149 := by positivity
    have normal : 2^23 ≤ y.hi.toNat := by
      by_contra n
      have s := (real_sign y.hi).1 hp
      have a : value F.n y.hi.toNat ≤ value F.n (2^23) := value_le.mpr (by omega)
      rw [show value F.n (2^23) = 2^23 by decide +kernel] at a
      have a : (value F.n y.hi.toNat : ℝ) ≤ 2^23 := by exact_mod_cast a
      rw [real_value s, lt_div_iff₀ T] at half
      norm_num at a half; linarith
    obtain ⟨e, m', P, f1, f2, ok, near⟩ := ln_real R1.ok hp (by norm_num at s2 q64 ⊢; linarith) (fun c => absurd c (by omega))
    have e1' : -1 ≤ e := by
      by_contra n
      have hm : (m':ℝ) < 2^23 := by exact_mod_cast P.bound
      have M2 : 1 + (m':ℝ)/2^23 < 2 := by have : (m':ℝ)/2^23 < 1 := by rw [div_lt_one (by positivity)]; exact hm
                                          linarith
      have pw : (2:ℝ)^e ≤ 2^(-2:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have pe : (0:ℝ) < 2^e := by positivity
      have : (1 + (m':ℝ)/2^23)*2^e < 2*2^e := by gcongr
      rw [P.head] at half
      norm_num at pw half; linarith
    have tot := total_le P.high
    have ee : (1:ℝ) - e ≤ 2 := by
      have : (-1:ℝ) ≤ e := by exact_mod_cast e1'
      linarith
    have near : |dv (asif_lgamma_log_df_pos y) - log (1 - q)| ≤ (15.76 + 5.3 + 1.0001*τ)/2^48 := by
      have a := abs_sub_le (dv (asif_lgamma_log_df_pos y)) (log (dv y)) (log (1 - q))
      have : (7.5*(1 - (e:ℝ)) + 0.76)/2^48 ≤ 15.76/2^48 := by gcongr; norm_num at ee ⊢; linarith
      refine a.trans ((add_le_add near lg).trans ?_)
      rw [show (15.76 + 5.3 + 1.0001*τ)/2^48 = 15.76/2^48 + 53/10/2^48 + 1.0001*(τ/2^48) by ring]
      linarith
    have n30 : (15.76 + 5.3 + 1.0001*τ)/2^48 ≤ 1/2^40 := by rw [div_le_iff₀ (by positivity)]; norm_num; linarith
    have near' := abs_le.mp (near.trans n30)
    have okl := ok (by
      have : dv (asif_lgamma_log_df_pos y) ≤ -(1/2^8) := by norm_num at near' q64 ⊢; linarith [near'.2, Ly.2]
      rw [abs_of_nonpos (this.trans (by norm_num))]; linarith)
    generalize asif_lgamma_log_df_pos y = l at *
    have ls := okl.small
    have lh : |real l.hi| ≤ 0.6934 := by
      have a := abs_add_le (dv l) (-real l.lo)
      rw [abs_neg, show dv l + -real l.lo = real l.hi by unfold dv; ring] at a
      have c : |dv l| ≤ 0.6933 := by rw [abs_le]; constructor <;> norm_num at near' ⊢ <;> linarith [near'.1, near'.2, Ly.1, Ly.2]
      norm_num [-abs_nonneg] at a c ls ⊢; linarith
    have tE : τ ≤ (17.002 + 2.15*b)/e1 + 1.01*(1 + 1/e1) := by
      have a : τ = δ*(1/E) + 1.01*(1 + 1/E) := by
        have : 1 - q = E*q := by linarith
        rw [hτ, this]; field_simp; linarith
      have b1 : 1/E ≤ 1/e1 := one_div_le_one_div_of_le e10 h2
      have b2 : δ*(1/E) ≤ (17.002 + 2.15*b)*(1/e1) := by
        have : δ ≤ 17.002 + 2.15*b := by rw [hδ]; linarith
        exact mul_le_mul this b1 (one_div_nonneg.mpr E0.le) (by linarith)
      rw [a, div_eq_mul_one_div (17.002 + 2.15*b)]
      linarith
    obtain ⟨g1, g2, g3⟩ := finish (lo := 0.6934) (A := 15.76 + 5.3 + 1.0001*τ) f1 f2 (ls.trans (by rw [one_div_mul_eq_div]; gcongr)) (by norm_num) near
      (by linarith) (by norm_num at tE ⊢; linarith)
    exact ⟨g1, g2, V18, g3⟩

/-! ### The direct sweeps -/

open AsIf.Invsoftplus (powers logLow Direct)

theorem powers_low {X : ℝ} (h : 0 ≤ X) {x : ℚ} (hx : (x:ℝ) = X) : ((powers x : ℚ) : ℝ) ≤ exp X - 1 := by
  have a := sum_le_exp_of_nonneg h 12
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at a
  unfold powers
  push_cast at a ⊢
  rw [hx]
  refine le_trans (le_of_eq ?_) (sub_le_sub_right a 1)
  ring

theorem powers_high {X : ℝ} (h : 0 ≤ X) (h1 : X ≤ 7/10) {x : ℚ} (hx : (x:ℝ) = X) : exp X - 1 ≤ ((powers x + 1/2^34 : ℚ) : ℝ) := by
  have a := (abs_le.mp (exp_bound (x := X) (by rw [abs_of_nonneg h]; linarith) (show 0 < 12 by norm_num))).2
  rw [abs_of_nonneg h] at a
  have p : X^12 ≤ (7/10)^12 := by gcongr
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at a
  unfold powers
  push_cast at a ⊢
  rw [hx]
  have e : X*(1 + X/2*(1 + X/3*(1 + X/4*(1 + X/5*(1 + X/6*(1 + X/7*(1 + X/8*(1 + X/9*(1 + X/10*(1 + X/11)))))))))) + 1/2^34 =
      (X + X^2/2 + X^3/6 + X^4/24 + X^5/120 + X^6/720 + X^7/5040 + X^8/40320 + X^9/362880 + X^10/3628800 + X^11/39916800) + 1/2^34 := by ring
  rw [e]
  norm_num at a p ⊢; linarith

theorem logLow_le {E : ℝ} (_h : 1 ≤ E) {e : ℚ} (e1 : 1 ≤ e) (he : (e:ℝ) ≤ E) : ((logLow e : ℚ) : ℝ) ≤ log E := by
  have e1 : (1:ℝ) ≤ e := by exact_mod_cast e1
  refine le_trans ?_ (log_le_log (by linarith) he)
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = ((e:ℝ) - 1)/(e + 1) := ⟨_, rfl⟩
  have w0 : 0 ≤ w := by rw [hw]; exact div_nonneg (by linarith) (by linarith)
  have w1 : w < 1 := by rw [hw, div_lt_one (by linarith)]; linarith
  have a := sum_range_le_log_div w0 w1 3
  have r : (1 + w)/(1 - w) = e := by
    have : (e:ℝ) + 1 ≠ 0 := by linarith
    rw [hw]; field_simp; ring
  rw [r] at a
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at a
  unfold logLow
  push_cast at a ⊢
  rw [← hw]
  norm_num at a ⊢; linarith

theorem lowF_eq {x : W} {f : ℕ → Bool} {up : Bool} (h : AsIf.Invsoftplus.magF up x f = true) :
    (cond up ((outcome x).toNat < 2^31) (2^31 ≤ (outcome x).toNat)) ∧ f ((outcome x).toNat % 2^31) = true := by
  unfold AsIf.Invsoftplus.magF at h
  have h := outcomeF_sound h
  rw [Bool.and_eq_true] at h
  refine ⟨?_, h.2⟩
  cases up
  · rw [cond_f] at h ⊢; exact Nat.le_of_ble_eq_true h.1
  · rw [cond_t] at h ⊢; exact Nat.le_of_ble_eq_true h.1

/-- The sign of the function. `0x3f317218` is the first number above `ln 2`. -/
theorem side_of {x : W} (x0 : 0 < real x) :
    (0x3f317218 ≤ x.toNat → 0 < size (real x)) ∧ (x.toNat < 0x3f317218 → size (real x) < 0) := by
  have T : (0:ℝ) < 2^149 := by positivity
  have s := (real_sign x).1 x0
  have rx := real_value s
  have l1 := log_two_gt_d9
  have l2 := log_two_lt_d9
  constructor
  · intro h
    have a : value F.n 0x3f317218 ≤ value F.n x.toNat := value_le.mpr h
    rw [show value F.n 0x3f317218 = 11629080*2^125 by decide +kernel] at a
    have a : ((11629080*2^125 : ℕ) : ℝ) ≤ value F.n x.toNat := by exact_mod_cast a
    have b : 11629080/2^24 ≤ real x := by
      rw [rx, le_div_iff₀ T]; exact le_trans (le_of_eq (by norm_num)) a
    have c := exp_lt_exp.mpr (show log 2 < real x by norm_num at b l2 ⊢; linarith)
    rw [exp_log (by norm_num)] at c
    exact log_pos (by linarith)
  · intro h
    have a : value F.n x.toNat ≤ value F.n 0x3f317217 := value_le.mpr (by omega)
    rw [show value F.n 0x3f317217 = 11629079*2^125 by decide +kernel] at a
    have a : (value F.n x.toNat : ℝ) ≤ ((11629079*2^125 : ℕ) : ℝ) := by exact_mod_cast a
    have b : real x ≤ 11629079/2^24 := by
      rw [rx, div_le_iff₀ T]; exact a.trans (le_of_eq (by norm_num))
    have c := exp_lt_exp.mpr (show real x < log 2 by norm_num at b l1 ⊢; linarith)
    rw [exp_log (by norm_num)] at c
    exact log_neg (grow_one x0) (by linarith)

/-- The sign and the magnitude together. -/
theorem sided_rounds {up : Bool} {X : ℝ} {y : W} (side : cond up (0 < size X) (size X < 0))
    (sgn : cond up (y.toNat < 2^31) (2^31 ≤ y.toNat)) (N : Nearest (sided up X) (y &&& 0x7fffffff#32)) : Rounds (size X) y := by
  cases up
  · exact .inr ⟨side, sgn, N⟩
  · refine .inl ⟨side, ?_⟩
    have e : y &&& 0x7fffffff#32 = y := by
      apply BitVec.eq_of_toNat_eq
      rw [AsIf.MathCore.mag_eq]; exact Nat.mod_eq_of_lt sgn
    rwa [e] at N

/-- One input, computed on its own. -/
theorem point_rounds {up : Bool} {c g : ℕ} {s : ℤ} {x : W} (x0 : 0 < real x) (side : cond up (0 < size (real x)) (size (real x) < 0))
    (hX : real x*2^g = s) (w : AsIf.Exp.wordOf g s = x) (ordinary : x ∉ hardWords)
    (ok : AsIf.Sigmoid1.pointOk (sizeOne up c) hardWords (AsIf.Invsoftplus.magF up) g s = true) :
    Rounds (size (real x)) (outcome x) := by
  rw [AsIf.Sigmoid1.pointOk, forceWord_eq, w, Bool.or_eq_true] at ok
  obtain ⟨sgn, ok⟩ := lowF_eq (ok.resolve_left (fun c => ordinary (List.contains_iff_mem.mp c)))
  refine sided_rounds side sgn (point_nearest (sizeOne_makes up c) (y := outcome x &&& 0x7fffffff#32) ?_ hX x0)
  rwa [AsIf.MathCore.mag_eq]

/-- What a fitting span says about the errors, for the input `x`. -/
theorem span_value {d : Direct} (fit : d.fits = true) {x : W} (fx : finite x) (x0 : 0 < real x) {s : ℤ}
    (hX : real x*2^d.r.g = s) (lo : d.r.lo ≤ s) (hi : s < d.r.hi) (h1 : 0x3e800000 ≤ x.toNat)
    (branch : cond d.up (0x3f317218 < x.toNat) (x.toNat ≤ 0x3f317218)) :
    d.r.sound = true ∧ finite (pair x).hi ∧ finite (pair x).lo ∧ 0 < sided d.up (real x) ∧
      |dv (pair x) - size (real x)| ≤ (d.r.rel:ℝ)/2^80*sided d.up (real x) := by
  obtain ⟨r, up, c⟩ := d
  dsimp only at *
  unfold Direct.fits at fit
  dsimp only at fit
  have G : (0:ℝ) < 2^r.g := by positivity
  obtain ⟨a, ha⟩ : ∃ a : ℚ, a = (r.lo:ℚ)/2^r.g := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℚ, b = (r.hi:ℚ)/2^r.g := ⟨_, rfl⟩
  rw [← ha, ← hb] at fit
  have ax : (a:ℝ) ≤ real x := by
    rw [ha]; push_cast; rw [div_le_iff₀ G, hX]; exact_mod_cast lo
  have bx : real x ≤ (b:ℝ) := by
    rw [hb]; push_cast; rw [le_div_iff₀ G, hX]; exact_mod_cast hi.le
  rw [Bool.and_eq_true, Bool.and_eq_true] at fit
  obtain ⟨⟨sound, l0⟩, fit⟩ := fit
  have l0 := of_decide_eq_true l0
  have a0 : (0:ℝ) ≤ a := by
    rw [ha]; push_cast
    have : (0:ℝ) ≤ r.lo := by exact_mod_cast l0.le
    positivity
  have low := (powers_low a0 rfl).trans (sub_le_sub_right (exp_le_exp.mpr ax) 1)
  obtain ⟨e, he⟩ : ∃ e : ℚ, e = powers a := ⟨_, rfl⟩
  rw [← he] at fit low
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℚ, ρ = (r.rel:ℚ)/2^32 := ⟨_, rfl⟩
  rw [← hρ] at fit
  have rr : (r.rel:ℝ)/2^80 = (ρ:ℝ)/2^48 := by
    rw [hρ]; push_cast; rw [div_div, ← pow_add]
  rw [rr]
  refine ⟨sound, ?_⟩
  cases up
  · -- Up to `ln 2`.
    rw [cond_f] at fit branch
    simp only [Bool.and_eq_true, decide_eq_true_eq] at fit
    obtain ⟨⟨⟨⟨a4, e4⟩, b7⟩, f1⟩, num⟩ := fit
    obtain ⟨f, hf⟩ : ∃ f : ℚ, f = powers b + 1/2^34 := ⟨_, rfl⟩
    rw [← hf] at f1 num
    have b7 : (b:ℝ) ≤ 7/10 := rat_le (b7) (by norm_num) (by norm_num)
    have e4 : (26/100:ℝ) ≤ e := rat_le (e4) (by norm_num) (by norm_num)
    have a4 : (1/4:ℝ) ≤ a := rat_le (a4) (by norm_num) (by norm_num)
    have f1 : (f:ℝ) ≤ 1 - 1/2^20 := rat_le (f1) (by norm_num) (by norm_num)
    have hi := (sub_le_sub_right (exp_le_exp.mpr bx) 1).trans (powers_high (x0.le.trans bx) b7 rfl)
    rw [← hf] at hi
    obtain ⟨E, hE⟩ : ∃ E, E = exp (real x) - 1 := ⟨_, rfl⟩
    have ex : exp (real x) = 1 + E := by linarith
    rw [← hE] at low hi
    have E0 : 0 < E := by linarith
    have e0 : (0:ℝ) < e := by linarith
    have K0 : exp (real x) ≤ (1 + e)/e*(exp (real x) - 1) := by
      rw [← hE, ex, div_mul_eq_mul_div, le_div_iff₀ e0]; linarith
    have K1 : (1 + (e:ℝ))/e ≤ 18 := by rw [div_le_iff₀ e0]; linarith
    have Kp : 0 ≤ (1 + (e:ℝ))/e := by positivity
    have R := exp_less fx (by omega) (by linarith) (bx.trans (by norm_num at b7 ⊢; linarith)) K0 K1
    have δm : (18.012 + 2.15*real x)*((1 + (e:ℝ))/e) + 1.01 ≤ (18.012 + 2.15*b)*((1 + (e:ℝ))/e) + 1.01 := by gcongr
    have δp : 0 ≤ (18.012 + 2.15*real x)*((1 + (e:ℝ))/e) + 1.01 := by positivity
    have δt : (18.012 + 2.15*(b:ℝ))*((1 + (e:ℝ))/e) + 1.01 ≤ 500 := by
      have : (18.012 + 2.15*(b:ℝ))*((1 + (e:ℝ))/e) ≤ 20*18 := by gcongr; norm_num at b7 ⊢; linarith
      linarith
    obtain ⟨r1, r2⟩ := R.hi (δm.trans (δt.trans (by norm_num)))
    rw [← hE, abs_of_pos E0] at r1 r2
    obtain ⟨g1, g2, e', m, P, near⟩ := low_from x0 R δp (δm.trans (δt.trans (by norm_num))) (by linarith [show (1:ℝ)/2^26 ≤ 1/4 by norm_num])
      (lt_of_le_of_lt ((le_abs_self _).trans r2) (by norm_num at f1 ⊢; linarith))
    have hp : 0 < real (lessOne x).hi := by rw [P.head]; positivity
    rw [abs_of_pos hp] at r1
    have hm : (m:ℝ) < 2^23 := by exact_mod_cast P.bound
    have M2 : 1 + (m:ℝ)/2^23 < 2 := by have : (m:ℝ)/2^23 < 1 := by rw [div_lt_one (by positivity)]; exact hm
                                       linarith
    have expo {n : ℤ} (h : 2*(2:ℝ)^n < real (lessOne x).hi) : n < e' := by
      by_contra c
      have pw : (2:ℝ)^e' ≤ 2^n := zpow_le_zpow_right₀ (by norm_num) (not_lt.mp c)
      have pe : (0:ℝ) < 2^e' := by positivity
      have : (1 + (m:ℝ)/2^23)*2^e' < 2*2^e' := by gcongr
      rw [P.head] at h; linarith
    have tot := total_le P.high
    have tb : 7.5*(1 - (e':ℝ)) + 0.76 ≤ ((cond (decide (5001/10000 ≤ e)) (1576/100) (2326/100) : ℚ) : ℝ) := by
      cases t : decide (5001/10000 ≤ e)
      · have := expo (n := -3) (by norm_num at r1 e4 ⊢; linarith)
        have : (-2:ℝ) ≤ e' := by exact_mod_cast (by omega : -2 ≤ e')
        rw [cond_f]; push_cast; norm_num; linarith
      · have t : (5001/10000:ℝ) ≤ e := rat_le (of_decide_eq_true t) (by norm_num) (by norm_num)
        have := expo (n := -2) (by norm_num at r1 t ⊢; linarith)
        have : (-1:ℝ) ≤ e' := by exact_mod_cast (by omega : -1 ≤ e')
        rw [cond_t]; push_cast; norm_num; linarith
    have num : (((cond (decide (5001/10000 ≤ e)) (1576/100) (2326/100) : ℚ) + 531/100 +
       10001/10000*((18012/1000 + 215/100*b)*((1 + e)/e) + 101/100) : ℚ) : ℝ) ≤ ((ρ*logLow (1/f) : ℚ) : ℝ) := Rat.cast_le.mpr num
    generalize (cond (decide (5001/10000 ≤ e)) (1576/100) (2326/100) : ℚ) = t0 at *
    push_cast at num
    -- The value.
    have f0 : (0:ℝ) < f := E0.trans_le hi
    have sz : -size (real x) = log (1/E) := by unfold size; rw [← hE, one_div, log_inv]
    have L := logLow_le (E := 1/E) (e := 1/f) (by rw [le_div_iff₀ E0]; linarith [show (0:ℝ) < 1/2^20 by positivity])
      (by
        have f0 : 0 < f := by exact_mod_cast f0
        have : f ≤ 1 := by
          have : (f:ℝ) ≤ 1 := by linarith [show (0:ℝ) < 1/2^20 by positivity]
          exact_mod_cast this
        rw [le_div_iff₀ f0]; linarith)
      (by push_cast; exact one_div_le_one_div_of_le E0 hi)
    have pos : 0 < sided false (real x) := by
      change 0 < -size (real x)
      rw [sz]; refine log_pos ?_
      rw [lt_div_iff₀ E0]; linarith [show (0:ℝ) < 1/2^20 by positivity]
    have shape : pair x = AsIf.Invsoftplus.low x := by
      unfold pair
      rw [show BitVec.ult x 0x32800000#32 = false by rw [BitVec.ult, decide_eq_false_iff_not]; exact not_lt.mpr (le_trans (by decide) h1),
        cond_f, show BitVec.ule x 0x3f317218#32 = true by rw [BitVec.ule, decide_eq_true_eq]; exact branch, cond_t]
    rw [shape]
    refine ⟨g1, g2, pos, near.trans ((add_le_add tot le_rfl).trans ?_)⟩
    change _ ≤ (ρ:ℝ)/2^48*(-size (real x))
    rw [sz, ← add_div, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have ρ0 : (0:ℝ) ≤ ρ := by rw [hρ]; push_cast; positivity
    have := mul_le_mul_of_nonneg_left L ρ0
    norm_num at num δm tb this ⊢; linarith
  · -- Above `ln 2`.
    rw [cond_t] at fit branch
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at fit
    obtain ⟨⟨b18, e1⟩, num⟩ := fit
    have b18 : (b:ℝ) ≤ 18 := by exact_mod_cast b18
    have e1' : (1 + 1/2^17:ℝ) ≤ e := rat_le (e1) (by norm_num) (by norm_num)
    obtain ⟨g1, g2, V0, near⟩ := high_value fx x0 bx b18 e1' low
    have e0 : (0:ℝ) < e := by linarith [show (0:ℝ) < 1/2^17 by positivity]
    have shape : pair x = AsIf.Invsoftplus.high x := by
      unfold pair
      rw [show BitVec.ult x 0x32800000#32 = false by rw [BitVec.ult, decide_eq_false_iff_not]; exact not_lt.mpr (le_trans (by decide) h1),
        cond_f, show BitVec.ule x 0x3f317218#32 = false by rw [BitVec.ule, decide_eq_false_iff_not]; exact not_le.mpr branch, cond_f]
    rw [shape]
    refine ⟨g1, g2, lt_of_lt_of_le (by positivity) V0, near.trans ?_⟩
    change _ ≤ (ρ:ℝ)/2^48*size (real x)
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have key {v : ℝ} (v0 : 0 ≤ v) (h : v ≤ size (real x))
        (n : 21.8 + 1.0001*((17.002 + 2.15*(b:ℝ))/e + 1.01*(1 + 1/e)) ≤ (ρ - 2.21)*v) :
        21.8 + 1.0001*((17.002 + 2.15*(b:ℝ))/e + 1.01*(1 + 1/e)) + 2.21*size (real x) ≤ ρ*size (real x) := by
      have p : 0 < 21.8 + 1.0001*((17.002 + 2.15*(b:ℝ))/e + 1.01*(1 + 1/e)) := by
        have : 0 ≤ (b:ℝ) := x0.le.trans bx
        positivity
      have : 0 ≤ (ρ:ℝ) - 2.21 := by
        by_contra c
        have := mul_nonpos_of_nonpos_of_nonneg (not_le.mp c).le v0
        linarith
      have := mul_le_mul_of_nonneg_left h this
      linarith
    rcases num with n | ⟨n0, n⟩
    · have n := (Rat.cast_le (K := ℝ)).mpr n
      have L := logLow_le (E := exp (real x) - 1) (e := e) (by linarith [show (0:ℝ) < 1/2^17 by positivity])
        (by
          have : (1:ℝ) ≤ e := by linarith [show (0:ℝ) < 1/2^17 by positivity]
          exact_mod_cast this) low
      refine key (v := ((logLow e : ℚ) : ℝ)) ?_ L (by push_cast at n ⊢; norm_num at n ⊢; linarith)
      have e2 : (1:ℚ) ≤ e := le_trans (by norm_num) e1
      have : 0 ≤ logLow e := by
        unfold logLow
        have : 0 ≤ (e-1)/(e+1) := div_nonneg (by linarith) (by linarith)
        positivity
      exact_mod_cast this
    · have n := (Rat.cast_le (K := ℝ)).mpr n
      have n0 := (Rat.cast_le (K := ℝ)).mpr n0
      push_cast at n0 n
      refine key (v := a - 1/e) (by linarith) ?_ (by norm_num at n ⊢; linarith)
      have E0 : 0 < exp (real x) - 1 := e0.trans_le low
      have q : 1 - exp (-real x) = (1 + 1/(exp (real x) - 1))⁻¹ := by
        rw [exp_neg]
        have := exp_pos (real x)
        have := E0.ne'
        field_simp; ring
      have l := log_le_sub_one_of_pos (show 0 < 1 + 1/(exp (real x) - 1) by positivity)
      have b1 : 1/(exp (real x) - 1) ≤ 1/e := one_div_le_one_div_of_le e0 low
      rw [size_flip x0, q, log_inv]
      linarith

/-- **`1/4 ≤ x < 18`**, outside the table. -/
theorem direct_rounds {x : W} (fx : finite x) (x0 : 0 < real x) (h1 : 0x3e800000 ≤ x.toNat) (h2 : x.toNat < 0x41900000)
    (ordinary : x ∉ hardWords) : Rounds (size (real x)) (outcome x) := by
  have sd := side_of x0
  obtain ⟨c1, c2, c3, c4⟩ := AsIf.Invsoftplus.close_ends
  have m : x.toNat % 2^31 = x.toNat := by omega
  obtain ⟨g, s, hg, hs, sg, s1, s2, e, w⟩ := AsIf.Exp.word_at (x := x) (by omega) (by omega)
  have hX := word_real (by omega) e
  rw [m] at hg hs
  have sp : s = ((2^23 + x.toNat % 2^23 : ℕ) : ℤ) := by omega
  -- The sweeps.
  have go {d : Direct} (mem : d ∈ AsIf.Invsoftplus.directs) (rg : d.r.g = g) (rlo : d.r.lo ≤ s) (rhi : s < d.r.hi)
      (side : cond d.up (0 < size (real x)) (size (real x) < 0)) (branch : cond d.up (0x3f317218 < x.toNat) (x.toNat ≤ 0x3f317218)) :
      Rounds (size (real x)) (outcome x) := by
    obtain ⟨swept, points⟩ := AsIf.Invsoftplus.all_directs d mem
    subst rg
    obtain ⟨sound, f1, f2, V0, near⟩ := span_value (List.all_eq_true.mp AsIf.Invsoftplus.directs_fit d mem) fx x0 hX rlo rhi h1 branch
    by_cases sk : (s - d.r.lo).toNat ∈ d.r.skip
    · exact point_rounds x0 side hX w ordinary (of_pointRange points sk rlo rhi)
    obtain ⟨-, far⟩ := span_far (size_makes d.up d.r.n 6 8 d.c) sound swept rlo rhi sk hX x0
    have rel : (d.r.rel:ℝ)/2^80 ≤ 1/2 := by
      simp only [Span.sound, Bool.and_eq_true, decide_eq_true_eq] at sound
      have : (d.r.rel:ℝ) ≤ 2^53 := by exact_mod_cast sound.1.1.2
      rw [div_le_iff₀ (by positivity)]; exact this.trans (by norm_num)
    have small : (d.r.rel:ℝ)/2^80*sided d.up (real x) ≤ 1/2*sided d.up (real x) := by gcongr
    have near' := abs_le.mp near
    cases up : d.up
    · rw [up] at near small V0 far near' side
      change _ ∧ _ at near'
      have neg : dv (pair x) < 0 := by
        change _ ≤ 1/2*(-size (real x)) at small
        change 0 < -size (real x) at V0
        change _ ∧ _ ≤ _ at near'
        linarith [near'.2]
      obtain ⟨sgn, N⟩ := negative_sum f1 f2 neg
      refine sided_rounds (up := false) side sgn (nearest_of_far N ?_ far)
      change |-dv (pair x) - -size (real x)| ≤ _
      rwa [show -dv (pair x) - -size (real x) = -(dv (pair x) - size (real x)) by ring, abs_neg]
    · rw [up] at near small V0 far near' side
      have pos : 0 < dv (pair x) := by
        change _ ≤ 1/2*size (real x) at small
        change 0 < size (real x) at V0
        linarith [near'.1]
      have N := (nearest_sum f1 f2 pos.ne').resolve_right (fun n => absurd n.1 (not_lt.mpr pos.le))
      exact .inl ⟨side, nearest_of_far N.2 near far⟩
  -- The ranges.
  by_cases l : x.toNat < 0x3f000000 + (closeLow - 2^23)
  · obtain ⟨r, mem, rg, rlo, rhi⟩ := coverOk_sound (s := s) AsIf.Invsoftplus.direct_cover.1 h1 l hg (by rw [cond_f]; exact sp)
    obtain ⟨d, md, rfl⟩ := List.mem_map.mp mem
    obtain ⟨md, hu⟩ := List.mem_filter.mp md
    have hu : d.up = false := by cases t : d.up <;> simp_all
    exact go md rg rlo rhi (by rw [hu]; exact sd.2 (by omega)) (by rw [hu, cond_f]; omega)
  by_cases u : 0x3f000000 + (closeHigh - 2^23) ≤ x.toNat
  · obtain ⟨r, mem, rg, rlo, rhi⟩ := coverOk_sound (s := s) AsIf.Invsoftplus.direct_cover.2 u h2 hg (by rw [cond_f]; exact sp)
    obtain ⟨d, md, rfl⟩ := List.mem_map.mp mem
    obtain ⟨md, hu⟩ := List.mem_filter.mp md
    have hu : d.up = true := hu
    by_cases one : x.toNat = 0x3f317218
    · exact absurd one (by have := AsIf.Invsoftplus.close_above_one; omega)
    exact go md rg rlo rhi (by rw [hu]; exact sd.1 (by omega)) (by rw [hu, cond_t]; omega)
  -- Next to `ln 2`.
  have g24 : g = 24 := by omega
  subst g24
  obtain ⟨p1, p2⟩ := AsIf.Invsoftplus.all_close
  by_cases b : x.toNat < 0x3f317218
  · exact point_rounds (up := false) x0 (sd.2 b) hX w ordinary
      (of_pointRange p1 (List.mem_range.mpr (by omega)) (by omega) (by omega))
  · exact point_rounds (up := true) x0 (sd.1 (by omega)) hX w ordinary
      (of_pointRange p2 (List.mem_range.mpr (by omega)) (by omega) (by omega))

/-- `18 ≤ x`: the logarithm of `1 - e^-x` is far below half a unit of the last place. -/
theorem high_rounds {x : W} (h1 : x.toNat % 2^31 < 0x7f800000) (h : 18 ≤ real x) : Rounds (size (real x)) x := by
  have l := ln2_bounds
  have pos : 0 < real x := by linarith
  have E := exp_pos (-real x)
  have e : exp (-real x) ≤ 1/2^25 := by
    have : (1:ℝ)/2^25 = exp (-(log 2*(25:ℕ))) := by
      rw [exp_neg, exp_mul, exp_log (by norm_num), rpow_natCast, one_div]
    rw [this]; apply exp_le_exp.mpr; push_cast; norm_num at l ⊢; linarith [l.2]
  have s := size_flip pos
  have y0 : 0 < 1 - exp (-real x) := by norm_num at e; linarith
  have L0 : log (1 - exp (-real x)) ≤ 0 := by have := log_le_sub_one_of_pos y0; linarith
  have L1 : -(1/2^24) ≤ log (1 - exp (-real x)) := by
    have a := one_sub_inv_le_log_of_pos y0
    have : (1 - exp (-real x))⁻¹ ≤ 1 + 1/2^24 := by
      rw [inv_le_iff_one_le_mul₀ y0]; norm_num at e ⊢; linarith
    linarith
  refine rounds_self (y := size (real x)) (x := x) (by
    by_contra n
    have z : val x = 0 := by
      have := (val_code x).1
      rw [show x.toNat % 2^31 = 0 by omega, show value F.n 0 = 0 by decide +kernel] at this
      omega
    unfold real at pos; rw [z] at pos; simp at pos) h1 (by
    rw [s, abs_of_pos pos, add_sub_cancel_left, abs_of_nonpos L0]
    norm_num at h L1 ⊢; linarith)

/-- The inputs of the table. -/
theorem hard_rounds {x : W} (h : x ∈ hardWords) (x0 : 0 < real x) : Rounds (size (real x)) (as_if_invsoftplusf_cr x) := by
  have ok := List.all_eq_true.mp AsIf.Invsoftplus.entries_ok x h
  have hy : (as_if_invsoftplusf_cr x &&& 0x7fffffff#32).toNat = (as_if_invsoftplusf_cr x).toNat % 2^31 := AsIf.MathCore.mag_eq _
  rw [← hy] at ok
  generalize as_if_invsoftplusf_cr x = y at *
  simp only [Bool.and_eq_true, Nat.blt_eq] at ok
  obtain ⟨⟨top, -⟩, ok⟩ := ok
  have sd := side_of x0
  cases c : Nat.blt x.toNat 0x3e800000
  · rw [c, cond_f, Bool.and_eq_true] at ok
    obtain ⟨sgn, ok⟩ := ok
    unfold AsIf.Sigmoid1.hardOk at ok
    extract_lets g m s at ok
    simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at ok
    refine sided_rounds (up := Nat.ble 0x3f317218 x.toNat) ?_ ?_
      (point_nearest (sizeOne_makes _ _) ok.2 (word_real ok.1.2 ok.1.1) x0)
    · cases d : Nat.ble 0x3f317218 x.toNat
      · refine sd.2 (Nat.lt_of_not_le fun n => ?_)
        rw [Nat.ble_eq_true_of_le n] at d; exact absurd d (by decide)
      · exact sd.1 (Nat.le_of_ble_eq_true d)
    · cases d : Nat.ble 0x3f317218 x.toNat
      · rw [d, cond_f, Nat.blt_eq] at sgn; exact sgn.le
      · rw [d, cond_t, Nat.blt_eq] at sgn; exact sgn
  · rw [c, cond_t, Bool.and_eq_true, Nat.blt_eq] at ok
    have c := Nat.le_of_ble_eq_true c
    obtain ⟨sgn, ok⟩ := ok
    refine .inr ⟨sd.2 (lt_of_lt_of_le c (by decide)), sgn.le, ?_⟩
    unfold backIs at ok
    rw [Bool.and_eq_true] at ok
    have a1 := (edge_real ok.1).2 rfl
    have a2 := (edge_real ok.2).1 rfl
    have vx : (((val x).toNat : ℕ) : ℝ)/2^149 = real x := by
      have : 0 ≤ val x := (val_code x).2.1 top
      unfold real
      congr 1
      have e : (((val x).toNat : ℕ) : ℤ) = val x := Int.toNat_of_nonneg this
      exact_mod_cast congrArg (Int.cast (R := ℝ)) e
    rw [vx] at a1 a2
    have code : 0 < (y &&& 0x7fffffff#32).toNat ∧ (y &&& 0x7fffffff#32).toNat ≤ 0x7f800000 := by
      have b := ok.1
      unfold edgeAt at b
      simp only [forceNat_eq, forceInt_eq, Bool.and_eq_true, Nat.ble_eq] at b
      have := b.1.1.2
      have := b.1.2
      omega
    have S := soft_pos (-cut (y &&& 0x7fffffff#32).toNat)
    have S' := soft_pos (-cut ((y &&& 0x7fffffff#32).toNat - 1))
    refine between x0 code.1 code.2 rfl ?_ ?_
    · push_cast at a2; norm_num at a2 ⊢; linarith
    · push_cast at a1; norm_num at a1 ⊢; linarith

theorem limit_word : finite 0x41900000#32 ∧ real 0x41900000#32 = 18 :=
  ⟨by unfold finite; decide, (real_const (q := 18) (by decide +kernel)).trans (by norm_num)⟩

end AsIfReal.Invsoftplus

namespace AsIfReal
open AsIf AsIf.Invsoftplus AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real AsIfReal.Expm1

set_option maxRecDepth 10000

/-- **`as_if_invsoftplusf_cr` is correctly rounded.** For every finite positive input, subnormals included, the result is the
binary32 number nearest to `log(e^x - 1)`, ties to even, with the sign of the exact value. -/
theorem invsoftplusf_correct {x : BitVec 32} (fx : finite x) (pos : 0 < real x) :
    Rounds (log (exp (real x) - 1)) (as_if_invsoftplusf_cr x) := by
  change Rounds (AsIfReal.Invsoftplus.size (real x)) _
  have s := (AsIfReal.Softsign.real_sign x).1 pos
  have f := AsIf.Exp.fields fx
  obtain ⟨fc, rc⟩ := AsIfReal.Invsoftplus.limit_word
  have x0 : 0 < x.toNat := by
    by_contra n
    have z := AsIfReal.Invsoftplus.real_value s
    rw [show x.toNat = 0 by omega, show value F.n 0 = 0 by decide +kernel] at z
    simp at z; linarith
  by_cases hard : x ∈ hardWords
  · exact AsIfReal.Invsoftplus.hard_rounds hard pos
  rw [unfolded]
  by_cases hi : 18 ≤ real x
  · rw [of_high x0 (by omega) (.inr (by rw [Sigmoid1.fle_real fc fx, rc]; exact decide_eq_true hi))]
    exact AsIfReal.Invsoftplus.high_rounds (by omega) hi
  rw [of_ordinary x0 (by omega) (by rw [Sigmoid1.fle_real fc fx, rc]; exact decide_eq_false hi) hard]
  by_cases low : x.toNat < 0x3e800000
  · obtain ⟨sgn, N⟩ := AsIfReal.Invsoftplus.small_rounds fx pos low hard
    exact .inr ⟨(AsIfReal.Invsoftplus.side_of pos).2 (lt_of_lt_of_le low (by decide)), sgn, N⟩
  refine AsIfReal.Invsoftplus.direct_rounds fx pos (by omega) ?_ hard
  by_contra n
  have a : value F.n 0x41900000 ≤ value F.n x.toNat := value_le.mpr (by omega)
  rw [show value F.n 0x41900000 = 18*2^149 by decide +kernel] at a
  have a : ((18*2^149 : ℕ) : ℝ) ≤ value F.n x.toNat := by exact_mod_cast a
  refine hi ?_
  rw [AsIfReal.Invsoftplus.real_value s, le_div_iff₀ (by positivity)]
  exact le_trans (le_of_eq (by push_cast; ring)) a

/-- The other inputs: zeros of both signs give `-inf`, negative numbers and `-inf` the NaN `0x7fc00000`, `+inf` gives itself, and
a NaN gives a NaN. -/
theorem invsoftplusf_special : as_if_invsoftplusf_cr 0#32 = 0xff800000#32 ∧ as_if_invsoftplusf_cr 0x80000000#32 = 0xff800000#32 ∧
    as_if_invsoftplusf_cr 0x7f800000#32 = 0x7f800000#32 ∧
    (∀ x : BitVec 32, 0x80000000 < x.toNat → x.toNat ≤ 0xff800000 → as_if_invsoftplusf_cr x = 0x7fc00000#32) ∧
    ∀ x : BitVec 32, 0x7f800000 < x.toNat % 2^31 → 0x7f800000 < (as_if_invsoftplusf_cr x).toNat % 2^31 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, fun x h1 h2 => ?_, fun x h => ?_⟩
  · rw [unfolded]
    exact of_negative (by omega) (by omega) (by omega) _
  · rw [unfolded, of_nan h]
    exact Hypot1.nan_add h

end AsIfReal
