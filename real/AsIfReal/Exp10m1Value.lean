import AsIfReal.Exp10m1Real
import AsIfReal.Sinh
import AsIf.MathCore.Exp10m1Far
import AsIf.MathCore.Exp10m1Tiny
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
The values that `as_if_exp10m1f_cr` rounds, against `10^x - 1 = e^(x*ln 10) - 1`: for `|x| < 2^-53` the
product `x*ln 10`, below `1/8` the series of `e^t - 1` at `t ≈ x*ln 10`, and above the core of `exp10f`,
scaled, minus 1.
-/

namespace AsIfReal.Exp10m1
open AsIf AsIf.Hyp AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real AsIfReal.Expm1
open AsIf.Real32 (rv)
open AsIfReal.Exp2m1 (exp_sub_exp)

set_option maxRecDepth 10000
set_option linter.constructorNameAsVariable false

/-- `|x| < 2^-53`: the result is `x*ln 10`, rounded once. -/
theorem tiny_val {x : W} (pos : 0 < x.toNat % 2^31) (lt : x.toNat % 2^31 < 0x25000000) :
    ∃ V : ℝ, Rounds V (Power.tiny AsIf.Exp10m1.ln10 x) ∧
      |V - (exp (real x*log 10) - 1)| ≤ 334/100*|real x|/2^48 := by
  obtain ⟨M, K, t, k, m1, m2, K1, K2, hk, hv, ht, pair, near⟩ := AsIf.Exp10m1.tiny_parts pos lt
  have l := ln10_bounds
  have L0 : (0:ℝ) < log 10 := by linarith [l.1]
  have pt := pair_tight
  have T : (0:ℝ) < 2^149 := by positivity
  have code : |real x| = (value F.n (x.toNat % 2^31) : ℝ)/2^149 := by
    unfold real
    rw [abs_div, abs_of_pos T, ← (val_code x).1, Nat.cast_natAbs, Int.cast_abs]
  have hv' : (value F.n (x.toNat % 2^31) : ℝ)*2^K = M*2^126 := by exact_mod_cast hv
  have xK : |real x| *2^K = M/2^23 := by
    rw [code, div_mul_eq_mul_div, hv', show (2:ℝ)^149 = 2^126*2^23 by norm_num,
      div_eq_div_iff (by positivity) (by positivity)]
    ring
  have M1 : (1:ℝ) ≤ M/2^23 := by
    rw [le_div_iff₀ (by positivity), one_mul]; exact_mod_cast m1
  have M2 : (M:ℝ)/2^23 ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : (M:ℝ) ≤ 2^24 := by exact_mod_cast m2.le
    linarith
  have x0 : 0 < |real x| := by
    rcases (abs_nonneg (real x)).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at xK; linarith
  have xn : |real x| ≠ 0 := x0.ne'
  have x53 : |real x| < 1/2^53 := by
    have v : value F.n (x.toNat % 2^31) < value F.n 0x25000000 := value_strict lt
    rw [show value F.n 0x25000000 = 2^96 by decide +kernel] at v
    have v : (value F.n (x.toNat % 2^31) : ℝ) < 2^96 := by exact_mod_cast v
    rw [code, div_lt_iff₀ T]
    calc _ < (2:ℝ)^96 := v
      _ = _ := by norm_num
  -- The pair against `M/2^23*ln 10`.
  have n1 := cast_within near
  push_cast at n1
  rw [real_rv, real_rv] at n1
  generalize hu : (M:ℝ)/2^23 = u at *
  have w1 : |realPair t - u*log 10| ≤ 317/100*u/2^48 := by
    unfold realPair
    have e : real t.hi + real t.lo - u*log 10 = (real t.hi + real t.lo - u*(4828871/2^21 - 9000285/2^48)) +
        u*((4828871/2^21 - 9000285/2^48) - log 10) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by linarith : (0:ℝ) < u)]
    have : u*|(4828871/2^21 - 9000285/2^48 : ℝ) - log 10| ≤ u*(32/100/2^48) :=
      mul_le_mul_of_nonneg_left pt (by linarith)
    linarith
  have wa := abs_le.mp w1
  have ul : 23025/10000 ≤ u*log 10 := by nlinarith [l.1]
  have ul2 : u*log 10 ≤ 2*(23026/10000) := by nlinarith [l.2]
  have R := scale_rounds pair
    (by rw [abs_of_pos (by linarith)]; linarith)
    (by rw [abs_le]; constructor <;> linarith)
    (by rw [hk]; omega)
  have zk : (2:ℝ)^k.toInt*2^K = 1 := by
    rw [hk, zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
  have Z0 : (0:ℝ) < 2^k.toInt := by positivity
  have xu : |real x| = u*2^k.toInt := by
    calc |real x| = |real x| *2^K*2^k.toInt := by rw [mul_assoc, mul_comm ((2:ℝ)^K), zk, mul_one]
      _ = _ := by rw [xK]
  generalize hV : realPair t*(2:ℝ)^k.toInt = V0 at R
  have V0p : 0 < V0 := by rw [← hV]; exact mul_pos (by linarith) Z0
  have N0 : Nearest V0 (asif_mc_scale_df_pow2 t k) := by
    rcases R with R | R
    · exact R.2
    · exact absurd R.1 (not_lt.mpr V0p.le)
  have fV : |real x| *(V0/|real x|) = V0 := by rw [mul_div_assoc', mul_div_cancel_left₀ _ xn]
  have S := AsIfReal.Hyp.signed_rounds (x := x) (f := fun X => X*(V0/|real x|))
    (fun X => by show -X*(V0/|real x|) = -(X*(V0/|real x|)); ring)
    (show 0 < |real x| *(V0/|real x|) by rw [fV]; exact V0p)
    (show Nearest (|real x| *(V0/|real x|)) _ by rw [fV]; exact N0)
  refine ⟨real x*(V0/|real x|), by rw [ht]; exact S, ?_⟩
  have e1 : |real x*(V0/|real x|) - real x*log 10| = |V0 - |real x| *log 10| := by
    have : real x*(V0/|real x|) - real x*log 10 = (real x/|real x|)*(V0 - |real x| *log 10) := by
      field_simp
    rw [this, abs_mul, abs_div, abs_abs, div_self xn, one_mul]
  have e2 : |V0 - |real x| *log 10| ≤ 317/100*|real x|/2^48 := by
    rw [← hV, xu, show realPair t*(2:ℝ)^k.toInt - u*2^k.toInt*log 10 = (realPair t - u*log 10)*2^k.toInt by ring,
      abs_mul, abs_of_pos Z0]
    calc _ ≤ 317/100*u/2^48*2^k.toInt := mul_le_mul_of_nonneg_right w1 Z0.le
      _ = _ := by ring
  -- `e^X - 1` against `X`.
  have X1 : |real x*log 10| ≤ 23026/10000/2^53 := by
    rw [abs_mul, abs_of_pos L0]
    calc _ ≤ 1/2^53*(23026/10000) := mul_le_mul x53.le (by linarith [l.2]) L0.le (by norm_num)
      _ = _ := by ring
  have q := abs_exp_sub_one_sub_id_le (X1.trans (by norm_num))
  have X2 : (real x*log 10)^2 ≤ 17/100*|real x|/2^48 := by
    rw [← sq_abs, sq]
    have a : |real x*log 10| ≤ |real x| *(23026/10000) := by
      rw [abs_mul, abs_of_pos L0]; exact mul_le_mul_of_nonneg_left (by linarith [l.2]) (abs_nonneg _)
    calc |real x*log 10| *|real x*log 10| ≤ (|real x| *(23026/10000))*(23026/10000/2^53) :=
          mul_le_mul a X1 (abs_nonneg _) (by positivity)
      _ ≤ _ := by
        rw [show |real x| *(23026/10000)*(23026/10000/2^53) = |real x| *((23026/10000)^2/2^53) by ring,
          show 17/100*|real x|/2^48 = |real x| *(17/100/2^48) by ring]
        exact mul_le_mul_of_nonneg_left (by norm_num) (abs_nonneg _)
  have split : real x*(V0/|real x|) - (exp (real x*log 10) - 1) =
      (real x*(V0/|real x|) - real x*log 10) + -(exp (real x*log 10) - 1 - real x*log 10) := by ring
  rw [split]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, e1]
  linarith

/-- `2^-53 ≤ |x| < 1/8`: the series of `e^t - 1` at the pair `t`. The quadratic coefficient `c` is 121 up
to `|x| = 1/16`, else 287. -/
theorem near_val {x : W} (fx : finite x) (lo : 2^96 ≤ (val x).natAbs) (hi : (val x).natAbs ≤ 2^146)
    (dx : (2^21 : ℤ) ∣ val x) {c : ℝ} (hc : (|real x| ≤ 1/16 ∧ c = 121) ∨ c = 287) :
    ∃ V : ℝ, Rounds V (Power.near AsIf.Exp10m1.ln10 x) ∧
      |V - (exp (real x*log 10) - 1)| ≤ (113/10*|real x| + c*|real x|^2)/2^48 + 27/100000*|real x|^11 := by
  have T : (0:ℚ) < 2^149 := by positivity
  have absA : |rv x| = ((val x).natAbs : ℚ)/2^149 := by
    unfold rv; rw [abs_div, abs_of_pos T, Nat.cast_natAbs, Int.cast_abs]
  have nA : ((2^96 : ℕ) : ℚ) ≤ (val x).natAbs := by exact_mod_cast lo
  have nB : ((val x).natAbs : ℚ) ≤ ((2^146 : ℕ) : ℚ) := by exact_mod_cast hi
  have A1 : 1/2^53 ≤ |rv x| := by
    rw [absA, show (1:ℚ)/2^53 = ((2^96 : ℕ) : ℚ)/2^149 by push_cast; norm_num]
    exact div_le_div_of_nonneg_right nA T.le
  have A2 : |rv x| ≤ 1/8 := by
    rw [absA, show (1:ℚ)/8 = ((2^146 : ℕ) : ℚ)/2^149 by push_cast; norm_num]
    exact div_le_div_of_nonneg_right nB T.le
  have sg : rv x = |rv x| ∨ rv x = -|rv x| := by
    rcases le_or_gt 0 (rv x) with h | h
    · exact .inl (abs_of_nonneg h).symm
    · right; rw [abs_of_neg h, neg_neg]
  have rabs : ((|rv x| : ℚ) : ℝ) = |real x| := by push_cast; rw [real_rv]
  have aq : |real x| ≤ 1/8 := by
    have := (Rat.cast_le (K := ℝ)).mpr A2
    rwa [rabs, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at this
  obtain ⟨G, hG, Gc⟩ : ∃ G : ℚ, ((|rv x| ≤ 1/16 ∧ G = 25/2^50) ∨ (|rv x| ≤ 1/8 ∧ G = 600/2^52)) ∧
      531/100*(G:ℝ) ≤ (c - 87)/2^48 - 1/2^60 := by
    rcases hc with ⟨h16, rfl⟩ | rfl
    · refine ⟨25/2^50, .inl ⟨?_, rfl⟩, by norm_num⟩
      have : ((|rv x| : ℚ) : ℝ) ≤ ((1/16 : ℚ) : ℝ) := by
        rw [rabs, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]; exact h16
      exact_mod_cast this
    · exact ⟨600/2^52, .inr ⟨A2, rfl⟩, by norm_num⟩
  obtain ⟨S, ne, code, T', hT, hS⟩ := AsIf.Exp10m1.near_sum fx sg A1 hG dx
  refine ⟨(S:ℝ)/2^149*(2^0/2^0), rounds_code ne (by rw [pow_zero, Nat.mul_one]; exact code), ?_⟩
  rw [pow_zero, div_one, mul_one]
  have h1 := cast_within hT
  have h2 := cast_within hS
  push_cast at h1 h2
  rw [poly_cast] at h2
  simp only [real_rv] at h1 h2
  have l := ln10_bounds
  have L0 : (0:ℝ) < log 10 := by linarith [l.1]
  have pt := pair_tight
  generalize (T':ℝ) = t at *
  have u0 := abs_nonneg (real x)
  -- `t` against `X = x*ln 10`.
  have d1 : |t - real x*log 10| ≤ 317/100*|real x|/2^48 := by
    have e : t - real x*log 10 = (t - real x*(4828871/2^21 - 9000285/2^48)) +
        real x*((4828871/2^21 - 9000285/2^48) - log 10) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have : |real x| *|(4828871/2^21 - 9000285/2^48 : ℝ) - log 10| ≤ |real x| *(32/100/2^48) :=
      mul_le_mul_of_nonneg_left pt u0
    linarith
  have aX : |real x*log 10| ≤ |real x| *(23026/10000) := by
    rw [abs_mul, abs_of_pos L0]; exact mul_le_mul_of_nonneg_left (by linarith [l.2]) u0
  have tA : |t| ≤ 2303/1000*|real x| := by
    have := abs_sub_abs_le_abs_sub t (real x*log 10)
    have : 317/100*|real x|/2^48 ≤ |real x| *(4/10000) := by
      rw [show 317/100*|real x|/2^48 = |real x| *(317/100/2^48) by ring]
      exact mul_le_mul_of_nonneg_left (by norm_num) u0
    linarith
  have t29 : |t| ≤ 29/100 := by linarith
  have ts := tail_wide t29
  have X29 : real x*log 10 ≤ 29/100 := by
    have := le_abs_self (real x*log 10); linarith
  have d0 : 317/100*|real x|/2^48 ≤ 1/2^48 := by
    rw [div_le_div_iff_of_pos_right (by positivity)]; linarith
  have ee := exp_sub_exp (exp_29 X29) d1 (d0.trans (by norm_num))
  -- The pieces.
  have t11 : t^2*(|t|^9*(2.734/10^8)) ≤ 27/100000*|real x|^11 := by
    have p : |t|^11 ≤ (2303/1000*|real x|)^11 := pow_le_pow_left₀ (abs_nonneg _) tA 11
    calc t^2*(|t|^9*(2.734/10^8)) = |t|^11*(2.734/10^8) := by rw [← sq_abs]; ring
      _ ≤ (2303/1000*|real x|)^11*(2.734/10^8) := by gcongr
      _ = |real x|^11*((2303/1000)^11*(2.734/10^8)) := by ring
      _ ≤ |real x|^11*(27/100000) := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      _ = _ := by ring
  have t2 : t^2 ≤ 6*|real x|^2 := by
    rw [← sq_abs]
    calc |t|^2 ≤ (2303/1000*|real x|)^2 := pow_le_pow_left₀ (abs_nonneg _) tA 2
      _ ≤ _ := by rw [mul_pow]; gcongr; norm_num
  have dd : (317/100*|real x|/2^48)^2 ≤ 317/100*|real x|/2^48*(1/2^48) := by
    rw [sq]; exact mul_le_mul_of_nonneg_left d0 (by positivity)
  have tsplit : t^2*(|t|^9*(2.734/10^8) + 1/2^90) = t^2*(|t|^9*(2.734/10^8)) + t^2*(1/2^90) := by ring
  rw [tsplit] at ts
  have t90 : t^2*(1/2^90) ≤ 6*|real x|^2*(1/2^90) := by gcongr
  have Gx : 531/100*(|real x| *|real x| *(G:ℝ)) ≤ |real x|^2*((c - 87)/2^48 - 1/2^60) := by
    rw [show 531/100*(|real x| *|real x| *(G:ℝ)) = |real x|^2*(531/100*(G:ℝ)) by ring]
    exact mul_le_mul_of_nonneg_left Gc (by positivity)
  have e : (S:ℝ)/2^149 - (exp (real x*log 10) - 1) = ((S:ℝ)/2^149 - (t + t*t*poly AsIf.Expm1.coeffs t)) +
      (t + t*t*poly AsIf.Expm1.coeffs t - (exp t - 1)) + (exp t - exp (real x*log 10)) := by ring
  rw [e]
  refine (abs_add_three _ _ _).trans ?_
  linarith [sq_nonneg |real x|]

/-- `exp (37/2) < 2^28/2.02`: the far branch keeps `k ≥ -27` for `x ≥ -8`. -/
theorem exp_low : exp (37/2) ≤ 2*2.7182818286^18 := by
  have a : exp (37/2) = exp 1^18*exp (1/2) := by
    rw [← Real.exp_natCast_mul, ← exp_add]; norm_num
  have b : exp 1^18 ≤ 2.7182818286^18 := pow_le_pow_left₀ (exp_pos 1).le Real.exp_one_lt_d9.le 18
  have c : exp (1/2) ≤ 2 := by
    have h : (1/2:ℝ) ≤ log 2 := by linarith [Real.log_two_gt_d9]
    calc exp (1/2) ≤ exp (log 2) := exp_le_exp.mpr h
      _ = 2 := exp_log (by norm_num)
  rw [a]
  calc _ ≤ 2.7182818286^18*2 := mul_le_mul b c (exp_pos _).le (by positivity)
    _ = _ := by ring

/-- `1/8 ≤ |x| ≤ 2^(e-1)`, `x ≥ -8`: the core of `exp10f`, as the pair `v` times `2^k`, minus 1. -/
theorem far_val {x : W} (fx : finite x) {e : ℕ} (he : e ≤ 7) (size : (val x).natAbs ≤ 2^(148+e))
    (lo : -8 ≤ real x) (away : 1/8 ≤ |real x|) (h6 : |real x| ≤ 2^6) :
    ∃ V : ℝ, Rounds V (AsIf.Exp10m1.far x) ∧
      |V - (exp (real x*log 10) - 1)| ≤ ((22 + 5*2^e)*exp (real x*log 10) + 102/100)/2^48 := by
  have T : (0:ℝ) < 2^149 := by positivity
  have big : 2^122 ≤ (val x).natAbs := by
    have c : |real x| = ((val x).natAbs : ℝ)/2^149 := by
      unfold real; rw [abs_div, abs_of_pos T, Nat.cast_natAbs, Int.cast_abs]
    rw [c, le_div_iff₀ T] at away
    have : ((2^122 : ℕ) : ℝ) ≤ (val x).natAbs := by push_cast; linarith
    exact_mod_cast this
  have C := computed10 fx big he size h6
  rw [AsIf.Exp10m1.far_eq]
  generalize Exp.power (Exp10.product x) = v at C ⊢
  generalize Exp.scaleOf (Exp10.product x) = k at C ⊢
  obtain ⟨pair, kb, -, err, Q1, Q2⟩ := C
  have l := ln10_bounds
  have L0 : (0:ℝ) < log 10 := by linarith [l.1]
  rw [mul_comm (log 10)] at err Q1 Q2
  have X1 : -(37/2) ≤ real x*log 10 := by
    nlinarith [mul_nonneg (show 0 ≤ real x + 8 by linarith) L0.le, l.2]
  -- `10^x` is at least `10^(1/8)` or at most `10^(-1/8)`.
  have ends : 12878/10000 ≤ exp (real x*log 10) ∨ exp (real x*log 10) ≤ 7766/10000 := by
    rcases le_or_gt 0 (real x) with s | s
    · rw [abs_of_nonneg s] at away
      left
      have c0 : 2878/10000 ≤ real x*log 10 := by nlinarith [l.1]
      linarith [add_one_le_exp (real x*log 10)]
    · rw [abs_of_neg s] at away
      right
      have c0 : 2878/10000 ≤ -(real x*log 10) := by nlinarith [l.1]
      have a := add_one_le_exp (-(real x*log 10))
      have b : exp (real x*log 10)*exp (-(real x*log 10)) = 1 := by rw [← exp_add]; simp
      have p := exp_pos (real x*log 10)
      have := mul_le_mul_of_nonneg_left (show 1 + 2878/10000 ≤ exp (-(real x*log 10)) by linarith) p.le
      linarith
  generalize real x*log 10 = X at *
  have ex := exp_pos X
  have P0 : (0:ℝ) < 2^k.toInt := by positivity
  have hQ : (2:ℝ)^k.toInt*(exp X*2^(-k.toInt)) = exp X := by
    rw [zpow_neg, mul_left_comm, mul_inv_cancel₀ P0.ne', mul_one]
  -- `k ≥ -27`, since `x ≥ -8`.
  have k27 : -27 ≤ k.toInt := by
    by_contra hk
    have P : (2:ℝ)^(28:ℤ) ≤ 2^(-k.toInt) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have m : 1 ≤ exp X*exp (37/2) := by rw [← exp_add]; exact one_le_exp (by linarith)
    have w := exp_low
    have a : 2^(28:ℤ)*1 ≤ 2^(-k.toInt)*(exp X*exp (37/2)) := mul_le_mul P m (by norm_num) (by positivity)
    have b : exp X*2^(-k.toInt)*exp (37/2) ≤ 2.02*(2*2.7182818286^18) :=
      mul_le_mul Q2 w (exp_pos _).le (by norm_num)
    have d : (2.02:ℝ)*(2*2.7182818286^18) < 2^28 := by norm_num
    rw [show (2:ℝ)^(28:ℤ) = 2^28 by norm_num] at a
    linarith
  generalize exp X*(2:ℝ)^(-k.toInt) = Q at err Q1 Q2 hQ
  have E1 : (17 + 5*(2:ℝ)^e)/2^48 ≤ 657/2^48 := by
    have : (2:ℝ)^e ≤ 2^7 := pow_le_pow_right₀ (by norm_num) he
    rw [div_le_div_iff_of_pos_right (by positivity)]; linarith
  have Qa := abs_le.mp (err.trans (mul_le_mul_of_nonneg_right E1 (by linarith)))
  -- The high word.
  have hl := pair_ratio pair
  have whole : realPair v = real v.hi + real v.lo := rfl
  rw [whole] at Qa err
  have H0 : 0 < real v.hi := by
    by_contra n
    rw [abs_of_nonpos (not_lt.mp n)] at hl
    have := abs_le.mp hl
    linarith
  rw [abs_of_pos H0] at hl
  have hl := abs_le.mp hl
  have A1 := mul_le_mul_of_nonneg_right Qa.1 P0.le
  have A2 := mul_le_mul_of_nonneg_right Qa.2 P0.le
  have B1 := mul_le_mul_of_nonneg_right hl.1 P0.le
  have B2 := mul_le_mul_of_nonneg_right hl.2 P0.le
  have err' : |real v.hi + real v.lo - Q| *2^k.toInt ≤ (17 + 5*2^e)/2^48*exp X := by
    rw [← hQ]
    calc _ ≤ (17 + 5*2^e)/2^48*Q*2^k.toInt := mul_le_mul_of_nonneg_right err P0.le
      _ = _ := by ring
  by_cases bk : 50 ≤ k.toInt
  · have e : Power.ending v k = asif_mc_scale_df_pow2 v k := by
      unfold Power.ending
      rw [BitVec.sle, show (50#32 : W).toInt = 50 by decide, decide_eq_true bk, cond_t]
    rw [e]
    have P50 : (2:ℝ)^(50:ℤ) ≤ 2^k.toInt := zpow_le_zpow_right₀ (by norm_num) bk
    rw [show (2:ℝ)^(50:ℤ) = 2^50 by norm_num] at P50
    have c : (2:ℝ)^50*0.98 ≤ exp X := by rw [← hQ]; exact mul_le_mul P50 Q1 (by norm_num) P0.le
    refine ⟨realPair v*2^k.toInt, scale_rounds pair ?_ ?_ kb, ?_⟩
    · rw [whole, abs_of_pos (by linarith)]; linarith
    · rw [whole, abs_le]; constructor <;> linarith
    · rw [whole]
      have s : (real v.hi + real v.lo)*2^k.toInt - (exp X - 1) = (real v.hi + real v.lo - Q)*2^k.toInt + 1 := by
        rw [← hQ]; ring
      rw [s]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos P0, abs_one]
      linarith
  · have e : Power.ending v k = fadd (Power.less v k).hi (Power.less v k).lo := by
      unfold Power.ending
      rw [BitVec.sle, show (50#32 : W).toInt = 50 by decide, decide_eq_false bk, cond_f]
    rw [e]
    obtain ⟨P, hP⟩ : ∃ P : ℚ, P = ((2^(k.toInt + 27).toNat : ℕ) : ℚ)/2^27 := ⟨_, rfl⟩
    have cP : (P:ℝ) = 2^k.toInt := by
      rw [hP]; push_cast
      rw [split_power (E := k.toInt + 27) (m := 27) (F := k.toInt) (by omega) (by omega),
        mul_div_cancel_left₀ _ (by positivity)]
    have rh : ((Real32.rv v.hi : ℚ) : ℝ) = real v.hi := real_rv _
    have rl2 : ((Real32.rv v.lo : ℚ) : ℝ) = real v.lo := real_rv _
    have h1 : (97/100 : ℚ) ≤ Real32.rv v.hi := by
      have : ((97/100 : ℚ) : ℝ) ≤ ((Real32.rv v.hi : ℚ) : ℝ) := by
        rw [rh]; push_cast; linarith
      exact_mod_cast this
    have h2 : Real32.rv v.hi ≤ 203/100 := by
      have : ((Real32.rv v.hi : ℚ) : ℝ) ≤ ((203/100 : ℚ) : ℝ) := by
        rw [rh]; push_cast; linarith
      exact_mod_cast this
    have away' : 1 + 1/2^10 ≤ Real32.rv v.hi*P ∨ Real32.rv v.hi*P ≤ 1 - 1/2^10 := by
      rcases ends with g | g
      · left
        have : ((1 + 1/2^10 : ℚ) : ℝ) ≤ ((Real32.rv v.hi*P : ℚ) : ℝ) := by
          push_cast; rw [rh, cP]; linarith
        exact_mod_cast this
      · right
        have : ((Real32.rv v.hi*P : ℚ) : ℝ) ≤ ((1 - 1/2^10 : ℚ) : ℝ) := by
          push_cast; rw [rh, cP]; linarith
        exact_mod_cast this
    obtain ⟨S, ne, code, hS⟩ := AsIf.Exp10m1.less_value pair k27 (by omega) h1 h2 hP away'
    refine ⟨(S:ℝ)/2^149*(2^0/2^0), rounds_code ne (by rw [pow_zero, Nat.mul_one]; exact code), ?_⟩
    rw [pow_zero, div_one, mul_one]
    have n2 := cast_within hS
    push_cast at n2
    rw [rh, rl2, cP] at n2
    have s : (S:ℝ)/2^149 - (exp X - 1) = ((S:ℝ)/2^149 - ((real v.hi + real v.lo)*2^k.toInt - 1)) +
        (real v.hi + real v.lo - Q)*2^k.toInt := by rw [← hQ]; ring
    rw [s]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul _ ((2:ℝ)^k.toInt), abs_of_pos P0]
    linarith

end AsIfReal.Exp10m1
