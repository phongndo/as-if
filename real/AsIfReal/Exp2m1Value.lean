import AsIfReal.Exp2m1Real
import AsIfReal.Exp2
import AsIfReal.Sinh
import AsIf.MathCore.Exp2m1Far
import AsIf.MathCore.Exp2m1Tiny

/-!
The values that `as_if_exp2m1f_cr` rounds, against `2^x - 1 = e^(x*ln 2) - 1`: for `|x| < 2^-51` the
product `x*ln 2`, up to `1/4` the series of `e^t - 1` at `t ≈ x*ln 2`, and above `2^x` from the table,
scaled, minus 1.
-/

namespace AsIfReal.Exp2m1
open AsIf AsIf.Hyp AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real AsIfReal.Expm1
open AsIf.Real32 (rv)

set_option maxRecDepth 10000
set_option linter.constructorNameAsVariable false

/-- `|x| < 2^-51`: the result is `x*ln 2`, rounded once. -/
theorem tiny_val {x : W} (pos : 0 < x.toNat % 2^31) (lt : x.toNat % 2^31 < 0x26000000) :
    ∃ V : ℝ, Rounds V (Power.tiny AsIf.Exp2m1.ln2 x) ∧ |V - (exp (real x*log 2) - 1)| ≤ 85/100*|real x|/2^48 := by
  obtain ⟨M, K, t, k, m1, m2, K1, K2, hk, hv, ht, pair, near⟩ := AsIf.Exp2m1.tiny_parts pos lt
  have l := ln2_bounds
  have L0 : (0:ℝ) < log 2 := by linarith [l.1]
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
  have x51 : |real x| < 1/2^51 := by
    have v : value F.n (x.toNat % 2^31) < value F.n 0x26000000 := value_strict lt
    rw [show value F.n 0x26000000 = 2^98 by decide +kernel] at v
    have v : (value F.n (x.toNat % 2^31) : ℝ) < 2^98 := by exact_mod_cast v
    rw [code, div_lt_iff₀ T]
    calc _ < (2:ℝ)^98 := v
      _ = _ := by norm_num
  -- The pair against `M/2^23*ln 2`.
  have n1 := cast_within near
  push_cast at n1
  rw [real_rv, real_rv] at n1
  generalize hu : (M:ℝ)/2^23 = u at *
  have w1 : |realPair t - u*log 2| ≤ 755/1000*u/2^48 := by
    unfold realPair
    have e : real t.hi + real t.lo - u*log 2 = (real t.hi + real t.lo - u*(11629080/2^24 - 8577800/2^52)) +
        u*((11629080/2^24 - 8577800/2^52) - log 2) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by linarith : (0:ℝ) < u)]
    have : u*|(11629080/2^24 - 8577800/2^52 : ℝ) - log 2| ≤ u*(25/1000/2^48) :=
      mul_le_mul_of_nonneg_left pt (by linarith)
    linarith
  have wa := abs_le.mp w1
  have ul : 6931/10000 ≤ u*log 2 := by nlinarith [l.1]
  have ul2 : u*log 2 ≤ 2*(6932/10000) := by nlinarith [l.2]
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
  have e1 : |real x*(V0/|real x|) - real x*log 2| = |V0 - |real x| *log 2| := by
    have : real x*(V0/|real x|) - real x*log 2 = (real x/|real x|)*(V0 - |real x| *log 2) := by
      field_simp
    rw [this, abs_mul, abs_div, abs_abs, div_self xn, one_mul]
  have e2 : |V0 - |real x| *log 2| ≤ 755/1000*|real x|/2^48 := by
    rw [← hV, xu, show realPair t*(2:ℝ)^k.toInt - u*2^k.toInt*log 2 = (realPair t - u*log 2)*2^k.toInt by ring,
      abs_mul, abs_of_pos Z0]
    calc _ ≤ 755/1000*u/2^48*2^k.toInt := mul_le_mul_of_nonneg_right w1 Z0.le
      _ = _ := by ring
  -- `e^X - 1` against `X`.
  have X1 : |real x*log 2| ≤ 6932/10000/2^51 := by
    rw [abs_mul, abs_of_pos L0]
    calc _ ≤ 1/2^51*(6932/10000) := mul_le_mul x51.le (by linarith [l.2]) L0.le (by norm_num)
      _ = _ := by ring
  have q := abs_exp_sub_one_sub_id_le (X1.trans (by norm_num))
  have X2 : (real x*log 2)^2 ≤ 601/10000*|real x|/2^48 := by
    rw [← sq_abs, sq]
    have a : |real x*log 2| ≤ |real x| *(6932/10000) := by
      rw [abs_mul, abs_of_pos L0]; exact mul_le_mul_of_nonneg_left (by linarith [l.2]) (abs_nonneg _)
    calc |real x*log 2| *|real x*log 2| ≤ (|real x| *(6932/10000))*(6932/10000/2^51) :=
          mul_le_mul a X1 (abs_nonneg _) (by positivity)
      _ ≤ _ := by
        rw [show |real x| *(6932/10000)*(6932/10000/2^51) = |real x| *((6932/10000)^2/2^51) by ring,
          show 601/10000*|real x|/2^48 = |real x| *(601/10000/2^48) by ring]
        exact mul_le_mul_of_nonneg_left (by norm_num) (abs_nonneg _)
  have split : real x*(V0/|real x|) - (exp (real x*log 2) - 1) =
      (real x*(V0/|real x|) - real x*log 2) + -(exp (real x*log 2) - 1 - real x*log 2) := by ring
  rw [split]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, e1]
  linarith

/-- `2^-51 ≤ |x| ≤ 1/4`: the series of `e^t - 1` at the pair `t`. -/
theorem near_val {x : W} (fx : finite x) (lo : 2^98 ≤ (val x).natAbs) (hi : (val x).natAbs ≤ 2^147)
    (dx : (2^21 : ℤ) ∣ val x) :
    ∃ V : ℝ, Rounds V (Power.near AsIf.Exp2m1.ln2 x) ∧
      |V - (exp (real x*log 2) - 1)| ≤ (304/100*|real x| + 11*|real x|^2)/2^48 + |real x|^11/2^30 := by
  have T : (0:ℚ) < 2^149 := by positivity
  have absA : |rv x| = ((val x).natAbs : ℚ)/2^149 := by
    unfold rv; rw [abs_div, abs_of_pos T, Nat.cast_natAbs, Int.cast_abs]
  have nA : ((2^98 : ℕ) : ℚ) ≤ (val x).natAbs := by exact_mod_cast lo
  have nB : ((val x).natAbs : ℚ) ≤ ((2^147 : ℕ) : ℚ) := by exact_mod_cast hi
  have A1 : 1/2^51 ≤ |rv x| := by
    rw [absA, show (1:ℚ)/2^51 = ((2^98 : ℕ) : ℚ)/2^149 by push_cast; norm_num]
    exact div_le_div_of_nonneg_right nA T.le
  have A2 : |rv x| ≤ 1/4 := by
    rw [absA, show (1:ℚ)/4 = ((2^147 : ℕ) : ℚ)/2^149 by push_cast; norm_num]
    exact div_le_div_of_nonneg_right nB T.le
  have sg : rv x = |rv x| ∨ rv x = -|rv x| := by
    rcases le_or_gt 0 (rv x) with h | h
    · exact .inl (abs_of_nonneg h).symm
    · right; rw [abs_of_neg h, neg_neg]
  obtain ⟨S, ne, code, T', hT, hS⟩ := AsIf.Exp2m1.near_sum fx sg A1 A2 dx
  refine ⟨(S:ℝ)/2^149*(2^0/2^0), rounds_code ne (by rw [pow_zero, Nat.mul_one]; exact code), ?_⟩
  rw [pow_zero, div_one, mul_one]
  have aq : |real x| ≤ 1/4 := by
    have := (Rat.cast_le (K := ℝ)).mpr A2
    push_cast at this
    rwa [real_rv] at this
  have h1 := cast_within hT
  have h2 := cast_within hS
  push_cast at h1 h2
  rw [poly_cast] at h2
  simp only [real_rv] at h1 h2
  have l := ln2_bounds
  have L0 : (0:ℝ) < log 2 := by linarith [l.1]
  have pt := pair_tight
  generalize (T':ℝ) = t at *
  have u0 := abs_nonneg (real x)
  -- `t` against `X = x*ln 2`.
  have d1 : |t - real x*log 2| ≤ 755/1000*|real x|/2^48 := by
    have e : t - real x*log 2 = (t - real x*(11629080/2^24 - 8577800/2^52)) +
        real x*((11629080/2^24 - 8577800/2^52) - log 2) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have : |real x| *|(11629080/2^24 - 8577800/2^52 : ℝ) - log 2| ≤ |real x| *(25/1000/2^48) :=
      mul_le_mul_of_nonneg_left pt u0
    linarith
  have aX : |real x*log 2| ≤ |real x| *(6932/10000) := by
    rw [abs_mul, abs_of_pos L0]; exact mul_le_mul_of_nonneg_left (by linarith [l.2]) u0
  have tA : |t| ≤ 7/10*|real x| := by
    have := abs_sub_abs_le_abs_sub t (real x*log 2)
    have : 755/1000*|real x|/2^48 ≤ |real x| *(68/10000) := by
      rw [show 755/1000*|real x|/2^48 = |real x| *(755/1000/2^48) by ring]
      exact mul_le_mul_of_nonneg_left (by norm_num) u0
    linarith
  have t4 : |t| ≤ 1/4 := by linarith
  have ts := tail_series t4
  have X18 : real x*log 2 ≤ 18/100 := by
    have := le_abs_self (real x*log 2); linarith
  have d0 : 755/1000*|real x|/2^48 ≤ 1/2^48 := by
    rw [div_le_div_iff_of_pos_right (by positivity)]; linarith
  have ee := exp_sub_exp (exp_small X18) d1 (d0.trans (by norm_num))
  -- The pieces.
  have t11 : t^2*(|t|^9*(2.734/10^8)) ≤ |real x|^11/2^30 := by
    have p : |t|^11 ≤ (7/10*|real x|)^11 := pow_le_pow_left₀ (abs_nonneg _) tA 11
    calc t^2*(|t|^9*(2.734/10^8)) = |t|^11*(2.734/10^8) := by rw [← sq_abs]; ring
      _ ≤ (7/10*|real x|)^11*(2.734/10^8) := by gcongr
      _ = |real x|^11*((7/10)^11*(2.734/10^8)) := by ring
      _ ≤ |real x|^11*(1/2^30) := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      _ = _ := by ring
  have t2 : t^2 ≤ |real x|/4 := by
    rw [← sq_abs]
    calc |t|^2 ≤ (7/10*|real x|)^2 := pow_le_pow_left₀ (abs_nonneg _) tA 2
      _ = 49/100*(|real x| *|real x|) := by ring
      _ ≤ 49/100*(|real x| *(1/4)) := by gcongr
      _ ≤ _ := by linarith
  have dd : (755/1000*|real x|/2^48)^2 ≤ 755/1000*|real x|/2^48*(1/2^48) := by
    rw [sq]; exact mul_le_mul_of_nonneg_left d0 (by positivity)
  have tsplit : t^2*(|t|^9*(2.734/10^8) + 1/2^90) = t^2*(|t|^9*(2.734/10^8)) + t^2*(1/2^90) := by ring
  rw [tsplit] at ts
  have e : (S:ℝ)/2^149 - (exp (real x*log 2) - 1) = ((S:ℝ)/2^149 - (t + t*t*poly AsIf.Expm1.coeffs t)) +
      (t + t*t*poly AsIf.Expm1.coeffs t - (exp t - 1)) + (exp t - exp (real x*log 2)) := by ring
  rw [e]
  refine (abs_add_three _ _ _).trans ?_
  have t90 : t^2*(1/2^90) ≤ |real x|/4*(1/2^90) := by gcongr
  linarith

/-- `1/4 < |x| < 128`, `x > -25`: `2^x` from the table, as the pair `v` times `2^k`, minus 1. -/
theorem far_val {x : W} (fx : finite x) (hx : (val x).natAbs ≤ 2^157) (lo : -25 ≤ real x)
    (away : 1/4 ≤ |real x|) :
    ∃ V : ℝ, Rounds V (AsIf.Exp2m1.far x) ∧
      |V - (exp (real x*log 2) - 1)| ≤ (18*exp (real x*log 2) + 101/100)/2^48 := by
  obtain ⟨n, T, k, nb, hk, hfar, hr, hT, T1, T2, pair, hcore⟩ := AsIf.Exp2m1.far_parts fx hx
  obtain ⟨j, hj⟩ : ∃ j : ℕ, j = (n%64).toNat := ⟨_, rfl⟩
  rw [← hj] at hT
  have j64 : j < 64 := by omega
  have nk : n = 64*k.toInt + j := by omega
  have l := ln2_bounds
  have L0 : (0:ℝ) < log 2 := by linarith [l.1]
  have r1 := cast_within hr
  have t1 := cast_within hT
  have c1 := cast_within hcore
  push_cast at r1 t1 c1
  rw [poly_cast] at c1
  push_cast at c1
  simp only [real_rv] at r1 c1
  have T1' : (1:ℝ) - 1/2^24 ≤ T := by
    have := (Rat.cast_le (K := ℝ)).mpr T1; push_cast at this; linarith
  have T2' : (T:ℝ) ≤ 2 + 1/2^24 := by
    have := (Rat.cast_le (K := ℝ)).mpr T2; push_cast at this; linarith
  -- `2^x = 2^k*2^(j/64)*2^r`.
  have nd : (n:ℝ) = 64*k.toInt + j := by exact_mod_cast nk
  -- `2^x` is at least `2^(1/4)` or at most `2^(-1/4)`.
  have ends : 11732/10000 ≤ exp (real x*log 2) ∨ exp (real x*log 2) ≤ 8524/10000 := by
    rcases le_or_gt 0 (real x) with s | s
    · rw [abs_of_nonneg s] at away
      left
      have c0 : 1732/10000 ≤ real x*log 2 := by nlinarith [l.1]
      linarith [add_one_le_exp (real x*log 2)]
    · rw [abs_of_neg s] at away
      right
      have c0 : 1732/10000 ≤ -(real x*log 2) := by nlinarith [l.1]
      have a := add_one_le_exp (-(real x*log 2))
      have b : exp (real x*log 2)*exp (-(real x*log 2)) = 1 := by rw [← exp_add]; simp
      have p := exp_pos (real x*log 2)
      have := mul_le_mul_of_nonneg_left (show 1 + 1732/10000 ≤ exp (-(real x*log 2)) by linarith) p.le
      linarith
  have two (y : ℝ) : (2:ℝ)^y = exp (y*log 2) := by rw [rpow_def_of_pos (by norm_num), mul_comm]
  have split : exp (real x*log 2) = 2^k.toInt*(exp ((j:ℝ)/64*log 2)*exp ((real x - n/64)*log 2)) := by
    have e2 : (2:ℝ)^k.toInt = exp ((k.toInt:ℝ)*log 2) := by rw [← two, rpow_intCast]
    rw [e2, ← exp_add, ← exp_add, nd]; congr 1; ring
  have en := entry_near j64
  rw [two] at en
  have pn := poly_near r1
  rw [two] at pn
  -- The sizes of the factors.
  have E1 : 1 ≤ exp ((j:ℝ)/64*log 2) := one_le_exp (by positivity)
  have E2 : exp ((j:ℝ)/64*log 2) ≤ 2 := by
    calc _ ≤ exp (log 2) := exp_le_exp.mpr (by
            have : (j:ℝ)/64 ≤ 1 := by
              rw [div_le_one (by norm_num)]; exact_mod_cast (by omega : j ≤ 64)
            have := mul_le_mul_of_nonneg_right this L0.le
            linarith)
      _ = 2 := exp_log (by norm_num)
  have rl : |(real x - n/64)*log 2| ≤ 55/10000 := by
    rw [abs_mul, abs_of_pos L0]
    calc _ ≤ 1/2^7*(6932/10000) := mul_le_mul r1 (by linarith [l.2]) L0.le (by norm_num)
      _ ≤ _ := by norm_num
  have rb := abs_le.mp (abs_exp_sub_one_sub_id_le (rl.trans (by norm_num)))
  have rs : ((real x - n/64)*log 2)^2 ≤ (55/10000)^2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) rl 2
  have rl' := abs_le.mp rl
  have R1 : 9944/10000 ≤ exp ((real x - n/64)*log 2) := by linarith
  have R2 : exp ((real x - n/64)*log 2) ≤ 10056/10000 := by linarith
  generalize exp ((j:ℝ)/64*log 2) = E at *
  generalize exp ((real x - n/64)*log 2) = R at *
  generalize poly AsIf.Exp2.coeffs (real x - n/64) = p at *
  have R0 : 0 < R := by linarith
  -- The pair against `2^(j/64)*2^r`.
  have Q1 : |realPair (AsIf.Exp2m1.core x) - E*R| ≤ 1349/100/2^48 := by
    unfold realPair
    have e : real (AsIf.Exp2m1.core x).hi + real (AsIf.Exp2m1.core x).lo - E*R =
        (real (AsIf.Exp2m1.core x).hi + real (AsIf.Exp2m1.core x).lo - T*p) + T*(p - R) +
          (T - (AsIf.Exp2.entry j : ℝ)/2^100)*R + ((AsIf.Exp2.entry j : ℝ)/2^100 - E)*R := by ring
    rw [e]
    have a1 : |(T:ℝ)*(p - R)| ≤ 3*(1/2^84) := by
      rw [abs_mul, abs_sub_comm]
      exact mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩) pn (abs_nonneg _) (by norm_num)
    have a2 : |((T:ℝ) - (AsIf.Exp2.entry j : ℝ)/2^100)*R| ≤ 31/2^54*(10056/10000) := by
      rw [abs_mul, abs_of_pos R0]; exact mul_le_mul t1 R2 R0.le (by positivity)
    have a3 : |((AsIf.Exp2.entry j : ℝ)/2^100 - E)*R| ≤ 1/2^100*(10056/10000) := by
      rw [abs_mul, abs_of_pos R0, abs_sub_comm]; exact mul_le_mul en R2 R0.le (by positivity)
    have s3 := abs_add_three (real (AsIf.Exp2m1.core x).hi + real (AsIf.Exp2m1.core x).lo - T*p) (T*(p - R))
      ((T - (AsIf.Exp2.entry j : ℝ)/2^100)*R)
    have s4 := abs_add_le (real (AsIf.Exp2m1.core x).hi + real (AsIf.Exp2m1.core x).lo - T*p + T*(p - R) +
      (T - (AsIf.Exp2.entry j : ℝ)/2^100)*R) (((AsIf.Exp2.entry j : ℝ)/2^100 - E)*R)
    have n : (13:ℝ)/2^48 + 3*(1/2^84) + 31/2^54*(10056/10000) + 1/2^100*(10056/10000) ≤ 1349/100/2^48 := by
      norm_num
    linarith
  have Qa := abs_le.mp Q1
  have Q0 : 9944/10000 ≤ E*R := by nlinarith
  have Q2 : E*R ≤ 20112/10000 := by nlinarith
  have P0 : (0:ℝ) < 2^k.toInt := by positivity
  have PQ : (2:ℝ)^k.toInt*(9944/10000) ≤ 2^k.toInt*(E*R) := mul_le_mul_of_nonneg_left Q0 P0.le
  generalize E*R = Q at *
  generalize hX : exp (real x*log 2) = X at split ends ⊢
  -- The high word.
  have hl := pair_ratio pair
  have whole : realPair (AsIf.Exp2m1.core x) = real (AsIf.Exp2m1.core x).hi + real (AsIf.Exp2m1.core x).lo := rfl
  rw [whole] at Qa
  have H0 : 0 < real (AsIf.Exp2m1.core x).hi := by
    by_contra n
    rw [abs_of_nonpos (not_lt.mp n)] at hl
    have := abs_le.mp hl
    linarith
  rw [abs_of_pos H0] at hl
  have hl := abs_le.mp hl
  generalize hh : real (AsIf.Exp2m1.core x).hi = h at *
  generalize hl2 : real (AsIf.Exp2m1.core x).lo = l' at *
  have hA : h*(1 - 1/2^24) ≤ Q + 1349/100/2^48 := by linarith [hl.1]
  have hB : Q - 1349/100/2^48 ≤ h*(1 + 1/2^24) := by linarith [hl.2]
  have hA' := mul_le_mul_of_nonneg_right hA P0.le
  have hB' := mul_le_mul_of_nonneg_right hB P0.le
  have hQ : (2:ℝ)^k.toInt*Q = X := split.symm
  by_cases big : 50 ≤ k.toInt
  · have e : AsIf.Exp2m1.far x = asif_mc_scale_df_pow2 (AsIf.Exp2m1.core x) k := by
      rw [hfar]; unfold Power.ending
      rw [BitVec.sle, show (50#32 : W).toInt = 50 by decide, decide_eq_true big, cond_t]
    rw [e]
    have P50 : (2:ℝ)^(50:ℤ) ≤ 2^k.toInt := zpow_le_zpow_right₀ (by norm_num) big
    have e50 : (2:ℝ)^(50:ℤ) = 2^50 := by norm_num
    refine ⟨realPair (AsIf.Exp2m1.core x)*2^k.toInt, scale_rounds pair ?_ ?_ (by omega), ?_⟩
    · rw [whole, abs_of_pos (by linarith)]; linarith
    · rw [whole, abs_le]; constructor <;> linarith
    · rw [whole]
      have s : (h + l')*2^k.toInt - (X - 1) = (h + l' - Q)*2^k.toInt + 1 := by rw [← hQ]; ring
      rw [s]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos P0, abs_one]
      have a : |h + l' - Q| *2^k.toInt ≤ 1349/100/2^48*2^k.toInt :=
        mul_le_mul_of_nonneg_right (abs_le.mpr Qa) P0.le
      have b : (1:ℝ) ≤ 2^k.toInt/2^50 := by rw [le_div_iff₀ (by positivity)]; linarith
      linarith
  · have e : AsIf.Exp2m1.far x = fadd (Power.less (AsIf.Exp2m1.core x) k).hi (Power.less (AsIf.Exp2m1.core x) k).lo := by
      rw [hfar]; unfold Power.ending
      rw [BitVec.sle, show (50#32 : W).toInt = 50 by decide, decide_eq_false big, cond_f]
    rw [e]
    have k1 : -26 ≤ k.toInt := by
      have a : (-1601:ℝ) < n := by
        have := (abs_le.mp r1).2
        linarith
      have a : (-1601:ℤ) < n := by exact_mod_cast a
      omega
    obtain ⟨P, hP⟩ : ∃ P : ℚ, P = ((2^(k.toInt + 26).toNat : ℕ) : ℚ)/2^26 := ⟨_, rfl⟩
    have cP : (P:ℝ) = 2^k.toInt := by
      rw [hP]; push_cast
      rw [split_power (E := k.toInt + 26) (m := 26) (F := k.toInt) (by omega) (by omega),
        mul_div_cancel_left₀ _ (by positivity)]
    have rh : ((Real32.rv (AsIf.Exp2m1.core x).hi : ℚ) : ℝ) = real (AsIf.Exp2m1.core x).hi := real_rv _
    have rl2 : ((Real32.rv (AsIf.Exp2m1.core x).lo : ℚ) : ℝ) = real (AsIf.Exp2m1.core x).lo := real_rv _
    have h1 : (97/100 : ℚ) ≤ Real32.rv (AsIf.Exp2m1.core x).hi := by
      have : ((97/100 : ℚ) : ℝ) ≤ ((Real32.rv (AsIf.Exp2m1.core x).hi : ℚ) : ℝ) := by
        rw [rh, hh]; push_cast; linarith
      exact_mod_cast this
    have h2 : Real32.rv (AsIf.Exp2m1.core x).hi ≤ 203/100 := by
      have : ((Real32.rv (AsIf.Exp2m1.core x).hi : ℚ) : ℝ) ≤ ((203/100 : ℚ) : ℝ) := by
        rw [rh, hh]; push_cast; linarith
      exact_mod_cast this
    have away' : 1 + 1/2^10 ≤ Real32.rv (AsIf.Exp2m1.core x).hi*P ∨
        Real32.rv (AsIf.Exp2m1.core x).hi*P ≤ 1 - 1/2^10 := by
      rcases ends with g | g
      · left
        have : ((1 + 1/2^10 : ℚ) : ℝ) ≤ ((Real32.rv (AsIf.Exp2m1.core x).hi*P : ℚ) : ℝ) := by
          push_cast; rw [rh, hh, cP]; linarith
        exact_mod_cast this
      · right
        have : ((Real32.rv (AsIf.Exp2m1.core x).hi*P : ℚ) : ℝ) ≤ ((1 - 1/2^10 : ℚ) : ℝ) := by
          push_cast; rw [rh, hh, cP]; linarith
        exact_mod_cast this
    obtain ⟨S, ne, code, hS⟩ := AsIf.Exp2m1.less_value pair k1 (by omega) h1 h2 hP away'
    refine ⟨(S:ℝ)/2^149*(2^0/2^0), rounds_code ne (by rw [pow_zero, Nat.mul_one]; exact code), ?_⟩
    rw [pow_zero, div_one, mul_one]
    have n2 := cast_within hS
    push_cast at n2
    rw [rh, rl2, hh, hl2, cP] at n2
    have s : (S:ℝ)/2^149 - (X - 1) = ((S:ℝ)/2^149 - ((h + l')*2^k.toInt - 1)) + (h + l' - Q)*2^k.toInt := by
      rw [← hQ]; ring
    rw [s]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul _ ((2:ℝ)^k.toInt), abs_of_pos P0]
    have a : |h + l' - Q| *2^k.toInt ≤ 1349/100/2^48*2^k.toInt :=
      mul_le_mul_of_nonneg_right (abs_le.mpr Qa) P0.le
    linarith
