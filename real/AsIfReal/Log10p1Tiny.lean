import AsIfReal.Erff
import AsIfReal.Log10
import AsIf.MathCore.Log10p1Tiny

/-!
The branch `|x| < 2^-51` of `as_if_log10p1f_cr`: the product of `log10 e` with the significand, scaled, as in `Log2p1Tiny`.
-/

namespace AsIfReal.Log10p1
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.Alg Real Softsign AsIfReal.Erf
open AsIf.Log10p1 (log10eDF kap rate tinyProd cross tiny_side TieSide tinyOf)
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

/-- `log10 e` to `2^-97`. -/
theorem inv_near : |1/log 10 - kap/2^100| ≤ 1/2^97 := by
  obtain ⟨t0, t1⟩ := Log10.ln10_bounds
  have pos : 0 < log 10 := by linarith
  have h := abs_le.mp Log10.ln10_near
  have c : |1 - (kap:ℝ)/2^100*((Log10.ln10 : ℝ)/2^100)| ≤ 1/2^98 := by
    rw [show Log10.ln10 = 2918873375210475425442079017696 by decide +kernel]
    unfold kap; norm_num [abs_le]
  have c := abs_le.mp c
  have k1 : (kap:ℝ)/2^100 ≤ 0.4343 := by unfold kap; norm_num
  have k0 : (0:ℝ) ≤ kap/2^100 := by positivity
  rw [show 1/log 10 - kap/2^100 = (1 - kap/2^100*log 10)/log 10 by field_simp,
    abs_div, abs_of_pos pos, div_le_iff₀ pos, abs_le]
  generalize (Log10.ln10 : ℝ)/2^100 = L at *
  have m1 : (kap:ℝ)/2^100*(log 10 - L) ≤ 0.4343*(1/2^96) := by
    calc (kap:ℝ)/2^100*(log 10 - L) ≤ kap/2^100*(1/2^96) := by gcongr; linarith [h.2]
      _ ≤ 0.4343*(1/2^96) := by gcongr
  have m2 : -(0.4343*(1/2^96)) ≤ (kap:ℝ)/2^100*(log 10 - L) := by
    have a : (kap:ℝ)/2^100*(-(1/2^96)) ≤ kap/2^100*(log 10 - L) := by gcongr; linarith [h.1]
    have b := mul_le_mul_of_nonneg_right k1 (show (0:ℝ) ≤ 1/2^96 by positivity)
    linarith
  have n : (1:ℝ)/2^98 + 0.4343*(1/2^96) ≤ 1/2^97*2.3025 := by norm_num
  have n' := mul_le_mul_of_nonneg_left t0 (show (0:ℝ) ≤ 1/2^97 by positivity)
  constructor <;> linarith [c.1, c.2, mul_sub ((kap:ℝ)/2^100) (log 10) L]

theorem inv_bounds : (0.4342:ℝ) ≤ 1/log 10 ∧ 1/log 10 ≤ 0.4343 := by
  have h := abs_le.mp inv_near
  have : (kap:ℝ)/2^100 = 550533660660465090951150130557/2^100 := by unfold kap; norm_num
  constructor <;> norm_num at * <;> linarith

/-- The stored `log10 e`. -/
theorem stored_near : Ok log10eDF ∧ 0.4342 ≤ real log10eDF.hi ∧ real log10eDF.hi ≤ 0.4343 ∧
    |dv log10eDF - 1/log 10| ≤ 116/2^60 := by
  have v : val log10eDF.hi = 14572505*2^124 := by decide +kernel
  have r : real log10eDF.hi = 14572505/2^25 := by
    unfold real; rw [v]; push_cast; norm_num
  refine ⟨⟨by unfold finite; decide +kernel, by unfold finite; decide +kernel, ?_⟩, ?_, ?_, ?_⟩
  · unfold real; exact natAbs_real (by decide +kernel)
  · rw [r]; norm_num
  · rw [r]; norm_num
  · have n : ((val log10eDF.hi + val log10eDF.lo) - (kap:ℤ)*2^49).natAbs ≤ 463*2^87 := by decide +kernel
    have n : |((val log10eDF.hi + val log10eDF.lo : ℤ) : ℝ) - kap*2^49| ≤ 463*2^87 := by
      have : |(val log10eDF.hi + val log10eDF.lo) - (kap:ℤ)*2^49| ≤ 463*2^87 := by
        rw [Int.abs_eq_natAbs]; exact_mod_cast n
      exact_mod_cast this
    have k := inv_near
    have e : dv log10eDF - 1/log 10 = (((val log10eDF.hi + val log10eDF.lo : ℤ) : ℝ) - kap*2^49)/2^149 -
        (1/log 10 - kap/2^100) := by
      unfold dv real; push_cast; rw [show (2:ℝ)^149 = 2^100*2^49 by norm_num]; field_simp; ring
    rw [e]
    have t := abs_sub ((((val log10eDF.hi + val log10eDF.lo : ℤ) : ℝ) - kap*2^49)/2^149) (1/log 10 - kap/2^100)
    rw [abs_div, abs_of_pos (show (0:ℝ) < 2^149 by positivity)] at t
    have : |((val log10eDF.hi + val log10eDF.lo : ℤ) : ℝ) - kap*2^49|/2^149 ≤ 463*2^87/2^149 := by gcongr
    norm_num at *; linarith

theorem side_scale {V w m c : ℝ} {z : ℤ} (c0 : 0 < c) (h : SameSide V w m z) : SameSide (V*c) (w*c) (m*c) z := by
  unfold SameSide at *
  rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, ⟨d, b⟩ | ⟨d, b⟩⟩
  · exact .inl ⟨mul_lt_mul_of_pos_right a c0, mul_lt_mul_of_pos_right b c0⟩
  · exact .inr (.inl ⟨mul_lt_mul_of_pos_right a c0, mul_lt_mul_of_pos_right b c0⟩)
  · exact .inr (.inr ⟨by rw [a], .inl ⟨d, mul_lt_mul_of_pos_right b c0⟩⟩)
  · exact .inr (.inr ⟨by rw [a], .inr ⟨d, mul_lt_mul_of_pos_right b c0⟩⟩)

/-- The unrounded product, for a significand `M/2^23` between 1 and 2. -/
theorem tiny_product {M : ℕ} (m1 : 2^23 ≤ M) (m2 : M < 2^24) : Exp.Pair (tinyProd M).hi (tinyProd M).lo ∧
    |dv (tinyProd M) - 1/log 10*(M/2^23)| ≤ 7350/2^60 := by
  obtain ⟨fq, vq⟩ := AsIf.Sincos.val_one (x := BitVec.ofNat 32 (0x3f800000 + (M - 2^23))) (M := M)
    (by rw [BitVec.toNat_ofNat]; omega) m1 m2
  change Exp.Pair (asif_df_mul_f log10eDF _).hi (asif_df_mul_f log10eDF _).lo ∧ |dv (asif_df_mul_f log10eDF _) - _| ≤ _
  generalize BitVec.ofNat 32 (0x3f800000 + (M - 2^23)) = q at *
  have mR : (2:ℝ)^23 ≤ M := by exact_mod_cast m1
  have mR' : (M:ℝ) ≤ 2^24 := by exact_mod_cast m2.le
  have rq : real q = M/2^23 := by
    unfold real
    rw [vq, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, show (2:ℝ)^149 = 2^126*2^23 by norm_num]
    field_simp
  have q1 : 1 ≤ real q := by rw [rq, le_div_iff₀ (by positivity)]; linarith
  have q2 : real q ≤ 2 := by rw [rq, div_le_iff₀ (by positivity)]; linarith
  obtain ⟨ok, h1, h2, h3⟩ := stored_near
  generalize log10eDF = c at *
  have m : |real c.hi*real q| = real c.hi*real q := abs_of_pos (by positivity)
  have b1 : 0.4342*1 ≤ real c.hi*real q := by gcongr
  have b2 : real c.hi*real q ≤ 0.4343*2 := by gcongr
  obtain ⟨⟨x, pair⟩, d1, d2⟩ := mulf_real ok fq (by rw [m]; linarith) (by rw [m]; linarith)
  rw [m] at d1 d2
  generalize asif_df_mul_f c q = P at *
  have H : 0 < real P.hi := by linarith [(abs_le.mp d1).1]
  have H0 : 0 < val P.hi := by
    unfold real at H
    have := pos_of_mul_pos_left (by rw [div_eq_mul_inv] at H; exact H) (by positivity : (0:ℝ) ≤ (2^149)⁻¹)
    exact_mod_cast this
  have sm := pair.small
  have ss := pair.sum
  refine ⟨⟨pair.hi, pair.lo, Atanpi.normal_of_pair pair (by omega) H0⟩, ?_⟩
  rw [← rq]
  have t := abs_add_le (dv P - dv c*real q) ((dv c - 1/log 10)*real q)
  rw [show dv P - dv c*real q + (dv c - 1/log 10)*real q = dv P - 1/log 10*real q by ring, abs_mul (dv c - 1/log 10),
    abs_of_pos (show 0 < real q by linarith)] at t
  have k : |dv c - 1/log 10| * real q ≤ 116/2^60*2 := by gcongr
  norm_num [-abs_mul] at *; linarith

/-- **The tiny branch** rounds `x*log10 e` for `0 < x < 2^-51`, and a value `Y` that is close enough to it the same
way. `a` is the magnitude word. -/
theorem tiny_nearest_of {a : BitVec 32} (n0 : 0 < a.toNat) (h : a.toNat < 0x26000000) {Y : ℝ}
    (hY : |Y - 1/log 10*real a| ≤ 7*real a/2^56) :
    Nearest Y (asif_mc_scale_df_pow2 (asif_df_mul_f log10eDF (Sincos.splitOf a).1) (Sincos.splitOf a).2) := by
  obtain ⟨M, K, m1, m2, k26, k149, q, k, v⟩ := AsIf.Sincos.split_spec n0 (by omega)
  have r : real a = (M:ℝ)/2^(23+K) := by
    rw [Atan.real_of_code (by omega), div_eq_div_iff (by positivity) (by positivity), pow_add,
      show (2:ℝ)^149 = 2^126*2^23 by norm_num]
    have v' : (value F.n a.toNat : ℝ)*2^K = M*2^126 := by exact_mod_cast v
    linear_combination (2:ℝ)^23*v'
  have e : asif_mc_scale_df_pow2 (asif_df_mul_f log10eDF (Sincos.splitOf a).1) (Sincos.splitOf a).2 =
      asif_mc_scale_df_pow2 (tinyProd M) (AsIf.Sincos.splitOf a).2 := by
    unfold tinyProd
    rw [← q, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [e]
  obtain ⟨pair, near⟩ := tiny_product m1 m2
  have mR : (2:ℝ)^23 ≤ M := by exact_mod_cast m1
  have mR' : (M:ℝ) ≤ 2^24 := by exact_mod_cast m2.le
  obtain ⟨X, hX⟩ : ∃ X, X = (M:ℝ)/2^23 := ⟨_, rfl⟩
  have X1 : 1 ≤ X := by rw [hX, le_div_iff₀ (by positivity)]; linarith
  have X2 : X ≤ 2 := by rw [hX, div_le_iff₀ (by positivity)]; linarith
  have xX : real a = X/2^K := by rw [r, hX, pow_add]; field_simp
  -- The exact value, scaled.
  obtain ⟨w, hw⟩ : ∃ w, w = Y*2^K := ⟨_, rfl⟩
  have F2 : Y = (2:ℝ)^(-(K:ℤ))*w := by rw [hw, zpow_neg, zpow_natCast]; field_simp
  obtain ⟨c1, c2⟩ := inv_bounds
  have series : |w - 1/log 10*X| ≤ 14/2^56 := by
    have e : w - 1/log 10*X = (Y - 1/log 10*real a)*2^K := by rw [hw, xX]; field_simp
    rw [e, abs_mul, abs_of_pos (show (0:ℝ) < 2^K by positivity)]
    calc |Y - 1/log 10*real a| * 2^K ≤ 7*real a/2^56*2^K := by gcongr
      _ = 7*X/2^56 := by rw [xX]; field_simp
      _ ≤ 7*2/2^56 := by gcongr
      _ = _ := by norm_num
  have kp := inv_near
  have rateR : ((rate*M : ℕ) : ℝ)/2^161 = kap/2^100*X := by
    unfold rate; push_cast; rw [hX, show (2:ℝ)^161 = 2^100*2^23*2^38 by norm_num]; field_simp; norm_num
  have kX : |1/log 10*X - kap/2^100*X| ≤ 1/2^96 := by
    rw [← sub_mul, abs_mul, abs_of_pos (show 0 < X by linarith)]
    calc |1/log 10 - kap/2^100| * X ≤ 1/2^97*2 := by gcongr
      _ = _ := by norm_num
  rw [← hX] at near
  -- The integers of the check.
  have VI : dv (tinyProd M) = (((val (tinyProd M).hi + val (tinyProd M).lo)*2^12 : ℤ) : ℝ)/2^161 := by
    unfold dv real; push_cast; rw [show (2:ℝ)^161 = 2^149*2^12 by norm_num]; field_simp; ring
  have side := fun {s : ℕ} (hs : s < 160) {z : ℤ} (hz : z % 2 = 1) => tiny_side m1 m2 (by
    have t := abs_add_le (dv (tinyProd M) - 1/log 10*X) (1/log 10*X - kap/2^100*X)
    rw [show dv (tinyProd M) - 1/log 10*X + (1/log 10*X - kap/2^100*X) = dv (tinyProd M) - kap/2^100*X by ring] at t
    have u := (t.trans (add_le_add near kX)).trans (show (7350:ℝ)/2^60 + 1/2^96 ≤ 7358*2^101/2^161 by norm_num)
    rw [← rateR, VI, ← sub_div, abs_div, abs_of_pos (show (0:ℝ) < 2^161 by positivity),
      div_le_div_iff_of_pos_right (by positivity)] at u
    have u : |(val (tinyProd M).hi + val (tinyProd M).lo)*2^12 - ((rate*M : ℕ) : ℤ)| ≤ 7358*2^101 := by
      exact_mod_cast u
    rw [Int.abs_eq_natAbs] at u
    exact_mod_cast u) hs hz
  have n1 := abs_le.mp near
  have n2 := abs_le.mp series
  have n3 := abs_le.mp kX
  have b1 : 0.4342*1 ≤ 1/log 10*X := by gcongr
  have b2 : 1/log 10*X ≤ 0.4343*2 := by gcongr
  have s40 : (7350:ℝ)/2^60 ≤ 1/2^40 ∧ (14:ℝ)/2^56 ≤ 1/2^40 ∧ (1:ℝ)/2^96 ≤ 1/2^40 := by norm_num
  have V1 : (0.434:ℝ) ≤ dv (tinyProd M) := by linarith [n1.1, b1, s40.1]
  have V2 : dv (tinyProd M) ≤ 0.87 := by linarith [n1.2, b2, s40.1]
  have N := nearest_scaled (h := (tinyProd M).hi) (l := (tinyProd M).lo) (k := (AsIf.Sincos.splitOf a).2) pair
    (by
      have : ((2^147 : ℤ) : ℝ) ≤ ((val (tinyProd M).hi + val (tinyProd M).lo : ℤ) : ℝ) := by
        have : dv (tinyProd M)*2^149 = ((val (tinyProd M).hi + val (tinyProd M).lo : ℤ) : ℝ) := by
          unfold dv real; push_cast; field_simp
        rw [← this]; push_cast; linarith [V1]
      exact_mod_cast this)
    (by
      have : ((val (tinyProd M).hi + val (tinyProd M).lo : ℤ) : ℝ) ≤ ((2^151 : ℤ) : ℝ) := by
        have : dv (tinyProd M)*2^149 = ((val (tinyProd M).hi + val (tinyProd M).lo : ℤ) : ℝ) := by
          unfold dv real; push_cast; field_simp
        rw [← this]; push_cast; linarith [V2]
      exact_mod_cast this) (by rw [k]; omega) (by rw [k]; omega)
  rw [k] at N
  change Nearest (dv (tinyProd M)*(2:ℝ)^(-(K:ℤ))) (asif_mc_scale_df_pow2 (tinyProd M) _) at N
  -- Both sides of every midpoint.
  have both (H : ℤ) (h : ℕ) (hH : (H:ℝ) = 2^161/2^h) {s : ℕ} {z : ℤ}
      (t : TieSide ((val (tinyProd M).hi + val (tinyProd M).lo)*2^12) (rate*M : ℕ) H s z) :
      SameSide (dv (tinyProd M)) w (z*2^s/2^h) z := by
    have scale (c : ℤ) : (z:ℝ)*2^s/2^h = ((z*2^s*H : ℤ) : ℝ)/2^161 := by
      push_cast; rw [hH]; field_simp
    have P0 : (0:ℝ) < 2^161 := by positivity
    have close : |w - ((rate*M : ℕ) : ℝ)/2^161| < 2^109/2^161 := by
      have e : (14:ℝ)/2^56 + 1/2^96 < 2^109/2^161 := by norm_num
      rw [rateR, abs_lt]; constructor <;> linarith [n2.1, n2.2, n3.1, n3.2]
    have close := abs_lt.mp close
    unfold SameSide
    rw [scale 0, VI]
    rcases t with ⟨t1, t2⟩ | ⟨t1, t2⟩ | ⟨t1, t2, t3⟩ | ⟨t1, t2, t3⟩
    · left
      have t1 : ((z*2^s*H : ℤ) : ℝ) < (((val (tinyProd M).hi + val (tinyProd M).lo)*2^12 : ℤ) : ℝ) := by exact_mod_cast t1
      have t2 : ((z*2^s*H : ℤ) : ℝ) + 2^109 ≤ ((rate*M : ℕ) : ℝ) := by exact_mod_cast t2
      refine ⟨div_lt_div_of_pos_right t1 P0, ?_⟩
      have := div_le_div_of_nonneg_right t2 P0.le
      rw [add_div] at this; linarith [close.1]
    · right; left
      have t1 : (((val (tinyProd M).hi + val (tinyProd M).lo)*2^12 : ℤ) : ℝ) < ((z*2^s*H : ℤ) : ℝ) := by exact_mod_cast t1
      have t2 : ((rate*M : ℕ) : ℝ) + 2^109 ≤ ((z*2^s*H : ℤ) : ℝ) := by exact_mod_cast t2
      refine ⟨div_lt_div_of_pos_right t1 P0, ?_⟩
      have := div_le_div_of_nonneg_right t2 P0.le
      rw [add_div] at this; linarith [close.2]
    · right; right
      have t3 : ((rate*M : ℕ) : ℝ) + 2^109 ≤ ((z*2^s*H : ℤ) : ℝ) := by exact_mod_cast t3
      refine ⟨by rw [t1], .inr ⟨t2, ?_⟩⟩
      have := div_le_div_of_nonneg_right t3 P0.le
      rw [add_div] at this; linarith [close.2]
    · right; right
      have t3 : ((z*2^s*H : ℤ) : ℝ) + 2^109 ≤ ((rate*M : ℕ) : ℝ) := by exact_mod_cast t3
      refine ⟨by rw [t1], .inl ⟨t2, ?_⟩⟩
      have := div_le_div_of_nonneg_right t3 P0.le
      rw [add_div] at this; linarith [close.1]
  have top : (kap:ℝ)*9657741 ≤ 2^122 := by exact_mod_cast (by decide +kernel : kap*9657741 ≤ 2^122)
  have low : (2:ℝ)^122 ≤ kap*9657742 := by exact_mod_cast (by decide +kernel : 2^122 ≤ kap*9657742)
  have kM : (kap:ℝ)/2^100*X = kap*M/2^123 := by rw [hX, show (2:ℝ)^123 = 2^100*2^23 by norm_num]; field_simp
  have K0 : (0:ℝ) < kap := by exact_mod_cast (by decide +kernel : 0 < kap)
  rw [F2]
  by_cases c : M < cross
  · have b3 : (kap:ℝ)/2^100*X ≤ 1/2 := by
      have : (M:ℝ) ≤ 9657741 := by exact_mod_cast (by unfold cross at c; omega : M ≤ 9657741)
      rw [kM, div_le_iff₀ (by positivity)]
      calc (kap:ℝ)*M ≤ kap*9657741 := by gcongr
        _ ≤ 2^122 := top
        _ = _ := by norm_num
    have shift (v : ℝ) : (2:ℝ)^(-(K:ℤ))*v = 2^(-2-(K:ℤ))*(v*4) := by
      rw [show (-2-(K:ℤ)) = -2 + -(K:ℤ) by ring, zpow_add₀ (by norm_num)]; norm_num; ring
    rw [mul_comm, shift] at N
    rw [shift]
    refine nearest_of_sides N (by linarith [V1]) (by linarith [n1.2, n3.2, b3, s40.1, s40.2.2])
      (by linarith [n2.1, b1, s40.2.1]) (by linarith [n2.2, n3.2, b3, s40.2.1, s40.2.2]) fun z hz => ?_
    have t := side (s := (-126- (-2-(K:ℤ))).toNat) (by omega) hz
    rw [ite_eq_left c] at t
    have := side_scale (c := 4) (by norm_num) (both (2^135) 26 (by push_cast; norm_num) t)
    rw [Erf.half_eq, ← mul_div_assoc]
    generalize (z:ℝ)*2^(-126- (-2-(K:ℤ))).toNat = n at *
    have e : n/2^24 = n/2^26*4 := by rw [show (2:ℝ)^26 = 2^24*4 by norm_num]; field_simp
    rw [e]
    exact this
  · have b3 : 1/2 ≤ (kap:ℝ)/2^100*X := by
      have : (9657742:ℝ) ≤ M := by exact_mod_cast (by unfold cross at c; omega : 9657742 ≤ M)
      rw [kM, le_div_iff₀ (by positivity)]
      calc (1:ℝ)/2*2^123 = (2:ℝ)^122 := by norm_num
        _ ≤ (kap:ℝ)*9657742 := low
        _ ≤ (kap:ℝ)*M := by gcongr
    have shift (v : ℝ) : (2:ℝ)^(-(K:ℤ))*v = 2^(-1-(K:ℤ))*(v*2) := by
      rw [show (-1-(K:ℤ)) = -1 + -(K:ℤ) by ring, zpow_add₀ (by norm_num)]; norm_num; ring
    rw [mul_comm, shift] at N
    rw [shift]
    refine nearest_of_sides N (by linarith [n1.1, n3.1, b3, s40.1, s40.2.2]) (by linarith [V2])
      (by linarith [n2.1, n3.1, b3, s40.2.1, s40.2.2]) (by linarith [n2.2, b2, s40.2.1]) fun z hz => ?_
    have t := side (s := (-126- (-1-(K:ℤ))).toNat) (by omega) hz
    rw [ite_eq_right c] at t
    have := side_scale (c := 2) (by norm_num) (both (2^136) 25 (by push_cast; norm_num) t)
    rw [Erf.half_eq, ← mul_div_assoc]
    generalize (z:ℝ)*2^(-126- (-1-(K:ℤ))).toNat = n at *
    have e : n/2^24 = n/2^25*2 := by rw [show (2:ℝ)^25 = 2^24*2 by norm_num]; field_simp
    rw [e]
    exact this

/-- `log (1+t)` is `t` up to `t^2/2 + |t|^3/(1-|t|)`. -/
theorem log_linear {t : ℝ} (h : |t| < 1) : |log (1+t) - t| ≤ t^2/2 + |t|^3/(1-|t|) := by
  have s := abs_log_sub_add_sum_range_le (show |-t| < 1 by rwa [abs_neg]) 2
  rw [Finset.sum_range_succ, Finset.sum_range_one, abs_neg, sub_neg_eq_add] at s
  norm_num at s
  have e : log (1+t) - t = (-t + t^2/2 + log (1+t)) - t^2/2 := by ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (show 0 ≤ t^2/2 by positivity)]
  have : |-t + t^2/2 + log (1+t)| ≤ |t|^3/(1-|t|) := by
    convert s using 2
  linarith

/-- **The branch `0 < |x| < 2^-51`** rounds `log10 (1+x)` correctly. -/
theorem tiny_rounds {x : BitVec 32} (pos : 0 < x.toNat % 2^31) (lt : x.toNat % 2^31 < 0x26000000) :
    Rounds (logb 10 (1 + real x)) (tinyOf x) := by
  have ma : (x &&& 0x7fffffff#32).toNat = x.toNat % 2^31 := mag_eq x
  generalize hw : asif_mc_scale_df_pow2 (asif_df_mul_f log10eDF (Sincos.splitOf (x &&& 0x7fffffff#32)).1)
    (Sincos.splitOf (x &&& 0x7fffffff#32)).2 = w
  have tw : tinyOf x = (x &&& 0x80000000#32) ||| w := by rw [← hw]; rfl
  -- The magnitude.
  generalize ha : x &&& 0x7fffffff#32 = a at *
  have key : val a = |val x| := by
    have c := (val_code x).1
    have d := (val_code a).1
    have p := (val_code a).2.1 (by omega)
    rw [ma, Nat.mod_mod] at d
    rw [Int.abs_eq_natAbs]
    omega
  have ra : real a = |real x| := by
    unfold real
    rw [abs_div, abs_of_pos (show (0:ℝ) < 2^149 by positivity), ← Int.cast_abs, key]
  have a0 : 0 < real a := by
    rw [Atan.real_of_code (by omega)]
    have : 0 < value F.n a.toNat := by
      have := value_strict (show 0 < a.toNat by omega)
      rwa [show value F.n 0 = 0 by decide +kernel] at this
    positivity
  have a1 : real a < 1/2^51 := by
    rw [Atan.real_of_code (by omega)]
    have T : (value F.n a.toNat : ℝ) < value F.n 0x26000000 := by exact_mod_cast value_strict (by omega)
    rw [show value F.n 0x26000000 = 2^98 by decide +kernel, Nat.cast_pow, Nat.cast_ofNat] at T
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    calc (value F.n a.toNat : ℝ)*2^51 < 2^98*2^51 := by gcongr
      _ = _ := by norm_num
  obtain ⟨l2, -⟩ := Log10.ln10_bounds
  have L0 : 0 < log 10 := by linarith
  -- The value is `a*log10 e` up to about `a^2/2*log10 e`.
  have close {Y : ℝ} (hY : |Y*log 10 - real a| ≤ real a^2/2 + |real a|^3/(1-|real a|)) :
      |Y - 1/log 10*real a| ≤ 7*real a/2^56 := by
    rw [abs_of_pos a0] at hY
    have e : Y - 1/log 10*real a = (Y*log 10 - real a)/log 10 := by field_simp
    rw [e, abs_div, abs_of_pos L0, div_le_iff₀ L0]
    have q1 : real a^2/2 ≤ real a*(1/2^51)/2 := by
      rw [sq]; gcongr
    have q2 : real a^3/(1-real a) ≤ real a*(1/2^100) := by
      rw [div_le_iff₀ (by linarith)]
      have s : real a*real a ≤ 1/2^51*(1/2^51) := by gcongr
      have : real a^3 = real a*(real a*real a) := by ring
      rw [this]
      have : real a*(real a*real a) ≤ real a*(1/2^51*(1/2^51)) := by gcongr
      nlinarith
    have : 0 ≤ real a := a0.le
    nlinarith
  have sgn := (val_code x)
  by_cases neg : 2^31 ≤ x.toNat
  · -- `x = -a`.
    have rx : real x = -real a := by
      rw [ra, abs_of_neg]; ring
      unfold real
      have : val x < 0 := by
        have c := sgn.2.2 neg
        have : 0 < value F.n (x.toNat % 2^31) := by
          have := value_strict (show 0 < x.toNat % 2^31 from pos)
          rwa [show value F.n 0 = 0 by decide +kernel] at this
        omega
      have : (val x : ℝ) < 0 := by exact_mod_cast this
      exact div_neg_of_neg_of_pos this (by positivity)
    have v0 : logb 10 (1 + real x) < 0 := by
      rw [rx]; exact logb_neg (by norm_num) (by linarith) (by linarith)
    have N := tiny_nearest_of (a := a) (by omega) (by omega) (Y := -logb 10 (1 + real x)) (close (by
      rw [rx, logb, neg_mul, div_mul_cancel₀ _ L0.ne',
        show -log (1 + -real a) - real a = -(log (1 + -real a) - -real a) by ring, abs_neg]
      have := log_linear (t := -real a) (by rw [abs_neg, abs_of_pos a0]; linarith)
      rwa [abs_neg, neg_sq] at this))
    rw [hw] at N
    have s : x &&& 0x80000000#32 = 0x80000000#32 := by
      apply BitVec.eq_of_toNat_eq
      rw [sign_eq]
      have := x.isLt
      simp; omega
    have wl : w.toNat < 2^31 := by have := N.1; omega
    have o : (0x80000000#32 ||| w).toNat = 2^31 + w.toNat := or_eq_add (k := 31) wl (by decide)
    have m : (0x80000000#32 ||| w) &&& 0x7fffffff#32 = w := by
      apply BitVec.eq_of_toNat_eq
      rw [mag_eq, o]
      omega
    right
    rw [tw, s]
    exact ⟨v0, by omega, by rw [m]; exact N⟩
  · -- `x = a`.
    have rx : real x = real a := by
      rw [ra, abs_of_nonneg]
      unfold real
      have : 0 ≤ val x := sgn.2.1 (by omega)
      have : (0:ℝ) ≤ val x := by exact_mod_cast this
      positivity
    have v0 : 0 < logb 10 (1 + real x) := by
      rw [rx]; exact logb_pos (by norm_num) (by linarith)
    left
    refine ⟨v0, ?_⟩
    have N := tiny_nearest_of (a := a) (by omega) (by omega) (Y := logb 10 (1 + real x)) (close (by
      rw [rx, logb, div_mul_cancel₀ _ L0.ne']
      exact log_linear (by rw [abs_of_pos a0]; linarith)))
    rw [hw] at N
    have z : (x &&& 0x80000000#32) = 0#32 := by
      apply BitVec.eq_of_toNat_eq
      rw [sign_eq]
      simp; omega
    rw [tw, z, BitVec.zero_or]
    exact N

end AsIfReal.Log10p1
