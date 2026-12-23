import AsIfReal.Erff
import AsIf.MathCore.ErfInvTiny

/-! The linear range of `erfinvf`. The proof follows the one of `erff`, with the constant `√π/2`. -/

namespace AsIfReal.ErfInv
open AsIf AsIf.Erf AsIf.ErfInv AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIf.Poly Real Softsign AsIfReal.Erf

set_option maxRecDepth 10000
set_option exponentiation.threshold 20000

/-- The branch for `a < 2^-25`. -/
def iTinyOf (a : W) : W := asif_mc_scale_df_pow2 (asif_df_mul_f halfSpi (AsIf.Sincos.splitOf a).1) (AsIf.Sincos.splitOf a).2

/-- `√π/2` between two numbers. -/
theorem spi_between {l h : ℝ} (h0 : 0 ≤ h) (hl : (2*l)^2 ≤ 3.14159265358979323846) (hh : 3.14159265358979323847 ≤ (2*h)^2) :
    l ≤ √π/2 ∧ √π/2 ≤ h := by
  have p1 := pi_gt_d20
  have p2 := pi_lt_d20
  have a : 2*l ≤ √π := le_sqrt_of_sq_le (by linarith)
  have b : √π ≤ 2*h := sqrt_le_iff.mpr ⟨by linarith, by linarith⟩
  constructor <;> linarith

theorem spi_low : 0.886 ≤ √π/2 := (spi_between (h := 1) (by norm_num) (by norm_num) (by norm_num)).1
theorem spi_high : √π/2 ≤ 0.8863 := (spi_between (l := 0) (by norm_num) (by norm_num) (by norm_num)).2

/-- `rho/2^98` is the inverse of `2/√π`. -/
theorem rho_near : |√π/2 - rho/2^98| ≤ 1/2^96 := by
  have k := abs_le.mp kappa_near
  have one : √π/2*(2/√π) = 1 := by
    have : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
    field_simp
  have lo := spi_low
  have hi := spi_high
  have c1 : ((2^196 : ℕ) : ℝ) ≤ ((rho*kappa + 2^98 : ℕ) : ℝ) := by exact_mod_cast (by decide +kernel : 2^196 ≤ rho*kappa + 2^98)
  have c2 : ((rho*kappa : ℕ) : ℝ) ≤ ((2^196 + 2^98 : ℕ) : ℝ) := by exact_mod_cast (by decide +kernel : rho*kappa ≤ 2^196 + 2^98)
  push_cast at c1 c2
  obtain ⟨R, hR⟩ : ∃ R, R = (rho:ℝ)/2^98 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = (kappa:ℝ)/2^98 := ⟨_, rfl⟩
  have e : R*T = (rho:ℝ)*kappa/2^196 := by rw [hR, hT, div_mul_div_comm]; norm_num
  have r0 : 0 ≤ R := by rw [hR]; positivity
  have r1 : R ≤ 0.89 := by
    rw [hR, div_le_iff₀ (by positivity)]
    have : ((100*rho : ℕ) : ℝ) ≤ ((89*2^98 : ℕ) : ℝ) := by exact_mod_cast (by decide +kernel : 100*rho ≤ 89*2^98)
    push_cast at this; norm_num at *; linarith
  have a1 : 1 - 1/2^98 ≤ R*T := by rw [e, le_div_iff₀ (by positivity)]; norm_num at *; linarith
  have a2 : R*T ≤ 1 + 1/2^98 := by rw [e, div_le_iff₀ (by positivity)]; norm_num at *; linarith
  rw [← hT] at k
  rw [← hR]
  generalize √π/2 = h at *
  generalize 2/√π = κ at *
  -- `h - R = h*(1 - R*κ)`
  have b1 : |1 - R*κ| ≤ 1/2^98 + 0.89*(1/2^97) := by
    have t := abs_add_le (1 - R*T) (-(R*(κ - T)))
    rw [show 1 - R*T + -(R*(κ - T)) = 1 - R*κ by ring, abs_neg, abs_mul, abs_of_nonneg r0] at t
    have u : |1 - R*T| ≤ 1/2^98 := by rw [abs_le]; constructor <;> linarith
    have v : R*|κ - T| ≤ 0.89*(1/2^97) := by gcongr; exact abs_le.mpr k
    linarith
  rw [show h - R = h*(1 - R*κ) by linear_combination R*one, abs_mul, abs_of_nonneg (by linarith)]
  calc h*|1 - R*κ| ≤ 0.8863*(1/2^98 + 0.89*(1/2^97)) := by gcongr
    _ ≤ _ := by norm_num

theorem spi_ok : Ok halfSpi ∧ 0.8862 ≤ real halfSpi.hi ∧ real halfSpi.hi ≤ 0.8863 ∧ |dv halfSpi - √π/2| ≤ 1/2^50 := by
  have r1 : real halfSpi.hi = 14868421/2^24 := by
    unfold real; rw [show val halfSpi.hi = 14868421*2^125 by decide +kernel]; push_cast; norm_num
  have r2 : real halfSpi.lo = -(14987529/2^49) := by
    unfold real; rw [show val halfSpi.lo = -(14987529*2^100) by decide +kernel]; push_cast; norm_num
  have d : dv halfSpi = 14868421/2^24 - 14987529/2^49 := by unfold dv; rw [r1, r2]; ring
  have b := spi_between (l := dv halfSpi - 1/2^50) (h := dv halfSpi + 1/2^50) (by rw [d]; norm_num)
    (by rw [d]; norm_num) (by rw [d]; norm_num)
  refine ⟨⟨by unfold finite; decide +kernel, by unfold finite; decide +kernel, ?_⟩, by rw [r1]; norm_num, by rw [r1]; norm_num, ?_⟩
  · rw [r1, r2, abs_neg, abs_of_pos (by norm_num), abs_of_pos (by norm_num)]; norm_num
  · rw [abs_le]; constructor <;> linarith [b.1, b.2]

/-- The unrounded product, for a significand `M/2^23` between 1 and 2. -/
theorem iTiny_product {M : ℕ} (m1 : 2^23 ≤ M) (m2 : M < 2^24) : Exp.Pair (iProd M).hi (iProd M).lo ∧
    |dv (iProd M) - √π/2*(M/2^23)| ≤ 20800/2^60 := by
  obtain ⟨fq, vq⟩ := AsIf.Sincos.val_one (x := BitVec.ofNat 32 (0x3f800000 + (M - 2^23))) (M := M)
    (by rw [BitVec.toNat_ofNat]; omega) m1 m2
  change Exp.Pair (asif_df_mul_f halfSpi _).hi (asif_df_mul_f halfSpi _).lo ∧ |dv (asif_df_mul_f halfSpi _) - _| ≤ _
  generalize BitVec.ofNat 32 (0x3f800000 + (M - 2^23)) = q at *
  have mR : (2:ℝ)^23 ≤ M := by exact_mod_cast m1
  have mR' : (M:ℝ) ≤ 2^24 := by exact_mod_cast m2.le
  have rq : real q = M/2^23 := by
    unfold real
    rw [vq, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, show (2:ℝ)^149 = 2^126*2^23 by norm_num]
    field_simp
  have q1 : 1 ≤ real q := by rw [rq, le_div_iff₀ (by positivity)]; linarith
  have q2 : real q ≤ 2 := by rw [rq, div_le_iff₀ (by positivity)]; linarith
  obtain ⟨ok, h1, h2, h3⟩ := spi_ok
  generalize halfSpi = c at *
  have m : |real c.hi*real q| = real c.hi*real q := abs_of_pos (by positivity)
  have b1 : 0.8862*1 ≤ real c.hi*real q := by gcongr
  have b2 : real c.hi*real q ≤ 0.8863*2 := by gcongr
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
  have t := abs_add_le (dv P - dv c*real q) ((dv c - √π/2)*real q)
  rw [show dv P - dv c*real q + (dv c - √π/2)*real q = dv P - √π/2*real q by ring, abs_mul (dv c - √π/2),
    abs_of_pos (show 0 < real q by linarith)] at t
  have k : |dv c - √π/2| * real q ≤ 1/2^50*2 := by gcongr
  norm_num [-abs_mul] at *; linarith

theorem side_double {V w m : ℝ} {z : ℤ} (h : SameSide V w m z) : SameSide (2*V) (2*w) (2*m) z := by
  unfold SameSide at *
  rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, ⟨c, b⟩ | ⟨c, b⟩⟩
  · exact .inl ⟨by linarith, by linarith⟩
  · exact .inr (.inl ⟨by linarith, by linarith⟩)
  · exact .inr (.inr ⟨by rw [a], .inl ⟨c, by linarith⟩⟩)
  · exact .inr (.inr ⟨by rw [a], .inr ⟨c, by linarith⟩⟩)

/-- **The tiny branch** rounds `√π/2*x`, and a value `Y` that is close enough to it lies on the same side of every midpoint. -/
theorem iTiny_nearest_of {a : BitVec 32} (n0 : 0 < a.toNat) (h : a.toNat < 0x33000000) {Y : ℝ}
    (hY : |Y - √π/2*real a| ≤ 25*real a/2^56) : Nearest Y (iTinyOf a) := by
  obtain ⟨M, K, m1, m2, k26, k149, q, k, v⟩ := AsIf.Sincos.split_spec n0 h
  have r : real a = (M:ℝ)/2^(23+K) := by
    rw [Atan.real_of_code (by omega), div_eq_div_iff (by positivity) (by positivity), pow_add,
      show (2:ℝ)^149 = 2^126*2^23 by norm_num]
    have v' : (value F.n a.toNat : ℝ)*2^K = M*2^126 := by exact_mod_cast v
    linear_combination (2:ℝ)^23*v'
  have e : iTinyOf a = asif_mc_scale_df_pow2 (iProd M) (AsIf.Sincos.splitOf a).2 := by
    unfold iTinyOf iProd
    rw [← q, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [e]
  obtain ⟨pair, near⟩ := iTiny_product m1 m2
  have mR : (2:ℝ)^23 ≤ M := by exact_mod_cast m1
  have mR' : (M:ℝ) ≤ 2^24 := by exact_mod_cast m2.le
  obtain ⟨X, hX⟩ : ∃ X, X = (M:ℝ)/2^23 := ⟨_, rfl⟩
  have X1 : 1 ≤ X := by rw [hX, le_div_iff₀ (by positivity)]; linarith
  have X2 : X ≤ 2 := by rw [hX, div_le_iff₀ (by positivity)]; linarith
  have xX : real a = X/2^K := by rw [r, hX, pow_add]; field_simp
  -- The exact value, scaled.
  obtain ⟨w, hw⟩ : ∃ w, w = Y*2^K := ⟨_, rfl⟩
  have F2 : Y = (2:ℝ)^(-(K:ℤ))*w := by rw [hw, zpow_neg, zpow_natCast]; field_simp
  have c1 := spi_low
  have c2 := spi_high
  have series : |w - √π/2*X| ≤ 50/2^56 := by
    have e : w - √π/2*X = (Y - √π/2*real a)*2^K := by rw [hw, xX]; field_simp
    rw [e, abs_mul, abs_of_pos (show (0:ℝ) < 2^K by positivity)]
    calc |Y - √π/2*real a| * 2^K ≤ 25*real a/2^56*2^K := by gcongr
      _ = 25*X/2^56 := by rw [xX]; field_simp
      _ ≤ 25*2/2^56 := by gcongr
      _ = _ := by norm_num
  have kap := rho_near
  have rateR : ((iRate*M : ℕ) : ℝ)/2^161 = rho/2^98*X := by
    unfold iRate; push_cast; rw [hX, show (2:ℝ)^161 = 2^98*2^23*2^40 by norm_num]; field_simp; norm_num
  have kX : |√π/2*X - rho/2^98*X| ≤ 1/2^95 := by
    rw [← sub_mul, abs_mul, abs_of_pos (show 0 < X by linarith)]
    calc |√π/2 - rho/2^98| * X ≤ 1/2^96*2 := by gcongr
      _ = _ := by norm_num
  rw [← hX] at near
  -- The integers of the check.
  have VI : dv (iProd M) = (((val (iProd M).hi + val (iProd M).lo)*2^12 : ℤ) : ℝ)/2^161 := by
    unfold dv real; push_cast; rw [show (2:ℝ)^161 = 2^149*2^12 by norm_num]; field_simp; ring
  have side := fun {s : ℕ} (hs : s < 160) {z : ℤ} (hz : z % 2 = 1) => iTiny_side m1 m2 (by
    have t := abs_add_le (dv (iProd M) - √π/2*X) (√π/2*X - rho/2^98*X)
    rw [show dv (iProd M) - √π/2*X + (√π/2*X - rho/2^98*X) = dv (iProd M) - rho/2^98*X by ring] at t
    have u := (t.trans (add_le_add near kX)).trans (show (20800:ℝ)/2^60 + 1/2^95 ≤ 20902*2^101/2^161 by norm_num)
    rw [← rateR, VI, ← sub_div, abs_div, abs_of_pos (show (0:ℝ) < 2^161 by positivity),
      div_le_div_iff_of_pos_right (by positivity)] at u
    have u : |(val (iProd M).hi + val (iProd M).lo)*2^12 - ((iRate*M : ℕ) : ℤ)| ≤ 20902*2^101 := by exact_mod_cast u
    rw [Int.abs_eq_natAbs] at u
    exact_mod_cast u) hs hz
  have n1 := abs_le.mp near
  have n2 := abs_le.mp series
  have n3 := abs_le.mp kX
  have b1 : 0.886*1 ≤ √π/2*X := by gcongr
  have b2 : √π/2*X ≤ 0.8863*2 := by gcongr
  have sumV : realPair (iProd M) = dv (iProd M) := rfl
  have V1 : (0.88:ℝ) ≤ dv (iProd M) := by norm_num at *; linarith
  have V2 : dv (iProd M) ≤ 1.78 := by norm_num at *; linarith
  have N := nearest_scaled (h := (iProd M).hi) (l := (iProd M).lo) (k := (AsIf.Sincos.splitOf a).2) pair
    (by
      have : ((2^147 : ℤ) : ℝ) ≤ ((val (iProd M).hi + val (iProd M).lo : ℤ) : ℝ) := by
        have : dv (iProd M)*2^149 = ((val (iProd M).hi + val (iProd M).lo : ℤ) : ℝ) := by
          unfold dv real; push_cast; field_simp
        rw [← this]; push_cast; norm_num at *; linarith
      exact_mod_cast this)
    (by
      have : ((val (iProd M).hi + val (iProd M).lo : ℤ) : ℝ) ≤ ((2^151 : ℤ) : ℝ) := by
        have : dv (iProd M)*2^149 = ((val (iProd M).hi + val (iProd M).lo : ℤ) : ℝ) := by
          unfold dv real; push_cast; field_simp
        rw [← this]; push_cast; norm_num at *; linarith
      exact_mod_cast this) (by rw [k]; omega) (by rw [k]; omega)
  rw [k] at N
  change Nearest (dv (iProd M)*(2:ℝ)^(-(K:ℤ))) (asif_mc_scale_df_pow2 (iProd M) _) at N
  -- Both sides of every midpoint.
  have both (H : ℤ) (h : ℕ) (hH : (H:ℝ) = 2^161/2^h) {s : ℕ} {z : ℤ}
      (t : TinySide ((val (iProd M).hi + val (iProd M).lo)*2^12) (iRate*M : ℕ) H s z) :
      SameSide (dv (iProd M)) w (z*2^s/2^h) z := by
    have scale (c : ℤ) : (z:ℝ)*2^s/2^h = ((z*2^s*H : ℤ) : ℝ)/2^161 := by
      push_cast; rw [hH]; field_simp
    have P0 : (0:ℝ) < 2^161 := by positivity
    have close : |w - ((iRate*M : ℕ) : ℝ)/2^161| < 2^111/2^161 := by
      rw [rateR, abs_lt]; constructor <;> norm_num at * <;> linarith
    have close := abs_lt.mp close
    unfold SameSide
    rw [scale 0, VI]
    rcases t with ⟨t1, t2⟩ | ⟨t1, t2⟩ | ⟨t1, t2, t3⟩
    · left
      have t1 : ((z*2^s*H : ℤ) : ℝ) < (((val (iProd M).hi + val (iProd M).lo)*2^12 : ℤ) : ℝ) := by exact_mod_cast t1
      have t2 : ((z*2^s*H : ℤ) : ℝ) + 2^111 ≤ ((iRate*M : ℕ) : ℝ) := by exact_mod_cast t2
      refine ⟨div_lt_div_of_pos_right t1 P0, ?_⟩
      have := div_le_div_of_nonneg_right t2 P0.le
      rw [add_div] at this; linarith [close.1]
    · right; left
      have t1 : (((val (iProd M).hi + val (iProd M).lo)*2^12 : ℤ) : ℝ) < ((z*2^s*H : ℤ) : ℝ) := by exact_mod_cast t1
      have t2 : ((iRate*M : ℕ) : ℝ) + 2^111 ≤ ((z*2^s*H : ℤ) : ℝ) := by exact_mod_cast t2
      refine ⟨div_lt_div_of_pos_right t1 P0, ?_⟩
      have := div_le_div_of_nonneg_right t2 P0.le
      rw [add_div] at this; linarith [close.2]
    · right; right
      have t3 : ((iRate*M : ℕ) : ℝ) + 2^111 ≤ ((z*2^s*H : ℤ) : ℝ) := by exact_mod_cast t3
      refine ⟨by rw [t1], .inr ⟨t2, ?_⟩⟩
      have := div_le_div_of_nonneg_right t3 P0.le
      rw [add_div] at this; linarith [close.2]
  have top : (rho:ℝ)*9465530 ≤ 2^121 := by exact_mod_cast (by decide +kernel : rho*9465530 ≤ 2^121)
  have low : (2:ℝ)^121 ≤ rho*9465531 := by exact_mod_cast (by decide +kernel : 2^121 ≤ rho*9465531)
  have kM : (rho:ℝ)/2^98*X = rho*M/2^121 := by rw [hX, show (2:ℝ)^121 = 2^98*2^23 by norm_num]; field_simp
  have K0 : (0:ℝ) < rho := by exact_mod_cast (by decide +kernel : 0 < rho)
  rw [F2]
  by_cases c : M < iCross
  · have b3 : (rho:ℝ)/2^98*X ≤ 1 := by
      have : (M:ℝ) ≤ 9465530 := by exact_mod_cast (by unfold iCross at c; omega : M ≤ 9465530)
      rw [kM, div_le_iff₀ (by positivity)]
      calc (rho:ℝ)*M ≤ rho*9465530 := by gcongr
        _ ≤ 2^121 := top
        _ = _ := by norm_num
    have shift (v : ℝ) : (2:ℝ)^(-(K:ℤ))*v = 2^(-1-(K:ℤ))*(2*v) := by
      rw [show (-1-(K:ℤ)) = -1 + -(K:ℤ) by ring, zpow_add₀ (by norm_num), zpow_neg_one]; ring
    rw [mul_comm, shift] at N
    rw [shift]
    refine nearest_of_sides N (by norm_num at *; linarith) (by norm_num at *; linarith) (by norm_num at *; linarith)
      (by norm_num at *; linarith) fun z hz => ?_
    have t := side (s := (-126- (-1-(K:ℤ))).toNat) (by omega) hz
    rw [ite_eq_left c] at t
    have := both (2^136) 25 (by push_cast; norm_num) t
    rw [Erf.half_eq, ← mul_div_assoc]
    generalize (z:ℝ)*2^(-126- (-1-(K:ℤ))).toNat = n at *
    have e : n/2^24 = 2*(n/2^25) := by rw [show (2:ℝ)^25 = 2^24*2 by norm_num]; field_simp
    rw [e]
    exact side_double this
  · have b3 : 1 ≤ (rho:ℝ)/2^98*X := by
      have : (9465531:ℝ) ≤ M := by exact_mod_cast (by unfold iCross at c; omega : 9465531 ≤ M)
      rw [kM, le_div_iff₀ (by positivity)]
      calc (1:ℝ)*2^121 = (2:ℝ)^121 := by norm_num
        _ ≤ (rho:ℝ)*9465531 := low
        _ ≤ (rho:ℝ)*M := by gcongr
    rw [mul_comm] at N
    refine nearest_of_sides N (by norm_num at *; linarith) (by norm_num at *; linarith) (by norm_num at *; linarith)
      (by norm_num at *; linarith) fun z hz => ?_
    have t := side (s := (-126- -(K:ℤ)).toNat) (by omega) hz
    rw [ite_eq_right c] at t
    have := both (2^137) 24 (by push_cast; norm_num) t
    rwa [Erf.half_eq, ← mul_div_assoc]

end AsIfReal.ErfInv
