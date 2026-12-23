import AsIfReal.TrigSincReduce
import AsIfReal.LgammaNeg
import AsIfReal.TgammaSine
import AsIfReal.StirlingPairs

/-!
The error of the main branch of `sincf` on `x = M/2^t`, `2^-5 ≤ x < 2^23`, `x` not an integer: the pair before the last
rounding is within `182*2^-48` (relative) of `sin(πx)/(πx)`. The sine of `π|r|` is `LgammaNeg.sine_near`, the
product `π*x` is `Rel.mulf`, the quotient `Rel.div` (`x ≥ 1/2`) or `div_low` below (`x < 1/2`).
-/

namespace AsIfReal.TrigSinc
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Alg AsIf.Sincos AsIf.TrigSinc AsIfReal.Softsign
open AsIfReal.Softplus (Rel)
open scoped Real

set_option maxRecDepth 10000

/-- `Rel.div` for a divisor down to `2^-40`, with a numerator near 1. -/
theorem div_low {r d : DF} {V D δ ε τ : ℝ} (hr : Rel r V δ) (hd : Rel d D ε) (d1 : δ ≤ 2^24) (e0 : 0 ≤ ε) (e1 : ε ≤ 2^12)
    (D0 : 1/2^40 ≤ D) (D1 : D ≤ 2^50) (lo : 1/15 ≤ |V|) (hi : |V| ≤ 3) (hτ : δ + ε + 7.1 ≤ τ) :
    Rel (asif_df_div r d) (V/D) τ := by
  obtain ⟨r1, r2⟩ := hr.hi d1
  have e2 : ε ≤ 2^24 := e1.trans (by norm_num)
  obtain ⟨s1, s2⟩ := hd.hi e2
  have Dp : 0 < D := lt_of_lt_of_le (by positivity) D0
  have ed := hd.err
  rw [abs_of_pos Dp] at s1 s2 ed
  have ed' : |dv d - D| ≤ 1/2^36*D := ed.trans (by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity); rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num at e1 ⊢; linarith)
  have hl := hd.lo e2
  rw [abs_of_pos Dp] at hl
  have pos : 0 < real d.hi := by
    have a := (abs_le.mp ed').1
    have b := (abs_le.mp hl).2
    unfold dv at a
    norm_num at a b; linarith
  rw [abs_of_pos pos] at s1 s2
  obtain ⟨o, -, e⟩ := AsIfReal.Stirling.df_div_low hr.ok hd.ok (by norm_num at s1 D0 ⊢; nlinarith) (by norm_num at s2 D1 ⊢; linarith)
    (by norm_num [-abs_nonneg] at *; linarith) (by norm_num [-abs_nonneg] at *; linarith)
  refine ⟨o, ?_⟩
  generalize asif_df_div r d = Z at *
  have E := hr.err
  have V0 := abs_nonneg V
  have a := abs_add_le (dv d*dv Z - dv r) (dv r - V)
  rw [sub_add_sub_cancel] at a
  have G : |dv d*dv Z - V| ≤ (δ + 7.05)/2^48*|V| := by
    rw [show (δ + 7.05)/2^48*|V| = δ/2^48*|V| + 7.05/2^48*|V| by ring]
    norm_num [-abs_nonneg] at *; linarith
  have δ0 : (δ + 7.05)/2^48 ≤ 1/2^23 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num at d1 ⊢; linarith
  have G' : |dv d*dv Z| ≤ (1 + 1/2^23)*|V| := by
    have := abs_near G
    have : (δ + 7.05)/2^48*|V| ≤ 1/2^23*|V| := by gcongr
    linarith
  have dl := (abs_le.mp ed').1
  have dp : (1 - 1/2^36)*D ≤ dv d := by linarith
  have dq : 0 < dv d := lt_of_lt_of_le (mul_pos (by norm_num) Dp) dp
  have Zb : |D*dv Z| ≤ (1 + 1/2^22)*|V| := by
    rw [abs_mul, abs_of_pos dq] at G'
    rw [abs_mul, abs_of_pos Dp]
    have a : (1 - 1/2^36)*D*|dv Z| ≤ dv d*|dv Z| := by gcongr
    have a : (1 - 1/2^36)*(D*|dv Z|) ≤ (1 + 1/2^23)*|V| := by linarith
    generalize D*|dv Z| = K at *
    norm_num [-abs_nonneg] at *; linarith
  have key : |D*dv Z - V| ≤ (δ + ε + 7.1)/2^48*|V| := by
    have b := abs_add_le (dv d*dv Z - V) ((D - dv d)*dv Z)
    rw [show dv d*dv Z - V + (D - dv d)*dv Z = D*dv Z - V by ring] at b
    have c : |(D - dv d)*dv Z| ≤ ε/2^48*((1 + 1/2^22)*|V|) := by
      rw [abs_mul, abs_sub_comm]
      calc |dv d - D| * |dv Z| ≤ ε/2^48*D*|dv Z| := by gcongr
        _ = ε/2^48*|D*dv Z| := by rw [abs_mul, abs_of_pos Dp]; ring
        _ ≤ _ := by gcongr
    have f : ε/2^48*((1 + 1/2^22)*|V|) ≤ ε/2^48*|V| + 0.04/2^48*|V| := by
      have : ε*(1/2^22) ≤ 0.04 := by norm_num at e1 ⊢; linarith
      calc _ = ε/2^48*|V| + ε*(1/2^22)/2^48*|V| := by ring
        _ ≤ _ := by gcongr
    rw [show (δ + ε + 7.1)/2^48*|V| = (δ + 7.05)/2^48*|V| + ε/2^48*|V| + 0.05/2^48*|V| by ring]
    norm_num [-abs_nonneg] at *; linarith
  rw [show dv Z - V/D = (D*dv Z - V)/D by field_simp, abs_div, abs_div, abs_of_pos Dp, ← mul_div_assoc]
  gcongr
  exact key.trans (by gcongr)

theorem word_real {t M : ℕ} (t1 : 1 ≤ t) (t2 : t ≤ 148) (m1 : 2^23 ≤ M) (m2 : M < 2^24) :
    finite (word t M) ∧ real (word t M) = M/2^t := by
  obtain ⟨-, f, -, v⟩ := word_spec t1 t2 m1 m2
  refine ⟨f, ?_⟩
  unfold real; rw [v]; push_cast
  rw [show ((2:ℝ)^149) = 2^(149-t)*2^t by rw [← pow_add]; congr 1; omega]; field_simp

/-- The sine bound of `LgammaNeg`, in one number. -/
theorem sine_rel {w : W} (f : finite w) (r0 : 1/2^24 ≤ real w) (r1 : real w ≤ 1/2) :
    Rel (asif_lgamma_sinpi_half_df w) (Real.sin (π*real w)) 172 ∧ 1/2^23 ≤ Real.sin (π*real w) := by
  obtain ⟨s, δ, rfl, δ0, R, s0, -, z⟩ := AsIfReal.Lgamma.sine_near f r0 r1
  refine ⟨R.mono ?_, s0⟩
  rcases z with ⟨a, b⟩ | ⟨a, -, b⟩ | ⟨-, b⟩
  · nlinarith
  · have : δ*Real.sin (π*real w) ≤ 172*Real.sin (π*real w) := by nlinarith
    exact le_of_mul_le_mul_right this (by linarith)
  · linarith

theorem pi_eq : piDF = ⟨0x40490fdb#32, 0xb3bbbd2e#32⟩ := rfl

/-- **The pair of the main branch.** For `x = M/2^t` not an integer, `mainOf` is the rounded sum of a pair within
`182*2^-48` of `sin(πx)/(πx)`. -/
theorem main_near {t M : ℕ} (t1 : 1 ≤ t) (t2 : t ≤ 28) (m1 : 2^23 ≤ M) (m2 : M < 2^24) (r0 : (M:ℤ) - nOf t M*2^t ≠ 0) :
    ∃ q : DF, mainOf t M = fadd q.hi q.lo ∧
      Rel q (Real.sin (π*(M/2^t))/(π*(M/2^t))) 182 := by
  have R := reduced t1 t2 m1 m2
  obtain ⟨n, hn⟩ : ∃ n : ℕ, nOf t M = n := ⟨(nOf t M).toNat, (Int.toNat_of_nonneg R.n0).symm⟩
  have half := R.half
  have fits := R.fits
  rw [hn] at r0 half fits
  obtain ⟨fx, vx⟩ := word_real (t := t) (M := M) t1 (by omega) m1 m2
  generalize hr : (M:ℤ) - n*2^t = r at r0 half fits
  have T : (0:ℝ) < 2^t := by positivity
  -- the word of `|r|`
  have cw := code_word (t := t) (a := r.natAbs) (by omega) fits (by omega)
  generalize ha : BitVec.ofNat 32 (codeOf 23 t r.natAbs) = w at cw
  have wr : real w = (r.natAbs : ℝ)/2^t := by
    unfold real; rw [cw.2.2]; push_cast
    rw [show ((2:ℝ)^149) = 2^(149-t)*2^t by rw [← pow_add]; congr 1; omega]; field_simp
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hab : ((r.natAbs : ℕ) : ℝ) = |(r:ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  have w1 : real w ≤ 1/2 := by
    rw [wr, div_le_iff₀ T]
    have : ((2*r.natAbs : ℕ) : ℝ) ≤ ((2^t : ℕ) : ℝ) := by exact_mod_cast half
    push_cast at this; linarith
  -- `x ≥ 1/2` or `n = 0`
  have big : t ≤ 24 ∨ (n = 0 ∧ r = M) := by
    by_cases c : t ≤ 24
    · exact .inl c
    · right
      have : n = 0 := by
        by_contra c'
        have n1 : (1:ℤ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr c'
        have p : (2:ℤ)^25 ≤ 2^t := pow_le_pow_right₀ (by norm_num) (by omega)
        have : (2:ℤ)^t ≤ n*2^t := by nlinarith
        have : (2^24 : ℤ) ≤ 2^t/2 := by omega
        omega
      subst this
      exact ⟨rfl, by rw [← hr]; ring⟩
  have w0 : 1/2^24 ≤ real w := by
    rw [wr, le_div_iff₀ T]
    rcases big with c | ⟨-, e⟩
    · have : (1:ℝ) ≤ r.natAbs := by exact_mod_cast (show 1 ≤ r.natAbs by omega)
      have : (2:ℝ)^t ≤ 2^24 := pow_le_pow_right₀ (by norm_num) c
      calc 1/2^24*(2:ℝ)^t ≤ 1/2^24*2^24 := by gcongr
        _ ≤ _ := by norm_num; linarith
    · have : r.natAbs = M := by rw [e]; rfl
      rw [this]
      have : (2:ℝ)^23 ≤ M := by exact_mod_cast m1
      have : (2:ℝ)^t ≤ 2^28 := pow_le_pow_right₀ (by norm_num) t2
      nlinarith
  obtain ⟨S, s0⟩ := sine_rel cw.1 w0 w1
  -- the sign
  have sx : Real.sin (π*(M/2^t)) = cond ((n % 2 == 1) != decide (r < 0)) (-1) 1 * Real.sin (π*real w) := by
    have e : π*((M:ℝ)/2^t) = π*((r:ℝ)/2^t) + n*π := by
      have : (r:ℝ) = M - n*2^t := by rw [← hr]; push_cast; ring
      rw [this]; field_simp; ring
    rw [e, Real.sin_add_nat_mul_pi, wr, hab]
    rcases Nat.mod_two_eq_zero_or_one n with p | p <;> rcases lt_or_ge r 0 with s | s
    · have : (-1:ℝ)^n = 1 := by rw [← Nat.mod_add_div n 2, pow_add, pow_mul, p]; norm_num
      rw [this, abs_of_neg (by exact_mod_cast s), p, decide_eq_true s]
      rw [show π*((-(r:ℝ))/2^t) = -(π*((r:ℝ)/2^t)) by ring, Real.sin_neg]; simp
    · have : (-1:ℝ)^n = 1 := by rw [← Nat.mod_add_div n 2, pow_add, pow_mul, p]; norm_num
      rw [this, abs_of_nonneg (by exact_mod_cast s), p, decide_eq_false (by omega)]; simp
    · have : (-1:ℝ)^n = -1 := by rw [← Nat.mod_add_div n 2, pow_add, pow_mul, p]; norm_num
      rw [this, abs_of_neg (by exact_mod_cast s), p, decide_eq_true s]
      rw [show π*((-(r:ℝ))/2^t) = -(π*((r:ℝ)/2^t)) by ring, Real.sin_neg]; simp
    · have : (-1:ℝ)^n = -1 := by rw [← Nat.mod_add_div n 2, pow_add, pow_mul, p]; norm_num
      rw [this, abs_of_nonneg (by exact_mod_cast s), p, decide_eq_false (by omega)]; simp
  have S' : Rel (cond ((n % 2 == 1) != decide (r < 0)) (⟨fneg (asif_lgamma_sinpi_half_df w).hi, fneg (asif_lgamma_sinpi_half_df w).lo⟩ : DF)
      (asif_lgamma_sinpi_half_df w)) (Real.sin (π*(M/2^t))) 172 := by
    rw [sx]
    cases (n % 2 == 1) != decide (r < 0)
    · simpa using S
    · have := S.neg; simpa using this
  obtain ⟨sv, hsv⟩ : ∃ sv : DF, cond ((n % 2 == 1) != decide (r < 0)) (⟨fneg (asif_lgamma_sinpi_half_df w).hi,
      fneg (asif_lgamma_sinpi_half_df w).lo⟩ : DF) (asif_lgamma_sinpi_half_df w) = sv := ⟨_, rfl⟩
  rw [hsv] at S'
  -- the divisor
  have xr : (0:ℝ) < M/2^t := by positivity
  have x0 : 1/2^5 ≤ (M:ℝ)/2^t := by
    rw [le_div_iff₀ T]
    have : (2:ℝ)^23 ≤ M := by exact_mod_cast m1
    have : (2:ℝ)^t ≤ 2^28 := pow_le_pow_right₀ (by norm_num) t2
    nlinarith
  have x1 : (M:ℝ)/2^t ≤ 2^23 := by
    rw [div_le_iff₀ T]
    have : (M:ℝ) ≤ 2^24 := by exact_mod_cast m2.le
    have : (2:ℝ)^1 ≤ 2^t := pow_le_pow_right₀ (by norm_num) t1
    nlinarith
  have g := Real.pi_gt_three
  have l := Real.pi_lt_four
  have Dl : 3/2^5 ≤ π*(M/2^t) := by nlinarith
  have Dh : π*(M/2^t) ≤ 2^25 := by nlinarith
  have den := AsIfReal.Tgamma.pi_rel.mulf fx (Q := real (word t M)) (ε := 0) (by rw [_root_.sub_self, abs_zero, zero_div, zero_mul])
    (by norm_num) (by norm_num) (by norm_num) (by rw [vx, abs_of_pos (by positivity)]; linarith)
    (by rw [vx, abs_of_pos (by positivity)]; linarith) (τ := 2.31) (by norm_num)
  rw [vx, ← pi_eq] at den
  -- the sine is not small
  have sa : |Real.sin (π*(M/2^t))| = Real.sin (π*real w) := by
    rw [sx]; cases (n % 2 == 1) != decide (r < 0) <;> simp [abs_of_pos (lt_of_lt_of_le (by positivity) s0)]
  have sin1 : Real.sin (π*real w) ≤ 1 := Real.sin_le_one _
  refine ⟨asif_df_div sv (asif_df_mul_f piDF (word t M)), ?_, ?_⟩
  · unfold mainOf; simp only [hn, Int.toNat_natCast]; rw [hr, ha, hsv]
  rcases big with c | ⟨n0, e⟩
  · have D6 : 0.6 ≤ π*(M/2^t) := by
      have : (1:ℝ)/2 ≤ M/2^t := by
        rw [le_div_iff₀ T]
        have : (2:ℝ)^23 ≤ M := by exact_mod_cast m1
        have : (2:ℝ)^t ≤ 2^24 := pow_le_pow_right₀ (by norm_num) c
        nlinarith
      nlinarith
    exact (S'.div den (by norm_num) (by norm_num) (by norm_num) D6 (by linarith) (by rw [sa]; linarith)
      (by rw [sa]; linarith) (by norm_num)).1
  · -- `x < 1/2`: the sine is at least `sin(π/32)`
    have wx : real w = M/2^t := by
      rw [wr, show r.natAbs = M by rw [e]; rfl]
    have sl : 1/15 ≤ Real.sin (π*real w) := by
      rw [wx]
      have q0 : 0 < π*(M/2^t) := by positivity
      have q1 : π*(M/2^t) ≤ π/2 := by
        have : (M:ℝ)/2^t ≤ 1/2 := by rw [← wx]; exact w1
        nlinarith
      have q2 : 3/32 ≤ π*(M/2^t) := by nlinarith
      generalize π*(M/2^t) = y at q0 q1 q2
      by_cases c : y ≤ 1
      · have s := Real.sin_gt_sub_cube q0
        have h2 : y*y ≤ 1 := by nlinarith
        have : y^3 ≤ y := by rw [show y^3 = y*(y*y) by ring]; nlinarith
        linarith
      · have := Real.mul_le_sin q0.le q1
        have : 2/π*y ≥ 2/π := by
          have : 0 < 2/π := by positivity
          nlinarith
        have : 2/π ≥ 2/4 := by gcongr
        linarith
    exact div_low S' den (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith) (by rw [sa]; exact sl)
      (by rw [sa]; linarith) (by norm_num)

end AsIfReal.TrigSinc
