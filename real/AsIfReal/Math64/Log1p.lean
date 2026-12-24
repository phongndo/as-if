import AsIfReal.Math64.Expm1
import AsIfReal.Math64.Expm1Core
import AsIfReal.Math64.HyperParts
import AsIfReal.Math64.Log1pRatio
import AsIfReal.Math64.LogDd

/-!
**`as_if_log1p_cr` rounds `ln(1 + x)` correctly for every binary64 `x`**: `log1p_correct` for the
finite ones above -1 but the zeros, and `log1p_every` for all words.
-/

namespace AsIfReal.Math64.Log1p
open AsIf AsIf.Grid AsIf.Math64 AsIf.Float64 Real DdRound HyperNear HyperParts

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

variable {x : W64}

/-! The size of the logarithm -/

/-- Next to 0. -/
theorem near_id {v : ℝ} (h : |v| ≤ 1/2^7) : |log (1 + v) - v| ≤ 0.52*|v|^2 := by
  have a := LogCore.log_series h
  have b := LogCore.series_size h
  have p : |v|^11 ≤ |v|^2*0.001 := by
    calc |v|^11 = |v|^2*|v|^9 := by ring
      _ ≤ |v|^2*(1/2^7)^9 := by gcongr
      _ ≤ _ := by gcongr; norm_num
  have q : 0 ≤ |v|^2 := by positivity
  have := (abs_add_le _ _).trans (add_le_add a b)
  rw [show log (1+v) - (v - v^2/2 + v^3*LogCore.tail v) + (v - v^2/2 + v^3*LogCore.tail v - v) =
    log (1+v) - v by ring] at this
  refine this.trans ?_
  generalize |v|^11 = y at *
  generalize |v|^2 = z at *
  linarith

/-- From both sides, for a number above -1. -/
theorem sizes {v : ℝ} (h : -1 < v) : v/(1+v) ≤ log (1+v) ∧ log (1+v) ≤ v := by
  have p : 0 < 1 + v := by linarith
  refine ⟨?_, by linarith [log_le_sub_one_of_pos p]⟩
  rw [show v/(1+v) = 1 - (1+v)⁻¹ by field_simp; ring]
  exact one_sub_inv_le_log_of_pos p

/-- The logarithm has the sign of its argument. -/
theorem sign (h : -1 < real64 x) (nz : real64 x ≠ 0) : 0 < |log (1 + real64 x)| ∧
    log (1 + real64 x) =
      cond (SineSign.isNeg x) (-|log (1 + real64 x)|) |log (1 + real64 x)| := by
  have p := abs_pos.mpr nz
  have s := SineSign.real_sign x
  cases e : SineSign.isNeg x <;> rw [e] at s
  · rw [Bool.cond_false] at s ⊢
    have : 0 < log (1 + real64 x) := log_pos (by linarith)
    rw [abs_of_pos this]
    exact ⟨this, rfl⟩
  · rw [Bool.cond_true] at s ⊢
    have := (sizes h).2
    rw [abs_of_neg (by linarith)]
    exact ⟨by linarith, by ring⟩

/-- A finite word above -1 is at least `2^-53` above it. -/
theorem above (h : -1 < real64 x) : 1/2^53 ≤ 1 + real64 x := by
  rcases le_or_gt 0 (real64 x) with p | n
  · linarith [show (1:ℝ)/2^53 ≤ 1 by norm_num]
  · have ab : real64 (dabs x) = |real64 x| := real64_dabs x
    rw [abs_of_neg n] at ab
    have l := (ExpStep.border (x := dabs x) (c := 0x3fefffffffffffff#64)
      (d := 0x3ff0000000000000#64) (by decide) (by decide)).1 (by
        rw [ab, LogRound.real64_one]; linarith)
    rw [ab, ExpCore.const (c := 0x3fefffffffffffff#64) (m := 0x1fffffffffffff) (k := 1021)
      (n := 53) (by decide +kernel) (by norm_num)] at l
    norm_num at l ⊢
    linarith

/-- The largest numbers. -/
theorem finite_le (fx : finite x) : |real64 x| ≤ 2^1024 := by
  obtain ⟨m, e, hx, hm, -, he, -⟩ := mantissa fx
  have hm : |(m:ℝ)| ≤ 2^53 := by exact_mod_cast hm.le
  have pos : (0:ℝ) < 2^e := zpow_pos (by norm_num) e
  rw [hx, abs_mul, abs_of_pos pos]
  calc |(m:ℝ)| * 2^e ≤ 2^53 * 2^(971:ℤ) := by
        gcongr
        norm_num
    _ = 2^1024 := by
        rw [show (971:ℤ) = ((971:ℕ):ℤ) from rfl, zpow_natCast, ← pow_add]

/-- The largest results. -/
theorem most (fx : finite x) (h : -1 < real64 x) : |log (1 + real64 x)| ≤ 711 := by
  have p : 0 < 1 + real64 x := by linarith
  have l := above h
  obtain ⟨L1, L2⟩ := ExpTable.ln2_bounds
  rw [abs_le]
  constructor
  · have := log_le_log (by positivity) l
    rw [one_div, log_inv, log_pow] at this
    push_cast at this
    linarith
  · have : 1 + real64 x ≤ 2^1025 := by
      have u := (le_abs_self _).trans (finite_le fx)
      have : (1:ℝ) ≤ 2^1024 := one_le_pow₀ (by norm_num)
      rw [pow_succ]
      linarith
    have := log_le_log p this
    rw [log_pow] at this
    push_cast at this
    linarith

/-! The pair -/

theorem c7 : finite 0x3f80000000000000#64 ∧ real64 0x3f80000000000000#64 = 1/2^7 := by
  obtain ⟨f, e⟩ := real64_power (w := 0x3f80000000000000#64) (b := 1016) (by decide)
    (by norm_num) (by norm_num)
  exact ⟨f, by rw [e]; norm_num⟩

theorem c800 : finite 0x71f0000000000000#64 ∧ real64 0x71f0000000000000#64 = 2^800 := by
  obtain ⟨f, e⟩ := real64_power (w := 0x71f0000000000000#64) (b := 1823) (by decide)
    (by norm_num) (by norm_num)
  exact ⟨f, by rw [e, show ((1823:ℕ):ℤ) - 1023 = ((800:ℕ):ℤ) by norm_num, zpow_natCast]⟩

theorem quarter : finite 0x3fd0000000000000#64 ∧ real64 0x3fd0000000000000#64 = 1/4 := by
  obtain ⟨f, e⟩ := real64_power (w := 0x3fd0000000000000#64) (b := 1021) (by decide)
    (by norm_num) (by norm_num)
  exact ⟨f, by rw [e]; norm_num⟩

/-- What the three ways to the logarithm have in common. -/
def Good (p : Sdd) (L : ℝ) : Prop := Approx (1/2^52) (17/16/2^65) p L ∧ |realDD p - L| ≤ 17/16/2^72

/-- Next to 0. -/
theorem pair_near (fx : finite x) (lo : 1/2^54 ≤ |real64 x|) (h : |real64 x| ≤ 1/2^7) :
    Good (asif_m64_dd_norm (asif_m64_dd_mul_d (asif_m64_log1p_ratio x) x))
      (log (1 + real64 x)) := by
  obtain ⟨fr, r1, r2⟩ := Log1pRatio.ratio_spec fx h
  have n := near_id h
  have X0 := abs_nonneg (real64 x)
  have q : |real64 x|^2 ≤ |real64 x| * (1/2^7) := by rw [sq]; gcongr
  have a := abs_sub_abs_le_abs_sub (log (1 + real64 x)) (real64 x)
  have b := abs_sub_abs_le_abs_sub (real64 x) (log (1 + real64 x))
  rw [abs_sub_comm (real64 x)] at b
  generalize |real64 x|^2 = z at *
  have s1 : |real64 x| * (15/16) ≤ |log (1 + real64 x)| := by linarith
  have s2 : |log (1 + real64 x)| ≤ |real64 x| * 1.07 := by linarith
  have r := Expm1Core.product fx lo (h.trans (by norm_num)) fr r1
    (r2.trans (by gcongr; norm_num)) s1 s2
  refine ⟨r.mono (by norm_num) (by norm_num), r.near.trans ?_⟩
  calc 17/20/2^65 * |log (1 + real64 x)| ≤ 17/20/2^65 * (1/2^7 * 1.07) := by
        gcongr; exact s2.trans (by gcongr)
    _ ≤ _ := by norm_num

/-- Large numbers, where the 1 does not count. -/
theorem pair_large (fx : finite x) (h : 2^800 ≤ real64 x) :
    Good (asif_m64_ln (asif_m64_normalize x)) (log (1 + real64 x)) := by
  have big : (2:ℝ)^100 ≤ 2^800 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have big : (2:ℝ)^100 ≤ real64 x := big.trans h
  have two : (2:ℝ) ≤ 2^100 := by norm_num
  have pos : 0 < real64 x := by linarith
  obtain ⟨p0, p1⟩ := LogRound.positive fx pos
  obtain ⟨f, l, a, -⟩ := LogCore.ln_correct p0 p1 (by linarith)
  generalize asif_m64_ln (asif_m64_normalize x) = p at *
  have size : 500 ≤ log (real64 x) := by
    have := log_le_log (by positivity) h
    rw [log_pow] at this
    push_cast at this
    linarith [ExpTable.ln2_bounds.1]
  have step : |log (real64 x) - log (1 + real64 x)| ≤ 1/2^100 := by
    have q : 0 < 1 + real64 x := by linarith
    have up := log_le_log pos (show real64 x ≤ 1 + real64 x by linarith)
    have d := log_le_sub_one_of_pos (div_pos q pos)
    rw [log_div q.ne' pos.ne', show (1 + real64 x)/real64 x - 1 = 1/real64 x by
      field_simp; ring] at d
    have e := one_div_le_one_div_of_le (by positivity) big
    rw [abs_of_nonpos (by linarith)]
    linarith
  have near : |realDD p - log (1 + real64 x)| ≤ 17/16/2^72 :=
    (abs_sub_le _ (log (real64 x)) _).trans ((add_le_add a step).trans (by norm_num))
  have grow := log_le_log pos (show real64 x ≤ 1 + real64 x by linarith)
  refine ⟨⟨⟨f, ?_⟩, near.trans ?_⟩, near⟩
  · unfold realDD at l
    have := abs_add_le (real64 p.hi) (real64 p.lo)
    have := abs_nonneg (real64 p.hi)
    norm_num at l ⊢
    linarith
  · rw [abs_of_nonneg (by linarith)]
    calc (17:ℝ)/16/2^72 ≤ 17/16/2^65 * 500 := by norm_num
      _ ≤ _ := by gcongr; linarith

/-- All other numbers. -/
theorem pair_middle (fx : finite x) (h : -1 < real64 x) (lo : 1/2^7 ≤ |real64 x|)
    (hi : real64 x ≤ 2^800) :
    Good (asif_m64_log_dd (asif_m64_two_sum 0x3ff0000000000000#64 x)) (log (1 + real64 x)) := by
  have f1 : finite 0x3ff0000000000000#64 := by unfold finite; decide
  have one : (1:ℝ) ≤ 2^800 := one_le_pow₀ (by norm_num)
  have s := above h
  have r1 : |real64 0x3ff0000000000000#64| ≤ 2^1020 := by
    rw [LogRound.real64_one, abs_one]; exact one_le_pow₀ (by norm_num)
  have r2 : |real64 x| ≤ 2^1020 := by
    have : (2:ℝ)^800 ≤ 2^1020 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    rw [abs_le]; constructor <;> linarith
  have low := two_sum_low f1 fx r1 r2
  obtain ⟨-, -, e, -⟩ := two_sum f1 fx r1 r2
  rw [LogRound.real64_one] at e
  have a := Approx.of_low low
  rw [e] at a
  obtain ⟨g, c⟩ := log_dd_spec a (by norm_num) (by norm_num)
    (le_trans (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by norm_num))) s)
    (by
      have : (2:ℝ)^800*2 ≤ 2^900 := by
        rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
      linarith) (by
      obtain ⟨u, v⟩ := sizes h
      rcases le_or_gt 0 (real64 x) with p | n
      · rw [abs_of_nonneg p] at lo
        have : (1:ℝ)/2^28 ≤ real64 x/(1 + real64 x) := by
          rw [le_div_iff₀ (by linarith)]
          norm_num at lo ⊢
          linarith
        exact (this.trans u).trans (le_abs_self _)
      · rw [abs_of_neg n] at lo
        rw [abs_of_neg (by linarith)]
        norm_num at lo ⊢
        linarith)
  exact ⟨g.mono (by norm_num) le_rfl, c⟩

/-- **The logarithm of `1 + x` as a pair.** -/
theorem pair (fx : finite x) (h : -1 < real64 x) (lo : 1/2^54 ≤ |real64 x|) :
    Good (asif_m64_log1p_dd x) (log (1 + real64 x)) := by
  obtain ⟨f7, e7⟩ := c7
  obtain ⟨f8, e8⟩ := c800
  have small := dlt_iff (finite_dabs.mpr fx) f7
  have large := dle_iff f8 fx
  rw [real64_dabs, e7] at small
  rw [e8] at large
  unfold asif_m64_log1p_dd
  cases a : dlt (dabs x) 0x3f80000000000000#64 with
  | true => exact pair_near fx lo (small.mp a).le
  | false =>
    have a : 1/2^7 ≤ |real64 x| := not_lt.mp fun h => by rw [small.mpr h] at a; cases a
    cases b : dle 0x71f0000000000000#64 x with
    | true => exact pair_large fx (large.mp b)
    | false =>
      exact pair_middle fx h a (le_of_not_ge fun h => by rw [large.mpr h] at b; cases b)

/-- From a pair to a code. Large results use the absolute error, which is the smaller one. -/
theorem to_code {q : Sdd} {V : ℝ} (a : Approx (1/2^52) (17/16/2^65) q V)
    (c : |realDD q - V| ≤ 17/16/2^72) (size : 1/2^800 ≤ V) (top : V ≤ 2^1000) :
    Right V (asif_m64_dd_near q (cond (dlt q.hi 0x3fd0000000000000#64) 64#32 69#32)) := by
  obtain ⟨f4, e4⟩ := quarter
  have large := dlt_iff a.low.1.1 f4
  rw [e4] at large
  cases b : dlt q.hi 0x3fd0000000000000#64 with
  | true =>
    have a : Approx (1/2^52) (9/10/2^64) q V := a.mono le_rfl (by norm_num)
    rw [Bool.cond_true]
    exact pair_right 64#32 a (by decide) (by decide) (by norm_num) le_rfl size top
  | false =>
    have b : 1/4 ≤ real64 q.hi := not_lt.mp fun h => by rw [large.mpr h] at b; cases b
    have l := a.low.2
    have V0 : 0.24 ≤ V := by
      rw [abs_of_nonneg (show 0 ≤ real64 q.hi by linarith)] at l
      have l := abs_le.mp l
      have c := abs_le.mp c
      unfold realDD at c
      norm_num at l c ⊢
      linarith [l.1, c.2]
    have a : Approx (1/2^52) (9/10/2^69) q V := by
      refine ⟨a.low, c.trans ?_⟩
      rw [abs_of_nonneg (show 0 ≤ V by linarith)]
      calc (17:ℝ)/16/2^72 ≤ 9/10/2^69 * 0.24 := by norm_num
        _ ≤ _ := by gcongr
    rw [Bool.cond_false]
    exact pair_right 69#32 a (by decide) (by decide) (by norm_num) le_rfl size top

/-- The code before the exact step. -/
theorem guess_right (fx : finite x) (h : -1 < real64 x) (lo : 1/2^54 ≤ |real64 x|)
    (size : 1/2^800 ≤ |log (1 + real64 x)|) :
    Right |log (1 + real64 x)| (asif_m64_log1p_guess x) := by
  obtain ⟨a, c⟩ := pair fx h lo
  have top : |log (1 + real64 x)| ≤ 2^1000 := (most fx h).trans (by
    calc (711:ℝ) ≤ 2^10 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by norm_num))
  have minus := dlt_iff fx finite_zero
  rw [real64_zero] at minus
  unfold asif_m64_log1p_guess
  generalize asif_m64_log1p_dd x = p at *
  refine to_code ?_ ?_ size top <;> cases n : dlt x 0x0000000000000000#64 with
  | true =>
    have l : log (1 + real64 x) < 0 := (sizes h).2.trans_lt (minus.mp n)
    rw [abs_of_neg l]
    first
    | exact a.neg
    | unfold realDD at c ⊢
      dsimp only [Bool.cond_true]
      rw [real64_dneg, real64_dneg, ← abs_neg]
      refine le_of_eq_of_le ?_ c
      congr 1
      ring
  | false =>
    have n : 0 ≤ real64 x := not_lt.mp fun h => by rw [minus.mpr h] at n; cases n
    have l : 0 ≤ log (1 + real64 x) := log_nonneg (by linarith)
    rw [abs_of_nonneg l]
    first
    | exact a
    | exact c

/-! The exact step -/

/-- The comparison that decides about a midpoint `y`. -/
theorem inverse (h : -1 < real64 x) (nz : real64 x ≠ 0) (y : ℝ) :
    real64 (dabs x) < hyper (cond ((cond ((x &&& 0x8000000000000000#64) == 0#64) 0#32 1#32 : W) ==
      0#32) 0#32 1#32) y ↔ |log (1 + real64 x)| < y := by
  obtain ⟨-, e⟩ := sign h nz
  have s := SineSign.real_sign x
  have pos : 0 < 1 + real64 x := by linarith
  rw [SineSign.sign_word, real64_dabs]
  cases b : SineSign.isNeg x <;> rw [b] at s e
  · rw [Bool.cond_false] at s e
    rw [show cond ((cond (cond false 0x8000000000000000#64 0#64 == 0#64) 0#32 1#32 : W) == 0#32)
      0#32 1#32 = 0#32 from rfl, hyper_expm1, ← e, ← s, log_lt_iff_lt_exp pos]
    constructor <;> intro <;> linarith
  · rw [Bool.cond_true] at s e
    rw [show cond ((cond (cond true 0x8000000000000000#64 0#64 == 0#64) 0#32 1#32 : W) == 0#32)
      0#32 1#32 = 1#32 by decide, hyper_rest, show |log (1 + real64 x)| = -log (1 + real64 x) by
      linarith, show |real64 x| = -real64 x by linarith]
    have k := lt_log_iff_exp_lt (x := -y) pos
    exact ⟨fun g => by linarith [k.mpr (by linarith)], fun g => by linarith [k.mp (by linarith)]⟩

/-- A normal number as the point of the exact step. -/
theorem point_real {u : W64} (lo : 2^52 ≤ u.toNat) (hi : u.toNat < 0x7ff0000000000000) :
    2^63 ≤ (((u &&& 0xfffffffffffff#64) ||| 0x10000000000000#64) <<< 11).toNat ∧
      ((((u &&& 0xfffffffffffff#64) ||| 0x10000000000000#64) <<< 11).toNat : ℝ) *
        (2:ℝ)^(BitVec.setWidth 32 (u >>> 52) - 0x43e#32).toInt = real64 u := by
  have m : ((u &&& 0xfffffffffffff#64) ||| 0x10000000000000#64).toNat =
      2^52 + u.toNat % 2^52 := by
    rw [BitVec.toNat_or, BitVec.toNat_and, show (0xfffffffffffff#64).toNat = 2^52 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, show (0x10000000000000#64).toNat = 2^52*1 from rfl,
      Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by positivity)), Nat.mul_one]
  have m : (((u &&& 0xfffffffffffff#64) ||| 0x10000000000000#64) <<< 11).toNat =
      (2^52 + u.toNat % 2^52) * 2^11 := by
    rw [BitVec.toNat_shiftLeft, m, Nat.shiftLeft_eq]
    omega
  have s : (BitVec.setWidth 32 (u >>> 52) - 0x43e#32).toInt = ((u.toNat/2^52 : ℕ) : ℤ) - 1086 := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_sub, BitVec.toNat_setWidth,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show (0x43e#32).toNat = 1086 from rfl]
    split_ifs <;> omega
  refine ⟨by rw [m]; omega, ?_⟩
  rw [m, s, real64_pos (by omega), PowerRound.point_normal (by omega) (by omega), Nat.cast_mul,
    show ((u.toNat/2^52 : ℕ) : ℤ) - 1075 = (((u.toNat/2^52 : ℕ) : ℤ) - 1086) + (11:ℕ) by
      push_cast; ring, zpow_add₀ (by norm_num), zpow_natCast]
  push_cast
  ring

/-- The exact comparison ends, and adds one if the logarithm is above the midpoint. -/
theorem near_ends {c : W64} (fx : finite x) (lo : 2^52 ≤ (dabs x).toNat) (h : -1 < real64 x)
    (nz : real64 x ≠ 0) (hc : c.toNat < 0x7ff0000000000000) (top : cut .binary64 c.toNat < 1024) :
    ∃ N, ∀ fuel ≥ N, asif_m64_log1p_near fuel
      (cond ((x &&& 0x8000000000000000#64) == 0#64) 0#32 1#32) (dabs x) c =
        some (if |log (1 + real64 x)| < cut .binary64 c.toNat then c else c + 1#64) := by
  have code : (dabs x).toNat < 0x7ff0000000000000 := by rw [SineSign.dabs_toNat]; exact fx
  obtain ⟨m1, m2⟩ := point_real lo code
  obtain ⟨z0, -, -, hz⟩ := cut_point hc
  have neg : (asif_m64_mid c).e.toInt ≤ 0 := by
    by_contra n
    have : (1:ℝ) ≤ 2^(asif_m64_mid c).e.toInt := one_le_zpow₀ (by norm_num) (by omega)
    have b : (2:ℝ)^63 ≤ ((asif_m64_mid c).m.toNat : ℝ) := by exact_mod_cast z0
    rw [← hz] at top
    have := mul_le_mul b this (by norm_num) (by positivity)
    norm_num at this
    linarith
  have e := dyadic_neg neg ((asif_m64_mid c).m.toNat : ℝ)
  rw [hz] at e
  obtain ⟨N, all⟩ := hyper_above_ends (m := (asif_m64_mid c).m) (s := 0#32 - (asif_m64_mid c).e)
    (ze := BitVec.setWidth 32 (dabs x >>> 52) - 0x43e#32)
    (cond ((cond ((x &&& 0x8000000000000000#64) == 0#64) 0#32 1#32 : W) == 0#32) 0#32 1#32)
    (lt_of_lt_of_le (by positivity) z0) (by rw [e]; exact top) m1
  refine ⟨N, fun fuel hf => ?_⟩
  have := all fuel hf
  simp only [e, m2, inverse h nz] at this
  unfold asif_m64_log1p_near
  dsimp only
  rw [this]
  dsimp only
  split_ifs <;> rfl

/-- No midpoint is a logarithm. -/
theorem ne_mid (fx : finite x) (nz : real64 x ≠ 0) (h : -1 < real64 x) (j : ℕ) :
    |log (1 + real64 x)| ≠ cut .binary64 j := by
  obtain ⟨m, e, hx, -, -, -, -⟩ := mantissa fx
  obtain ⟨c, hc⟩ := ExpStep.cut_dyadic j
  have m0 : m ≠ 0 := fun z => nz (by rw [hx, z, Int.cast_zero, zero_mul])
  rw [hx] at h ⊢
  rw [hc]
  rcases abs_cases (log (1 + (m:ℝ) * 2^e)) with ⟨a, -⟩ | ⟨a, -⟩ <;> rw [a]
  · exact log1p_ne_dyadic _ _ m0 h
  · intro b
    refine log1p_ne_dyadic (-c) (-1075) m0 h ?_
    push_cast
    linarith

/-- Numbers below `2^-54`. -/
theorem near_zero (fx : finite x) (nz : real64 x ≠ 0) (h : |real64 x| ≤ 1/2^54) :
    Rounds64 (log (1 + real64 x)) x := by
  have p := abs_pos.mpr nz
  have q : |real64 x|^2 ≤ 1/2^54 * |real64 x| := by rw [sq]; gcongr
  have c := abs_le.mp (abs_abs_sub_abs_le (log (1 + real64 x)) (real64 x))
  have d := near_id (h.trans (by norm_num))
  have d : |log (1 + real64 x) - real64 x| ≤ 0.52 * (1/2^54 * |real64 x|) := d.trans (by gcongr)
  have l := neg_abs_le (real64 x)
  have h1 : -1 < real64 x := by norm_num at h; linarith
  have n := small (V := |log (1 + real64 x)|) fx nz (by linarith) (by linarith)
  obtain ⟨s, e⟩ := sign h1 nz
  have r := SineSign.signed s n (SineSign.isNeg x)
  rwa [← e, ← SineSign.sign_word, parts] at r

/-! The function -/

/-- The words of the numbers above -1. -/
theorem above_code (nz : x.toNat % 2^63 ≠ 0) :
    -1 < real64 x ↔ x.toNat < 0xbff0000000000000 := by
  have xl := x.isLt
  obtain ⟨a, b⟩ := real64_sign (Nat.pos_of_ne_zero nz)
  rcases Nat.lt_or_ge x.toNat (2^63) with p | n
  · exact ⟨fun _ => by omega, fun _ => by linarith [a p]⟩
  · have c := (real64_code x).1
    rw [abs_of_neg (b n)] at c
    have one := LogRound.real64_one
    rw [real64_pos (by decide)] at one
    rw [show -1 < real64 x ↔ point .binary64 (x.toNat % 2^63) <
      point .binary64 (0x3ff0000000000000#64).toNat by
        rw [← c, one]; constructor <;> intro <;> linarith, ← not_le, point_le_iff,
      show (0x3ff0000000000000#64).toNat = 0x3ff0000000000000 from rfl]
    omega

theorem range_test {x : W64} : ((BitVec.ule 0x7ff0000000000000#64 (x &&& 0x7fffffffffffffff#64)) ||
    (BitVec.ule 0xbff0000000000000#64 x)) = true ↔
      0x7ff0000000000000 ≤ x.toNat % 2^63 ∨ 0xbff0000000000000 ≤ x.toNat := by
  rw [Bool.or_eq_true, BitVec.ule_iff_toNat_le, BitVec.ule_iff_toNat_le,
    show (x &&& 0x7fffffffffffffff#64).toNat = x.toNat % 2^63 from SineSign.dabs_toNat x]
  rfl

/-- **`as_if_log1p_cr` returns the rounding of `ln(1 + x)`** for every finite `x > -1` but the
zeros, for every large enough number of steps. -/
theorem _root_.AsIfReal.Math64.log1p_correct (fx : finite x) (nz : real64 x ≠ 0)
    (h : -1 < real64 x) :
    ∃ n y, Rounds64 (log (1 + real64 x)) y ∧ ∀ fuel ≥ n, as_if_log1p_cr fuel x = some y := by
  have ab : real64 (dabs x) = |real64 x| := real64_dabs x
  have code := SineSign.dabs_toNat x
  have fx' : x.toNat % 2^63 < 0x7ff0000000000000 := fx
  obtain ⟨-, e54⟩ := real64_power (w := 0x3c90000000000000#64) (b := 969) (by decide)
    (by norm_num) (by norm_num)
  have e54 : real64 0x3c90000000000000#64 = 1/2^54 := by rw [e54]; norm_num
  by_cases s : x.toNat % 2^63 < 0x3c90000000000000
  · refine ⟨0, x, near_zero fx nz ?_, fun fuel _ => ?_⟩
    · rw [← ab, ← e54]
      exact real_le (by decide) (by rw [code]; exact s.le)
    · unfold as_if_log1p_cr
      dsimp only
      rw [below_test.mpr s, Bool.cond_true]
  have lo : 1/2^54 ≤ |real64 x| := by
    rw [← ab, ← e54]
    exact real_le (by rw [code]; omega) (by rw [code]; exact not_lt.mp s)
  have word := (above_code (by omega)).mp h
  obtain ⟨pos, eq⟩ := sign h nz
  have size : 1/2^800 ≤ |log (1 + real64 x)| := by
    have t : (1:ℝ)/2^800 ≤ 1/2^55 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    refine t.trans ?_
    obtain ⟨u, v⟩ := sizes h
    rcases le_or_gt 0 (real64 x) with p | n
    · rw [abs_of_nonneg p] at lo
      have : (1:ℝ)/2^55 ≤ real64 x/(1 + real64 x) := by
        rw [le_div_iff₀ (by linarith)]
        norm_num at lo ⊢
        linarith
      exact (this.trans u).trans (le_abs_self _)
    · rw [abs_of_neg n] at lo
      rw [abs_of_neg (by linarith)]
      norm_num at lo ⊢
      linarith
  have right := guess_right fx h lo size
  have start (fuel : ℕ) : as_if_log1p_cr fuel x =
      cond ((asif_m64_log1p_guess x).sure != 0#32)
        (some ((x &&& 0x8000000000000000#64) ||| (asif_m64_log1p_guess x).c))
        (match (asif_m64_log1p_near fuel (cond ((x &&& 0x8000000000000000#64) == 0#64) 0#32 1#32)
          (dabs x) (asif_m64_log1p_guess x).c) with
        | none => none
        | some c => some ((x &&& 0x8000000000000000#64) ||| c)) := by
    unfold as_if_log1p_cr
    dsimp only
    rw [Bool.eq_false_iff.mpr (mt below_test.mp s), Bool.eq_false_iff.mpr (mt range_test.mp (by
      omega)), Bool.cond_false, Bool.cond_false]
    rfl
  generalize asif_m64_log1p_guess x = r at *
  have done {y : W64} (near : Nearest64 |log (1 + real64 x)| y) :
      Rounds64 (log (1 + real64 x)) ((x &&& 0x8000000000000000#64) ||| y) := by
    have := SineSign.signed pos near (SineSign.isNeg x)
    rwa [← eq, ← SineSign.sign_word] at this
  by_cases sure : r.sure = 0#32
  · obtain ⟨hc, l, -⟩ := right.2 sure
    have top : cut .binary64 r.c.toNat < 1024 := by
      obtain ⟨-, b⟩ := real64_power (w := BitVec.ofNat 64 (1033*2^52)) (b := 1033) (by decide)
        (by norm_num) (by norm_num)
      have b : point .binary64 (1033*2^52) = 1024 := by
        rw [real64_pos (by decide)] at b
        rw [show 1033*2^52 = (BitVec.ofNat 64 (1033*2^52)).toNat by decide, b]
        norm_num
      have lt : r.c.toNat < 1033*2^52 := by
        by_contra n
        have := point_le (f := .binary64) (not_lt.mp n)
        rw [b] at this
        linarith [most fx h]
      rw [← b]
      exact cut_lt_point lt
    obtain ⟨N, all⟩ := near_ends fx (by rw [code]; omega) h nz hc top
    have near := right.side sure (ne_mid fx nz h _) rfl
    refine ⟨N, _, done near, fun fuel hf => ?_⟩
    rw [start, all fuel hf, show (r.sure != 0#32) = false by rw [sure]; rfl, Bool.cond_false]
    dsimp only
    rcases lt_or_gt_of_ne (ne_mid fx nz h r.c.toNat) with c | c
    · rw [ite_eq_left c, ite_eq_right (not_lt.mpr c.le)]
      simp
    · rw [ite_eq_right (not_lt.mpr c.le), ite_eq_left c]
      rfl
  · exact ⟨0, _, done (right.1 sure), fun fuel _ => by
      rw [start, bne_iff_ne.mpr sure, Bool.cond_true]⟩

/-- **Every input.** A zero gives itself, -1 gives `-∞`, `∞` gives itself, and a NaN or a number
below -1 gives the NaN of the model. All other inputs are correctly rounded. -/
theorem _root_.AsIfReal.Math64.log1p_every (x : W64) :
    (x.toNat % 2^63 = 0 ∧ ∀ fuel, as_if_log1p_cr fuel x = some x) ∨
    (finite x ∧ real64 x ≠ 0 ∧ -1 < real64 x ∧ ∃ y, Rounds64 (log (1 + real64 x)) y ∧
      ∃ n, ∀ fuel ≥ n, as_if_log1p_cr fuel x = some y) ∨
    (x = 0x7ff0000000000000#64 ∧ ∀ fuel, as_if_log1p_cr fuel x = some x) ∨
    (x = 0xbff0000000000000#64 ∧ ∀ fuel, as_if_log1p_cr fuel x = some 0xfff0000000000000#64) ∨
    ((isNaN x ∨ x = 0xfff0000000000000#64 ∨ (finite x ∧ real64 x < -1)) ∧
      ∀ fuel, as_if_log1p_cr fuel x = some 0x7ff8000000000000#64) := by
  have xl := x.isLt
  by_cases z : x.toNat % 2^63 = 0
  · refine .inl ⟨z, fun fuel => ?_⟩
    unfold as_if_log1p_cr
    dsimp only
    rw [below_test.mpr (by rw [z]; decide), Bool.cond_true]
  by_cases g : finite x ∧ -1 < real64 x
  · obtain ⟨n, y, h, all⟩ := log1p_correct g.1 (zero_code z) g.2
    exact .inr (.inl ⟨g.1, zero_code z, g.2, y, h, n, all⟩)
  have far : 0x7ff0000000000000 ≤ x.toNat % 2^63 ∨ 0xbff0000000000000 ≤ x.toNat := by
    by_cases fx : finite x
    · exact .inr (not_lt.mp fun c => g ⟨fx, (above_code z).mpr c⟩)
    · exact .inl (not_lt.mp fx)
  have t : BitVec.ult (x &&& 0x7fffffffffffffff#64) 0x3c90000000000000#64 = false :=
    Bool.eq_false_iff.mpr (mt below_test.mp (by
      rw [show (0x3c90000000000000#64).toNat = 0x3c90000000000000 from rfl]; omega))
  have run (fuel : ℕ) : as_if_log1p_cr fuel x = cond (x == 0x7ff0000000000000#64) (some x)
      (cond (x == 0xbff0000000000000#64) (some 0xfff0000000000000#64)
        (some 0x7ff8000000000000#64)) := by
    unfold as_if_log1p_cr
    dsimp only
    rw [t, range_test.mpr far, Bool.cond_false, Bool.cond_true]
  by_cases i : x = 0x7ff0000000000000#64
  · exact .inr (.inr (.inl ⟨i, fun fuel => by rw [run, i]; rfl⟩))
  by_cases m : x = 0xbff0000000000000#64
  · exact .inr (.inr (.inr (.inl ⟨m, fun fuel => by rw [run, m]; rfl⟩)))
  refine .inr (.inr (.inr (.inr ⟨?_, fun fuel => by
    rw [run, beq_false_of_ne i, beq_false_of_ne m]; rfl⟩)))
  by_cases fx : finite x
  · refine .inr (.inr ⟨fx, lt_of_le_of_ne (not_lt.mp fun c => g ⟨fx, c⟩) fun c => m ?_⟩)
    have a := (real64_code x).1
    have one := LogRound.real64_one
    rw [real64_pos (by decide)] at one
    rw [c, abs_neg, abs_one, ← one] at a
    have a := Nat.le_antisymm (point_le_iff.mp a.le) (point_le_iff.mp a.ge)
    rw [show (0x3ff0000000000000#64).toNat = 0x3ff0000000000000 from rfl] at a
    refine BitVec.eq_of_toNat_eq ?_
    rw [show (0xbff0000000000000#64).toNat = 0xbff0000000000000 from rfl]
    omega
  · have fx : 0x7ff0000000000000 ≤ x.toNat % 2^63 := not_lt.mp fx
    rcases Nat.eq_or_lt_of_le fx with e | nan
    · refine .inr (.inl (BitVec.eq_of_toNat_eq ?_))
      have : x.toNat ≠ 0x7ff0000000000000 := fun e => i (BitVec.eq_of_toNat_eq e)
      rw [show (0xfff0000000000000#64).toNat = 0xfff0000000000000 from rfl]
      omega
    · exact .inl nan

end AsIfReal.Math64.Log1p
