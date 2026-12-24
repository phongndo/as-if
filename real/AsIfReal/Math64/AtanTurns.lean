import AsIfReal.Math64.AtanPoint
import AsIfReal.Math64.HyperParts
import AsIfReal.Math64.LogCore

/-!
Angles in half turns, for `atanpi`, `asinpi` and `acospi`:

* `half_turns_spec`: the pair of an angle divided by `π`, and `turns_right`: its rounding;
* `atanpi_tiny_spec`: the rounding of a number next to `x/π`, also for subnormal numbers, and
  `arctan_near` and `arcsin_near`: both functions are that close;
* `cut_args` and `sine_ends`: the exact step, a comparison of `x` with the sine or the cosine at
  a midpoint;
* `near_half` and `invalid`: results next to `1/2`, and `(x - x)/(x - x)`.
-/

namespace AsIfReal.Math64.AtanTurns
open AsIf AsIf.Grid AsIf.Math64 AsIf.Float64 Real DdRound
open Turn (pi_parts)
open LogCore (normalize_real)

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

theorem bits67 : (67#32 : W).toNat = 67 := rfl

theorem mid_small {v : ℝ} {n : ℕ} (lo : 1/2^n ≤ v) (hi : v ≤ 1) (hn : n ≤ 400) : Mid v := by
  have v0 : 0 < v := lt_of_lt_of_le (by positivity) lo
  unfold Mid
  rw [abs_of_pos v0]
  exact ⟨(one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two hn)).trans lo,
    hi.trans (one_le_pow₀ one_le_two)⟩

/-! ## The factor `1/π` -/

/-- The two constants of `1/π`. -/
theorem inverse : Approx (1/2^53) (1/2^100)
    ⟨0x3fd45f306dc9c883#64, dneg 0x3c76b01ec5417056#64⟩ (1/π) := by
  have h : real64 0x3fd45f306dc9c883#64 = 0x145f306dc9c883/2^54 :=
    ExpCore.const (m := 0x145f306dc9c883) (k := 1020) (n := 54) (by decide +kernel) (by norm_num)
  have l : real64 (dneg 0x3c76b01ec5417056#64) = -(0x16b01ec5417056/2^108) := by
    rw [real64_dneg, ExpCore.const (m := 0x16b01ec5417056) (k := 966) (n := 108)
      (by decide +kernel) (by norm_num)]
    norm_num
  have p := pi_pos
  refine ⟨⟨⟨by unfold finite; decide, by unfold finite; decide⟩, ?_⟩, ?_⟩
  · dsimp only
    rw [h, l, abs_neg, abs_of_pos (by positivity), abs_of_pos (by positivity)]
    norm_num
  · unfold realDD
    dsimp only
    rw [h, l, abs_of_pos (show 0 < 1/π by positivity),
      show (0x145f306dc9c883/2^54 + -(0x16b01ec5417056/2^108) - 1/π : ℝ) =
        ((0x145f306dc9c883/2^54 + -(0x16b01ec5417056/2^108)) * π - 1) * (1/π) by field_simp,
      abs_mul, abs_of_pos (show 0 < 1/π by positivity)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have q := abs_le.mp pi_parts
    norm_num at q
    rw [abs_le]
    constructor <;> norm_num <;> linarith [q.1, q.2]

theorem mid_inverse : Mid (1/π) := by
  have p := pi_pos
  have p1 := pi_lt_d2
  unfold Mid
  rw [abs_of_pos (by positivity)]
  constructor
  · refine one_div_le_one_div_of_le p (le_trans ?_ (pow_le_pow_right₀ one_le_two
      (show 2 ≤ 400 by norm_num)))
    linarith
  · have : 1/π ≤ 1 := by rw [div_le_one p]; linarith [pi_gt_three]
    exact this.trans (one_le_pow₀ one_le_two)

/-- **An angle in half turns.** -/
theorem half_turns_spec {a : Sdd} {A : ℝ}
    (h : Approx (1/2^53) (6/10/2^67) a A) (r : Mid A) :
    Approx (1/2^51) (7/10/2^67) (asif_m64_atan_half_turns a) (A/π) := by
  have := h.mul inverse r mid_inverse (μ := 1/2^51) (E := 7/10/2^67) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rwa [mul_one_div] at this

/-- Its rounding. -/
theorem turns_right {a : Sdd} {A : ℝ} (h : Approx (1/2^53) (6/10/2^67) a A) (lo : 1/2^64 ≤ A)
    (hi : A ≤ 4) : Right (A/π) (asif_m64_dd_near (asif_m64_atan_half_turns a) 67#32) := by
  have p := pi_pos
  have p1 := pi_lt_d2
  have A0 : 0 < A := lt_of_lt_of_le (by positivity) lo
  have s := half_turns_spec h (by
    unfold Mid
    rw [abs_of_pos A0]
    constructor
    · exact (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ one_le_two (by norm_num))).trans lo
    · refine hi.trans ?_
      calc (4:ℝ) = 2^2 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ one_le_two (by norm_num))
  refine near_right (bits := 67#32) (s.mono le_rfl ?_) (by norm_num) ?_ (by decide) (by decide)
    ?_ ?_
  · rw [bits67]; norm_num
  · rw [bits67]; norm_num
  · rw [le_div_iff₀ p]
    calc 1/2^899 * π ≤ 1/2^899 * 2^2 := by gcongr; linarith
      _ = 1/2^897 := by rw [show 899 = 897 + 2 from rfl, pow_add]; field_simp
      _ ≤ 1/2^64 := one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ one_le_two (by norm_num))
      _ ≤ _ := lo
  · rw [div_le_iff₀ p]
    have : (1:ℝ) ≤ 2^1000 := one_le_pow₀ one_le_two
    nlinarith [pi_gt_three]

/-! ## Tiny numbers -/

/-- **The step for tiny numbers** gives the rounding of every number that is close to `x/π`. The
result may be subnormal. -/
theorem _root_.AsIfReal.Math64.atanpi_tiny_spec {u : W64} {V : ℝ} (u0 : 0 < u.toNat)
    (u1 : u.toNat < 0x7ff0000000000000) (V1 : V ≤ 1)
    (near : |V - real64 u/π| ≤ 1/2^69 * (real64 u/π)) : Right V (asif_m64_atanpi_tiny u) := by
  have p := pi_pos
  have p1 := pi_lt_d2
  obtain ⟨m0, m1, e1, -⟩ := normalize_eq u0 u1
  have v := normalize_real u0 u1
  unfold asif_m64_atanpi_tiny
  dsimp only
  generalize asif_m64_normalize u = n at *
  have ti : n.m.toInt = (n.m.toNat : ℤ) := BitVec.toInt_eq_toNat_of_lt (by omega)
  obtain ⟨fm, em⟩ := i64d_exact (i := n.m) (by rw [ti, abs_of_nonneg (by positivity)]; omega)
  rw [ti, Int.cast_natCast] at em
  have ek : (BitVec.setWidth 32 n.e - 0x466#32).toInt = (n.e.toNat : ℤ) - 1126 := by
    have s : (BitVec.setWidth 32 n.e).toNat = n.e.toNat := by rw [BitVec.toNat_setWidth]; omega
    have i : (BitVec.setWidth 32 n.e).toInt = (n.e.toNat : ℤ) := by
      rw [BitVec.toInt_eq_toNat_of_lt (by omega), s]
    rw [BitVec.toInt_sub, i, show (0x466#32 : W).toInt = 1126 from by decide]
    simp only [Int.bmod_def]
    omega
  rw [← ek] at v
  have k1 : -2^20 ≤ (BitVec.setWidth 32 n.e - 0x466#32).toInt := by omega
  have k2 : (BitVec.setWidth 32 n.e - 0x466#32).toInt ≤ 2^20 := by omega
  clear ek
  generalize BitVec.setWidth 32 n.e - 0x466#32 = k at *
  have M0 : (2:ℝ)^52 ≤ n.m.toNat := by exact_mod_cast m0
  have M1 : (n.m.toNat:ℝ) ≤ 2^53 := by exact_mod_cast m1.le
  generalize (n.m.toNat:ℝ) = M at *
  have T : (0:ℝ) < 2^k.toInt := by positivity
  have M2 : 0 < M := lt_of_lt_of_le (by positivity) M0
  have mid : Mid (real64 (i64d n.m)) := by
    unfold Mid
    rw [em, abs_of_pos M2]
    refine ⟨le_trans ?_ M0, M1.trans (pow_le_pow_right₀ one_le_two (by norm_num))⟩
    exact (one_div_le_one_div_of_le one_pos (one_le_pow₀ one_le_two)).trans
      (by norm_num)
  have P := inverse.mul_d fm mid_inverse mid (μ := 1/2^51) (E := 1/2^99) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [em] at P
  -- The number without its power of two.
  obtain ⟨W, hW⟩ : ∃ W, W = V/2^k.toInt := ⟨_, rfl⟩
  have eW : 2^k.toInt * W = V := by rw [hW]; field_simp
  have Y0 : 0 < 1/π * M := by positivity
  have near : |1/π * M - W| ≤ 1/2^69 * (1/π * M) := by
    refine le_of_mul_le_mul_left ?_ T
    rw [← abs_of_pos T, ← abs_mul, abs_of_pos T, mul_sub, eW, abs_sub_comm]
    calc _ = |V - real64 u/π| := by rw [v]; congr 1; ring
      _ ≤ _ := near
      _ = _ := by rw [v]; ring
  have Y1 : 2^50 ≤ 1/π * M := by
    rw [one_div_mul_eq_div, le_div_iff₀ p]
    calc (2:ℝ)^50 * π ≤ 2^50 * 2^2 := by gcongr; linarith
      _ = 2^52 := by norm_num
      _ ≤ M := M0
  have Y2 : 1/π * M ≤ 2^53 := by
    rw [one_div_mul_eq_div, div_le_iff₀ p]
    nlinarith [pi_gt_three]
  generalize 1/π * M = Y at *
  have b := abs_le.mp near
  have W0 : Y/2 ≤ W := by norm_num at b; linarith [b.2]
  have W1 : W ≤ 2*Y := by norm_num at b; linarith [b.1]
  have W2 : 0 < W := by linarith
  have near : |Y - W| ≤ 1/2^68 * |W| := by
    rw [abs_of_pos W2]
    refine near.trans ?_
    norm_num; linarith
  have Q := P.trans near (E := 9/10/2^67) (by norm_num) (by norm_num)
  rw [← eW]
  refine code_right (bits := 67#32) (by rw [bits67]; exact Q) (by norm_num) (by decide) (by decide)
    ?_ ?_ k1 k2 ?_
  · calc (1:ℝ)/2^899 ≤ 1 := by
          rw [div_le_one (by positivity)]; exact one_le_pow₀ one_le_two
      _ ≤ 2^50/2 := by norm_num
      _ ≤ _ := (div_le_div_of_nonneg_right Y1 (by norm_num)).trans W0
  · calc W ≤ 2*2^53 := W1.trans (by linarith)
      _ = 2^54 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ one_le_two (by norm_num)
  · rw [eW]
    calc V * (1 + 1/2^54) ≤ 1 * (1 + 1/2^54) := by gcongr
      _ ≤ 2^1 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ one_le_two (by norm_num)

/-- From a bound for the angle to one for its half turns. -/
theorem scale {x t : ℝ} (h : |t - x| ≤ 1/2^69 * x) : |t/π - x/π| ≤ 1/2^69 * (x/π) := by
  have p := pi_pos
  rw [← sub_div, abs_div, abs_of_pos p, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h p.le

theorem arctan_near {x : ℝ} (x0 : 0 < x) (x1 : x ≤ 1/2^36) :
    |arctan x/π - x/π| ≤ 1/2^69 * (x/π) := by
  have a0 := arctan_pos.mpr x0
  have up : arctan x ≤ x := by
    have := le_tan a0.le (arctan_lt_pi_div_two x)
    rwa [tan_arctan] at this
  have down : x * (1 - 1/2^72) ≤ arctan x := by
    refine le_trans ?_ (sin_le a0.le)
    rw [sin_arctan, le_div_iff₀ (by positivity)]
    have r : √(1 + x^2) ≤ 1 + 1/2^72 := by
      rw [sqrt_le_left (by positivity)]
      have : x^2 ≤ (1/2^36)^2 := by gcongr
      norm_num at this ⊢; linarith
    calc x * (1 - 1/2^72) * √(1 + x^2) ≤ x * (1 - 1/2^72) * (1 + 1/2^72) := by
          refine mul_le_mul_of_nonneg_left r (mul_nonneg x0.le (by norm_num))
      _ = x * (1 - (1/2^72)^2) := by ring
      _ ≤ x := mul_le_of_le_one_right x0.le (by norm_num)
  refine scale ?_
  rw [abs_le]
  constructor <;> norm_num at down ⊢ <;> linarith

theorem arcsin_near {x : ℝ} (x0 : 0 < x) (x1 : x ≤ 1/2^36) :
    |arcsin x/π - x/π| ≤ 1/2^69 * (x/π) := by
  have p := pi_pos
  have p1 := pi_lt_d2
  have a0 := arcsin_pos.mpr x0
  have e : sin (arcsin x) = x := sin_arcsin (by linarith) (x1.trans (by norm_num))
  have up : x ≤ arcsin x := by
    have := sin_le a0.le
    rwa [e] at this
  have two : arcsin x ≤ 2*x := by
    have := mul_le_sin a0.le (arcsin_le_pi_div_two x)
    rw [e, div_mul_eq_mul_div, div_le_iff₀ p] at this
    nlinarith
  have cube := (sin_gt_sub_cube a0).le
  rw [e] at cube
  have small : arcsin x^2 ≤ 1/2^70 := by
    calc arcsin x^2 ≤ (2*(1/2^36))^2 := by gcongr; linarith
      _ = _ := by norm_num
  have : arcsin x^3 ≤ 2*x * (1/2^70) := by
    rw [show arcsin x^3 = arcsin x * arcsin x^2 by ring]
    gcongr
  refine scale ?_
  rw [abs_le]
  constructor <;> norm_num at this ⊢ <;> linarith

/-! ## The exact step with a sine or a cosine -/

theorem half_word : point .binary64 0x3fe0000000000000 = 1/2 := by
  obtain ⟨-, o⟩ := real64_power (w := 0x3fe0000000000000#64) (b := 1022) (by decide)
    (by norm_num) (by norm_num)
  rw [real64_pos (by decide)] at o
  exact o.trans (by norm_num)

theorem one_word : point .binary64 0x3ff0000000000000 = 1 := by
  obtain ⟨-, o⟩ := real64_power (w := 0x3ff0000000000000#64) (b := 1023) (by decide)
    (by norm_num) (by norm_num)
  rw [real64_pos (by decide)] at o
  exact o.trans (by norm_num)

/-- The code of a number below another one. -/
theorem code_lt {i j : ℕ} (h : point .binary64 i < point .binary64 j) : i < j := by
  by_contra n
  exact absurd (point_le (f := .binary64) (not_lt.mp n)) (not_le.mpr h)

/-- The midpoints below and above `1/2`. -/
theorem cut_half {c : ℕ} : (point .binary64 c < 1/2 → cut .binary64 c < 1/2) ∧
    (1/2 < point .binary64 (c+1) → 1/2 < cut .binary64 c) := by
  rw [← half_word]
  constructor <;> intro h
  · exact cut_lt_point (code_lt h)
  · exact (point_le (Nat.le_of_lt_succ (code_lt h))).trans_lt (point_lt_cut c)

/-- The sine and the cosine of `π y` are no numbers `m/2^s`, for `0 < y < 1` but `1/2`. -/
theorem wave_ne (cosine : Bool) {ym yk m s : ℕ} (y0 : 0 < ym) (y1 : ym < 2^yk)
    (half : 2*ym ≠ 2^yk) : TrigSide.wave cosine (π * ((ym:ℝ)/2^yk)) ≠ (m:ℝ)/2^s := by
  have p : (0:ℝ) < 2^yk := by positivity
  have frac : ∀ j : ℤ, (2:ℝ) * (((ym:ℤ):ℝ) * 2^(-(yk:ℤ))) ≠ j := by
    intro j c
    rw [← TrigSide.dyadic_nat, ← mul_div_assoc, div_eq_iff p.ne'] at c
    have c : 2 * (ym:ℤ) = j * 2^yk := by exact_mod_cast c
    have q : (0:ℤ) < 2^yk := by positivity
    have y1 : (ym:ℤ) < 2^yk := by exact_mod_cast y1
    have j0 : 0 < j := by
      by_contra n
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp n) q.le
      omega
    have j1 : j < 2 := by
      by_contra n
      have := mul_le_mul_of_nonneg_right (not_lt.mp n) q.le
      omega
    obtain rfl : j = 1 := by omega
    rw [one_mul] at c
    exact half (by exact_mod_cast c)
  rw [TrigSide.dyadic_nat, TrigSide.dyadic_nat m]
  unfold TrigSide.wave
  cases cosine
  · exact sin_pi_mul_ne_dyadic _ _ frac
  · exact cos_pi_mul_ne_dyadic _ _ frac

/-- The midpoint after a code below that of 1, as the arguments of the exact step. -/
theorem cut_args {c : W64} (hc : c.toNat < 0x3ff0000000000000) :
    2^53 ≤ ((asif_m64_mid c).m >>> 10).toNat ∧ ((asif_m64_mid c).m >>> 10).toNat < 2^54 ∧
      (((asif_m64_mid c).m >>> 10).toNat : ℝ) /
        2^(((-10#32) - (asif_m64_mid c).e) &&& 0x7ff#32).toNat = cut .binary64 c.toNat := by
  obtain ⟨a, b, -, d⟩ := cut_small (c := c) (by omega)
  rw [SineRound.mid_mask hc]
  exact ⟨a, b, d⟩

/-- **The exact step ends** for `y = ym/2^yk` between 0 and 1 but `1/2`, with the order of
`X = m/2^s` and the sine or the cosine of `π y`, which are not equal. -/
theorem sine_ends {cosine yk s : W} {ym m : W64} {y X : ℝ} (ey : (ym.toNat:ℝ)/2^yk.toNat = y)
    (eX : (m.toNat:ℝ)/2^s.toNat = X) (y0 : 0 < y) (y1 : y < 1) (half : y ≠ 1/2)
    (y62 : ym.toNat < 2^62) (m62 : m.toNat < 2^62) :
    TrigSide.wave (cosine != 0#32) (π * y) ≠ X ∧
      ∃ n, ∀ fuel ≥ n, asif_m64_sinpi_above fuel cosine ym yk m s =
        some (if X < TrigSide.wave (cosine != 0#32) (π * y) then 1#32 else 0#32) := by
  subst ey eX
  have p : (0:ℝ) < 2^yk.toNat := by positivity
  have a : 0 < ym.toNat := by
    by_contra n
    rw [show ym.toNat = 0 by omega, Nat.cast_zero, zero_div] at y0
    exact lt_irrefl _ y0
  have b : ym.toNat < 2^yk.toNat := by
    rw [div_lt_one p] at y1; exact_mod_cast y1
  have c : 2*ym.toNat ≠ 2^yk.toNat := by
    intro c
    have c : (2:ℝ)*ym.toNat = 2^yk.toNat := by exact_mod_cast c
    exact half (by rw [div_eq_div_iff p.ne' two_ne_zero]; linarith)
  exact ⟨wave_ne _ a b c, sinpi_above_ends cosine ym yk m s a b c y62 m62⟩

/-! ## The tests of a word -/

theorem from_test {b x : W64} : BitVec.ule b (x &&& 0x7fffffffffffffff#64) = true ↔
    b.toNat ≤ x.toNat % 2^63 := by
  rw [BitVec.ule_iff_toNat_le, ← SineSign.dabs_toNat]; rfl

theorem same_test {b x : W64} : ((x &&& 0x7fffffffffffffff#64) == b) = true ↔
    x.toNat % 2^63 = b.toNat := by
  rw [beq_iff_eq, ← BitVec.toNat_inj, ← SineSign.dabs_toNat]; rfl

/-- The code of 1 and those below it. -/
theorem one_test (x : W64) : (x.toNat % 2^63 < 0x3ff0000000000000 ↔ |real64 x| < 1) ∧
    (x.toNat % 2^63 = 0x3ff0000000000000 ↔ |real64 x| = 1) := by
  rw [(real64_code x).1, ← one_word]
  generalize x.toNat % 2^63 = i
  rcases Nat.lt_trichotomy i 0x3ff0000000000000 with h | h | h
  · have := point_lt (f := .binary64) h
    exact ⟨iff_of_true h this, iff_of_false h.ne this.ne⟩
  · subst h; simp
  · have := point_lt (f := .binary64) h
    exact ⟨iff_of_false h.not_gt this.not_gt, iff_of_false h.ne' this.ne'⟩

/-- The largest number below 1. -/
theorem below_top {x : W64} (h : x.toNat % 2^63 < 0x3ff0000000000000) :
    |real64 x| ≤ 1 - 1/2^53 := by
  have top : point .binary64 0x3fefffffffffffff = 1 - 1/2^53 := by
    have e : value Format.binary64.n 0x3fefffffffffffff = (2^53-1) * 2^1021 := by decide +kernel
    unfold point
    rw [e, show Format.binary64.q = 53 + 1021 from rfl, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, pow_add, mul_div_mul_right _ _ (by positivity)]
    norm_num
  rw [(real64_code x).1, ← top]
  exact point_le (Nat.le_of_lt_succ h)

/-- `√(1 - X²)` for the numbers below 1. -/
theorem leg_range {X : ℝ} (X0 : 0 < X) (X1 : X ≤ 1 - 1/2^53) :
    1/2^27 ≤ √(1 - X^2) ∧ √(1 - X^2) ≤ 1 := by
  constructor
  · refine le_sqrt_of_sq_le ?_
    norm_num at X1 ⊢
    nlinarith
  · rw [sqrt_le_one]; nlinarith

/-- From the guess to the result, with a sign. -/
theorem finish {s : W64} {r : Sguess} {V : ℝ} {f : ℕ → Option W64} (h : Right V r)
    (step : r.sure = 0#32 → ∃ n y, Nearest64 V y ∧ ∀ fuel ≥ n, f fuel = some y) :
    ∃ n y, Nearest64 V y ∧ ∀ fuel ≥ n, (cond (r.sure != 0#32) (some (s ||| r.c))
      (match f fuel with
      | none => none
      | some c => some (s ||| c))) = some (s ||| y) := by
  by_cases c : r.sure = 0#32
  · obtain ⟨n, y, near, all⟩ := step c
    refine ⟨n, y, near, fun fuel hf => ?_⟩
    rw [c, all fuel hf]; rfl
  · refine ⟨0, r.c, h.1 c, fun fuel _ => ?_⟩
    rw [bne_iff_ne.mpr c, Bool.cond_true]

/-! ## Other results -/

/-- Numbers next to `1/2`. -/
theorem near_half {V : ℝ} (lo : 1/2 - 1/2^55 < V) (hi : V < 1/2 + 1/2^54) :
    Nearest64 V 0x3fe0000000000000#64 := by
  have h := half_word
  have down : point .binary64 0x3fdfffffffffffff = 1/2 - 1/2^54 := by
    have e : value Format.binary64.n 0x3fdfffffffffffff = (2^53-1) * 2^1020 := by decide +kernel
    unfold point
    rw [e, show Format.binary64.q = 54 + 1020 from rfl, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, pow_add, mul_div_mul_right _ _ (by positivity)]
    norm_num
  have up : point .binary64 0x3fe0000000000001 = 1/2 + 1/2^53 := by
    have e : value Format.binary64.n 0x3fe0000000000001 = (2^52+1) * 2^1021 := by decide +kernel
    unfold point
    rw [e, show Format.binary64.q = 53 + 1021 from rfl, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, pow_add, mul_div_mul_right _ _ (by positivity)]
    norm_num
  rcases le_total V (1/2) with c | c
  · refine (nearest_of_side (f := .binary64) (i := 0x3fdfffffffffffff) (by decide +kernel) ?_
      (by rw [h]; exact c)).1 ?_
    · rw [down]; norm_num at lo ⊢; linarith
    · rw [cut_eq, h, down]; norm_num at lo ⊢; linarith
  · refine (nearest_of_side (f := .binary64) (i := 0x3fe0000000000000) (by decide +kernel)
      (by rw [h]; exact c) ?_).2.1 ?_
    · rw [up]; norm_num at hi ⊢; linarith
    · rw [cut_eq, h, up]; norm_num at hi ⊢; linarith

/-- `(x - x)/(x - x)` is the NaN of the model for every word. -/
theorem invalid (x : W64) : ddiv (dsub x x) (dsub x x) = 0x7ff8000000000000#64 := by
  by_cases fx : finite x
  · have r := dsub_rounded fx fx
    have f := r.finite (by rw [sub_self, abs_zero]; positivity)
    have z : real64 (dsub x x) = 0 := by
      have := r.exact finite_zero (by rw [sub_self, real64_zero])
      exact this.2.trans (sub_self _)
    have m : (dsub x x).toNat % 2^63 = 0 := by
      by_contra n
      exact HyperNear.zero_code n z
    have l := (dsub x x).isLt
    rcases (show (dsub x x).toNat = 0 ∨ (dsub x x).toNat = 2^63 by omega) with h | h
    · rw [show dsub x x = 0#64 from BitVec.eq_of_toNat_eq h]; decide +kernel
    · rw [show dsub x x = 0x8000000000000000#64 from BitVec.eq_of_toNat_eq h]; decide +kernel
  · rw [dsub_self_special fx]
    decide +kernel

end AsIfReal.Math64.AtanTurns
