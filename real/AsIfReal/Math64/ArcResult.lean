import AsIf.Math64.Cbrt
import AsIfReal.Math64.AtanNear
import AsIfReal.Math64.AtanPoint
import AsIfReal.Math64.Sin

/-!
What `atan`, `asin` and `acos` share around their fast path: results next to the argument, next to
`π/2` and at `π`, the sign of an odd function, the fields of a word, and the invalid operation.
-/

namespace AsIfReal.Math64.ArcResult
open AsIf AsIf.Grid AsIf.Math64 AsIf.Float64 DdRound Real SineSign
open TrigReduce (half_pi)

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

variable {x : W64}

/-! ## Results next to the argument -/

/-- A number that is closer to a code than a quarter unit in the last place of the smallest
significand. -/
theorem self_near {V : ℝ} {i : ℕ} (i0 : 0 < i) (hi : i < Format.binary64.inf)
    (lo : point .binary64 i * (1 - 0.9/2^54) ≤ V) (up : V ≤ point .binary64 i * (1 + 1/2^54)) :
    Nearest .binary64 V i := by
  rcases lt_or_ge V (point .binary64 i) with l | g
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    exact Sin.nearest_below (by omega) lo l.le
  · have gap := half_gap (f := .binary64) (2*i)
    rw [half_odd, half_even, show 4*Format.binary64.n = 2^54 from rfl, Nat.cast_pow,
      Nat.cast_ofNat] at gap
    have below : V < cut .binary64 i := by
      generalize cut .binary64 i = C at *
      generalize point .binary64 i = P at *
      norm_num at gap up ⊢
      linarith
    exact (nearest_of_side hi g (below.trans (cut_lt_point (Nat.lt_succ_self i))).le).2.1 below

/-- The sign of an odd function. -/
theorem odd_result {f : ℝ → ℝ} (odd : ∀ t, f (-t) = -f t) {y : W64} (pos : 0 < f |real64 x|)
    (h : Nearest64 (f |real64 x|) y) :
    Rounds64 (f (real64 x)) ((x &&& 0x8000000000000000#64) ||| y) := by
  have r := signed pos h (isNeg x)
  have e : f (real64 x) = cond (isNeg x) (-f |real64 x|) (f |real64 x|) := by
    conv_lhs => rw [real_sign x]
    cases isNeg x
    · rfl
    · exact odd _
  rw [sign_word, e]
  exact r

theorem self_word (x : W64) : (x &&& 0x8000000000000000#64) ||| dabs x = x := by
  unfold dabs
  rw [← BitVec.and_or_distrib_left,
    show (0x8000000000000000#64 ||| 0x7fffffffffffffff#64 : W64) = BitVec.allOnes 64 by decide,
    BitVec.and_allOnes]

theorem magnitude_pos (m0 : 0 < x.toNat % 2^63) : 0 < |real64 x| := by
  rw [(real64_code x).1, ← point_zero (f := .binary64)]
  exact point_lt m0

/-- An odd function that is next to its argument has the argument as its rounding. -/
theorem self_result {f : ℝ → ℝ} (odd : ∀ t, f (-t) = -f t) (fx : finite x)
    (m0 : 0 < x.toNat % 2^63) (lo : |real64 x| * (1 - 0.9/2^54) ≤ f |real64 x|)
    (up : f |real64 x| ≤ |real64 x| * (1 + 1/2^54)) : Rounds64 (f (real64 x)) x := by
  have fin : x.toNat % 2^63 < 0x7ff0000000000000 := fx
  have near : Nearest64 (f |real64 x|) (dabs x) := by
    show Nearest .binary64 _ (dabs x).toNat
    rw [dabs_toNat]
    refine self_near m0 (fin.trans_eq (by decide +kernel)) ?_ ?_ <;> rw [← (real64_code x).1]
    exacts [lo, up]
  have pos : 0 < f |real64 x| :=
    lt_of_lt_of_le (mul_pos (magnitude_pos m0) (by norm_num)) lo
  have r := odd_result odd pos near
  rwa [self_word] at r

/-! ## Words and magnitudes -/

theorem power_point {b : ℕ} (h1 : 1 ≤ b) (h2 : b ≤ 2046) :
    point .binary64 (b * 2^52) = 2^((b:ℤ) - 1023) := by
  have n : (BitVec.ofNat 64 (b * 2^52)).toNat = b * 2^52 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have p := (real64_power (w := BitVec.ofNat 64 (b * 2^52)) (b := b) n h1 h2).2
  rwa [real64_pos (by rw [n]; omega), n] at p

/-- The magnitude of a word with an exponent below `b`. -/
theorem abs_lt_power (b : ℕ) (h1 : 1 ≤ b) (h2 : b ≤ 2046) (h : x.toNat % 2^63 < b * 2^52) :
    |real64 x| < 2^((b:ℤ) - 1023) := by
  rw [(real64_code x).1, ← power_point h1 h2]
  exact point_lt h

theorem power_le_abs (b : ℕ) (h1 : 1 ≤ b) (h2 : b ≤ 2046) (h : b * 2^52 ≤ x.toNat % 2^63) :
    2^((b:ℤ) - 1023) ≤ |real64 x| := by
  rw [(real64_code x).1, ← power_point h1 h2]
  exact point_le h

/-- A code before a number below 2, or below 4. -/
theorem code_below {c : W64} {V : ℝ} (b : ℕ) (h1 : 1 ≤ b) (h2 : b ≤ 2046)
    (lo : point .binary64 c.toNat < V) (hi : V ≤ 2^((b:ℤ) - 1023)) : c.toNat < b * 2^52 := by
  by_contra h
  have := point_le (f := .binary64) (not_lt.mp h)
  rw [power_point h1 h2] at this
  linarith

/-- The order of numbers gives that of their codes. -/
theorem code_lt {i j : ℕ} (h : point .binary64 i < point .binary64 j) : i < j := by
  by_contra c
  exact absurd (point_le (f := .binary64) (not_lt.mp c)) (not_le.mpr h)

/-- The significand and the exponent of a positive normal number. -/
theorem fields {u : W64} (h : u.toNat < 2^63) (e1 : 1 ≤ u.toNat/2^52) :
    let m := (u &&& 0xfffffffffffff#64) ||| 0x10000000000000#64
    2^52 ≤ m.toNat ∧ m.toNat < 2^53 ∧
      real64 u = (m.toNat:ℝ) * 2^(((u.toNat/2^52 : ℕ) : ℤ) - 1075) ∧
      (BitVec.setWidth 32 (u >>> 52)).toNat = u.toNat/2^52 := by
  have mn : ((u &&& 0xfffffffffffff#64) ||| 0x10000000000000#64).toNat = 2^52 + u.toNat % 2^52 := by
    have f : (u &&& 0xfffffffffffff#64).toNat = u.toNat % 2^52 := by
      rw [BitVec.toNat_and, show (0xfffffffffffff#64).toNat = 2^52-1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
    rw [BitVec.or_comm, BitVec.toNat_or, f, show (0x10000000000000#64).toNat = 2^52*1 from rfl,
      ← Nat.two_pow_add_eq_or_of_lt (by omega), Nat.mul_one]
  dsimp only
  rw [mn]
  refine ⟨by omega, by omega, real64_normal h e1, ?_⟩
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

theorem zero_words {y : W64} (h : real64 y = 0) : y = 0#64 ∨ y = 0x8000000000000000#64 := by
  have m0 : y.toNat % 2^63 = 0 := by
    by_contra n
    exact (magnitude_pos (Nat.pos_of_ne_zero n)).ne' (by rw [h, abs_zero])
  have l := y.isLt
  rcases Nat.lt_or_ge y.toNat (2^63) with s | s
  · exact .inl (BitVec.eq_of_toNat_eq (by rw [show (0#64).toNat = 0 from rfl]; omega))
  · refine .inr (BitVec.eq_of_toNat_eq ?_)
    rw [show (0x8000000000000000#64).toNat = 2^63 from rfl]
    omega

/-- `(x - x)/(x - x)` is a NaN for every `x`. -/
theorem invalid (x : W64) : ddiv (dsub x x) (dsub x x) = 0x7ff8000000000000#64 := by
  by_cases fx : finite x
  · have z := ((dsub_rounded fx fx).exact finite_zero (by rw [sub_self, real64_zero])).2
    rw [sub_self] at z
    rcases zero_words z with h | h <;> rw [h] <;> decide +kernel
  · rw [dsub_self_special fx]
    decide +kernel

/-! ## The guess -/

/-- The rounding test for an angle. -/
theorem guess_right {p : Sdd} {V : ℝ} (h : Approx (1/2^53) (6/10/2^67) p V) (lo : 1/2^100 ≤ V)
    (hi : V ≤ 4) : Right V (asif_m64_dd_near p 67#32) := by
  have b : (67#32 : W).toNat = 67 := rfl
  refine near_right (h.mono le_rfl ?_) (by norm_num) ?_ (by decide) (by decide) ?_ ?_
  · rw [b]; norm_num
  · rw [b]; norm_num
  · exact le_trans (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ one_le_two (by norm_num))) lo
  · refine hi.trans ?_
    calc (4:ℝ) = 2^2 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ one_le_two (by norm_num)

/-! ## The point on the unit circle -/

/-- Both angles of the point `(√(1 - v²), v)`, as `asin` and `acos` ask for them. -/
theorem circle {v : W64} (fv : finite v) (lo : 1/2^55 ≤ real64 v) (hi : real64 v < 1) (l : Bool) :
    Approx (1/2^53) (6/10/2^67) (asif_m64_atan_core ⟨v, 0#64⟩ (asif_m64_atan_leg v) (bit l))
        (TrigSide.angleOf l (real64 v) (√(1 - real64 v^2))) ∧
      Approx (1/2^53) (6/10/2^67) (asif_m64_atan_core (asif_m64_atan_leg v) ⟨v, 0#64⟩ (bit l))
        (TrigSide.angleOf l (√(1 - real64 v^2)) (real64 v)) := by
  have v0 : 0 < real64 v := lt_of_lt_of_le (by positivity) lo
  have low : (1:ℝ)/2^56 ≤ real64 v := le_trans (by norm_num) lo
  have leg := atan_leg_spec fv low hi
  have rest := (AtanPoint.rest_spec fv low hi).2
  have word := (Approx.word fv).mono (show (0:ℝ) ≤ 1/2^52 by positivity)
    (show (0:ℝ) ≤ 1/2^90 by positivity)
  have L0 : 1/2^27 ≤ √(1 - real64 v^2) := by
    rw [le_sqrt (by positivity) (by linarith [show (0:ℝ) < 1/2^53 by positivity])]
    exact le_trans (by norm_num) rest
  have L1 : √(1 - real64 v^2) ≤ 1 := by
    rw [sqrt_le_left zero_le_one]
    linarith [sq_nonneg (real64 v)]
  generalize √(1 - real64 v^2) = L at *
  have mid {a : ℝ} (h0 : 1/2^55 ≤ a) (h1 : a ≤ 1) : Mid a := by
    unfold Mid
    rw [abs_of_pos (lt_of_lt_of_le (by positivity) h0)]
    exact ⟨le_trans (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ one_le_two (by norm_num))) h0, h1.trans (one_le_pow₀ one_le_two)⟩
  have ml := mid (le_trans (by norm_num) L0) L1
  have mv := mid lo hi.le
  have Lp : 0 < L := lt_of_lt_of_le (by positivity) L0
  have r1 : L ≤ 2^64 * real64 v := L1.trans (by
    calc (1:ℝ) ≤ 2^64 * (1/2^55) := by norm_num
      _ ≤ _ := by gcongr)
  have r2 : real64 v ≤ 2^64 * L := hi.le.trans (by
    calc (1:ℝ) ≤ 2^64 * (1/2^27) := by norm_num
      _ ≤ _ := by gcongr)
  exact ⟨atan_core_spec word leg le_rfl le_rfl v0 Lp mv ml r1 r2 l,
    atan_core_spec leg word le_rfl le_rfl Lp v0 ml mv r2 r1 l⟩

/-! ## The exact step of `asin` and `acos` -/

open TrigSide (wave argument)

theorem wave_ne {c : W64} (hc : c.toNat < 0x7ff0000000000000) (cosine : Bool) (a b : ℤ) :
    wave cosine (cut .binary64 c.toNat) ≠ a * 2^b := by
  obtain ⟨m0, -, val, -, -⟩ := cut_short hc
  have ne : ((((asif_m64_mid c).m >>> 10).toNat : ℕ) : ℤ) ≠ 0 := by omega
  rw [← val, ← Int.cast_natCast (((asif_m64_mid c).m >>> 10).toNat)]
  unfold wave
  cases cosine
  · exact sin_ne_dyadic _ _ ne
  · exact cos_ne_dyadic _ _ ne

/-- The comparison of a number `m/2^yk` with the sine or the cosine of the midpoint after `c`. -/
theorem wave_side {c : W64} (hc : c.toNat < 1025 * 2^52) (cosine : W) {m : W64} (yk : W)
    (m62 : m.toNat < 2^62) :
    ∃ n, ∀ fuel ≥ n, asif_m64_trig_above fuel cosine ((asif_m64_mid c).m >>> 10) 2#32
      (((-61#32) - (asif_m64_mid c).e) &&& 0x7ff#32) m yk =
        some (if (m.toNat:ℝ)/2^yk.toNat < |wave (cosine != 0#32) (cut .binary64 c.toNat)|
          then 1#32 else 0#32) := by
  have fin : c.toNat < 0x7ff0000000000000 := by omega
  obtain ⟨m0, m1, val, -, -⟩ := cut_short fin
  obtain ⟨-, e0, -, -⟩ := cut_point fin
  have four := (cut_lt_point hc).trans_eq (power_point (by norm_num) (by norm_num))
  generalize asif_m64_mid c = z at *
  obtain ⟨p, hp⟩ : ∃ p, p = z.m >>> 10 := ⟨_, rfl⟩
  rw [← hp] at m0 m1 val ⊢
  -- The midpoint is below 4, so its unit is at most `2^-52`.
  have e1 : z.e.toInt ≤ -62 := by
    by_contra h
    have h : (-51:ℤ) ≤ z.e.toInt + 10 := by omega
    have : (2:ℝ)^(53:ℕ) * 2^(-51:ℤ) ≤ p.toNat * 2^(z.e.toInt + 10) := by
      have a : (2:ℝ)^53 ≤ p.toNat := by exact_mod_cast m0
      have b : (2:ℝ)^(-51:ℤ) ≤ 2^(z.e.toInt + 10) := zpow_le_zpow_right₀ one_le_two h
      gcongr
    rw [val] at this
    norm_num at this four
    linarith
  have down : (((((-61#32) - z.e) &&& 0x7ff#32).toNat : ℕ) : ℤ) = -61 - z.e.toInt := by
    have c := BitVec.toInt_eq_toNat_cond z.e
    have l := z.e.isLt
    rw [BitVec.toNat_and, show (0x7ff#32 : W).toNat = 2^11-1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_sub,
      show (-61#32 : W).toNat = 2^32 - 61 by decide]
    split at c <;> omega
  generalize ((-61#32) - z.e) &&& 0x7ff#32 = d at *
  have arg : argument p 2#32 d = cut .binary64 c.toNat := by
    rw [TrigSide.argument_dyadic, ← val, Int.cast_natCast]
    congr 2
    rw [show (2#32 : W).toNat = 2 from rfl]
    push_cast
    omega
  have small : p.toNat ≤ 2^(d.toNat + 53) :=
    m1.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have ends := trig_above_ends_wide cosine p 2#32 d m yk (by omega) small (by omega) m62
  rwa [arg] at ends

/-- The value of a word below 1 as the comparison takes it. -/
theorem word_fraction {u : W64} (h : u.toNat < 1023 * 2^52) (e1 : 1 ≤ u.toNat/2^52) :
    let m := (u &&& 0xfffffffffffff#64) ||| 0x10000000000000#64
    m.toNat < 2^62 ∧
      (m.toNat:ℝ)/(2:ℝ)^(0x433#32 - BitVec.setWidth 32 (u >>> 52)).toNat = real64 u := by
  obtain ⟨m0, m1, val, en⟩ := fields (u := u) (by omega) e1
  dsimp only
  generalize (u &&& 0xfffffffffffff#64) ||| 0x10000000000000#64 = m at *
  generalize BitVec.setWidth 32 (u >>> 52) = e at *
  refine ⟨by omega, ?_⟩
  have k : (0x433#32 - e).toNat = 1075 - u.toNat/2^52 := by
    rw [BitVec.toNat_sub, show (0x433#32 : W).toNat = 1075 from rfl, en]; omega
  rw [val, k, div_eq_mul_inv, ← zpow_natCast, ← zpow_neg]
  congr 2
  omega

/-! ## Results next to `π/2` and at `π` -/

/-- The number of a code. -/
theorem point_const {i k n : ℕ} {m : ℤ} (hi : i < 2^63)
    (h : Float64.val (BitVec.ofNat 64 i) = m * 2^k) (e : n + k = 1074) :
    point .binary64 i = m/2^n := by
  have w : (BitVec.ofNat 64 i).toNat = i := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have p := real64_pos (w := BitVec.ofNat 64 i) (by rw [w]; exact hi)
  rw [w] at p
  rw [← p]
  exact ExpCore.const h e

theorem half_word : finite 0x3ff921fb54442d18#64 ∧
    real64 0x3ff921fb54442d18#64 = 0x1921fb54442d18/2^52 :=
  ⟨by unfold finite; decide,
    ExpCore.const (m := 0x1921fb54442d18) (k := 1022) (n := 52) (by decide +kernel) rfl⟩

/-- `π/2` is above its rounding by more than half of the distance to the midpoint. -/
theorem half_pi_bounds : (0x1921fb54442d18/2^52 : ℝ) + 0.55/2^53 ≤ π/2 ∧
    π/2 ≤ (0x1921fb54442d18/2^52 : ℝ) + 0.56/2^53 := by
  obtain ⟨-, -, -, -, -, h⟩ := half_pi
  rw [half_word.2, ExpCore.const (c := 0x3c91a62633145c07#64) (m := 0x11a62633145c07) (k := 968)
    (n := 106) (by decide +kernel) rfl] at h
  have h := abs_le.mp h
  norm_num at h ⊢
  constructor <;> linarith [h.1, h.2]

theorem half_point : point .binary64 0x3ff921fb54442d18 = 0x1921fb54442d18/2^52 :=
  (point_const (m := 0x1921fb54442d18) (k := 1022) (n := 52) (by norm_num) (by decide +kernel)
    rfl).trans (by norm_num)

theorem half_cuts : cut .binary64 0x3ff921fb54442d17 = (0x1921fb54442d18/2^52 : ℝ) - 1/2^53 ∧
    cut .binary64 0x3ff921fb54442d18 = (0x1921fb54442d18/2^52 : ℝ) + 1/2^53 := by
  have a : point .binary64 0x3ff921fb54442d17 = 0x1921fb54442d17/2^52 :=
    (point_const (m := 0x1921fb54442d17) (k := 1022) (n := 52) (by norm_num) (by decide +kernel)
      rfl).trans (by norm_num)
  have b : point .binary64 0x3ff921fb54442d19 = 0x1921fb54442d19/2^52 :=
    (point_const (m := 0x1921fb54442d19) (k := 1022) (n := 52) (by norm_num) (by decide +kernel)
      rfl).trans (by norm_num)
  constructor
  · rw [cut_eq, a, show 0x3ff921fb54442d17 + 1 = 0x3ff921fb54442d18 from rfl, half_point]
    norm_num
  · rw [cut_eq, half_point, show 0x3ff921fb54442d18 + 1 = 0x3ff921fb54442d19 from rfl, b]
    norm_num

/-- **The results next to `π/2`.** -/
theorem half_pi_near {V : ℝ} (lo : π/2 - 1.01/2^53 ≤ V) (hi : V ≤ π/2 + 1.01/2^55) :
    Nearest64 V 0x3ff921fb54442d18#64 := by
  obtain ⟨p0, p1⟩ := half_pi_bounds
  obtain ⟨c0, c1⟩ := half_cuts
  have up : V < cut .binary64 0x3ff921fb54442d18 := by
    rw [c1]
    norm_num at p1 hi ⊢
    linarith
  have down : cut .binary64 0x3ff921fb54442d17 < V := by
    rw [c0]
    norm_num at p0 lo ⊢
    linarith
  have inf : 0x3ff921fb54442d18 < Format.binary64.inf := by decide +kernel
  rcases lt_or_ge V (point .binary64 0x3ff921fb54442d18) with l | g
  · exact (nearest_of_side (i := 0x3ff921fb54442d17) (by omega)
      ((point_lt_cut _).trans down).le l.le).1 down
  · exact (nearest_of_side (i := 0x3ff921fb54442d18) inf g
      (up.trans (cut_lt_point (Nat.lt_succ_self _))).le).2.1 up

/-- The rounding of `π/2` is an angle whose sine is closer to 1 than any other word. -/
theorem sine_half : 1 - 1/2^53 ≤ sin (0x1921fb54442d18/2^52) := by
  obtain ⟨p0, p1⟩ := half_pi_bounds
  rw [← cos_pi_div_two_sub]
  refine le_trans ?_ (one_sub_sq_div_two_le_cos (x := _))
  have a : (0:ℝ) ≤ π/2 - 0x1921fb54442d18/2^52 := by
    linarith [show (0:ℝ) ≤ 0.55/2^53 by positivity]
  have b : π/2 - 0x1921fb54442d18/2^52 ≤ 1/2^53 := by
    linarith [show (0.56:ℝ)/2^53 ≤ 1/2^53 by norm_num]
  have : (π/2 - 0x1921fb54442d18/2^52)^2 ≤ (1/2^53)^2 := by gcongr
  linarith [show ((1:ℝ)/2^53)^2/2 ≤ 1/2^53 by norm_num]

theorem pi_point : point .binary64 0x400921fb54442d18 = 0x1921fb54442d18/2^51 :=
  (point_const (m := 0x1921fb54442d18) (k := 1023) (n := 51) (by norm_num) (by decide +kernel)
    rfl).trans (by norm_num)

/-- `π` rounded. -/
theorem pi_nearest : Nearest64 π 0x400921fb54442d18#64 := by
  obtain ⟨p0, p1⟩ := half_pi_bounds
  have next : point .binary64 0x400921fb54442d19 = 0x1921fb54442d19/2^51 :=
    (point_const (m := 0x1921fb54442d19) (k := 1023) (n := 51) (by norm_num) (by decide +kernel)
      rfl).trans (by norm_num)
  have low : point .binary64 0x400921fb54442d18 ≤ π := by
    rw [pi_point]
    norm_num at p0 ⊢
    linarith
  have up : π < cut .binary64 0x400921fb54442d18 := by
    rw [cut_eq, pi_point, show 0x400921fb54442d18 + 1 = 0x400921fb54442d19 from rfl, next]
    norm_num at p1 ⊢
    linarith
  exact (nearest_of_side (i := 0x400921fb54442d18) (by decide +kernel) low
    (up.trans (cut_lt_point (Nat.lt_succ_self _))).le).2.1 up

end AsIfReal.Math64.ArcResult
