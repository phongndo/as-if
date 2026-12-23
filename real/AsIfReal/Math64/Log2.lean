import AsIf.Math64.Source.Log2
import AsIfReal.Math64.Irrational
import AsIfReal.Math64.LogRound

/-!
**`as_if_log2_cr` is the logarithm to the base 2, correctly rounded**, for every binary64 word.
-/

namespace AsIfReal.Math64.LogTwo
open AsIf AsIf.Math64 AsIf.Float64 LogCore LogRound

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

/-! The product with `1 / log 2`. -/

/-- The two words of `1 / log 2`. -/
def invHi : W64 := 0x3ff71547652b82fe#64
def invLo : W64 := 0x3c7777d0ffda0d24#64

theorem inverse : finite invHi ∧ finite invLo ∧ 1.4426 ≤ |real64 invHi| ∧ |real64 invHi| ≤ 1.4427 ∧
    |real64 invLo| ≤ 1/2^55 ∧ |real64 invHi + real64 invLo - 1/Real.log 2| ≤ 1/2^105 := by
  have a := Near.const (w := invHi) (6497320848556798/2^52) 0 (by decide +kernel) rfl rfl
  have b := Near.const (w := invLo) (6605663993728292/2^108) 0 (by decide +kernel) rfl rfl
  have ea := sub_eq_zero.mp (abs_nonpos_iff.mp (a.2.trans (le_of_eq (by norm_num))))
  have eb := sub_eq_zero.mp (abs_nonpos_iff.mp (b.2.trans (le_of_eq (by norm_num))))
  obtain ⟨l1, l2⟩ := log_two_bounds
  have p : 0 < Real.log 2 := by linarith
  have n := ln2_near
  refine ⟨a.1, b.1, by rw [ea]; norm_num [abs_of_pos], by rw [ea]; norm_num [abs_of_pos],
    by rw [eb]; norm_num [abs_of_pos], ?_⟩
  rw [ea, eb]
  push_cast
  unfold ln2 at n
  generalize Real.log 2 = L at *
  rw [show (6497320848556798:ℝ)/2^52 + 6605663993728292/2^108 - 1/L =
    ((6497320848556798/2^52 + 6605663993728292/2^108)*L - 1)/L by
    field_simp, abs_div, abs_of_pos p, div_le_iff₀ p]
  rw [abs_le] at n ⊢
  constructor <;> linarith [n.1, n.2]

/-- The logarithm to the base 2 as two words. -/
def convert (y : Sdd) : Sdd :=
  let z : Sdd := asif_m64_two_prod y.hi invHi
  Sdd.mk z.hi (dfma y.hi invLo (dfma y.lo invHi z.lo))

/-- `L` is the natural logarithm, with the errors of `ln_correct`. -/
theorem convert_near {y : Sdd} {L : ℝ} (fy : finiteDD y) (l : |real64 y.lo| ≤ |realDD y|/2^53)
    (a : |realDD y - L| ≤ 1/2^72) (r : |realDD y - L| ≤ |L|/2^65) (v1 : 1/2^53 ≤ |L|)
    (v2 : |L| ≤ 750) :
    finiteDD (convert y) ∧ |real64 (convert y).lo| ≤ |real64 (convert y).hi|/2^51 ∧
      |real64 (convert y).hi + real64 (convert y).lo - L/Real.log 2| ≤ 3/4*(1/2^70) ∧
      |real64 (convert y).hi + real64 (convert y).lo - L/Real.log 2| ≤
        3/4*(|L/Real.log 2|/2^64) := by
  obtain ⟨fh, fl⟩ := fy
  obtain ⟨i1, i2, i0, i3, i4, i5⟩ := inverse
  obtain ⟨b1, b2⟩ := log_two_bounds
  unfold realDD at l a r
  have hi0 := abs_nonneg (real64 y.hi)
  have s := abs_sum (le_refl |real64 y.hi|) (le_refl |real64 y.lo|)
  have s1 := abs_sum r (le_refl |L|)
  rw [sub_add_cancel] at s1
  have s2 := abs_dif (le_refl |real64 y.hi + real64 y.lo|) r
  rw [sub_sub_cancel] at s2
  have t := tiny_small
  have t0 := tiny_pos
  unfold convert
  dsimp only
  have big {x : ℝ} (h : |x| ≤ 2^20) : |x| ≤ 2^1023 := in_range h
  have m0 : |real64 y.hi| * 1.4426 ≤ |real64 y.hi * real64 invHi| := by rw [abs_mul]; gcongr
  have m1 : |real64 y.hi * real64 invHi| ≤ |real64 y.hi| * 1.4427 := by rw [abs_mul]; gcongr
  have m2 : |real64 y.lo * real64 invHi| ≤ |real64 y.lo| * 1.4427 := by rw [abs_mul]; gcongr
  have m3 : |real64 y.hi * real64 invLo| ≤ |real64 y.hi| * (1/2^55) := by rw [abs_mul]; gcongr
  have m4 : |real64 y.lo * real64 invLo| ≤ |real64 y.lo| * (1/2^55) := by rw [abs_mul]; gcongr
  have least : (2:ℝ)^(-969:ℤ) ≤ 1/2^60 := by
    rw [show (-969:ℤ) = -((969:ℕ):ℤ) by norm_num, zpow_neg, zpow_natCast, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have s3 := abs_dif (le_refl |real64 y.hi + real64 y.lo|) (le_refl |real64 y.lo|)
  rw [add_sub_cancel_right] at s3
  obtain ⟨⟨z1, z2⟩, -, z3, z4⟩ := two_prod_exact fh i1 (big (by linarith))
    (.inl (least.trans (by linarith)))
  generalize asif_m64_two_prod y.hi invHi = z at *
  unfold realDD at z3
  have g0 := abs_sum m2 z4
  obtain ⟨g1, g2⟩ := dfma_spec fl i1 z2 (big (by linarith))
  generalize dfma y.lo invHi z.lo = g at *
  have g3 := abs_sum g2 g0
  rw [sub_add_cancel] at g3
  have k0 := abs_sum m3 g3
  obtain ⟨k1, k2⟩ := dfma_spec fh i2 g1 (big (by linarith))
  generalize dfma y.hi invLo g = k at *
  have k3 := abs_sum k2 k0
  rw [sub_add_cancel] at k3
  have z5 := abs_sum (le_refl |real64 z.hi|) z4
  rw [z3] at z5
  refine ⟨⟨z1, k1⟩, by linarith, ?_⟩
  -- the error
  have w0 := abs_sum i3 i4
  have w1 : |(real64 y.hi + real64 y.lo - L)*(real64 invHi + real64 invLo)| ≤
      |real64 y.hi + real64 y.lo - L| * 1.4428 := by
    rw [abs_mul]; gcongr; exact w0.trans (by norm_num)
  have w2 : |L*(real64 invHi + real64 invLo - 1/Real.log 2)| ≤ |L| * (1/2^105) := by
    rw [abs_mul]; gcongr
  have w3 : 1.44*|L| ≤ |L/Real.log 2| := by
    have p : 0 < Real.log 2 := by linarith
    rw [abs_div, abs_of_pos p, le_div_iff₀ p]
    nlinarith [abs_nonneg L]
  have total := abs_dif (abs_sum (abs_sum (abs_sum k2 g2) w1) w2) m4
  rw [show real64 k - (real64 y.hi * real64 invLo + real64 g) +
      (real64 g - (real64 y.lo * real64 invHi + real64 z.lo)) +
      (real64 y.hi + real64 y.lo - L)*(real64 invHi + real64 invLo) +
      L*(real64 invHi + real64 invLo - 1/Real.log 2) - real64 y.lo * real64 invLo =
      real64 z.hi + real64 k - L/Real.log 2 by linear_combination -z3] at total
  constructor <;> linarith

/-! The powers of two. -/

/-- `asif_m64_normalize` finds the powers of two. -/
theorem power_iff {m : ℕ} {e : ℤ} (m1 : 2^52 ≤ m) (m2 : m < 2^53) :
    (∃ j : ℤ, (m:ℝ) * 2^(e - 1126) = 2^j) ↔ m = 2^52 := by
  constructor
  · rintro ⟨j, hj⟩
    have h : (m:ℝ) = 2^(j - e + 1126) := by
      rw [show j - e + 1126 = j - (e - 1126) by ring, zpow_sub₀ two_ne_zero,
        eq_div_iff (by positivity)]
      exact hj
    have a : (2:ℝ)^(52:ℤ) ≤ 2^(j - e + 1126) := by rw [← h]; exact_mod_cast m1
    have b : (2:ℝ)^(j - e + 1126) < 2^(53:ℤ) := by rw [← h]; exact_mod_cast m2
    have a := (zpow_le_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp a
    have b := (zpow_lt_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp b
    rw [show j - e + 1126 = 52 by omega] at h
    exact_mod_cast h
  · rintro rfl
    refine ⟨e - 1074, ?_⟩
    rw [show e - 1074 = (e - 1126) + (52:ℕ) by push_cast; ring, zpow_add₀ two_ne_zero, zpow_natCast]
    push_cast
    ring

theorem log2_power (fuel : ℕ) {x : W64} (h0 : 0 < x.toNat) (h : x.toNat < 0x7ff0000000000000)
    (p : (asif_m64_normalize x).m = 0x10000000000000#64) :
    as_if_log2_cr fuel x = some (i64d ((asif_m64_normalize x).e - 0x432#64)) := by
  unfold as_if_log2_cr
  dsimp only
  rw [range, decide_eq_true ⟨h0, h⟩, p, beq_self_eq_true, Bool.not_true, Bool.cond_false,
    Bool.cond_true]

theorem log2_close (fuel : ℕ) {x : W64} (h0 : 0 < x.toNat) (h : x.toNat < 0x7ff0000000000000)
    (p : (asif_m64_normalize x).m ≠ 0x10000000000000#64) :
    as_if_log2_cr fuel x =
      close fuel (convert (asif_m64_ln (asif_m64_normalize x))).hi
        (convert (asif_m64_ln (asif_m64_normalize x))).lo
        0x3b90000000000000#64 (asif_m64_normalize x) 0x200000000000000#64 1#32 := by
  unfold as_if_log2_cr
  dsimp only
  rw [range, decide_eq_true ⟨h0, h⟩, beq_eq_false_iff_ne.mpr p, Bool.not_true, Bool.cond_false,
    Bool.cond_false]
  unfold close convert invHi invLo
  dsimp only

/-- **A power of two.** The result is the exponent, without an error. -/
theorem power {x : W64} (h0 : 0 < x.toNat) (h : x.toNat < 0x7ff0000000000000)
    (p : (asif_m64_normalize x).m.toNat = 2^52) :
    ∃ y, (∀ fuel, as_if_log2_cr fuel x = some y) ∧ finite y ∧
      real64 y = Real.logb 2 (real64 x) ∧ (real64 x = 1 → y = 0#64) := by
  obtain ⟨-, -, e1, -⟩ := normalize_eq h0 h
  have X := normalize_real h0 h
  simp only [log2_power _ h0 h (BitVec.eq_of_toNat_eq p)]
  generalize asif_m64_normalize x = n at *
  have t : (n.e - 0x432#64).toInt = (n.e.toNat : ℤ) - 1074 := by
    rw [BitVec.toInt_sub, BitVec.toInt_eq_toNat_of_lt (by omega),
      show (0x432#64).toInt = 1074 from rfl]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have X : real64 x = 2^((n.e.toNat : ℤ) - 1074) := by
    rw [X, p, show (n.e.toNat : ℤ) - 1074 = ((n.e.toNat : ℤ) - 1126) + (52:ℕ) by push_cast; ring,
      zpow_add₀ two_ne_zero, zpow_natCast]
    push_cast
    ring
  obtain ⟨f, v⟩ := i64d_exact (i := n.e - 0x432#64) (by rw [t, abs_le]; constructor <;> omega)
  refine ⟨i64d (n.e - 0x432#64), fun _ => rfl, f, ?_, fun one => ?_⟩
  · rw [v, t, X, ← Real.rpow_intCast, Real.logb_rpow (by norm_num) (by norm_num)]
  · rw [X] at one
    have z := (zpow_eq_one_iff_right₀ (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).mp one
    rw [show n.e = 0x432#64 from BitVec.eq_of_toNat_eq (by
      rw [show (0x432#64).toNat = 1074 from rfl]; omega)]
    decide +kernel

end AsIfReal.Math64.LogTwo

namespace AsIfReal.Math64
open AsIf AsIf.Math64 AsIf.Float64 LogCore LogRound LogTwo

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

/-- **`as_if_log2_cr` is correctly rounded.** For every positive finite input other than 1, normal
or subnormal, the program ends, and the result is the real number `log2 x` rounded to nearest, ties
to even. -/
theorem log2_correct {x : W64} (fx : finite x) (pos : 0 < real64 x) (ne : real64 x ≠ 1) :
    ∃ y, Rounds64 (Real.logb 2 (real64 x)) y ∧
      ∃ n, ∀ fuel ≥ n, as_if_log2_cr fuel x = some y := by
  obtain ⟨h0, h⟩ := positive fx pos
  obtain ⟨m1, m2, e1, -⟩ := normalize_eq h0 h
  have X := normalize_real h0 h
  have v0 : Real.logb 2 (real64 x) ≠ 0 := by
    rw [Real.logb, div_ne_zero_iff]
    exact ⟨Real.log_ne_zero_of_pos_of_ne_one pos ne, by linarith [log_two_bounds.1]⟩
  by_cases p : (asif_m64_normalize x).m.toNat = 2^52
  · obtain ⟨y, hy, f, v, -⟩ := power h0 h p
    refine ⟨y, ?_, 0, fun fuel _ => hy fuel⟩
    rw [← v] at v0 ⊢
    exact (rounded_self f).rounds v0
  obtain ⟨fy, l, a, r⟩ := ln_correct h0 h ne
  simp only [log2_close _ h0 h fun c => p (congrArg BitVec.toNat c)]
  generalize asif_m64_normalize x = n at *
  obtain ⟨-, v1, v2⟩ := log_size m1 m2 (by omega) (by omega) X ne
  obtain ⟨z1, z2⟩ := argument m1 m2 e1
  rw [← X] at z2
  obtain ⟨⟨fh, fl⟩, s, a, r⟩ := convert_near fy l a r v1 v2
  generalize convert (asif_m64_ln n) = y at *
  obtain ⟨c0, c1⟩ := real64_power (w := 0x3b90000000000000#64) (b := 953) rfl (by decide)
    (by decide)
  have c1 : real64 0x3b90000000000000#64 = 1/2^70 := by
    rw [c1, show ((953:ℕ):ℤ) - 1023 = -((70:ℕ):ℤ) by norm_num, zpow_neg, zpow_natCast, one_div]
  have none (j : ℤ) : real64 x ≠ 2^j := by
    rw [X]; exact fun c => p ((power_iff m1 m2).mp ⟨j, c⟩)
  obtain ⟨b1, b2⟩ := log_two_bounds
  have b0 : 0 < Real.log 2 := by linarith
  have size : |Real.log (real64 x) / Real.log 2| * Real.log 2 = |Real.log (real64 x)| := by
    rw [abs_div, abs_of_pos b0, div_mul_cancel₀ _ b0.ne']
  have q0 := abs_nonneg (Real.log (real64 x) / Real.log 2)
  have q1 := mul_le_mul_of_nonneg_left b1 q0
  have q2 := mul_le_mul_of_nonneg_left b2 q0
  rw [size] at q1 q2
  unfold Real.logb
  refine close_rounds fh fl c0 (by rw [c1]; norm_num) (by rw [c1]; norm_num) (by linarith)
    (by linarith) s (by rw [c1]; exact a) r ?_ ?_
  · intro m k
    have := AsIfReal.Math64.logb_two_ne_dyadic (m := n.m.toNat) (e := (n.e.toNat : ℤ) - 1126)
      (n := m) (k := k) (by omega) (fun j => by have := none j; rw [X] at this; exact_mod_cast this)
    rw [X]
    exact_mod_cast this
  · intro minus y s _
    obtain ⟨N, hN⟩ := ln_side_two_ends (minus := minus) (y := y) (s := s) z1
      (fun j _ => by rw [z2]; exact none j)
    refine ⟨N, fun fuel le => ?_⟩
    rw [hN fuel le, z2]
    simp only [← Real.logb_lt_iff_lt_rpow (by norm_num : (1:ℝ) < 2) pos, Real.logb]

/-- **Every input.** Both zeros give `-inf`, 1 gives `+0` and `+inf` gives `+inf`. Negative numbers,
`-inf` and NaNs give the NaN of the model. All other inputs are correctly rounded. -/
theorem log2_every (x : W64) :
    (x.toNat % 2^63 = 0 ∧ ∀ fuel, as_if_log2_cr fuel x = some 0xfff0000000000000#64) ∨
    (x = 0x3ff0000000000000#64 ∧ ∀ fuel, as_if_log2_cr fuel x = some 0#64) ∨
    (finite x ∧ 0 < real64 x ∧ real64 x ≠ 1 ∧ ∃ y, Rounds64 (Real.logb 2 (real64 x)) y ∧
      ∃ n, ∀ fuel ≥ n, as_if_log2_cr fuel x = some y) ∨
    (x = 0x7ff0000000000000#64 ∧ ∀ fuel, as_if_log2_cr fuel x = some x) ∨
    ((0x7ff0000000000000 < x.toNat % 2^63 ∨ 2^63 < x.toNat) ∧
      ∀ fuel, as_if_log2_cr fuel x = some 0x7ff8000000000000#64) := by
  rcases cases x with ⟨h, c⟩ | ⟨rfl, one⟩ | h | ⟨h, c⟩ | ⟨h, c⟩
  · exact .inl ⟨h, fun fuel => by
      unfold as_if_log2_cr; dsimp only; rw [c.1, c.2, Bool.cond_true]⟩
  · obtain ⟨y, hy, -, -, z⟩ := power (x := 0x3ff0000000000000#64) (by decide) (by decide)
      (by decide)
    exact .inr (.inl ⟨rfl, fun fuel => by rw [hy, z one]⟩)
  · exact .inr (.inr (.inl ⟨h.1, h.2.1, h.2.2, log2_correct h.1 h.2.1 h.2.2⟩))
  · exact .inr (.inr (.inr (.inl ⟨h, fun fuel => by
      unfold as_if_log2_cr; dsimp only; rw [c.1, c.2, Bool.cond_true]⟩)))
  · exact .inr (.inr (.inr (.inr ⟨h, fun fuel => by
      unfold as_if_log2_cr; dsimp only; rw [c.1, c.2, Bool.cond_true]⟩)))

end AsIfReal.Math64
