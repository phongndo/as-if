import AsIf.Math64.Source.Log10
import AsIfReal.Math64.LogRound
import AsIfReal.Math64.Midpoint
import AsIfReal.Math64.Ten

/-!
**`as_if_log10_cr` is the decimal logarithm, correctly rounded**, for every binary64 word. The
logarithm is an integer for the numbers `10^0` to `10^22`, and irrational for all others.
-/

namespace AsIfReal.Math64.LogTen
open AsIf AsIf.Math64 AsIf.Float64 LogCore LogRound

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

/-! The product with `1 / log 10`. -/

/-- The two words of `1 / log 10`. -/
def invHi : W64 := 0x3fdbcb7b1526e50e#64
def invLo : W64 := 0x3c695355baaafad3#64

theorem inverse : finite invHi ∧ finite invLo ∧ 0.4342 ≤ |real64 invHi| ∧ |real64 invHi| ≤ 0.4343 ∧
    |real64 invLo| ≤ 1/2^56 ∧ |real64 invHi + real64 invLo - 1/Real.log 10| ≤ 1/2^105 := by
  have a := Near.const (w := invHi) (0x1bcb7b1526e50e/2^54) 0 (by decide +kernel) rfl rfl
  have b := Near.const (w := invLo) (0x195355baaafad3/2^109) 0 (by decide +kernel) rfl rfl
  have ea := sub_eq_zero.mp (abs_nonpos_iff.mp (a.2.trans (le_of_eq (by norm_num))))
  have eb := sub_eq_zero.mp (abs_nonpos_iff.mp (b.2.trans (le_of_eq (by norm_num))))
  obtain ⟨l1, l2⟩ := Ten.ln10_bounds
  have p : 0 < Real.log 10 := by linarith
  have n := Ten.ln10_near
  refine ⟨a.1, b.1, by rw [ea]; norm_num [abs_of_pos], by rw [ea]; norm_num [abs_of_pos],
    by rw [eb]; norm_num [abs_of_pos], ?_⟩
  rw [ea, eb]
  push_cast
  unfold Ten.ln10 at n
  generalize Real.log 10 = L at *
  rw [show (0x1bcb7b1526e50e:ℝ)/2^54 + 0x195355baaafad3/2^109 - 1/L =
    ((0x1bcb7b1526e50e/2^54 + 0x195355baaafad3/2^109)*L - 1)/L by
    field_simp, abs_div, abs_of_pos p, div_le_iff₀ p]
  rw [abs_le] at n ⊢
  constructor <;> linarith [n.1, n.2]

/-- The logarithm to the base 10 as two words. -/
def convert (y : Sdd) : Sdd :=
  let z : Sdd := asif_m64_two_prod y.hi invHi
  Sdd.mk z.hi (dfma y.hi invLo (dfma y.lo invHi z.lo))

/-- `L` is the natural logarithm, with the errors of `ln_correct`. -/
theorem convert_near {y : Sdd} {L : ℝ} (fy : finiteDD y) (l : |real64 y.lo| ≤ |realDD y|/2^53)
    (a : |realDD y - L| ≤ 1/2^72) (r : |realDD y - L| ≤ |L|/2^65) (v1 : 1/2^53 ≤ |L|)
    (v2 : |L| ≤ 750) :
    finiteDD (convert y) ∧ |real64 (convert y).lo| ≤ |real64 (convert y).hi|/2^51 ∧
      |real64 (convert y).hi + real64 (convert y).lo - L/Real.log 10| ≤ 3/4*(1/2^71) ∧
      |real64 (convert y).hi + real64 (convert y).lo - L/Real.log 10| ≤
        3/4*(|L/Real.log 10|/2^64) := by
  obtain ⟨fh, fl⟩ := fy
  obtain ⟨i1, i2, i0, i3, i4, i5⟩ := inverse
  obtain ⟨b1, b2⟩ := Ten.ln10_bounds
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
  have m0 : |real64 y.hi| * 0.4342 ≤ |real64 y.hi * real64 invHi| := by rw [abs_mul]; gcongr
  have m1 : |real64 y.hi * real64 invHi| ≤ |real64 y.hi| * 0.4343 := by rw [abs_mul]; gcongr
  have m2 : |real64 y.lo * real64 invHi| ≤ |real64 y.lo| * 0.4343 := by rw [abs_mul]; gcongr
  have m3 : |real64 y.hi * real64 invLo| ≤ |real64 y.hi| * (1/2^56) := by rw [abs_mul]; gcongr
  have m4 : |real64 y.lo * real64 invLo| ≤ |real64 y.lo| * (1/2^56) := by rw [abs_mul]; gcongr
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
      |real64 y.hi + real64 y.lo - L| * 0.4344 := by
    rw [abs_mul]; gcongr; exact w0.trans (by norm_num)
  have w2 : |L*(real64 invHi + real64 invLo - 1/Real.log 10)| ≤ |L| * (1/2^105) := by
    rw [abs_mul]; gcongr
  have w3 : 0.4342*|L| ≤ |L/Real.log 10| := by
    have p : 0 < Real.log 10 := by linarith
    rw [abs_div, abs_of_pos p, le_div_iff₀ p]
    nlinarith [abs_nonneg L]
  have total := abs_dif (abs_sum (abs_sum (abs_sum k2 g2) w1) w2) m4
  rw [show real64 k - (real64 y.hi * real64 invLo + real64 g) +
      (real64 g - (real64 y.lo * real64 invHi + real64 z.lo)) +
      (real64 y.hi + real64 y.lo - L)*(real64 invHi + real64 invLo) +
      L*(real64 invHi + real64 invLo - 1/Real.log 10) - real64 y.lo * real64 invLo =
      real64 z.hi + real64 k - L/Real.log 10 by linear_combination -z3] at total
  constructor <;> linarith

theorem log10_close (fuel : ℕ) {x : W64} (h0 : 0 < x.toNat) (h : x.toNat < 0x7ff0000000000000)
    (one : x ≠ 0x3ff0000000000000#64) :
    as_if_log10_cr fuel x =
      close fuel (convert (asif_m64_ln (asif_m64_normalize x))).hi
        (convert (asif_m64_ln (asif_m64_normalize x))).lo
        0x3b80000000000000#64 (asif_m64_normalize x) 0x280000000000000#64 3#32 := by
  unfold as_if_log10_cr
  dsimp only
  rw [range, decide_eq_true ⟨h0, h⟩, beq_eq_false_iff_ne.mpr one, Bool.not_true, Bool.cond_false,
    Bool.cond_false]
  unfold close convert invHi invLo
  dsimp only

theorem mantissa_ten : Mantissa (0x280000000000000#64) := by constructor <;> decide

theorem scaled_ten : scaled 0x280000000000000#64 3#32 = 10 := by
  rw [scaled, show (0x280000000000000#64).toNat = 5*2^55 from rfl,
    show (3#32).toInt = 3 from rfl]
  norm_num

/-- A positive word as an integer times a power of two. -/
theorem split {x : W64} (fx : finite x) (pos : 0 < real64 x) :
    ∃ m e : ℤ, 0 < m ∧ m < 2^53 ∧ real64 x = m * 2^e := by
  obtain ⟨m, e, hx, h1, -, -, -⟩ := mantissa fx
  refine ⟨m, e, ?_, (abs_lt.mp h1).2, hx⟩
  by_contra n
  have n : (m:ℝ) ≤ 0 := by exact_mod_cast not_lt.mp n
  have p : (0:ℝ) < 2^e := by positivity
  rw [hx] at pos
  nlinarith

/-- The decimal logarithm of a word is never a midpoint. -/
theorem free {x : W64} (fx : finite x) (pos : 0 < real64 x) (i : ℕ) :
    |Real.logb 10 (real64 x)| ≠ cut .binary64 i := by
  obtain ⟨m, e, m0, m1, hx⟩ := split fx pos
  by_cases h : ∃ j : ℕ, real64 x = 10^j
  · obtain ⟨j, hj⟩ := h
    have s : j ≤ 22 := by
      refine (ten_short (c := m.toNat) (d := e) ?_).1 (by omega)
      rw [← hj, hx, show ((m.toNat : ℕ) : ℝ) = m by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg m0.le]]
    rw [hj, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, abs_of_nonneg (by simp)]
    have e : (j:ℝ) = ((j:ℤ):ℝ) * 2^(0:ℤ) := by simp
    have s' : (j:ℝ) ≤ 22 := by exact_mod_cast s
    rw [e]
    refine dyadic_ne_cut ?_ (by norm_num) (by positivity) (in_range ?_) i
    · rw [abs_of_nonneg (by positivity)]; omega
    · rw [← e, abs_of_nonneg (by positivity)]; exact s'.trans (by norm_num)
  · obtain ⟨c, hc⟩ := ExpStep.cut_dyadic i
    have n := logb_ten_ne_dyadic (e := e) (h := m0) (h1 := fun j c => h ⟨j, by rw [hx, c]⟩)
    rw [← hx] at n
    rw [hc]
    rcases abs_choice (Real.logb 10 (real64 x)) with a | a <;> rw [a]
    · exact n _ _
    · intro h
      refine n (-c) (-1075) ((neg_eq_iff_eq_neg.mp h).trans ?_)
      rw [Int.cast_neg, neg_mul]

end AsIfReal.Math64.LogTen

namespace AsIfReal.Math64
open AsIf AsIf.Math64 AsIf.Float64 LogCore LogRound LogTen

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

/-- **`as_if_log10_cr` is correctly rounded.** For every positive finite input other than 1, normal
or subnormal, the program ends, and the result is the real number `log₁₀ x` rounded to nearest, ties
to even. -/
theorem log10_correct {x : W64} (fx : finite x) (pos : 0 < real64 x) (ne : real64 x ≠ 1) :
    ∃ y, Rounds64 (Real.logb 10 (real64 x)) y ∧
      ∃ n, ∀ fuel ≥ n, as_if_log10_cr fuel x = some y := by
  obtain ⟨h0, h⟩ := positive fx pos
  obtain ⟨m1, m2, e1, -⟩ := normalize_eq h0 h
  have X := normalize_real h0 h
  have cuts := free fx pos
  obtain ⟨fy, l, a, r⟩ := ln_correct h0 h ne
  simp only [log10_close _ h0 h fun c => ne (by rw [c]; exact real64_one)]
  generalize asif_m64_normalize x = n at *
  obtain ⟨-, v1, v2⟩ := log_size m1 m2 (by omega) (by omega) X ne
  obtain ⟨z1, z2⟩ := argument m1 m2 e1
  rw [← X] at z2
  obtain ⟨⟨fh, fl⟩, s, a, r⟩ := convert_near fy l a r v1 v2
  generalize convert (asif_m64_ln n) = y at *
  obtain ⟨c0, c1⟩ := real64_power (w := 0x3b80000000000000#64) (b := 952) rfl (by decide)
    (by decide)
  have c1 : real64 0x3b80000000000000#64 = 1/2^71 := by
    rw [c1, show ((952:ℕ):ℤ) - 1023 = -((71:ℕ):ℤ) by norm_num, zpow_neg, zpow_natCast, one_div]
  obtain ⟨b1, b2⟩ := Ten.ln10_bounds
  have b0 : 0 < Real.log 10 := by linarith
  have size : |Real.log (real64 x) / Real.log 10| * Real.log 10 = |Real.log (real64 x)| := by
    rw [abs_div, abs_of_pos b0, div_mul_cancel₀ _ b0.ne']
  have q0 := abs_nonneg (Real.log (real64 x) / Real.log 10)
  have q1 := mul_le_mul_of_nonneg_left b1.le q0
  have q2 := mul_le_mul_of_nonneg_left b2.le q0
  rw [size] at q1 q2
  refine close_rounds_cut fh fl c0 (by rw [c1]) (by rw [c1]; norm_num)
    (by unfold Real.logb; linarith) (by unfold Real.logb; linarith) s
    (by rw [c1]; exact a) r cuts ?_
  intro minus y s _ other
  have p : (10:ℝ) ^ dyadic minus y s ≠ real64 x := fun c => other (by
    rw [← c, Real.logb_rpow (by norm_num) (by norm_num)])
  obtain ⟨N, hN⟩ := ln_side_rpow_ends (minus := minus) (y := y) (s := s) z1 mantissa_ten
    (by rw [z2, scaled_ten]; exact p)
  refine ⟨N, fun fuel le => ?_⟩
  rw [hN fuel le, z2, scaled_ten]
  simp only [← Real.logb_lt_iff_lt_rpow (by norm_num : (1:ℝ) < 10) pos]

/-- **The exact results**: `log₁₀ (10^n)` is the number `n`. -/
theorem log10_power {x : W64} {n : ℕ} (fx : finite x) (h : real64 x = 10^n) (n0 : 0 < n) :
    ∃ y, finite y ∧ real64 y = n ∧ ∃ N, ∀ fuel ≥ N, as_if_log10_cr fuel x = some y := by
  have one : real64 x ≠ 1 := by
    rw [h]; exact (one_lt_pow₀ (by norm_num) n0.ne').ne'
  obtain ⟨y, hy, N, hN⟩ := log10_correct fx (by rw [h]; positivity) one
  obtain ⟨m, e, m0, m1, hx⟩ := LogTen.split fx (by rw [h]; positivity)
  have s : n ≤ 22 := by
    refine (ten_short (c := m.toNat) (d := e) ?_).1 (by omega)
    rw [← h, hx, show ((m.toNat : ℕ) : ℝ) = m by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg m0.le]]
  have s' : (n:ℝ) ≤ 22 := by exact_mod_cast s
  have p' : (0:ℝ) < n := by exact_mod_cast n0
  rw [h, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hy
  obtain ⟨c, fc, hc⟩ := exists_word (m := n) (e := 0)
    (by rw [abs_of_nonneg (by positivity)]; omega) (by norm_num) (in_range (by
      rw [zpow_zero, mul_one, Int.cast_natCast, abs_of_pos p']; exact s'.trans (by norm_num)))
  rw [zpow_zero, mul_one, Int.cast_natCast] at hc
  have q := (rounded_self fc).rounds (by rw [hc]; exact p'.ne')
  rw [hc] at q
  refine ⟨y, ?_⟩
  rcases hy with ⟨-, hy⟩ | ⟨hy, -⟩
  · rcases q with ⟨-, q⟩ | ⟨q, -⟩
    · rw [BitVec.eq_of_toNat_eq (hy.unique q)] at hN ⊢
      exact ⟨fc, hc, N, hN⟩
    · linarith
  · linarith

/-- **All other decimal logarithms are irrational.** -/
theorem log10_irrational {x : W64} (fx : finite x) (pos : 0 < real64 x)
    (h : ∀ n ≤ 22, real64 x ≠ 10^n) : Irrational (Real.logb 10 (real64 x)) := by
  obtain ⟨m, e, m0, m1, hx⟩ := LogTen.split fx pos
  have none (j : ℕ) : (m:ℝ) * 2^e ≠ 10^j := by
    intro c
    refine h j ((ten_short (c := m.toNat) (d := e) ?_).1 (by omega)) (by rw [hx, c])
    rw [← c, show ((m.toNat : ℕ) : ℝ) = m by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg m0.le]]
  rw [hx]
  exact irrational_logb_ten_dyadic m0 none

/-- **Every input.** Both zeros give `-inf`, 1 gives `+0` and `+inf` gives `+inf`. Negative numbers,
`-inf` and NaNs give the NaN of the model. All other inputs are correctly rounded. -/
theorem log10_every (x : W64) :
    (x.toNat % 2^63 = 0 ∧ ∀ fuel, as_if_log10_cr fuel x = some 0xfff0000000000000#64) ∨
    (x = 0x3ff0000000000000#64 ∧ ∀ fuel, as_if_log10_cr fuel x = some 0#64) ∨
    (finite x ∧ 0 < real64 x ∧ real64 x ≠ 1 ∧ ∃ y, Rounds64 (Real.logb 10 (real64 x)) y ∧
      ∃ n, ∀ fuel ≥ n, as_if_log10_cr fuel x = some y) ∨
    (x = 0x7ff0000000000000#64 ∧ ∀ fuel, as_if_log10_cr fuel x = some x) ∨
    ((0x7ff0000000000000 < x.toNat % 2^63 ∨ 2^63 < x.toNat) ∧
      ∀ fuel, as_if_log10_cr fuel x = some 0x7ff8000000000000#64) := by
  rcases cases x with ⟨h, c⟩ | ⟨rfl, one⟩ | h | ⟨h, c⟩ | ⟨h, c⟩
  · exact .inl ⟨h, fun fuel => by
      unfold as_if_log10_cr; dsimp only; rw [c.1, c.2, Bool.cond_true]⟩
  · exact .inr (.inl ⟨rfl, fun fuel => by
      unfold as_if_log10_cr
      dsimp only
      rw [range, decide_eq_true (by decide), Bool.not_true, Bool.cond_false, beq_self_eq_true,
        Bool.cond_true]⟩)
  · exact .inr (.inr (.inl ⟨h.1, h.2.1, h.2.2, log10_correct h.1 h.2.1 h.2.2⟩))
  · exact .inr (.inr (.inr (.inl ⟨h, fun fuel => by
      unfold as_if_log10_cr; dsimp only; rw [c.1, c.2, Bool.cond_true]⟩)))
  · exact .inr (.inr (.inr (.inr ⟨h, fun fuel => by
      unfold as_if_log10_cr; dsimp only; rw [c.1, c.2, Bool.cond_true]⟩)))

end AsIfReal.Math64
