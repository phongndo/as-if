import AsIfReal.Math64.Turn
import AsIf.Math64.Widen
import AsIf.Math64.Source.Sinpi
import AsIf.Math64.Source.Cospi

/-!
**`as_if_sinpi_cr` and `as_if_cospi_cr` round `sin(π x)` and `cos(π x)` correctly for every binary64
`x`**: `sinpi_correct` and `cospi_correct` for the finite ones, `sinpi_special` and `cospi_special`
for the infinities and NaNs.
-/

namespace AsIfReal.Math64.Sinpi
open AsIf AsIf.Grid AsIf.Math64 AsIf.Float64 Real SineRound Turn

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

/-! Signs. -/

/-- The sign bit of a word. -/
def neg (w : W64) : Bool := decide (2^63 ≤ w.toNat)

theorem neg_bit (w : W64) : neg w = w.toNat.testBit 63 := by
  have := w.isLt
  rw [neg, Nat.testBit_eq_decide_div_mod_eq]
  exact decide_eq_decide.mpr (by omega)

theorem sign_word (w : W64) :
    w &&& 0x8000000000000000#64 = cond (neg w) 0x8000000000000000#64 0#64 := by
  rw [show 0x8000000000000000#64 = BitVec.twoPow 64 63 by decide, BitVec.and_twoPow,
    show w.getLsbD 63 = neg w from (neg_bit w).symm]
  cases neg w <;> rfl

theorem neg_xor (a b : W64) : neg (a ^^^ b) = (neg a ^^ neg b) := by
  rw [neg_bit, neg_bit, neg_bit, BitVec.toNat_xor, Nat.testBit_xor]

theorem neg_shift (o : W64) : neg (o <<< 63) = decide (o.toNat % 2 = 1) := by
  have := o.isLt
  rw [neg, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  exact decide_eq_decide.mpr (by omega)

theorem real_sign (w : W64) : real64 w = cond (neg w) (-|real64 w|) |real64 w| := by
  obtain ⟨-, p, n⟩ := real64_code w
  unfold neg
  by_cases h : 2^63 ≤ w.toNat
  · rw [decide_eq_true h, Bool.cond_true, abs_of_nonpos (n h), neg_neg]
  · rw [decide_eq_false h, Bool.cond_false, abs_of_nonneg (p (not_le.mp h))]

/-- A rounded magnitude with a sign bit. -/
theorem signed {V : ℝ} {y : W64} (pos : 0 < V) (h : Nearest64 V y) (s : Bool) :
    Rounds64 (cond s (-V) V) (cond s 0x8000000000000000#64 0#64 ||| y) := by
  have l : y.toNat < 2^63 := lt_of_le_of_lt h.1 Format.binary64.room
  cases s
  · rw [Bool.cond_false, Bool.cond_false, BitVec.zero_or]; exact .inl ⟨pos, h⟩
  · have e : (0x8000000000000000#64 ||| y).toNat = 2^63 + y.toNat := by
      rw [BitVec.toNat_or, show (0x8000000000000000#64).toNat = 2^63*1 from rfl,
        ← Nat.two_pow_add_eq_or_of_lt l, Nat.mul_one]
    rw [Bool.cond_true, Bool.cond_true]
    refine .inr ⟨by linarith, ?_, ?_⟩
    · rw [e]; exact Nat.le_add_right _ _
    · rw [e, neg_neg, show Format.binary64.sign = 2^63 from rfl, Nat.add_sub_cancel_left]; exact h

/-- A whole number of half turns. -/
theorem turns (k : ℕ) (x : ℝ) :
    sin (π * (k + x)) = cond (decide (k % 2 = 1)) (-sin (π * x)) (sin (π * x)) ∧
    cos (π * (k + x)) = cond (decide (k % 2 = 1)) (-cos (π * x)) (cos (π * x)) := by
  rw [show π * (k + x) = π * x + k * π by ring, sin_add_nat_mul_pi, cos_add_nat_mul_pi]
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · rw [(Nat.even_iff.mpr h).neg_one_pow, h]; simp
  · rw [(Nat.odd_iff.mpr h).neg_one_pow, h]; simp

/-! The end of both functions. -/

theorem small_word {g : W64} (s : g.toNat < 2^63) (h : real64 g ≤ 1/2) :
    g.toNat < 0x3ff0000000000000 := by
  rw [real64_pos s] at h
  exact below_one (by linarith)

/-- From the guess to the result. -/
theorem finish {cosine : W} {g s : W64} {r : Sguess} {V : ℝ} (sg : g.toNat < 2^63)
    (g0 : 0 < real64 g) (g1 : real64 g ≤ 1/2)
    (hV : V = TrigSide.wave (cosine != 0#32) (π * real64 g)) (h : Right V r) :
    ∃ n y, Nearest64 V y ∧ ∀ fuel ≥ n, (cond (r.sure != 0#32) (some (s ||| r.c))
      (match (asif_m64_sinpi_near fuel cosine g r.c) with
      | none => none
      | some c => some (s ||| c))) = some (s ||| y) := by
  obtain ⟨sure, unsure⟩ := h
  by_cases c : r.sure = 0#32
  · obtain ⟨hc, lo, hi⟩ := unsure c
    have half : real64 g ≠ 1/2 := by
      intro e
      have top : point .binary64 (r.c.toNat + 1) ≤ 1 := by
        obtain ⟨-, o⟩ := real64_power (w := 0x3ff0000000000000#64) (b := 1023) (by decide)
          (by norm_num) (by norm_num)
        rw [real64_pos (by decide),
          show (0x3ff0000000000000#64).toNat = 0x3ff0000000000000 from rfl] at o
        refine (point_le (f := .binary64)
          (show r.c.toNat + 1 ≤ 0x3ff0000000000000 by omega)).trans ?_
        rw [o]; norm_num
      have low := point_nonneg (f := .binary64) r.c.toNat
      rw [e, mul_one_div] at hV
      unfold TrigSide.wave at hV
      cases c : cosine != 0#32
      · rw [c, Bool.cond_false, sin_pi_div_two] at hV; linarith
      · rw [c, Bool.cond_true, cos_pi_div_two] at hV; linarith
    obtain ⟨n, y, near, all⟩ := near_spec (small_word sg g1) g0 (lt_of_le_of_ne g1 half) hV hc lo hi
    refine ⟨n, y, near, fun fuel hf => ?_⟩
    rw [c, all fuel hf]; rfl
  · refine ⟨0, r.c, sure c, fun fuel _ => ?_⟩
    rw [bne_iff_ne.mpr c, Bool.cond_true]

theorem dabs_toNat (a : W64) : (dabs a).toNat = a.toNat % 2^63 := Widen.dabs_toNat a

theorem dabs_small (a : W64) : (dabs a).toNat < 2^63 := by
  rw [dabs_toNat]; exact Nat.mod_lt _ (by decide)

theorem finite_test {x : W64} (fx : finite x) :
    BitVec.ule 0x7ff0000000000000#64 (dabs x) = false := by
  have f : x.toNat % 2^63 < 0x7ff0000000000000 := fx
  rw [Bool.eq_false_iff, Ne, BitVec.ule_iff_toNat_le, dabs_toNat]
  exact not_le.mpr f

theorem special_test {x : W64} (h : ¬ finite x) :
    BitVec.ule 0x7ff0000000000000#64 (dabs x) = true := by
  have f : ¬ x.toNat % 2^63 < 0x7ff0000000000000 := h
  rw [BitVec.ule_iff_toNat_le, dabs_toNat]
  exact not_lt.mp f

/-- **`as_if_sinpi_cr` returns the rounding of `sin(π x)`** for every finite `x`, for every large
enough number of steps. An integer `x` gives a zero with the sign of `x`. -/
theorem _root_.AsIfReal.Math64.sinpi_correct {x : W64} (fx : finite x) :
    ∃ n y, (sin (π * real64 x) = 0 → y = x &&& 0x8000000000000000#64) ∧
      (sin (π * real64 x) ≠ 0 → Rounds64 (sin (π * real64 x)) y) ∧
      ∀ fuel ≥ n, as_if_sinpi_cr fuel x = some y := by
  have xs := real_sign x
  obtain ⟨k, ft, ek, f1, odd, -⟩ := half_turns (finite_dabs.mpr fx)
    (by rw [real64_dabs]; exact abs_nonneg _)
  have fin := finite_test fx
  -- The value.
  have value : sin (π * real64 x) = cond (neg x) (-sin (π * real64 (dabs x)))
      (sin (π * real64 (dabs x))) := by
    rw [real64_dabs]
    conv_lhs => rw [xs]
    cases neg x
    · rfl
    · rw [Bool.cond_true, Bool.cond_true, mul_neg, sin_neg]
  rw [ek, (turns _ _).1] at value
  unfold as_if_sinpi_cr
  simp only [show x &&& 0x7fffffffffffffff#64 = dabs x from rfl, fin, Bool.cond_false]
  generalize asif_m64_half_turns (dabs x) = t at *
  have zero := deq_iff ft finite_zero
  rw [real64_zero] at zero
  by_cases z : real64 t.f = 0
  · refine ⟨0, x &&& 0x8000000000000000#64, fun _ => rfl, fun h => absurd ?_ h, fun fuel _ => ?_⟩
    · rw [value, z, mul_zero, sin_zero]
      cases neg x <;> cases decide (k % 2 = 1) <;> simp
    · rw [zero.mpr z, Bool.cond_true]
  · rw [Bool.eq_false_iff.mpr (mt zero.mp z)]
    simp only [Bool.cond_false]
    have g0 : 0 < real64 (dabs t.f) := by rw [real64_dabs]; exact abs_pos.mpr z
    have g1 : real64 (dabs t.f) ≤ 1/2 := by rw [real64_dabs]; exact f1
    have fg := finite_dabs.mpr ft
    obtain ⟨f60, e60⟩ := real64_power (w := 0x3c30000000000000#64) (b := 963) (by decide)
      (by norm_num) (by norm_num)
    have c60 := dlt_iff fg f60
    rw [e60, show (2:ℝ)^(((963:ℕ):ℤ) - 1023) = 1/2^60 by norm_num] at c60
    have pos : 0 < sin (π * real64 (dabs t.f)) := by
      have p := pi_pos
      exact sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
    -- The guess.
    have guess : Right (sin (π * real64 (dabs t.f))) (cond (dlt (dabs t.f) 0x3c30000000000000#64)
        (asif_m64_sinpi_tiny (dabs t.f)) (asif_m64_sinpi_guess 0#32 (dabs t.f))) := by
      by_cases c : real64 (dabs t.f) < 1/2^60
      · rw [c60.mpr c, Bool.cond_true]; exact tiny_spec fg g0 c
      · rw [Bool.eq_false_iff.mpr (mt c60.mp c), Bool.cond_false]
        exact guess_spec fg (not_lt.mp c) g1 (fun h => absurd rfl h)
    obtain ⟨n, y, near, all⟩ := finish (cosine := 0#32) (dabs_small _) g0 g1 rfl guess
      (s := ((x ^^^ t.f) ^^^ (t.odd <<< 63)) &&& 0x8000000000000000#64)
    have result := signed pos near (neg ((x ^^^ t.f) ^^^ (t.odd <<< 63)))
    rw [← sign_word] at result
    have bit : neg ((x ^^^ t.f) ^^^ (t.odd <<< 63)) =
        ((neg x ^^ neg t.f) ^^ decide (k % 2 = 1)) := by
      rw [neg_xor, neg_xor, neg_shift, odd, Nat.mod_mod]
    have inner : sin (π * real64 t.f) = cond (neg t.f) (-sin (π * real64 (dabs t.f)))
        (sin (π * real64 (dabs t.f))) := by
      rw [real64_dabs]
      conv_lhs => rw [real_sign t.f]
      cases neg t.f
      · rfl
      · rw [Bool.cond_true, Bool.cond_true, mul_neg, sin_neg]
    have total : sin (π * real64 x) = cond (neg ((x ^^^ t.f) ^^^ (t.odd <<< 63)))
        (-sin (π * real64 (dabs t.f))) (sin (π * real64 (dabs t.f))) := by
      rw [value, inner, bit]
      cases neg x <;> cases neg t.f <;> cases decide (k % 2 = 1) <;> simp
    rw [← total] at result
    refine ⟨n, _, fun h => absurd h ?_, fun _ => result, all⟩
    rw [total]
    cases neg ((x ^^^ t.f) ^^^ (t.odd <<< 63))
    · exact pos.ne'
    · exact (neg_lt_zero.mpr pos).ne

/-- An infinity or a NaN gives the NaN of the model. -/
theorem _root_.AsIfReal.Math64.sinpi_special (fuel : ℕ) {x : W64} (h : ¬ finite x) :
    as_if_sinpi_cr fuel x = some 0x7ff8000000000000#64 := by
  unfold as_if_sinpi_cr
  simp only [show x &&& 0x7fffffffffffffff#64 = dabs x from rfl, special_test h, Bool.cond_true,
    dsub_self_special h]

/-! `cospi` -/

/-- Numbers next to 1. -/
theorem one_near {V : ℝ} (lo : 1 - 1/2^55 ≤ V) (hi : V ≤ 1) :
    Nearest64 V 0x3ff0000000000000#64 := by
  have cut : cut .binary64 0x3fefffffffffffff = 1 - 1/2^54 := by
    have e : value Format.binary64.n 0x3fefffffffffffff +
        value Format.binary64.n (0x3fefffffffffffff+1) = (2^54-1) * 2^1021 := by decide +kernel
    unfold AsIfReal.Math64.cut
    rw [e, show Format.binary64.q + 1 = 54 + 1021 from rfl, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, pow_add, mul_div_mul_right _ _ (by positivity)]
    norm_num
  have less : 1 - 1/2^54 < V := by norm_num at lo ⊢; linarith
  obtain ⟨-, o⟩ := real64_power (w := 0x3ff0000000000000#64) (b := 1023) (by decide)
    (by norm_num) (by norm_num)
  rw [real64_pos (by decide),
    show (0x3ff0000000000000#64).toNat = 0x3fefffffffffffff + 1 from rfl] at o
  refine (nearest_of_side (f := .binary64) (by decide +kernel) ?_ ?_).1 (by rw [cut]; exact less)
  · exact ((point_lt_cut _).trans (by rw [cut]; exact less)).le
  · rw [o]; simpa using hi

/-- The first guess for `cos(π/2)` is exact. -/
theorem half_guess : asif_m64_sinpi_guess 1#32 0x3fe0000000000000#64 = ⟨0#64, 1#32⟩ := by
  decide +kernel

/-- **`as_if_cospi_cr` returns the rounding of `cos(π x)`** for every finite `x`, for every large
enough number of steps. Half of an odd integer gives `+0`. -/
theorem _root_.AsIfReal.Math64.cospi_correct {x : W64} (fx : finite x) :
    ∃ n y, (cos (π * real64 x) = 0 → y = 0#64) ∧
      (cos (π * real64 x) ≠ 0 → Rounds64 (cos (π * real64 x)) y) ∧
      ∀ fuel ≥ n, as_if_cospi_cr fuel x = some y := by
  obtain ⟨k, ft, ek, f1, odd, tie⟩ := half_turns (finite_dabs.mpr fx)
    (by rw [real64_dabs]; exact abs_nonneg _)
  have fin := finite_test fx
  have value : cos (π * real64 x) = cos (π * real64 (dabs x)) := by
    rw [real64_dabs, ← cos_abs, abs_mul, abs_of_pos pi_pos]
  rw [ek, (turns _ _).2] at value
  have inner : cos (π * real64 (asif_m64_half_turns (dabs x)).f) =
      cos (π * real64 (dabs (asif_m64_half_turns (dabs x)).f)) := by
    rw [real64_dabs, ← cos_abs, abs_mul, abs_of_pos pi_pos]
  rw [inner] at value
  unfold as_if_cospi_cr
  simp only [show x &&& 0x7fffffffffffffff#64 = dabs x from rfl, fin, Bool.cond_false]
  generalize asif_m64_half_turns (dabs x) = t at *
  have g1 : real64 (dabs t.f) ≤ 1/2 := by rw [real64_dabs]; exact f1
  have g0 : 0 ≤ real64 (dabs t.f) := by rw [real64_dabs]; exact abs_nonneg _
  have fg := finite_dabs.mpr ft
  have shift : t.odd <<< 63 = cond (decide (k % 2 = 1)) 0x8000000000000000#64 0#64 := by
    have : t.odd = BitVec.ofNat 64 (k % 2) :=
      BitVec.eq_of_toNat_eq (by rw [odd, BitVec.toNat_ofNat]; omega)
    rw [this]
    rcases Nat.mod_two_eq_zero_or_one k with h | h <;> rw [h] <;> rfl
  rw [← real64_dabs] at tie
  rw [shift]
  obtain ⟨f29, e29⟩ := real64_power (w := 0x3e20000000000000#64) (b := 994) (by decide)
    (by norm_num) (by norm_num)
  have c29 := dlt_iff fg f29
  rw [e29, show (2:ℝ)^(((994:ℕ):ℤ) - 1023) = 1/2^29 by norm_num] at c29
  have p := pi_pos
  by_cases half : real64 (dabs t.f) = 1/2
  · -- A zero.
    have word : dabs t.f = 0x3fe0000000000000#64 := by
      obtain ⟨-, o⟩ := real64_power (w := 0x3fe0000000000000#64) (b := 1022) (by decide)
        (by norm_num) (by norm_num)
      have e : real64 (dabs t.f) = real64 0x3fe0000000000000#64 := by rw [half, o]; norm_num
      rw [real64_pos (dabs_small _), real64_pos (by decide)] at e
      exact BitVec.eq_of_toNat_eq (le_antisymm (point_le_iff.mp e.le) (point_le_iff.mp e.ge))
    have even := tie half
    refine ⟨0, 0#64, fun _ => rfl, fun h => absurd ?_ h, fun fuel _ => ?_⟩
    · rw [value, half, mul_one_div, cos_pi_div_two]
      cases decide (k % 2 = 1) <;> simp
    · rw [Bool.eq_false_iff.mpr (mt c29.mp (by rw [half]; norm_num)), word, half_guess, even]
      rfl
  · have pos : 0 < cos (π * real64 (dabs t.f)) := by
      have := lt_of_le_of_ne g1 half
      exact cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
    have nz : cos (π * real64 x) ≠ 0 := by
      rw [value]
      cases decide (k % 2 = 1)
      · exact pos.ne'
      · exact (neg_lt_zero.mpr pos).ne
    by_cases c : real64 (dabs t.f) < 1/2^29
    · -- Next to an integer.
      have near : Nearest64 (cos (π * real64 (dabs t.f))) 0x3ff0000000000000#64 := by
        refine one_near ?_ (cos_le_one _)
        have l := one_sub_sq_div_two_le_cos (x := π * real64 (dabs t.f))
        have : π * real64 (dabs t.f) ≤ 3.15 * (1/2^29) := by
          have := pi_lt_d2
          gcongr
        have : (π * real64 (dabs t.f))^2 ≤ (3.15 * (1/2^29))^2 := by gcongr
        norm_num at this ⊢
        linarith
      have result := signed pos near (decide (k % 2 = 1))
      rw [← value] at result
      refine ⟨0, _, fun h => absurd h nz, fun _ => result, fun fuel _ => ?_⟩
      rw [c29.mpr c, Bool.cond_true]
    · have g2 : 0 < real64 (dabs t.f) := lt_of_lt_of_le (by positivity) (not_lt.mp c)
      have guess := guess_spec (cosine := 1#32) fg
        ((one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans (not_lt.mp c)) g1 (fun _ => half)
      obtain ⟨n, y, near, all⟩ := finish (dabs_small _) g2 g1 rfl guess
        (s := cond (decide (k % 2 = 1)) 0x8000000000000000#64 0#64)
      have result := signed pos near (decide (k % 2 = 1))
      rw [← value] at result
      refine ⟨n, _, fun h => absurd h nz, fun _ => result, fun fuel hf => ?_⟩
      rw [Bool.eq_false_iff.mpr (mt c29.mp c), Bool.cond_false]
      exact all fuel hf

/-- An infinity or a NaN gives the NaN of the model. -/
theorem _root_.AsIfReal.Math64.cospi_special (fuel : ℕ) {x : W64} (h : ¬ finite x) :
    as_if_cospi_cr fuel x = some 0x7ff8000000000000#64 := by
  unfold as_if_cospi_cr
  simp only [show x &&& 0x7fffffffffffffff#64 = dabs x from rfl, special_test h, Bool.cond_true,
    dsub_self_special h]

end AsIfReal.Math64.Sinpi
