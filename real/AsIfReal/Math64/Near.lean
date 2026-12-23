import AsIfReal.Math64.Ops

/-!
Binary64 words near real numbers, with an absolute error. Each operation adds its own rounding error
to those of its operands. The lemmas are for polynomials and other sums of at most `2^20`.
-/

namespace AsIfReal.Math64
open AsIf AsIf.Math64 AsIf.Float64

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

variable {a b c : W64} {x y z X Y V da db dc E : ℝ}

/-- `w` is a finite word within `e` of `v`. -/
def Near (w : W64) (v e : ℝ) : Prop := finite w ∧ |real64 w - v| ≤ e

/-- The operations are within the range of binary64. -/
theorem in_range {v : ℝ} (h : |v| ≤ 2^20) : |v| ≤ 2^1023 :=
  h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))

theorem tiny_small : tiny ≤ 1/2^300 := tiny_le (by norm_num)

theorem abs_sum {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x + y| ≤ X + Y :=
  (abs_add_le _ _).trans (add_le_add hx hy)

theorem abs_dif {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x - y| ≤ X + Y :=
  (abs_sub _ _).trans (add_le_add hx hy)

theorem Near.exact (h : finite a) : Near a (real64 a) 0 := ⟨h, by simp⟩

theorem Near.mono (h : Near a x da) (le : da ≤ E) : Near a x E := ⟨h.1, h.2.trans le⟩

theorem Near.bound (h : Near a x da) (hx : |x| ≤ X) : |real64 a| ≤ X + da := by
  have := abs_sum h.2 hx
  rw [sub_add_cancel] at this
  linarith

/-- The error of a product, from the errors and bounds of its factors. -/
theorem abs_mul_near {p q : ℝ} (ha : |x - p| ≤ da) (hb : |y - q| ≤ db) (hp : |p| ≤ X)
    (hq : |q| ≤ Y) : |x*y - p*q| ≤ X*db + Y*da + da*db := by
  have d0 := (abs_nonneg _).trans ha
  have e0 := (abs_nonneg _).trans hb
  have X0 := (abs_nonneg _).trans hp
  have Y0 := (abs_nonneg _).trans hq
  rw [show x*y - p*q = p*(y - q) + q*(x - p) + (x - p)*(y - q) by ring]
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul]
  gcongr

/-- `fma(a, b, c)` near `x*y + z`. `V` bounds the result, and `X` and `Y` the factors. -/
theorem Near.fma (ha : Near a x da) (hb : Near b y db) (hc : Near c z dc) (hx : |x| ≤ X)
    (hy : |y| ≤ Y) (hV : |x*y + z| ≤ V) (hr : V + (X*db + Y*da + da*db + dc) ≤ 2^20)
    (hE : X*db + Y*da + da*db + dc + (V + (X*db + Y*da + da*db + dc))/2^53 + 1/2^300 ≤ E) :
    Near (dfma a b c) (x*y + z) E := by
  have m := abs_mul_near ha.2 hb.2 hx hy
  have d : |real64 a * real64 b + real64 c - (x*y + z)| ≤ X*db + Y*da + da*db + dc := by
    rw [show real64 a * real64 b + real64 c - (x*y + z) =
      (real64 a * real64 b - x*y) + (real64 c - z) by ring]
    exact (abs_add_le _ _).trans (add_le_add m hc.2)
  have s : |real64 a * real64 b + real64 c| ≤ V + (X*db + Y*da + da*db + dc) := by
    have := abs_add_le (real64 a * real64 b + real64 c - (x*y + z)) (x*y + z)
    rw [sub_add_cancel] at this
    linarith
  obtain ⟨f, e⟩ := dfma_spec ha.1 hb.1 hc.1 (in_range (s.trans hr))
  refine ⟨f, ?_⟩
  have t := tiny_small
  have := abs_add_le (real64 (dfma a b c) - (real64 a * real64 b + real64 c))
    (real64 a * real64 b + real64 c - (x*y + z))
  rw [sub_add_sub_cancel] at this
  have : |real64 a * real64 b + real64 c|/2^53 ≤ (V + (X*db + Y*da + da*db + dc))/2^53 := by gcongr
  linarith

theorem Near.mul (ha : Near a x da) (hb : Near b y db) (hx : |x| ≤ X)
    (hy : |y| ≤ Y) (hV : |x*y| ≤ V) (hr : V + (X*db + Y*da + da*db) ≤ 2^20)
    (hE : X*db + Y*da + da*db + (V + (X*db + Y*da + da*db))/2^53 + 1/2^300 ≤ E) :
    Near (dmul a b) (x*y) E := by
  have m := abs_mul_near ha.2 hb.2 hx hy
  have s : |real64 a * real64 b| ≤ V + (X*db + Y*da + da*db) := by
    have := abs_add_le (real64 a * real64 b - x*y) (x*y)
    rw [sub_add_cancel] at this
    linarith
  obtain ⟨f, e⟩ := dmul_spec ha.1 hb.1 (in_range (s.trans hr))
  refine ⟨f, ?_⟩
  have t := tiny_small
  have := abs_add_le (real64 (dmul a b) - real64 a * real64 b) (real64 a * real64 b - x*y)
  rw [sub_add_sub_cancel] at this
  have : |real64 a * real64 b|/2^53 ≤ (V + (X*db + Y*da + da*db))/2^53 := by gcongr
  linarith

theorem Near.add (ha : Near a x da) (hb : Near b y db) (hV : |x + y| ≤ V)
    (hr : V + (da + db) ≤ 2^20) (hE : da + db + (V + (da + db))/2^53 ≤ E) :
    Near (dadd a b) (x + y) E := by
  have d := abs_sum ha.2 hb.2
  rw [show real64 a - x + (real64 b - y) = real64 a + real64 b - (x + y) by ring] at d
  have s := abs_sum d hV
  rw [sub_add_cancel] at s
  obtain ⟨f, e⟩ := dadd_spec ha.1 hb.1 (in_range (s.trans (by linarith)))
  refine ⟨f, ?_⟩
  have := abs_sum e d
  rw [sub_add_sub_cancel] at this
  linarith

theorem Near.sub (ha : Near a x da) (hb : Near b y db) (hV : |x - y| ≤ V)
    (hr : V + (da + db) ≤ 2^20) (hE : da + db + (V + (da + db))/2^53 ≤ E) :
    Near (dsub a b) (x - y) E := by
  have d := abs_dif ha.2 hb.2
  rw [show real64 a - x - (real64 b - y) = real64 a - real64 b - (x - y) by ring] at d
  have s := abs_sum d hV
  rw [sub_add_cancel] at s
  obtain ⟨f, e⟩ := dsub_spec ha.1 hb.1 (in_range (s.trans (by linarith)))
  refine ⟨f, ?_⟩
  have := abs_sum e d
  rw [sub_add_sub_cancel] at this
  linarith

/-- A constant word next to a fraction. -/
theorem real64_near {w : W64} (q e : ℚ) (h : |(val w : ℚ) - q*2^1074| ≤ e*2^1074) :
    |real64 w - q| ≤ e := by
  have h := (Rat.cast_le (K := ℝ)).mpr h
  rw [Rat.cast_abs, Rat.cast_sub, Rat.cast_mul, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat,
    Rat.cast_intCast] at h
  have p : (0:ℝ) < 2^1074 := two_pow_pos _
  unfold real64
  generalize (2:ℝ)^1074 = D at *
  rw [show (val w : ℝ)/D - q = ((val w : ℝ) - q*D)/D by field_simp, abs_div, abs_of_pos p,
    div_le_iff₀ p]
  exact h

/-- A constant word. `decide +kernel` proves `h` for given numbers. -/
theorem Near.const {w : W64} (q e : ℚ) {q' e' : ℝ}
    (h : w.toNat % 2^63 < 0x7ff0000000000000 ∧ |(val w : ℚ) - q*2^1074| ≤ e*2^1074)
    (hq : (q:ℝ) = q') (he : (e:ℝ) = e') : Near w q' e' := by
  subst hq he
  exact ⟨h.1, real64_near q e h.2⟩

end AsIfReal.Math64
