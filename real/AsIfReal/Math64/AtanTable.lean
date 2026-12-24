import AsIfReal.Math64.Ops
import AsIfReal.Math64.Atan2Core
import AsIf.Math64.AtanCore

/-!
The table of `arctan (i/128)` in `kernels/math64/atan_core.h`. The difference of two entries that
follow each other is the arctangent of `128/(128² + i(i+1))`, which is at most `1/128`, so the
kernel compares it with eight terms of the series. The errors add up to less than `2^-98`.
-/

namespace AsIfReal.Math64.AtanTable
open AsIf AsIf.Math64 AsIf.Math64.AtanCore AsIf.Float64 Atan2 Real

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

/-- The tangent of the difference of the entries `j+1` and `j`. -/
def tan_step (j : ℕ) : ℚ := 128/(16384 + j*(j+1))

/-- The first eight terms of the series. -/
def terms (x : ℚ) : ℚ := ∑ i ∈ Finset.range 8, (-1)^i*(x^(2*i+1)/(2*i+1))

/-- An entry as one number. -/
def entry (j : ℕ) : ℚ := ((val (hi j) + val (lo j) : ℤ) : ℚ)/2^1074

/-- What the kernel checks for one entry: both words are finite, and the program of
`AsIf/Math64/AtanCore.lean` has them without a remainder. -/
def Words (j : ℕ) : Prop := finite (hi j) ∧ finite (lo j) ∧ (2^754 : ℤ) ∣ val (hi j) ∧
  (2^754 : ℤ) ∣ val (lo j)

instance (j : ℕ) : Decidable (Words j) := by unfold Words finite; infer_instance

theorem words : ∀ j < 129, Words j := by decide +kernel

theorem steps : ∀ j < 128, |entry (j+1) - entry j - terms (tan_step j)| ≤ 1/2^106 := by
  decide +kernel

theorem first : entry 0 = 0 := by decide +kernel

theorem terms_real (x : ℚ) : ((terms x : ℚ) : ℝ) = ser 8 x := by
  unfold terms ser
  push_cast
  rfl

/-- The step from one table point to the next. -/
theorem next (j : ℕ) :
    |arctan ((j+1 : ℕ)/128) - arctan (j/128) - ((terms (tan_step j) : ℚ) : ℝ)| ≤ 1/2^119 := by
  have j0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
  have e : arctan (((j+1 : ℕ) : ℝ)/128) - arctan (j/128) = arctan ((tan_step j : ℚ) : ℝ) := by
    rw [sub_eq (lt_of_lt_of_le neg_one_lt_zero (by positivity))]
    congr 1
    unfold tan_step
    push_cast
    have : (0:ℝ) < 16384 + j*(j+1) := by positivity
    rw [div_eq_div_iff (by positivity) this.ne']
    ring
  have p : (0:ℝ) < 16384 + j*(j+1) := by positivity
  have x0 : (0:ℝ) ≤ ((tan_step j : ℚ) : ℝ) := by
    unfold tan_step; push_cast; positivity
  have x1 : ((tan_step j : ℚ) : ℝ) ≤ 1/128 := by
    unfold tan_step; push_cast
    rw [div_le_div_iff₀ p (by norm_num)]
    nlinarith
  rw [e, terms_real]
  refine (series_pos x0 (x1.trans_lt (by norm_num)) 8).trans ?_
  calc ((tan_step j : ℚ) : ℝ)^(2*8+1)/(2*(8:ℕ)+1) ≤ (1/128)^(2*8+1)/(2*(8:ℕ)+1) := by gcongr
    _ ≤ _ := by norm_num

/-- **The table.** The two words of an entry are together `arctan (j/128)` within `2^-98`. -/
theorem entry_near {j : ℕ} (h : j ≤ 128) :
    |real64 (hi j) + real64 (lo j) - arctan (j/128)| ≤ j/2^105 := by
  have e (j : ℕ) : real64 (hi j) + real64 (lo j) = ((entry j : ℚ) : ℝ) := by
    unfold entry real64; push_cast; ring
  rw [e]
  induction j with
  | zero => rw [first]; simp
  | succ j ih =>
    have a := abs_le.mp (ih (by omega))
    have b := abs_le.mp (next j)
    have c := (Rat.cast_le (K := ℝ)).mpr (steps j (by omega))
    rw [Rat.cast_abs, Rat.cast_sub, Rat.cast_sub] at c
    have c := abs_le.mp c
    have k : ((1/2^106 : ℚ) : ℝ) + 1/2^119 ≤ 1/2^105 := by norm_num
    have s : ((j+1 : ℕ) : ℝ)/2^105 = j/2^105 + 1/2^105 := by push_cast; ring
    rw [s, abs_le]
    constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]

theorem get_hi (i : W) : get (get ASIF_M64_ATAN i) 0#32 = hi i.toNat := rfl
theorem get_lo (i : W) : get (get ASIF_M64_ATAN i) 1#32 = lo i.toNat := rfl

end AsIfReal.Math64.AtanTable
