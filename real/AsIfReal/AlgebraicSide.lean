import AsIfReal.RoundingCell
import Mathlib.Analysis.Real.Sqrt

/-!
# From one polynomial sign to a decision at a rounding boundary

The reference magnitude `v` is specified by a real equation. No root or
division is needed in the comparison. For negative inputs to sqrt1pm1
the upper bound on the magnitude is essential before squaring.
-/

namespace AsIfReal.AlgebraicSide

set_option maxRecDepth 10000

open RoundingCell

/-- Operations on an input magnitude. The negative branch uses the same
magnitude as the positive branch and a different defining equation. -/
inductive Op
  | softsign | rcbrt | rsqrtAdd | rsqrtSub | increment | decrement | hypot | lorentz

/-- The regular inputs in the experiment have positive magnitude.
`v` is the nonnegative magnitude of the exact result. -/
def Equation (op : Op) (a v : ℝ) : Prop :=
  0 < a ∧ 0 ≤ v ∧ match op with
    | .softsign => v * (1+a) = a
    | .rcbrt => v^3 * a = 1
    | .rsqrtAdd => v^2 * (1+a) = 1
    | .rsqrtSub => a < 1 ∧ v^2 * (1-a) = 1
    | .increment => (1+v)^2 = 1+a
    | .decrement => v ≤ 1 ∧ (1-v)^2 = 1-a
    | .hypot => v^2 = 1 + a^2
    | .lorentz => a < 1 ∧ v^2 * (1-a^2) = 1

/-- The signed residual of `second::bounds::side` in exact arithmetic. -/
noncomputable def residual (op : Op) (a b : ℝ) : ℝ :=
  match op with
  | .softsign => a - (b + a*b)
  | .rcbrt => 1 - b*b*b*a
  | .rsqrtAdd => 1 - (b*b + a*b*b)
  | .rsqrtSub => 1 + a*b*b - b*b
  | .increment => a - (2*b + b*b)
  | .decrement => if b > 1 then -1 else a + b*b - 2*b
  | .hypot => 1 + a*a - b*b
  | .lorentz => 1 + a*a*b*b - b*b

variable {op : Op} {a v : ℝ}

theorem factor (eq : Equation op a v) {b : ℝ} (hb : 0 < b) :
    ∃ r : ℝ, 0 < r ∧ residual op a b = (v-b)*r := by
  rcases eq with ⟨ha, hv, h⟩
  cases op <;> dsimp [residual] at h ⊢
  · exact ⟨1+a, by positivity, by linarith only [h]⟩
  · exact ⟨(v^2 + v*b + b^2)*a, by positivity, by linarith only [h]⟩
  · exact ⟨(v+b)*(1+a), by positivity, by linarith only [h]⟩
  · have : 0 < 1-a := sub_pos.mpr h.1
    exact ⟨(v+b)*(1-a), by positivity, by linarith only [h.2]⟩
  · exact ⟨2+v+b, by positivity, by linarith only [h]⟩
  · split
    · have lt : v < b := by linarith [h.1]
      refine ⟨(b-v)⁻¹, inv_pos.mpr (sub_pos.mpr lt), ?_⟩
      rw [← neg_sub b v, neg_mul, mul_inv_cancel₀ (sub_ne_zero.mpr lt.ne')]
    · rcases (show 0 ≤ 2-v-b by linarith [h.1]).eq_or_lt with e | lt
      · exact ⟨1, by norm_num, by nlinarith [h.1, h.2]⟩
      exact ⟨2-v-b, lt, by linarith only [h.2]⟩
  · exact ⟨v+b, by positivity, by linarith only [h]⟩
  · have : 0 < 1-a^2 := by nlinarith [h.1]
    exact ⟨(v+b)*(1-a^2), by positivity, by linarith only [h.2]⟩

private theorem positive (i : ℕ) : 0 < cut i := by
  obtain ⟨m, e, h, _⟩ := AsIf.MathCore.mid_spec i
  unfold cut
  rw [h]
  positivity

theorem side (eq : Equation op a v) (i : ℕ) :
    compare (residual op a (cut i)) 0 = compare v (cut i) := by
  obtain ⟨r, hr, fac⟩ := factor eq (positive i)
  rw [fac]
  rcases lt_trichotomy v (cut i) with lt | e | gt
  · rw [compare_lt_iff_lt.mpr (mul_neg_of_neg_of_pos (sub_neg.mpr lt) hr),
      compare_lt_iff_lt.mpr lt]
  · rw [e, sub_self, zero_mul, compare_eq_iff_eq.mpr rfl, compare_eq_iff_eq.mpr rfl]
  · rw [compare_gt_iff_gt.mpr (mul_pos (sub_pos.mpr gt) hr), compare_gt_iff_gt.mpr gt]

/-- The two residual signs suffice for exact nearest-even rounding of a
finite unsigned candidate, including zero and the greatest finite number. -/
theorem binary32 (eq : Equation op a v) {y : BitVec 32} (fin : y.toNat < 0x7f800000) :
    Nearest v y ↔
      accept y.toNat
        (if y.toNat = 0 then .gt else compare (residual op a (cut (y.toNat-1))) 0,
         compare (residual op a (cut y.toNat)) 0) = true := by
  rw [side eq, side eq, binary32_iff fin]

end AsIfReal.AlgebraicSide
