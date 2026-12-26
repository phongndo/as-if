import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
Exact floor sums for integer range reduction. Removing the whole parts of
the slope and intercept leaves a lattice count. Reading its columns in
reverse order exchanges the old denominator with the reduced slope.
-/

namespace AsIfReal.FloorSum

open Finset

/-- One recursive call per Euclidean step, independently of the number of
summands. A zero denominator agrees with natural number division by zero. -/
def eval (n q a b : ℕ) : ℕ :=
  if hq : 0 < q then
    let y := a % q * n + b % q
    a / q * (n * (n - 1) / 2) + n * (b / q) +
      (if y < q then 0 else eval (y / q) (a % q) q (y % q))
  else 0
termination_by q
decreasing_by exact Nat.mod_lt a hq

private theorem normalize (n q a b : ℕ) (hq : 0 < q) :
    (∑ i ∈ range n, (a * i + b) / q) =
      a / q * (n * (n - 1) / 2) + n * (b / q) +
      ∑ i ∈ range n, (a % q * i + b % q) / q := by
  calc
    _ = ∑ i ∈ range n, (a / q * i + b / q + (a % q * i + b % q) / q) := by
      apply sum_congr rfl
      intro i _
      have expand : a * i + b =
          (a % q * i + b % q) + q * (a / q * i + b / q) := by
        calc
          _ = (a % q + q * (a / q)) * i + (b % q + q * (b / q)) := by
            rw [Nat.mod_add_div, Nat.mod_add_div]
          _ = _ := by
            rw [Nat.add_mul, Nat.mul_add q, Nat.mul_assoc q]
            omega
      rw [expand, Nat.add_mul_div_left _ _ hq, Nat.add_comm]
    _ = _ := by
      rw [sum_add_distrib, sum_add_distrib, ← Finset.mul_sum, sum_range_id,
        sum_const, card_range, Nat.nsmul_eq_mul]

private theorem count (q x h : ℕ) (hq : 0 < q) (hx : x / q ≤ h) :
    x / q = ∑ j ∈ range h, if q * (j + 1) ≤ x then 1 else 0 := by
  calc
    _ = (range (x / q)).card := (card_range _).symm
    _ = ∑ j ∈ range h, if j ∈ range (x / q) then 1 else 0 :=
      card_eq_sum_ite (range_mono hx)
    _ = _ := by
      apply sum_congr rfl
      intro j _
      apply ite_cond_congr
      apply propext
      rw [mem_range, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hq, Nat.mul_comm q]

private theorem transpose (n q a b : ℕ) (hq : 0 < q) (ha : 0 < a) (hb : b < q) :
    (∑ i ∈ range n, (a * i + b) / q) =
      ∑ j ∈ range ((a * n + b) / q), (q * j + (a * n + b) % q) / a := by
  let h := (a * n + b) / q
  let r := (a * n + b) % q
  have height : q * h + r = a * n + b := Nat.div_add_mod _ _
  calc
    _ = ∑ i ∈ range n, ∑ j ∈ range h, if q * (j + 1) ≤ a * i + b then 1 else 0 := by
      apply sum_congr rfl
      intro i hi
      exact count q _ h hq (Nat.div_le_div_right
        (Nat.add_le_add_right (Nat.mul_le_mul_left a (mem_range.mp hi).le) b))
    _ = ∑ j ∈ range h, ∑ i ∈ range n, if q * (j + 1) ≤ a * i + b then 1 else 0 :=
      sum_comm
    _ = ∑ j ∈ range h, (q * (h - 1 - j) + r) / a := by
      apply sum_congr rfl
      intro j hj
      have ltj := mem_range.mp hj
      have column : q * (j + 1) + q * (h - 1 - j) = q * h := by
        rw [← Nat.mul_add, show j + 1 + (h - 1 - j) = h by omega]
      have bound : (q * (h - 1 - j) + r) / a ≤ n := by
        have first : q ≤ q * (j + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos j)
        apply Nat.le_of_lt
        rw [Nat.div_lt_iff_lt_mul ha, Nat.mul_comm n]
        omega
      rw [← sum_range_reflect, count a _ n ha bound]
      apply sum_congr rfl
      intro i hi
      have lti := mem_range.mp hi
      have row : a * (n - 1 - i) + a * (i + 1) = a * n := by
        rw [← Nat.mul_add, show n - 1 - i + (i + 1) = n by omega]
      apply ite_cond_congr
      apply propext
      omega
    _ = _ := sum_range_reflect (fun j => (q * j + r) / a) h

/-- The Euclidean evaluator computes the literal sum over the half-open range. -/
theorem eval_eq (n q a b : ℕ) (hq : 0 < q) :
    eval n q a b = ∑ i ∈ Finset.range n, (a * i + b) / q := by
  rw [eval, dite_eq_left hq, normalize n q a b hq]
  apply congrArg (a / q * (n * (n - 1) / 2) + n * (b / q) + ·)
  let y := a % q * n + b % q
  by_cases small : y < q
  · rw [ite_eq_left small]
    symm
    apply sum_eq_zero
    intro i hi
    exact Nat.div_eq_of_lt (lt_of_le_of_lt
      (Nat.add_le_add_right (Nat.mul_le_mul_left (a % q) (mem_range.mp hi).le) (b % q))
      small)
  · rw [ite_eq_right small]
    have hb := Nat.mod_lt b hq
    have ha : 0 < a % q := by
      by_contra zero
      have eq : a % q = 0 := by omega
      unfold y at small
      rw [eq, Nat.zero_mul, Nat.zero_add] at small
      exact small hb
    exact (eval_eq (y / q) (a % q) q (y % q) ha).trans
      (transpose n q (a % q) (b % q) hq ha hb).symm
termination_by q
decreasing_by exact Nat.mod_lt a hq

end AsIfReal.FloorSum
