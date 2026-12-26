import AsIfReal.FloorSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
Totals over all positive binary32 significands in one normal binade.
The denominator bound permits a fixed recursion budget. The multiplier
is arbitrary, including zero and values wider than the denominator.
-/

namespace AsIfReal.FloorSum

-- Expose the numeral before passing it to the next step. This keeps
-- closed kernel reductions from accumulating nested remainder expressions.
private def feed (v : ℕ) (f : ℕ → ℕ) : ℕ :=
  match v with
  | 0 => f 0
  | k + 1 => f (k + 1)

private theorem feed_eq (v : ℕ) (f : ℕ → ℕ) : feed v f = f v := by
  cases v <;> rfl

private def run (fuel n q a b : ℕ) : ℕ :=
  match fuel with
  | 0 => 0
  | k + 1 =>
    let y := a % q * n + b % q
    a / q * (n * (n - 1) / 2) + n * (b / q) +
      (if y < q then 0 else
        feed (y / q) fun n' =>
        feed (a % q) fun q' =>
        feed (y % q) fun b' =>
        run k n' q' q b')
termination_by structural fuel

private theorem run_step {fuel n q a b : ℕ} (hq : 0 < q)
    (ih : 0 < a % q → ∀ n' b',
      run fuel n' (a % q) q b' = eval n' (a % q) q b') :
    run (fuel + 1) n q a b = eval n q a b := by
  rw [run, eval, dite_eq_left hq]
  simp only [feed_eq]
  by_cases hz : a % q = 0
  · simp only [hz, Nat.zero_mul, Nat.zero_add, ite_eq_left (Nat.mod_lt b hq)]
  · rw [ih (Nat.pos_of_ne_zero hz)]

-- Two consecutive Euclidean steps starting at q replace it by q % r,
-- which is both smaller than r and at most q - r.
private theorem half (q r : ℕ) (hr : 0 < r) (lt : r < q) :
    2 * (q % r) ≤ q := by
  have first := Nat.mod_lt q hr
  have second : q % r ≤ q - r := by
    rw [Nat.mod_eq_sub_mod lt.le]
    exact Nat.mod_le _ _
  omega

private theorem run_eq (bits n q a b : ℕ) (hq : 0 < q) (bound : q ≤ 2^bits) :
    run (2 * bits + 1) n q a b = eval n q a b := by
  induction bits generalizing n q a b with
  | zero =>
    refine run_step (fuel := 0) hq ?_
    intro hr _ _
    have one : q ≤ 1 := bound
    have lt := Nat.mod_lt a hq
    omega
  | succ k ih =>
    rw [Nat.mul_succ]
    refine run_step (fuel := 2 * k + 2) hq ?_
    intro hr n' b'
    refine run_step (fuel := 2 * k + 1) hr ?_
    intro hnext n'' b''
    refine ih n'' _ _ b'' hnext ?_
    have decrease := half q (a % q) hr (Nat.mod_lt a hq)
    rw [Nat.pow_succ] at bound
    omega

/-- The sum of the integer quotients over the 24-bit significand interval.
The certified denominator range is 1 through 2^62. -/
def total (Q C : ℕ) : ℕ := run 125 (2^23) Q C (2^23 * C)

theorem total_eq (Q C : ℕ) (hQ : 0 < Q) (bound : Q ≤ 2^62) :
    total Q C = ∑ m ∈ Finset.Ico (2^23) (2^24), m * C / Q := by
  change run (2 * 62 + 1) (2^23) Q C (2^23 * C) = _
  rw [run_eq 62 _ Q C _ hQ bound, eval_eq _ _ _ _ hQ,
    Finset.sum_Ico_eq_sum_range, show (2 : ℕ)^24 - 2^23 = 2^23 by decide +kernel]
  apply Finset.sum_congr rfl
  intro m _
  rw [Nat.add_mul, Nat.mul_comm C m, Nat.add_comm]

private theorem ordered {Q C D : ℕ} (le : C ≤ D)
    (equal : (∑ m ∈ Finset.Ico (2^23) (2^24), m * C / Q) =
      ∑ m ∈ Finset.Ico (2^23) (2^24), m * D / Q) :
    ∀ m ∈ Set.Ico (2^23) (2^24), m * C / Q = m * D / Q := by
  have mono (m : ℕ) (_ : m ∈ Finset.Ico (2^23) (2^24)) :
      m * C / Q ≤ m * D / Q :=
    Nat.div_le_div_right (Nat.mul_le_mul_left m le)
  intro m hm
  exact (Finset.sum_eq_sum_iff_of_le mono).mp equal m
    (Finset.mem_Ico.mpr (Set.mem_Ico.mp hm))

/-- All summands move in the same direction with the multiplier. Thus a
single equality of totals certifies simultaneous equality of the floors. -/
theorem total_eq_iff (Q C D : ℕ) (hQ : 0 < Q) (bound : Q ≤ 2^62) :
    total Q C = total Q D ↔
      ∀ m ∈ Set.Ico (2^23) (2^24), m * C / Q = m * D / Q := by
  rw [total_eq Q C hQ bound, total_eq Q D hQ bound]
  constructor
  · intro equal m hm
    rcases Nat.le_total C D with le | le
    · exact ordered le equal m hm
    · exact (ordered le equal.symm m hm).symm
  · intro pointwise
    exact Finset.sum_congr rfl fun m hm => pointwise m (Set.mem_Ico.mpr (Finset.mem_Ico.mp hm))

end AsIfReal.FloorSum
