import AsIf.Semantics.Observation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The cost of an insufficient observation

Choose a Boolean result based on a finite observation. Every input has
unit mass. Repeated inputs at different physical scales are distinct inputs.
Within each fiber the minority count is the sharp number of unavoidable
mistakes. The optimum vanishes exactly at `Observation.Sufficient`.
-/

namespace AsIfReal.ObservationLoss

open AsIf.Observation Finset

variable {X V W : Type} [Fintype X] [Fintype V] [DecidableEq V]

def errors (view : X → V) (result : X → Bool) (decode : V → Bool) : ℕ :=
  ∑ x, if result x = decode (view x) then 0 else 1

def mass (view : X → V) (result : X → Bool) (v : V) (b : Bool) : ℕ :=
  ∑ x, if view x = v then (if result x = b then 1 else 0) else 0

def loss (view : X → V) (result : X → Bool) : ℕ :=
  ∑ v, min (mass view result v false) (mass view result v true)

def majority (view : X → V) (result : X → Bool) (v : V) : Bool :=
  decide (mass view result v false < mass view result v true)

variable (view : X → V) (result : X → Bool)

omit [Fintype V] [DecidableEq V] in
theorem exact_iff (decode : V → Bool) :
    errors view result decode = 0 ↔ ∀ x, decode (view x) = result x := by
  simp [errors, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _), eq_comm]

theorem by_fiber (decode : V → Bool) :
    errors view result decode = ∑ v, mass view result v (!decode v) := by
  unfold errors mass
  rw [sum_comm (s := (univ : Finset V))]
  apply sum_congr rfl
  intro x _
  simp only [sum_ite_eq, mem_univ, ↓reduceIte]
  cases result x <;> cases decode (view x) <;> decide

theorem lower (decode : V → Bool) : loss view result ≤ errors view result decode := by
  rw [by_fiber]
  apply sum_le_sum
  intro v _
  cases decode v
  · exact min_le_right _ _
  · exact min_le_left _ _

theorem attained : errors view result (majority view result) = loss view result := by
  rw [by_fiber]
  apply sum_congr rfl
  intro v _
  by_cases h : mass view result v false < mass view result v true
  · simp [majority, h, min_eq_left h.le]
  · simp [majority, h, min_eq_right (le_of_not_gt h)]

theorem budget (n : ℕ) :
    (∃ decode, errors view result decode ≤ n) ↔ loss view result ≤ n := by
  constructor
  · rintro ⟨decode, cost⟩
    exact (lower view result decode).trans cost
  · exact fun h => ⟨_, (attained view result).le.trans h⟩

theorem zero : loss view result = 0 ↔ Sufficient view result := by
  classical
  constructor
  · intro h
    exact sufficient_of_decoder (majority view result)
      ((exact_iff _ _ _).mp ((attained view result).trans h))
  · intro sufficient
    let decode (v : V) := if h : ∃ x, view x = v then result h.choose else false
    have good : errors view result decode = 0 := by
      refine (exact_iff _ _ _).mpr fun x => ?_
      have witness : ∃ y, view y = view x := ⟨x, rfl⟩
      unfold decode
      rw [dite_eq_left witness]
      exact sufficient x witness.choose witness.choose_spec
    exact Nat.eq_zero_of_le_zero ((lower _ _ decode).trans_eq good)

/-- Forgetting a field cannot improve the optimum. -/
theorem forget [Fintype W] [DecidableEq W] (f : V → W) :
    loss view result ≤ loss (f ∘ view) result := by
  rw [← attained (f ∘ view) result]
  exact lower view result (majority (f ∘ view) result ∘ f)

omit [Fintype X] [Fintype V] [DecidableEq V] in
/-- If the rule and the exact answer agree, no bit is set. Otherwise
flip the decision. One per-input bit suffices even on a split fiber. -/
theorem correction (decode : V → Bool) :
    Sufficient (fun x => (view x, decide (decode (view x) ≠ result x))) result := by
  refine sufficient_of_decoder (fun pair => xor (decode pair.1) pair.2) ?_
  intro x
  dsimp
  cases decode (view x) <;> cases result x <;> decide

end AsIfReal.ObservationLoss
