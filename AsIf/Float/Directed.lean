import AsIf.Float.Grid
import AsIf.Float.Search

/-!
Positive products, rounding toward −∞ with gradual underflow and overflow
to the largest finite value. The integer `z` counts *squared* subnormal
units. Comparing with `value n x * 2^q` restores the scale of the result.
-/

namespace AsIf.Grid

theorem monotone {n i j : Nat} (hn : 0 < n) (h : i ≤ j) :
    value n i ≤ value n j := by
  rcases Nat.eq_or_lt_of_le h with eq | lt
  · exact Nat.le_of_eq (congrArg _ eq)
  · exact Nat.le_of_lt (increasing hn lt)

/-- Largest finite code whose value does not exceed the given product.
Search for the first successor which is too large. -/
def down (n q last z : Nat) : Nat :=
  bisect (fun i => decide (value n (i+1) * 2^q ≤ z)) 0 last

theorem down_correct {n : Nat} (hn : 0 < n) (q last z : Nat) :
    down n q last z ≤ last ∧
    ∀ x, x ≤ last → (x ≤ down n q last z ↔ value n x * 2^q ≤ z) := by
  let p i := decide (value n (i+1) * 2^q ≤ z)
  have init : Initial p := by
    intro i j lt h
    simp only [p, decide_eq_true_eq] at h ⊢
    exact Nat.le_trans (Nat.mul_le_mul_right _ (monotone hn (by omega))) h
  have ⟨_, bound, cut⟩ := bisect_correct init 0 last (Nat.zero_le _)
  refine ⟨bound, ?_⟩
  intro x hx
  cases x with
  | zero => simp [value]
  | succ i =>
    have := cut i (Nat.zero_le _) hx
    simp only [p, decide_eq_true_eq] at this
    exact this

theorem down_maximal {n : Nat} (hn : 0 < n) (q last z : Nat) :
    let k := down n q last z
    k ≤ last ∧ value n k * 2^q ≤ z ∧
      (k = last ∨ z < value n (k+1) * 2^q) := by
  have ⟨b, cut⟩ := down_correct hn q last z
  refine ⟨b, (cut _ b).mp (Nat.le_refl _), ?_⟩
  rcases Nat.eq_or_lt_of_le b with eq | lt
  · exact Or.inl eq
  · have := cut (down n q last z + 1) lt
    omega

/-- Least representable magnitude above or equal to a product, with
`last + 1` representing infinity if even the last point is too small. -/
def up (n q last z : Nat) :=
  bisect (fun i => decide (value n i * 2^q < z)) 0 (last+1)

theorem up_correct {n : Nat} (hn : 0 < n) (q last z : Nat) :
    up n q last z ≤ last+1 ∧
    ∀ i, i ≤ last → (up n q last z ≤ i ↔ z ≤ value n i * 2^q) := by
  let p i := decide (value n i * 2^q < z)
  have init : Initial p := by
    intro i j lt h
    simp only [p, decide_eq_true_eq] at h ⊢
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (monotone hn (by omega))) h
  have ⟨_, b, edge⟩ := bisect_correct init 0 (last+1) (Nat.zero_le _)
  refine ⟨b, ?_⟩
  intro i hi
  have := edge i (Nat.zero_le _) (by omega)
  simp only [p, decide_eq_true_eq] at this
  unfold up
  omega

theorem up_zero {n : Nat} (hn : 0 < n) (q last z : Nat) :
    up n q last z = 0 ↔ z = 0 := by
  simpa [value] using (up_correct hn q last z).2 0 (Nat.zero_le _)

end AsIf.Grid
