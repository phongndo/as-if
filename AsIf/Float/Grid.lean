/-!
Nonnegative binary formats on an exact integer scale. `n` is the number of
fraction patterns per exponent, including zero. One unit is the smallest
positive subnormal. Exponent zero has no hidden bit. Exponent one has the
same spacing, then spacing doubles at each exponent boundary.

We continue the grid beyond the largest finite number. The next point
after it is the overflow threshold's upper neighbor (a power of two).
Exceptional encodings and actual exponent bounds belong to the caller.
-/

namespace AsIf.Grid

def spacing (n i : Nat) : Nat := 2 ^ (i / n - 1)

def value (n i : Nat) : Nat :=
  ((if i / n = 0 then 0 else n) + i % n) * spacing n i

theorem spacing_pos (n i : Nat) : 0 < spacing n i :=
  Nat.pow_pos (by decide)

private theorem fields {n : Nat} (hn : 0 < n) (e r : Nat) (hr : r < n) :
    value n (n * e + r) = ((if e = 0 then 0 else n) + r) * 2 ^ (e - 1) := by
  simp only [value, spacing, Nat.mul_add_div hn, Nat.mul_add_mod, Nat.div_eq_of_lt hr,
    Nat.mod_eq_of_lt hr, Nat.add_zero]

theorem step {n : Nat} (hn : 0 < n) (i : Nat) :
    value n (i + 1) = value n i + spacing n i := by
  have hm := Nat.mod_lt i hn
  have decomp : i + 1 = n * (i / n) + (i % n + 1) := by
    rw [← Nat.add_assoc, Nat.div_add_mod]
  rw [decomp]
  by_cases small : i % n + 1 < n
  · rw [fields hn _ _ small, ← Nat.add_assoc, Nat.add_mul, Nat.one_mul]
    rfl
  · have last : i % n + 1 = n := by omega
    rw [last, ← Nat.mul_succ, ← Nat.add_zero (n * (i / n + 1)), fields hn _ _ hn]
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_zero, Nat.add_sub_cancel,
      value, spacing, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.add_assoc, last]
    by_cases zero : i / n = 0
    · simp [zero]
    · rw [ite_eq_right zero, ← Nat.mul_two, Nat.mul_assoc, ← Nat.pow_succ',
        Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.pos_of_ne_zero zero)]

theorem increasing {n i j : Nat} (hn : 0 < n) (h : i < j) : value n i < value n j := by
  induction h with
  | refl => rw [step hn]; exact Nat.lt_add_of_pos_right (spacing_pos n i)
  | @step j _ ih => rw [step hn]; exact Nat.lt_of_lt_of_le ih (Nat.le_add_right _ _)

/-- A cut at every adjacent midpoint, owned by the even endpoint.
This definition is useful when only a comparison of the result is visible. -/
def Above (a b i x : Nat) : Prop :=
  a + b < 2 * x ∨ (a + b = 2 * x ∧ i % 2 = 1)

def NearestEven (g : Nat → Nat) (x k : Nat) : Prop :=
  ∀ i, i < k ↔ Above (g i) (g (i + 1)) i x

theorem unique {g x k l} (hk : NearestEven g x k) (hl : NearestEven g x l) : k = l := by
  have same (i) := (hk i).trans (hl i).symm
  have := same k
  have := same l
  omega

def distance (a b : Nat) : Nat := a - b + (b - a)

/-- The cut characterization really minimizes absolute error, against
*every* point on the grid. A tie can only be with an odd neighbor. -/
theorem optimal_bounded {g : Nat → Nat} (inc : ∀ {i j}, i < j → g i < g j)
    {x k endp : Nat} (hk : k ≤ endp)
    (h : ∀ i, i < endp → (i < k ↔ Above (g i) (g (i+1)) i x))
    (j : Nat) (hj : j ≤ endp) (diff : j ≠ k) :
    distance x (g k) < distance x (g j) ∨
    (distance x (g k) = distance x (g j) ∧ k % 2 = 0 ∧ j % 2 = 1) := by
  unfold distance
  rcases Nat.lt_or_gt_of_ne diff with lt | gt
  · have cut := (h (k-1) (by omega)).mp (by omega)
    rw [Nat.sub_add_cancel (by omega)] at cut
    unfold Above at cut
    have := inc lt
    by_cases adj : j + 1 = k
    · rw [show k - 1 = j by omega] at cut; omega
    · have := inc (show j < k - 1 by omega)
      omega
  · have cut := (not_congr (h k (by omega))).mp (Nat.lt_irrefl k)
    unfold Above at cut
    have := inc gt
    by_cases adj : k + 1 = j
    · rw [adj] at cut; omega
    · have := inc (show k + 1 < j by omega)
      omega

theorem optimal {g : Nat → Nat} (inc : ∀ {i j}, i < j → g i < g j)
    {x k : Nat} (h : NearestEven g x k) (j : Nat) (diff : j ≠ k) :
    distance x (g k) < distance x (g j) ∨
    (distance x (g k) = distance x (g j) ∧ k % 2 = 0 ∧ j % 2 = 1) :=
  optimal_bounded inc (Nat.le_max_left k j) (fun i _ => h i) j (Nat.le_max_right k j) diff

theorem bracket {g : Nat → Nat} (inc : ∀ {i j}, i < j → g i < g j)
    {x i k : Nat} (lo : g i ≤ x) (hi : x ≤ g (i+1)) (near : k = i ∨ k = i+1)
    (cut : i < k ↔ Above (g i) (g (i+1)) i x) :
    NearestEven g x k := by
  intro j
  rcases Nat.lt_trichotomy j i with lt | eq | gt
  · have := inc lt
    have : g (j + 1) ≤ g i := by
      by_cases a : j + 1 = i
      · exact Nat.le_of_eq (congrArg g a)
      · exact Nat.le_of_lt (inc (by omega))
    unfold Above
    omega
  · exact eq.symm ▸ cut
  · have := inc (show j < j + 1 by omega)
    have : g (i + 1) ≤ g j := by
      by_cases a : i + 1 = j
      · exact Nat.le_of_eq (congrArg g a)
      · exact Nat.le_of_lt (inc (by omega))
    unfold Above
    omega

/-- Refinement by `d` subdivisions preserves all binade boundaries. -/
theorem refine_value (n d x : Nat) :
    value (d * n) x = d * value n (x / d) + (x % d) * spacing n (x / d) := by
  have rem : x % (d * n) = d * (x / d % n) + x % d := by
    have h₁ := Nat.div_add_mod x (d * n)
    have h₂ := congrArg (fun z => d * z) (Nat.div_add_mod (x / d) n)
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.div_div_eq_div_mul] at h₂
    have := Nat.div_add_mod x d
    omega
  simp only [value, spacing, ← Nat.div_div_eq_div_mul, rem, ← Nat.mul_assoc,
    ← Nat.add_mul, Nat.mul_add, ← Nat.add_assoc]
  split <;> simp

def narrow (d x : Nat) : Nat :=
  let i := x / d
  let r := x % d
  if d < 2 * r ∨ (d = 2 * r ∧ i % 2 = 1) then i + 1 else i

/-- Rounding by discarding a fixed number of low bits is valid even at
changes of spacing. `d` can more generally be any positive refinement. -/
theorem narrow_correct {n d : Nat} (hn : 0 < n) (hd : 0 < d) (x : Nat) :
    NearestEven (fun i => d * value n i) (value (d * n) x) (narrow d x) := by
  have inc {i j} (h : i < j) := (Nat.mul_lt_mul_left hd).mpr (increasing hn h)
  have rem := Nat.mod_lt x hd
  have sp := spacing_pos n (x / d)
  rw [refine_value]
  apply bracket (i := x / d) inc
  · exact Nat.le_add_right _ _
  · rw [step hn, Nat.mul_add]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_of_lt rem)) _
  · unfold narrow
    dsimp only
    split <;> omega
  · dsimp only [Above, narrow]
    rw [step hn, Nat.mul_add, Nat.mul_add 2, ← Nat.mul_assoc 2 (x % d)]
    have := Nat.mul_lt_mul_right (b := d) (c := 2 * (x % d)) sp
    have := Nat.mul_right_cancel_iff (n := d) (k := 2 * (x % d)) sp
    split <;> omega

end AsIf.Grid
