/-!
Predictions of a sum of decision trees, a block of rows at a time.

LightGBM takes one row through all trees. The block walk takes the rows of a block
through one tree together, level by level, with a list of the rows that are not yet
in a leaf. A tree is any set of nodes with any rule that picks a child, and the
addition is any function, so the results hold for rounded sums.

The model does not cover the compiled code, the list's compaction in place, the
comparison of numbers with NaN beyond the hypothesis of `flat_eq_stock`, nodes for
categories and for zero as a missing value (the patch calls LightGBM's own function there),
threads, or what follows the sum.
-/

namespace AsIf.Optimizations.TreeBlocks

section Walk
variable {ρ ν : Type} (leaf : ν → Bool) (step : ρ → ν → ν)

/-- The serial loop `while (node is no leaf) node = child`, with at most `k` steps. -/
def serial (x : ρ) : Nat → ν → ν
  | 0, n => n
  | k + 1, n => if leaf n then n else serial x k (step x n)

def write (nodes : Nat → ν) (i : Nat) (c : ν) : Nat → ν := fun j => if j = i then c else nodes j

/-- One level: the loop over the list of live rows. It writes the child of each row and keeps the row
if the child is no leaf. -/
def level (rows : Nat → ρ) : List Nat → (Nat → ν) → (Nat → ν) × List Nat
  | [], nodes => (nodes, [])
  | i :: rest, nodes =>
    let c := step (rows i) (nodes i)
    let r := level rows rest (write nodes i c)
    (r.1, if leaf c then r.2 else i :: r.2)

/-- Levels until the list is empty, at most `k` of them. -/
def block (rows : Nat → ρ) : Nat → List Nat → (Nat → ν) → (Nat → ν)
  | 0, _, nodes => nodes
  | k + 1, act, nodes => let r := level leaf step rows act nodes; block rows k r.2 r.1

theorem level_nodes (rows : Nat → ρ) (act : List Nat) (nodes : Nat → ν) (h : act.Nodup) (i : Nat) :
    (level leaf step rows act nodes).1 i = if i ∈ act then step (rows i) (nodes i) else nodes i := by
  induction act generalizing nodes with
  | nil => simp [level]
  | cons a t ih =>
    have ha := (List.nodup_cons.mp h).1
    simp only [level, ih _ (List.nodup_cons.mp h).2, List.mem_cons, write]
    by_cases e : i = a
    · subst e; simp [ha]
    · simp [e]

theorem level_live (rows : Nat → ρ) (act : List Nat) (nodes : Nat → ν) (h : act.Nodup) :
    (level leaf step rows act nodes).2 = act.filter fun i => !leaf (step (rows i) (nodes i)) := by
  induction act generalizing nodes with
  | nil => rfl
  | cons a t ih =>
    have ha := (List.nodup_cons.mp h).1
    have e : (t.filter fun i => !leaf (step (rows i) (write nodes a (step (rows a) (nodes a)) i))) =
        t.filter fun i => !leaf (step (rows i) (nodes i)) := by
      apply List.filter_congr; intro i hi
      have : i ≠ a := fun c => ha (c ▸ hi)
      simp [write, this]
    simp only [level, ih _ (List.nodup_cons.mp h).2, e, List.filter_cons]
    cases leaf (step (rows a) (nodes a)) <;> simp

/-- Every row ends where its serial walk ends, for any bound `k`, any tree and any rule `step`. -/
theorem block_eq_serial (rows : Nat → ρ) (k : Nat) (act : List Nat) (nodes : Nat → ν)
    (h : act.Nodup) (live : ∀ i, i ∈ act ↔ leaf (nodes i) = false) (i : Nat) :
    block leaf step rows k act nodes i = serial leaf step (rows i) k (nodes i) := by
  induction k generalizing act nodes with
  | zero => rfl
  | succ k ih =>
    simp only [block, serial]
    rw [ih]
    · rw [level_nodes leaf step rows act nodes h]
      by_cases m : i ∈ act
      · simp [m, (live i).mp m]
      · have l : leaf (nodes i) = true := by
          cases e : leaf (nodes i) with
          | true => rfl
          | false => exact absurd ((live i).mpr e) m
        have s : ∀ j, serial leaf step (rows i) j (nodes i) = nodes i := by
          intro j; cases j <;> simp [serial, l]
        simp [m, l, s]
    · rw [level_live leaf step rows act nodes h]; exact h.filter _
    · intro j
      rw [level_live leaf step rows act nodes h, level_nodes leaf step rows act nodes h]
      simp only [List.mem_filter, Bool.not_eq_true']
      by_cases m : j ∈ act
      · simp [m]
      · have l : leaf (nodes j) = true := by
          cases e : leaf (nodes j) with
          | true => rfl
          | false => exact absurd ((live j).mpr e) m
        simp [m, l]
end Walk

/-- Trees outside, rows inside: every row still adds its own values in the order of the trees. -/
theorem sums_in_order {τ α : Type} (add : α → α → α) (val : τ → Nat → α) (trees : List τ) (out : Nat → α) (i : Nat) :
    (trees.foldl (fun o t => fun j => add (o j) (val t j)) out) i = trees.foldl (fun s t => add s (val t i)) (out i) := by
  induction trees generalizing out with
  | nil => rfl
  | cons t ts ih => simp only [List.foldl_cons]; exact ih _

/-- `Tree::NumericalDecision`. `mz`, `mn`: missing type is zero, NaN. A NaN counts as 0 unless the type is NaN. -/
def stock (nan zero less zeroLess dflt mz mn : Bool) : Bool :=
  let zero := if nan && !mn then true else zero
  let less := if nan && !mn then zeroLess else less
  let nan := if nan && !mn then false else nan
  if (mz && zero) || (mn && nan) then dflt else less

/-- The patch, for nodes whose missing type is not zero: `go_left |= isnan & ((mn & dflt) | (!mn & zeroLess))`. -/
def flat (nan less zeroLess dflt mn : Bool) : Bool := less || (nan && ((mn && dflt) || (!mn && zeroLess)))

/-- Equal for all inputs that exist: a comparison with NaN is false. -/
theorem flat_eq_stock : ∀ nan zero less zeroLess dflt mn : Bool, (nan = true → less = false) →
    flat nan less zeroLess dflt mn = stock nan zero less zeroLess dflt false mn := by decide

/-- A block without a NaN needs the comparison only. -/
theorem no_nan : ∀ zero less zeroLess dflt mn : Bool, stock false zero less zeroLess dflt false mn = less := by decide

/-- Wrong rule: "NaN goes right" (the comparison alone) differs from stock as soon as a NaN exists. -/
theorem wrong_rule_differs : ∃ zero zeroLess dflt mn : Bool, stock true zero false zeroLess dflt false mn ≠ false := by decide

/-- A share of `n` rows is cut into `k` blocks at these places, as in `BlockPredictor::Predict`. -/
def cut (n k b : Nat) : Nat := n * b / k

/-- The blocks follow each other from the first row to the last. -/
theorem cut_ends (n k : Nat) (h : 0 < k) : cut n k 0 = 0 ∧ cut n k k = n := by
  simp [cut, Nat.mul_div_cancel _ h]

theorem cut_mono (n k b : Nat) : cut n k b ≤ cut n k (b + 1) :=
  Nat.div_le_div_right (Nat.mul_le_mul_left n (Nat.le_succ b))

/-- With enough blocks for `m` rows each, no block has more than `m`. The buffers have room for `m`. -/
theorem cut_size (n k b m : Nat) (h : 0 < k) (enough : n ≤ m * k) : cut n k (b + 1) ≤ cut n k b + m := by
  have e : n * (b + 1) ≤ n * b + m * k := by rw [Nat.mul_succ]; exact Nat.add_le_add_left enough _
  calc n * (b + 1) / k ≤ (n * b + m * k) / k := Nat.div_le_div_right e
    _ = n * b / k + m := Nat.add_mul_div_right _ _ h

/-- If there are `m` rows for each block, no block has fewer. -/
theorem cut_large (n k b m : Nat) (h : 0 < k) (enough : m * k ≤ n) : cut n k b + m ≤ cut n k (b + 1) := by
  have e : n * b + m * k ≤ n * (b + 1) := by rw [Nat.mul_succ]; exact Nat.add_le_add_left enough _
  calc n * b / k + m = (n * b + m * k) / k := (Nat.add_mul_div_right _ _ h).symm
    _ ≤ n * (b + 1) / k := Nat.div_le_div_right e

/-- The limits of the patch, with `least` = 32. A call has `least` rows for each thread, and a buffer has room for
`2 * least` rows or more. Then no share of a thread and no block of a share has fewer than `least` rows. -/
theorem no_small_block (rows threads t m least b : Nat) (ht : 0 < threads) (pos : 0 < least)
    (call : least ≤ rows / threads) (room : 2 * least ≤ m) :
    let share := cut rows threads (t + 1) - cut rows threads t
    let k := (share + m - 1) / m
    least ≤ share ∧ cut share k b + least ≤ cut share k (b + 1) := by
  intro share k
  have large := cut_large rows threads t least ht ((Nat.le_div_iff_mul_le ht).mp call)
  have hs : least ≤ share := by omega
  have hm : 0 < m := by omega
  have hk : 0 < k := Nat.div_pos (by omega) hm
  refine ⟨hs, cut_large share k b least hk ?_⟩
  have low : k * m ≤ share + m - 1 := Nat.div_mul_le_self _ _
  match k, hk with
  | 1, _ => simpa using hs
  | j + 2, _ =>
    have fits : (j + 1) * m ≤ share := by
      have : (j + 2) * m = (j + 1) * m + m := Nat.succ_mul (j + 1) m
      omega
    calc least * (j + 2) ≤ least * (2 * (j + 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = (j + 1) * (2 * least) := by rw [Nat.mul_comm, Nat.mul_comm 2 (j + 1), Nat.mul_assoc]
      _ ≤ (j + 1) * m := Nat.mul_le_mul_left _ room
      _ ≤ share := fits

/-- Every row belongs to a block. By `cut_mono` it is the only one. -/
theorem cut_covers (n k i : Nat) (h : 0 < k) (hi : i < n) : ∃ b, b < k ∧ cut n k b ≤ i ∧ i < cut n k (b + 1) := by
  have go : ∀ j, j ≤ k → i < cut n k j → ∃ b, b < j ∧ cut n k b ≤ i ∧ i < cut n k (b + 1) := by
    intro j
    induction j with
    | zero => intro _ l; simp [cut] at l
    | succ j ih =>
      intro le l
      by_cases c : i < cut n k j
      · obtain ⟨b, hb, r⟩ := ih (Nat.le_of_succ_le le) c
        exact ⟨b, Nat.lt_succ_of_lt hb, r⟩
      · exact ⟨j, Nat.lt_succ_self j, Nat.le_of_not_lt c, l⟩
  exact go k (Nat.le_refl k) (by rw [(cut_ends n k h).2]; exact hi)

end AsIf.Optimizations.TreeBlocks
