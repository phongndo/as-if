/-!
Optimal threshold trees for finite ordered inputs. The answers can be
arbitrary, including a refusal. A boundary is a rank k whose answer
differs from that at k+1. Every such boundary requires its own test.
Balancing just those tests attains the least static size and depth
simultaneously. Construction takes a sparse superset of the boundaries
as input. It never enumerates the numerical domain.
-/

namespace AsIf

inductive ThresholdTree (α : Type) where
  | leaf (x : α)
  | branch (k : Nat) (left right : ThresholdTree α)
  deriving Repr

namespace ThresholdTree

variable {α : Type} {i k last d : Nat} {f : Nat → α} {xs : List Nat}

def run (i : Nat) : ThresholdTree α → α
  | .leaf x => x
  | .branch k left right => if i ≤ k then run i left else run i right

def tests : ThresholdTree α → List Nat
  | .leaf _ => []
  | .branch k left right => left.tests ++ k :: right.tests

def depth : ThresholdTree α → Nat
  | .leaf _ => 0
  | .branch _ left right => max left.depth right.depth + 1

/-- Number of comparisons actually executed for this input. -/
def steps (i : Nat) : ThresholdTree α → Nat
  | .leaf _ => 0
  | .branch k left right => (if i ≤ k then steps i left else steps i right) + 1

theorem steps_le (i : Nat) (t : ThresholdTree α) : steps i t ≤ t.depth := by
  induction t with
  | leaf => exact Nat.zero_le _
  | branch k left right il ir =>
    rw [steps, depth]
    split <;> omega

-- An unreachable subtree may give a competitor arbitrarily large structural
-- depth. Cut it off at a claimed execution bound before comparing depths.
private def cap : Nat → ThresholdTree α → ThresholdTree α
  | 0, t => .leaf (run 0 t)
  | _+1, .leaf x => .leaf x
  | d+1, .branch k l r => .branch k (cap d l) (cap d r)

private theorem cap_spec (t : ThresholdTree α) (d : Nat) :
    (cap d t).depth ≤ d ∧ ∀ i, steps i t ≤ d → run i (cap d t) = run i t := by
  induction d generalizing t with
  | zero => cases t <;> simp [cap, depth, steps, run]
  | succ d ih =>
    cases t with
    | leaf => simp [cap, depth, run]
    | branch k l r =>
      obtain ⟨ld, left⟩ := ih l
      obtain ⟨rd, right⟩ := ih r
      rw [cap, depth]
      refine ⟨by omega, ?_⟩
      intro i bound
      rw [steps] at bound
      rw [run, run]
      by_cases le : i ≤ k
      · simp only [ite_eq_left le] at bound ⊢
        exact left i (by omega)
      · simp only [ite_eq_right le] at bound ⊢
        exact right i (by omega)

private theorem separates (t : ThresholdTree α)
    (diff : run i t ≠ run (i+1) t) : i ∈ t.tests := by
  induction t with
  | leaf => exact False.elim (diff rfl)
  | branch k left right il ir =>
    simp only [tests, List.mem_append, List.mem_cons]
    simp only [run] at diff
    rcases Nat.lt_trichotomy i k with lt | eq | gt
    · exact .inl (il (by simpa [Nat.le_of_lt lt, show i+1 ≤ k from lt] using diff))
    · exact .inr (.inl eq)
    · exact .inr (.inr (ir (by simpa [Nat.not_le.mpr gt, show ¬ i+1 ≤ k by omega] using diff)))

private theorem capacity (t : ThresholdTree α) : t.tests.length < 2 ^ t.depth := by
  induction t with
  | leaf => simp [tests, depth]
  | branch k left right il ir =>
    have a := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_max_left left.depth right.depth)
    have b := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_max_right left.depth right.depth)
    rw [tests, List.length_append, List.length_cons, depth, Nat.pow_succ]
    omega

/-- Number of tests on the longest path when there are n distinct
boundaries. This is the ceiling of log₂(n+1), including zero. -/
def height (n : Nat) := if n = 0 then 0 else n.log2 + 1

theorem height_le {n : Nat} : height n ≤ d ↔ n < 2^d := by
  by_cases h : n = 0
  · simp [height, h, Nat.two_pow_pos]
  · rw [height, ite_eq_right h]
    exact Nat.log2_lt h

/-- The end of the left subtree is its parent threshold. -/
private def build (f : Nat → α) : Nat → Nat → List Nat → ThresholdTree α
  | 0, endRank, _ => .leaf (f endRank)
  | d+1, endRank, edges =>
    let m := edges.length/2
    match edges.drop m with
    | [] => .leaf (f endRank)
    | k :: rest => .branch k (build f d k (edges.take m)) (build f d endRank rest)

private theorem built (f : Nat → α) (enough : xs.length < 2^d) (last : Nat) :
    (build f d last xs).tests = xs ∧ (build f d last xs).depth ≤ d := by
  induction d generalizing last xs with
  | zero =>
    have empty := List.length_eq_zero_iff.mp (show xs.length = 0 by simpa using enough)
    simp [build, tests, depth, empty]
  | succ d ih =>
    rw [Nat.pow_succ] at enough
    have cover := List.take_append_drop (xs.length/2) xs
    have len := List.length_drop (i := xs.length/2) (l := xs)
    simp only [build]
    split
    · rename_i nil
      rw [nil, List.length_nil] at len
      have empty := List.length_eq_zero_iff.mp (show xs.length = 0 by omega)
      simp [tests, depth, empty]
    · rename_i k rest split
      rw [split, List.length_cons] at len
      have a := ih (xs := xs.take (xs.length/2)) (by rw [List.length_take]; omega) k
      have b := ih (xs := rest) (by omega) last
      rw [split] at cover
      rw [tests, depth, a.1, b.1, cover]
      exact ⟨rfl, by omega⟩

/-- Constancy follows by chaining equal adjacent answers. -/
theorem flat {i : Nat} (le : i ≤ k) (same : ∀ j, i ≤ j → j < k → f j = f (j+1)) :
    f i = f k := by
  by_cases eq : i = k
  · rw [eq]
  have lt : i < k := by omega
  exact (same i (Nat.le_refl _) lt).trans
    (flat (i := i+1) lt (fun j l => same j (by omega)))
termination_by k-i

private theorem no_test (valid : i ≤ last)
    (cover : ∀ k, i ≤ k → k < last → f k ≠ f (k+1) → k ∈ xs)
    (empty : xs = []) : f last = f i := by
  apply Eq.symm
  apply flat valid
  intro k lo hi
  exact Classical.byContradiction fun h => by simpa [empty] using cover k lo hi h

private theorem run_built (enough : xs.length < 2^d) (valid : i ≤ last)
    (order : xs.Pairwise (· ≤ ·)) (bound : ∀ k ∈ xs, k ≤ last)
    (cover : ∀ k, i ≤ k → k < last → f k ≠ f (k+1) → k ∈ xs) :
    run i (build f d last xs) = f i := by
  induction d generalizing last xs with
  | zero =>
    rw [build, run]
    exact no_test valid cover (List.length_eq_zero_iff.mp (by simpa using enough))
  | succ d ih =>
    rw [Nat.pow_succ] at enough
    have whole := List.take_append_drop (xs.length/2) xs
    have len := List.length_drop (i := xs.length/2) (l := xs)
    simp only [build]
    split
    · rename_i nil
      rw [nil, List.length_nil] at len
      exact no_test valid cover (List.length_eq_zero_iff.mp (by omega))
    · rename_i k right split
      let left := xs.take (xs.length/2)
      rw [split] at whole
      rw [split, List.length_cons] at len
      change left ++ k :: right = xs at whole
      have parts : ∀ j, j ∈ xs ↔ j ∈ left ∨ j = k ∨ j ∈ right := by
        intro j
        rw [← whole, List.mem_append, List.mem_cons]
      have sorted : (left ++ k :: right).Pairwise (· ≤ ·) := by rw [whole]; exact order
      obtain ⟨a, b, before⟩ := List.pairwise_append.mp sorted
      obtain ⟨after, c⟩ := List.pairwise_cons.mp b
      have high := bound k ((parts k).mpr (.inr (.inl rfl)))
      rw [run]
      split
      · rename_i le
        apply ih (xs := left) (by simp [left]; omega) le a
        · intro j mem
          exact before j mem k (by simp)
        · intro j lo hi diff
          rcases (parts j).mp (cover j lo (by omega) diff) with yes | eq | no
          · exact yes
          · omega
          · have := after j no
            omega
      · rename_i lt
        apply ih (xs := right) (by omega) valid c
        · exact fun j mem => bound j ((parts j).mpr (.inr (.inr mem)))
        · intro j lo hi diff
          rcases (parts j).mp (cover j lo hi diff) with no | eq | yes
          · have := before j no k (by simp)
            omega
          · omega
          · exact yes

def balanced (f : Nat → α) (last : Nat) (xs : List Nat) : ThresholdTree α :=
  build f (height xs.length) last xs

theorem balanced_tests (f : Nat → α) (last : Nat) (xs : List Nat) :
    (balanced f last xs).tests = xs :=
  (built (xs := xs) f (height_le.mp (Nat.le_refl _)) last).1

theorem balanced_depth (f : Nat → α) (last : Nat) (xs : List Nat) :
    (balanced f last xs).depth = height xs.length := by
  refine Nat.le_antisymm (built (xs := xs) f (height_le.mp (Nat.le_refl _)) last).2 ?_
  have lower := capacity (balanced f last xs)
  rw [balanced_tests] at lower
  exact height_le.mpr lower

theorem distinct (xs : List Nat) : xs.eraseDups.Nodup := by
  cases xs with
  | nil => exact List.nodup_nil
  | cons x xs =>
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨by simp, distinct _⟩
termination_by xs.length
decreasing_by
  have := List.length_filter_le (fun b => !b == x) xs
  simp only [List.length_cons]
  omega

variable [DecidableEq α]

/-- Check both sides of each candidate, then retain each real transition once. -/
def changes (f : Nat → α) (last : Nat) (xs : List Nat) : List Nat :=
  (xs.eraseDups.filter fun k => decide (k < last ∧ f k ≠ f (k+1))).mergeSort

def Covers (f : Nat → α) (last : Nat) (xs : List Nat) :=
  ∀ i, i < last → f i ≠ f (i+1) → i ∈ xs

theorem mem_changes (complete : Covers f last xs) :
    k ∈ changes f last xs ↔ k < last ∧ f k ≠ f (k+1) := by
  simp only [changes, List.mem_mergeSort, List.mem_filter, List.mem_eraseDups, decide_eq_true_eq]
  exact ⟨And.right, fun h => ⟨complete k h.1 h.2, h⟩⟩

def compile (f : Nat → α) (last : Nat) (xs : List Nat) : ThresholdTree α :=
  balanced f last (changes f last xs)

private theorem changes_ordered (f : Nat → α) (last : Nat) (xs : List Nat) :
    (changes f last xs).Pairwise (· < ·) := by
  have nd : (changes f last xs).Nodup :=
    (List.mergeSort_perm _ _).nodup_iff.mpr ((distinct xs).filter _)
  have order : (changes f last xs).Pairwise (· ≤ ·) := by
    have h := List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
      (by simp; omega) (by simp; omega)
      (xs.eraseDups.filter fun k => decide (k < last ∧ f k ≠ f (k+1)))
    exact h.imp fun h => of_decide_eq_true h
  exact (List.pairwise_and_iff.mpr ⟨order, nd⟩).imp fun h => Nat.lt_of_le_of_ne h.1 h.2

/-- Inorder tests are strictly increasing even with repeated or incomplete candidates. -/
theorem compile_ordered (f : Nat → α) (last : Nat) (xs : List Nat) :
    (compile f last xs).tests.Pairwise (· < ·) := by
  rw [compile, balanced_tests]
  exact changes_ordered f last xs

theorem size_bound (f : Nat → α) (last : Nat) (xs : List Nat) :
    (compile f last xs).tests.length ≤ xs.length := by
  have nd : (changes f last xs).Nodup := (changes_ordered f last xs).imp Nat.ne_of_lt
  rw [compile, balanced_tests]
  apply nd.length_le_of_subset
  intro k mem
  simp only [changes, List.mem_mergeSort, List.mem_filter, List.mem_eraseDups] at mem
  exact mem.1

theorem correct (complete : Covers f last xs) (valid : i ≤ last) :
    run i (compile f last xs) = f i := by
  have order := (changes_ordered f last xs).imp Nat.le_of_lt
  exact run_built (height_le.mp (Nat.le_refl _)) valid order
    (fun _ mem => Nat.le_of_lt ((mem_changes complete).mp mem).1)
    (fun _ _ lt diff => (mem_changes complete).mpr ⟨lt, diff⟩)

/-- Every tree with the same observable behavior must test each
emitted threshold, whether or not it groups equal outputs together. -/
theorem minimum (t : ThresholdTree α) (complete : Covers f last xs)
    (same : ∀ i ≤ last, run i t = f i) :
    (compile f last xs).tests.length ≤ t.tests.length ∧
      (compile f last xs).depth ≤ t.depth := by
  have nd : (changes f last xs).Nodup := (changes_ordered f last xs).imp Nat.ne_of_lt
  have le : (changes f last xs).length ≤ t.tests.length := by
    apply nd.length_le_of_subset
    intro k mem
    obtain ⟨lt, diff⟩ := (mem_changes complete).mp mem
    exact separates t (by rw [same k (by omega), same (k+1) lt]; exact diff)
  rw [compile, balanced_tests, balanced_depth]
  exact ⟨le, height_le.mpr (Nat.lt_of_le_of_lt le (capacity t))⟩

/-- Even when a competitor's longest path is unreachable, its worst
*realized* cost cannot beat the depth of the compiled tree. -/
theorem minimum_steps (t : ThresholdTree α) (complete : Covers f last xs)
    (same : ∀ i ≤ last, run i t = f i) (bound : ∀ i ≤ last, steps i t ≤ d) :
    (compile f last xs).depth ≤ d := by
  obtain ⟨limit, eq⟩ := cap_spec t d
  exact Nat.le_trans (minimum (cap d t) complete
    (fun i hi => (eq i (bound i hi)).trans (same i hi))).2 limit

theorem worst_case (complete : Covers f last xs) :
    ∃ i ≤ last, steps i (compile f last xs) = (compile f last xs).depth := by
  apply Classical.byContradiction
  intro no
  have lt (i : Nat) (hi : i ≤ last) : steps i (compile f last xs) < (compile f last xs).depth :=
    Nat.lt_of_le_of_ne (steps_le _ _) (fun eq => no ⟨i, hi, eq⟩)
  have pos := lt 0 (Nat.zero_le _)
  have bound := minimum_steps (d := (compile f last xs).depth - 1)
    (compile f last xs) complete (fun _ h => correct complete h)
    (fun i h => by have := lt i h; omega)
  omega

end ThresholdTree
end AsIf
