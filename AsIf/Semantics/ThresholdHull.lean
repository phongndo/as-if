import AsIf.Semantics.Observation
import AsIf.Semantics.ThresholdTree

/-!
An ordinary threshold tree compares the same rank at every node. Here
each executed comparison can choose its own rank from P. Only the final
answer is observable, though we also record the path to account for cost.

Every tree admits at least the answers on the integer interval between
the two attainable extremes. A tree with strictly increasing inorder
tests attains exactly those answers, even if P has holes.
-/

namespace AsIf.ThresholdTree

open Observation

variable {α : Type} {P : Nat → Prop} {lo hi last i j : Nat}
  {a : α} {t : ThresholdTree α} {f : Nat → α} {xs : List Nat}
  {log : List (Nat × Bool)}

def interval (lo hi i : Nat) := lo ≤ i ∧ i ≤ hi

structure Extremes (P : Nat → Prop) (lo hi : Nat) : Prop where
  low : P lo
  high : P hi
  inside : ∀ i, P i → interval lo hi i

theorem interval_extremes (le : lo ≤ hi) : Extremes (interval lo hi) lo hi :=
  ⟨⟨Nat.le_refl _, le⟩, ⟨le, Nat.le_refl _⟩, fun _ h => h⟩

/-- The thresholds and directions taken with a single fixed rank. -/
def path (i : Nat) : ThresholdTree α → List (Nat × Bool)
  | .leaf _ => []
  | .branch k l r =>
    if i ≤ k then (k, true) :: path i l else (k, false) :: path i r

theorem path_length (i : Nat) (t : ThresholdTree α) : (path i t).length = steps i t := by
  induction t with
  | leaf => rfl
  | branch k l r left right =>
    rw [path, steps]
    split <;> simp [left, right]

/-- Each branch consumes one fresh choice. A leaf consumes none.
The path records the threshold result, never the rank used to produce it. -/
inductive Fresh (P : Nat → Prop) : ThresholdTree α → α → List (Nat × Bool) → Prop
  | leaf (a : α) : Fresh P (.leaf a) a []
  | left {i k : Nat} {l r : ThresholdTree α} {a : α} {log : List (Nat × Bool)}
      (ok : P i) (yes : i ≤ k) (next : Fresh P l a log) :
      Fresh P (.branch k l r) a ((k, true) :: log)
  | right {i k : Nat} {l r : ThresholdTree α} {a : α} {log : List (Nat × Bool)}
      (ok : P i) (no : k < i) (next : Fresh P r a log) :
      Fresh P (.branch k l r) a ((k, false) :: log)

def Outcome (P : Nat → Prop) (t : ThresholdTree α) (a : α) := ∃ log, Fresh P t a log

theorem Fresh.length_le (h : Fresh P t a log) : log.length ≤ t.depth := by
  induction h with
  | leaf => exact Nat.le_refl _
  | left | right => rw [List.length_cons, depth]; omega

/-- The two endpoints suffice to reproduce every comparison made on an
intermediate rank, including ranks absent from P. -/
theorem Fresh.simulate (t : ThresholdTree α) (low : P lo) (high : P hi)
    (atRank : interval lo hi i) : Fresh P t (run i t) (path i t) := by
  induction t with
  | leaf => exact .leaf _
  | branch k l r left right =>
    rw [run, path]
    split
    · exact .left low (Nat.le_trans atRank.1 ‹i ≤ k›) left
    · exact .right high (Nat.lt_of_lt_of_le (Nat.lt_of_not_ge ‹¬ i ≤ k›) atRank.2) right

private theorem same_path (t : ThresholdTree α)
    (agree : ∀ k ∈ t.tests, i ≤ k ↔ j ≤ k) :
    run i t = run j t ∧ path i t = path j t := by
  induction t with
  | leaf => exact ⟨rfl, rfl⟩
  | branch k l r left right =>
    simp only [tests, List.mem_append, List.mem_cons] at agree
    have root := agree k (.inr (.inl rfl))
    by_cases yes : i ≤ k
    · obtain ⟨eq, same⟩ := left fun n hn => agree n (.inl hn)
      simp only [run, path, ite_eq_left yes, ite_eq_left (root.mp yes), eq, same, and_self]
    · obtain ⟨eq, same⟩ := right fun n hn => agree n (.inr (.inr hn))
      simp only [run, path, ite_eq_right yes, ite_eq_right (mt root.mpr yes), eq, same, and_self]

/-- A fresh path in an ordered tree has a single rank witness in the
hull. Clamp the child's witness to the side of the current comparison.
All descendant tests on that side preserve their answers. -/
theorem Fresh.realize (h : Fresh P t a log) (e : Extremes P lo hi)
    (order : t.tests.Pairwise (· < ·)) :
    ∃ i, interval lo hi i ∧ a = run i t ∧ log = path i t := by
  induction h with
  | leaf => exact ⟨lo, e.inside _ e.low, rfl, rfl⟩
  | @left x k l r a log ok yes _ ih =>
    rw [tests] at order
    obtain ⟨left, _, before⟩ := List.pairwise_append.mp order
    obtain ⟨j, ⟨low, high⟩, eq, seen⟩ := ih left
    have reach := Nat.le_trans (e.inside _ ok).1 yes
    have clip := same_path (i := j) (j := min j k) l (by
      intro b hb
      have := before b hb k (by simp)
      omega)
    refine ⟨min j k, ⟨by omega, by omega⟩, ?_⟩
    rw [run, path, ite_eq_left (Nat.min_le_right ..), ite_eq_left (Nat.min_le_right ..)]
    exact ⟨eq.trans clip.1, congrArg (List.cons _) (seen.trans clip.2)⟩
  | @right x k l r a log ok no _ ih =>
    rw [tests] at order
    obtain ⟨after, right⟩ := List.pairwise_cons.mp (List.pairwise_append.mp order).2.1
    obtain ⟨j, ⟨low, high⟩, eq, seen⟩ := ih right
    have reach := Nat.lt_of_lt_of_le no (e.inside _ ok).2
    have clip := same_path (i := j) (j := max j (k+1)) r (by
      intro b hb
      have := after b hb
      omega)
    have other : ¬ max j (k+1) ≤ k := by omega
    refine ⟨max j (k+1), ⟨by omega, by omega⟩, ?_⟩
    rw [run, path, ite_eq_right other, ite_eq_right other]
    exact ⟨eq.trans clip.1, congrArg (List.cons _) (seen.trans clip.2)⟩

/-- Every tree correct on deterministic ranks admits every hull answer.
The lower bound needs only the two endpoints, with no bound on P. -/
theorem unavoidable (low : P lo) (high : P hi) (valid : hi ≤ last)
    (same : ∀ i ≤ last, run i t = f i) :
    Refines (interval lo hi) f (Outcome P t) id := by
  intro i rank
  exact ⟨run i t, ⟨_, Fresh.simulate t low high rank⟩,
    (same i (Nat.le_trans rank.2 valid)).symm⟩

/-- For ordered tests, a hull rank is a complete explanation of each
fresh result. This witness need not belong to the original P. -/
theorem refines_hull (e : Extremes P lo hi) (valid : hi ≤ last)
    (same : ∀ i ≤ last, run i t = f i) (order : t.tests.Pairwise (· < ·)) :
    Refines (Outcome P t) id (interval lo hi) f := by
  rintro a ⟨_, fresh⟩
  obtain ⟨i, rank, eq, _⟩ := fresh.realize e order
  exact ⟨i, rank, eq.trans (same i (Nat.le_trans rank.2 valid))⟩

theorem ordered_outcome (e : Extremes P lo hi) (valid : hi ≤ last)
    (same : ∀ i ≤ last, run i t = f i) (order : t.tests.Pairwise (· < ·)) :
    Outcome P t a ↔ ∃ i, interval lo hi i ∧ a = f i := by
  refine ⟨refines_hull e valid same order a, ?_⟩
  rintro ⟨i, rank, rfl⟩
  rw [← same i (Nat.le_trans rank.2 valid)]
  exact ⟨_, Fresh.simulate _ e.low e.high rank⟩

/-- Exact guards concern the observation, so the path may be forgotten.
For an interval input P use interval_extremes directly. -/
theorem exact_hull {result : Option α} (e : Extremes P lo hi) (valid : hi ≤ last)
    (same : ∀ i ≤ last, run i t = f i) (order : t.tests.Pairwise (· < ·))
    (guard : Exact (interval lo hi) f result) :
    Exact (Outcome P t) id result :=
  guard.transport (refines_hull e valid same order) (unavoidable e.low e.high valid same)

section Compiler

variable [DecidableEq α]

theorem compile_outcome (complete : Covers f last xs) (e : Extremes P lo hi)
    (valid : hi ≤ last) :
    Outcome P (compile f last xs) a ↔ ∃ i, interval lo hi i ∧ a = f i :=
  ordered_outcome e valid (fun _ h => correct complete h) (compile_ordered ..)

/-- One compiled tree attains minimum size and depth over the entire
rank domain and minimum fresh outcome set on every admissible P. -/
theorem minimum_all (t : ThresholdTree α) (complete : Covers f last xs)
    (same : ∀ i ≤ last, run i t = f i) :
    (compile f last xs).tests.length ≤ t.tests.length ∧
    (compile f last xs).depth ≤ t.depth ∧
    ∀ {P lo hi}, Extremes P lo hi → hi ≤ last →
      Refines (Outcome P (compile f last xs)) id (Outcome P t) id := by
  obtain ⟨size, depth⟩ := minimum t complete same
  refine ⟨size, depth, ?_⟩
  intro P lo hi e valid
  exact (refines_hull e valid (fun _ h => correct complete h) (compile_ordered ..)).trans
    (unavoidable e.low e.high valid same)

/-- If P spans the full domain, even a competitor whose deepest branch
is dead must spend at least the compiler's depth on some fresh execution. -/
theorem minimum_fresh_steps {budget : Nat} (t : ThresholdTree α) (complete : Covers f last xs)
    (same : ∀ i ≤ last, run i t = f i) (low : P 0) (high : P last)
    (bound : ∀ a log, Fresh P t a log → log.length ≤ budget) :
    (compile f last xs).depth ≤ budget := by
  apply minimum_steps t complete same
  intro i hi
  rw [← path_length]
  exact bound _ _ (Fresh.simulate t low high ⟨Nat.zero_le _, hi⟩)

theorem fresh_worst_case (complete : Covers f last xs) (low : P 0) (high : P last) :
    ∃ a log, Fresh P (compile f last xs) a log ∧ log.length = (compile f last xs).depth := by
  obtain ⟨i, hi, eq⟩ := worst_case complete
  exact ⟨_, _, Fresh.simulate _ low high (i := i) ⟨Nat.zero_le _, hi⟩,
    (path_length ..).trans eq⟩

/-- Skipped ranks are harmless exactly when their answers occur at an
allowed rank. Equality of the underlying rank sets is unnecessary. -/
theorem compile_refines_iff (complete : Covers f last xs) (e : Extremes P lo hi)
    (valid : hi ≤ last) :
    Refines (Outcome P (compile f last xs)) id P f ↔ Refines (interval lo hi) f P f := by
  have same (i) (h : i ≤ last) := correct complete h
  exact ⟨fun ok => (unavoidable e.low e.high valid same).trans ok,
    fun ok => (refines_hull e valid same (compile_ordered ..)).trans ok⟩

theorem compile_exact {result : Option α} (complete : Covers f last xs)
    (le : lo ≤ hi) (valid : hi ≤ last) (guard : Exact (interval lo hi) f result) :
    Exact (Outcome (interval lo hi) (compile f last xs)) id result :=
  exact_hull (interval_extremes le) valid (fun _ h => correct complete h)
    (compile_ordered ..) guard

end Compiler

/-- The criterion also characterizes the existence of *any* tree that
is correct on every fixed rank and refines P under fresh comparisons.
The full candidate list here is just an existence witness. -/
theorem exists_refining_iff (e : Extremes P lo hi) (valid : hi ≤ last) :
    (∃ t : ThresholdTree α, (∀ i ≤ last, run i t = f i) ∧ Refines (Outcome P t) id P f) ↔
      Refines (interval lo hi) f P f := by
  constructor
  · rintro ⟨_, same, safe⟩
    exact (unavoidable e.low e.high valid same).trans safe
  · classical
    intro subset
    have cover : Covers f last (List.range last) := fun _ h _ => List.mem_range.mpr h
    exact ⟨compile f last _, fun _ h => correct cover h,
      (compile_refines_iff cover e valid).mpr subset⟩

end AsIf.ThresholdTree
