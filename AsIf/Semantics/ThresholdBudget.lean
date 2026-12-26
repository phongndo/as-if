import AsIf.Semantics.Independent
import AsIf.Semantics.ThresholdTree

/-!
A matching lower bound for arbitrary interleavings of threshold queries.
The observer keeps only f of the chosen rank. The allowed subset may
have holes and is unknown to the code. One token must bear both the full
static cost and the full worst-case depth of a one-input implementation.
-/

namespace AsIf.Observation.Protocol

open ThresholdTree

variable {A G : Type} {last : Nat} {f : Nat → A} {xs : List Nat}

def readRank (last : Nat) (_ : G) (k : Nat) (i : Fin (last+1)) := decide (i.val ≤ k)

def collapse : Protocol G Nat Bool A → ThresholdTree A
  | .done a => .leaf a
  | .ask _ k next => .branch k (collapse (next true)) (collapse (next false))

variable [DecidableEq G] {i : G} {s t : Protocol G Nat Bool A}

/-- All sites in the program addressing i, including unreachable ones. -/
def sites (i : G) : Protocol G Nat Bool A → List Nat
  | .done _ => []
  | .ask j k next =>
    let tail := sites i (next true) ++ sites i (next false)
    if i = j then k :: tail else tail

theorem Prune.size (h : Prune i t s) : (collapse s).tests.length ≤ (sites i t).length := by
  induction h with
  | done => exact Nat.le_refl _
  | keep _ ih =>
    have := ih true
    have := ih false
    simp only [collapse, tests, List.length_append, List.length_cons, sites, ↓reduceIte]
    omega
  | skip diff r _ ih =>
    simp only [sites, ite_eq_right diff, List.length_append]
    cases r <;> omega

theorem collapse_run (one : Only i s) (x : Fin (last+1)) :
    run (readRank last) (fun _ => x) s = ThresholdTree.run x.val (collapse s) ∧
    (trace i (readRank last) (fun _ => x) s).length = steps x.val (collapse s) := by
  induction s with
  | done => exact ⟨rfl,rfl⟩
  | ask j k next ih =>
    obtain ⟨rfl,children⟩ := one
    have sub := ih (decide (x.val ≤ k)) (children _)
    by_cases le : x.val ≤ k <;>
      simpa [run, trace, readRank, collapse, ThresholdTree.run, steps, le] using sub

variable [DecidableEq A] [Nonempty G]

/-- One token needs all the comparison sites, and some *realizable*
execution spends the entire depth bound on that same token. -/
theorem lower (complete : Covers f last xs)
    (ok : Universal (fun x : Fin (last+1) => f x.val) (fun v => run (readRank last) v t)) :
    ∃ i, (compile f last xs).tests.length ≤ (sites i t).length ∧
      ∃ v, (compile f last xs).depth ≤ (trace i (readRank last) v t).length := by
  let localBudget := fun i (x : Fin (last+1)) tr (a : A) =>
    ∃ v, v i = x ∧ run (readRank last) v t = a ∧ trace i (readRank last) v t = tr
  obtain ⟨i,s,prune,one,spec⟩ := universal_budget ok localBudget
    (fun v _ => ⟨v,rfl,rfl,rfl⟩)
  have correct (j : Nat) (valid : j ≤ last) : ThresholdTree.run j (collapse s) = f j := by
    let x : Fin (last+1) := ⟨j,Nat.lt_succ_of_le valid⟩
    exact (collapse_run one x).1.symm.trans (spec x).1
  refine ⟨i,Nat.le_trans (minimum _ complete correct).1 prune.size,?_⟩
  apply Classical.byContradiction
  intro no
  have small (j : Nat) (valid : j ≤ last) : steps j (collapse s) < (compile f last xs).depth := by
    let x : Fin (last+1) := ⟨j,Nat.lt_succ_of_le valid⟩
    obtain ⟨v,_,_,eq⟩ := (spec x).2
    have len := (congrArg List.length eq).trans (collapse_run one x).2
    exact Nat.lt_of_not_ge fun ge => no ⟨v, Nat.le_trans ge (Nat.le_of_eq len.symm)⟩
  have pos := small 0 (Nat.zero_le _)
  have bound := minimum_steps (d := (compile f last xs).depth-1)
    (collapse s) complete correct (fun j valid => by have := small j valid; omega)
  omega

def dedicated (i : G) : ThresholdTree A → Protocol G Nat Bool A
  | .leaf a => .done a
  | .branch k left right =>
    .ask i k (fun r => if r then dedicated i left else dedicated i right)

omit [DecidableEq A] [Nonempty G] in
private theorem dedicated_spec (i : G) (tree : ThresholdTree A) (v : G → Fin (last+1)) :
    run (readRank last) v (dedicated i tree) = ThresholdTree.run (v i).val tree ∧
    ∀ j, (sites j (dedicated i tree)).length ≤ tree.tests.length ∧
      (trace j (readRank last) v (dedicated i tree)).length ≤ tree.depth := by
  induction tree with
  | leaf => exact ⟨rfl, fun _ => ⟨Nat.le_refl _,Nat.le_refl _⟩⟩
  | branch k l r left right =>
    constructor
    · by_cases le : (v i).val ≤ k <;>
        simp [dedicated, run, readRank, ThresholdTree.run, le, left.1, right.1]
    intro j
    obtain ⟨sitesL,depthL⟩ := left.2 j
    obtain ⟨sitesR,depthR⟩ := right.2 j
    by_cases le : (v i).val ≤ k <;> by_cases same : j = i <;>
      simp only [sites, trace, dedicated, readRank, decide_eq_true_eq, tests, depth,
        same, le, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_cons] at * <;> omega

/-- Assign every site of the balanced tree to one arbitrary token.
This works on *every* allowed subset, even a subset with holes. -/
theorem upper (complete : Covers f last xs) (i : G) :
    let tree := compile f last xs
    let code := dedicated i tree
    Universal (fun x : Fin (last+1) => f x.val) (fun v => run (readRank last) v code) ∧
    ∀ v j, (sites j code).length ≤ tree.tests.length ∧
      (trace j (readRank last) v code).length ≤ tree.depth := by
  refine ⟨universal_iff.mpr ?_,fun v => (dedicated_spec i _ v).2⟩
  intro v
  exact ⟨i,(dedicated_spec i _ v).1.trans (correct complete (Nat.le_of_lt_succ (v i).isLt))⟩

end AsIf.Observation.Protocol
