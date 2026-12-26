import AsIf.Semantics.Filter
import AsIf.Semantics.Observation
import AsIf.Float.Search

/-!
A Boolean combination of thresholds on the result of a monotone operation
need not itself be monotone. Move its comparisons to the input, then keep
only edges that change the answer. Even if an operation skips some output
ranks, the resulting guard is exact on each closed interval of input ranks.
The domain here is ordered. An unordered input needs a separate rule.
-/

namespace AsIf.Filter

open Observation

def atRank (f : Filter) (x : Nat) : Bool := eval (some x) f

private theorem adjacent (f : Filter) (k : Nat) (absent : k ∉ f.edges) :
    f.atRank k = f.atRank (k + 1) := by
  unfold atRank
  induction f with
  | lit | ord => rfl
  | le i | gt i =>
    simp only [edges, List.mem_singleton] at absent
    simp [eval]
    omega
  | branch c yes no ic iy ino =>
    simp only [edges, List.mem_append, not_or] at absent
    rw [eval, eval, ic absent.1.1, iy absent.1.2, ino absent.2]

/-- The edge k separates k from k+1. Coincident comparisons only create
one edge. A test whose branches agree creates no boundary. -/
def boundaries (f : Filter) : List Nat :=
  f.edges.eraseDups.filter fun k => f.atRank k != f.atRank (k+1)

theorem mem_boundaries (f : Filter) (k : Nat) :
    k ∈ f.boundaries ↔ f.atRank k ≠ f.atRank (k+1) := by
  simp only [boundaries, List.mem_filter, List.mem_eraseDups, bne_iff_ne]
  exact ⟨And.right, fun h => ⟨Classical.byContradiction fun miss => h (adjacent f k miss), h⟩⟩

/-- Every expression that gives the right answers on the domain must
test every actual boundary at least once, even if it branches differently. -/
theorem necessary {f g : Filter} {last k : Nat}
    (same : ∀ i ≤ last, f.atRank i = g.atRank i)
    (hk : k < last) (change : k ∈ f.boundaries) : k ∈ g.edges := by
  apply Classical.byContradiction
  intro absent
  apply (mem_boundaries f k).mp change
  rw [same k (by omega), same (k+1) hk, adjacent g k absent]

/-- The first rank that fails a closed comparison. Zero and last+1
encode the two constant outcomes. The producer may skip output ranks. -/
def firstAbove (last : Nat) (op : Nat → Nat) (y : Nat) : Nat :=
  bisect (fun i => decide (i ≤ last ∧ op i ≤ y)) 0 (last+1)

theorem firstAbove_iff {last : Nat} {op : Nat → Nat}
    (mono : ∀ i j, i ≤ j → j ≤ last → op i ≤ op j)
    {x : Nat} (hx : x ≤ last) (y : Nat) :
    x < firstAbove last op y ↔ op x ≤ y := by
  have initial : Initial (fun i => decide (i ≤ last ∧ op i ≤ y)) := by
    intro i j lt ok
    simp only [decide_eq_true_eq] at *
    exact ⟨by omega, Nat.le_trans (mono i j (by omega) ok.1) ok.2⟩
  have h := (bisect_correct initial 0 (last+1) (Nat.zero_le _)).2.2 x
    (Nat.zero_le _) (by omega)
  simpa only [firstAbove, decide_eq_true_eq, hx, true_and] using h

def lessThan (k : Nat) : Filter := if k = 0 then .lit false else .le (k-1)

private theorem lessThan_iff (x k : Nat) : (lessThan k).atRank x = true ↔ x < k := by
  unfold lessThan
  split <;> simp [atRank, eval] <;> omega

/-- The compiler only needs cuts for thresholds that occur in the filter. -/
def pull (cut : Nat → Nat) : Filter → Filter
  | .lit b => .lit b
  | .ord => .lit true
  | .le k => lessThan (cut k)
  | .gt k => (lessThan (cut k)).invert
  | .branch c yes no => .branch (pull cut c) (pull cut yes) (pull cut no)

theorem pull_eval {cut : Nat → Nat} {x z : Nat}
    (ok : ∀ k, x < cut k ↔ z ≤ k) (f : Filter) :
    (pull cut f).atRank x = f.atRank z := by
  induction f with
  | lit | ord => rfl
  | le k =>
    apply Bool.eq_iff_iff.mpr
    rw [pull, lessThan_iff, ok]
    simp [atRank, eval]
  | gt k =>
    have h := (lessThan_iff x (cut k)).trans (ok k)
    change eval (some x) (.branch (lessThan (cut k)) (.lit false) (.lit true)) = _
    unfold atRank at *
    simp [eval, h]
    apply Bool.eq_iff_iff.mpr
    simp
  | branch c yes no ic iy ino =>
    unfold atRank at *
    rw [pull, eval, eval, ic, iy, ino]

end AsIf.Filter
