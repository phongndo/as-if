import AsIf.Semantics.Observation
import AsIf.Optimizations.HeadAdaptive

/-!
Exact row probes in independent closed integer intervals. The caller only
observes the least maximizing index. Reporting the score as well can cost
one additional probe. Even with just two rows, no deterministic adaptive
strategy can always avoid that extra probe relative to the shortest
certificate for the realized input. Computing bounds and choosing which
row to probe are free in this model.
-/

namespace AsIf.Head.Box

open Observation

variable {l u s : Scores} {n w : Nat}

/-- The score vectors still possible after probing these rows. -/
def completions (l u s : Scores) (n : Nat) (seen : List Nat) (t : Scores) :=
  Inside l u t n ∧ ∀ i ∈ seen, s i = t i

def IndexCertificate (l u s : Scores) (n : Nat) (seen : List Nat) (w : Nat) :=
  Forces (completions l u s n seen) (fun t => best t n) w

/-- The tree's second output need not be correct. Its probes still
determine the first output if that output is always correct. -/
def Tree.IndexSound (p : Tree) (l u : Scores) (n : Nat) : Prop :=
  ∀ s, Inside l u s n → Top s n (p.run s).1.1

theorem Tree.index_certificate {p : Tree} (ok : p.IndexSound l u n)
    (hs : Inside l u s n) (hw : Top s n w) : IndexCertificate l u s n (p.run s).2 w := by
  rintro t ⟨ht, same⟩
  have other := ok t ht
  rw [← p.same same] at other
  exact ((best_top t (Nat.zero_lt_of_lt hw.1)).unique other).trans ((ok s hs).unique hw)

/-- Relate the executable observer to the tie-aware specification. -/
theorem index_iff (hw : Top s n w) (seen : List Nat) :
    IndexCertificate l u s n seen w ↔
    ∀ t, Inside l u t n → (∀ i ∈ seen, s i = t i) → Top t n w := by
  constructor
  · intro cert t ht same
    rw [← cert t ⟨ht, same⟩]
    exact best_top t (Nat.zero_lt_of_lt hw.1)
  · rintro force t ⟨ht, same⟩
    exact (best_top t (Nat.zero_lt_of_lt hw.1)).unique (force t ht same)

/-- The score search performs at most one probe absent from *any*
index certificate. Any such extra probe reads the winner. -/
theorem index_bound (hs : Inside l u s n) (hw : Top s n w) {seen : List Nat}
    (cert : IndexCertificate l u s n seen w) :
    let trace := ((search n l u n).run s).2
    trace ⊆ w :: seen ∧ trace.length ≤ seen.length + 1 := by
  have score : Certificate l u s n w (fun i => i ∈ w :: seen) := by
    intro t ht agree
    exact ⟨(index_iff hw seen).mp cert t ht (fun i h => agree i (List.mem_cons_of_mem _ h)),
      agree w (List.mem_cons_self ..)⟩
  have sub : ((search n l u n).run s).2 ⊆ w :: seen :=
    fun i h => (exact_iff hs hw).mp score i ((trace_iff hs hw i).mp h)
  have hn := Nat.zero_lt_of_lt hw.1
  have distinct := (optimal hs hn (search_sound l u hn)).1
  exact ⟨sub, distinct.length_le_of_subset sub⟩

end AsIf.Head.Box
