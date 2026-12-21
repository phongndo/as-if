import AsIf.Optimizations.ReductionProtocol

/-! The optimum for the number of queries also minimizes the total
number of nonzero leaves, counting repeated use across queries. -/
namespace AsIf.Reduction
open Tree Monitor

def minimumLeaves (n : Nat) := n - 2 + 2 * ((n - 1) / 2)

private theorem leaf_budget {qs : List Support} {t : Tree}
    (k : ∀ q ∈ qs, t.active q ≤ 4) :
    let cap := total qs (fun q => t.active q - 2)
    cap + 2 * ((cap + 1) / 2) ≤ total qs (fun q => t.active q) := by
  induction qs with
  | nil => simp [total]
  | cons q qs ih =>
    have a := k q List.mem_cons_self
    have b := ih (fun i hi => k i (List.mem_cons_of_mem _ hi))
    simp only [total, List.map_cons, List.sum_cons] at b ⊢
    omega

theorem Protocol.leaves_lower {v : Protocol} {t : Tree} (ht : t.Valid) (h : v.Exact t)
    (k : ∀ q ∈ v.path t, t.active q ≤ 4) :
    minimumLeaves t.size ≤ total (v.path t) (fun q => t.active q) := by
  have a := leaf_budget k
  have b := obstruction ht (h.determines ht)
  unfold minimumLeaves
  omega

private def terms (p : Pattern) := if p.labels.k = .triple then 3 else 4

private theorem plan_cost (t : Tree) (o : Option Nat) :
    ((plan t o).map terms).sum =
      if o.isSome then 4 * ((t.size - 1) / 2) else minimumLeaves t.size := by
  induction t generalizing o with
  | tip => simp [plan, size, minimumLeaves]
  | join a b ha hb =>
    have l := a.positive
    have r := b.positive
    cases o <;> simp [plan, ha, hb, bundle, size, minimumLeaves] <;>
      split <;> split <;> simp [spine, terms, Pattern.labels] <;> omega

theorem Protocol.leaves_upper (s : Style) {t : Tree} (ht : t.Valid) :
    total ((verifier s t).path t) (fun q => t.active q) = minimumLeaves t.size := by
  unfold verifier total
  rw [asked, List.map_map]
  have h : List.map ((fun q => t.active q) ∘ (fun r : Pattern => r.support s))
      (plan t none) = List.map terms (plan t none) := by
    apply List.map_congr_left
    intro p hp
    exact sparse s ht hp
  rw [h,plan_cost]
  rfl

end AsIf.Reduction
