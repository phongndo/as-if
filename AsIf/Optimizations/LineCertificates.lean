import AsIf.Optimizations.LineBoundaries

/-!
Two exact costs for a specified source schedule. Count the number of buffer
boundaries needed to reproduce its result, or the number of one-mark tests
needed to distinguish it from every inequivalent schedule. Both optima have
matching lower certificates. There is no buffer-capacity restriction here.
Tests may observe just the indicated Boolean, only one input mark per call.
-/

namespace AsIf.Optimizations.LineBatch

open AsIf.Observation

abbrev Cell (n w : Nat) := Fin n × Fin w

def cells (n w : Nat) :=
  (List.finRange n).flatMap fun j => (List.finRange w).map fun k => (j,k)

theorem in_cells {n w} (q : Cell n w) : q ∈ cells n w :=
  List.mem_flatMap.mpr ⟨q.1,List.mem_finRange _,List.mem_map.mpr ⟨q.2,List.mem_finRange _,rfl⟩⟩

variable {ι α : Type} {w : Nat} {d : Layout ι w}
  {F : (Fin w → α) → Fin w → α} {step other : Turn ι α} {base mark : α}

/-- Does an isolated mark in this input leave its whole output row blank? -/
def blank (d : Layout ι w) (base mark : α) (step : Turn ι α) (ns : List Nat)
    {n : Nat} (q : Cell n w) :=
  turns step 0 ns 0 (d.impulse base mark q.1 q.2) ∘ d.dst q.1 = fun _ => base

/-- All candidates matching the selected tests must implement the source
on every input, including the ones with several non-background pixels. -/
def Certifies (d : Layout ι w) (base mark : α) (step other : Turn ι α)
    (ns : List Nat) (ts : List (Cell ns.sum w)) :=
  Forces (fun ms => ms.sum = ns.sum ∧ ∀ q ∈ ts,
      blank d base mark other ms q ↔ blank d base mark step ns q)
    (fun ms => turns other 0 ms 0) (turns step 0 ns 0)

namespace Snapshot

theorem answers (h : Snapshot d F step) (src : d.Independent) (sense : Sensitive F base mark)
    {ns : List Nat} {n : Nat} (total : ns.sum = n) :
    blank d base mark step ns (n := n) = Hit.hit d.band (· ∈ cuts ns) := by
  funext q
  exact propext ((h.pulse src sense ns q.1 (by omega) q.2).trans (d.visible_iff ns q total))

theorem equivalence (h : Snapshot d F step) (g : Snapshot d F other)
    (src : d.Independent) (sense : Sensitive F base mark)
    {ns ms : List Nat} (total : ms.sum = ns.sum) :
    turns other 0 ms 0 = turns step 0 ns 0 ↔
      Hit.hit (d.band (n := ns.sum)) (· ∈ cuts ms) = Hit.hit d.band (· ∈ cuts ns) := by
  rw [g.impulse_test h src sense total, ← h.answers src sense rfl, ← g.answers src sense total]
  constructor
  · intro all
    funext q
    exact propext (all q.1 (by omega) q.2)
  · intro eq j hj k
    exact Iff.of_eq (congrFun eq (⟨j,by omega⟩,k))

theorem test_criterion (h : Snapshot d F step) (g : Snapshot d F other)
    (src : d.Independent) (sense : Sensitive F base mark)
    (ns : List Nat) (ts : List (Cell ns.sum w)) :
    Certifies d base mark step other ns ts ↔ Hit.Complete d.band (· ∈ cuts ns) ts := by
  constructor
  · intro full C agree
    let ms := partition ns.sum C
    have total : ms.sum = ns.sum := partition_sum _ _
    have answer : blank d base mark other ms (n := ns.sum) =
        Hit.hit d.band C := (g.answers src sense total).trans (d.realize _ C)
    have eq := full ms ⟨total,by rw [answer,h.answers src sense rfl]; exact agree⟩
    exact (d.realize ns.sum C).symm.trans ((h.equivalence g src sense total).mp eq)
  · intro full ms test
    obtain ⟨total,agree⟩ := test
    rw [g.answers src sense total, h.answers src sense rfl] at agree
    exact (h.equivalence g src sense total).mpr (full (· ∈ cuts ms) agree)

theorem minimum_tests (h : Snapshot d F step) (g : Snapshot d F other)
    (src : d.Independent) (sense : Sensitive F base mark) (ns : List Nat) :
    ∃ (ts : List (Cell ns.sum w)) (ds : List (Sum Nat (Cell ns.sum w))),
      Certifies d base mark step other ns ts ∧
      (Hit.requirements d.band (· ∈ cuts ns)).Packing ds ∧ ts.length = ds.length ∧
      ∀ us, Certifies d base mark step other ns us → ts.length ≤ us.length := by
  obtain ⟨ts,ds,good,many,size,best⟩ :=
    (d.intervals ns.sum).minimum_tests (· ∈ cuts ns) (cells _ _) in_cells
  have link := h.test_criterion g src sense ns
  exact ⟨ts,ds,(link ts).mpr good,many,size,fun us ok => best us ((link us).mp ok)⟩

/-- Minimum number of cuts. For positive row counts the constructed schedule
has exactly one more buffer. Empty schedules need no cuts. -/
theorem minimum_boundaries (h : Snapshot d F step) (g : Snapshot d F other)
    (src : d.Independent) (sense : Sensitive F base mark) (ns : List Nat) :
    ∃ (ms : List Nat) (ds : List (Cell ns.sum w)),
      ms.sum = ns.sum ∧ turns other 0 ms 0 = turns step 0 ns 0 ∧
      (Hit.positions d.band (· ∈ cuts ns)).Packing ds ∧ ms.length - 1 = ds.length ∧
      ∀ us, us.sum = ns.sum → turns other 0 us 0 = turns step 0 ns 0 →
        ms.length - 1 ≤ us.length - 1 := by
  obtain ⟨xs,ds,eq,many,size,_,best⟩ :=
    (d.intervals ns.sum).minimum_points (· ∈ cuts ns) (cells _ _) in_cells
  let ms := partition ns.sum (· ∈ xs)
  have total : ms.sum = ns.sum := partition_sum _ _
  have same := (d.realize ns.sum (· ∈ xs)).trans eq
  have sub : cuts ms ⊆ xs := fun x mem => ((partition_cuts _ _ x).mp mem).2.2
  have cost : (cuts ms).length = xs.length :=
    Nat.le_antisymm ((partition_distinct _ _).length_le_of_subset sub) (best _ same)
  rw [cuts_length] at cost
  refine ⟨ms,ds,total,(h.equivalence g src sense total).mpr same,many,cost.trans size,?_⟩
  intro us len ok
  rw [cost, ← cuts_length]
  exact best _ ((h.equivalence g src sense len).mp ok)

/-- Information needed about the schedule before the input is known.
The whole transformer and the vector of mark responses have identical
equivalence classes. An encoder may use either specification. -/
theorem sufficient_iff {A : Type} (h : Snapshot d F step) (src : d.Independent)
    (sense : Sensitive F base mark) (n : Nat) (view : {ns : List Nat // ns.sum = n} → A) :
    Sufficient view (fun s => turns step 0 s.val 0) ↔
      Sufficient view (fun s => blank d base mark step s.val (n := n)) := by
  constructor
  · intro ok x y e
    funext q
    have same : turns step 0 y.val 0 = turns step 0 x.val 0 := ok x y e
    simp only [blank, same]
  · intro ok x y e
    apply (h.impulse_test h src sense (y.property.trans x.property.symm)).mpr
    intro j hj k
    have lt : j < n := by rw [← y.property]; exact hj
    exact Iff.of_eq (congrFun (ok x y e) (⟨j,lt⟩,k))

end Snapshot
end AsIf.Optimizations.LineBatch
