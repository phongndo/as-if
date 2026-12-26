import AsIf.Optimizations.HeadInstance

/-!
Lower bounds for one box. The low input sets every row to its lower
endpoint. A high input raises the lower leader h, and optionally one
rival j, to their upper endpoints. The leader wins on *all* these inputs.
Their force comes from requiring correct answers on every other completion.

The witnesses are independent of the tree, including when the tree
can repeat a query or ask about an index outside the box.
-/

namespace AsIf.Head.Box.Index

variable {l u : Scores} {n h i j p q : Nat} {T : Tree}

/-- Rows with upper rank strictly between h's endpoint ranks. -/
def middle (l u : Scores) (n h : Nat) :=
  (rivals l u n h).filter fun i => decide (i ∉ above u n h)

theorem mem_middle : i ∈ middle l u n h ↔ i ∈ rivals l u n h ∧ i ∉ above u n h := by
  simp [middle]

def high (l u : Scores) (h j : Nat) : Scores :=
  fun i => if i = h ∨ i = j then u i else l i

/-- Fix the two cardinalities independently of the revealed input. -/
structure Ranks (l u : Scores) (n h p q : Nat) : Prop where
  box : Inside l u l n
  top : Top l n h
  upper : (above u n h).length = p
  total : (rivals l u n h).length = p+q

namespace Ranks

variable (r : Ranks l u n h p q)
include r

theorem middle_size : (middle l u n h).length = q := by
  have nd : (above u n h ++ middle l u n h).Nodup := by
    refine List.nodup_append.mpr
      ⟨rivals_nodup .., (rivals_nodup ..).filter _, ?_⟩
    intro a ha b hb eq
    exact (mem_middle.mp hb).2 (eq ▸ ha)
  have same (i : Nat) :
      i ∈ above u n h ++ middle l u n h ↔ i ∈ rivals l u n h := by
    rw [List.mem_append, mem_middle]
    constructor
    · rintro (hi | ⟨hi,_⟩)
      · exact above_subset r.box r.top.1 hi
      · exact hi
    · intro hi
      by_cases mem : i ∈ above u n h
      · exact .inl mem
      · exact .inr ⟨hi, mem⟩
  have le := nd.length_le_of_subset (fun i h => (same i).mp h)
  have ge := (rivals_nodup ..).length_le_of_subset (fun i h => (same i).mpr h)
  rw [List.length_append, r.upper, r.total] at le ge
  omega

theorem low_cert : IndexCertificate l u l n (rivals l u n h) h :=
  (alternatives r.box r.top).mpr (.inr ⟨fun i hi _ => r.top.2 i hi, fun _ e => e⟩)

theorem low_must (ok : T.IndexSound l u n) : rivals l u n h ⊆ (T.run l).2 := by
  have cert := Tree.index_certificate ok r.box r.top
  rcases (alternatives r.box r.top).mp cert with hit | ⟨_, miss⟩
  · exact (List.cons_subset.mp hit).2
  · exact miss

theorem low_cost (ok : T.IndexSound l u n) : p+q ≤ T.cost l := by
  rw [← r.total]
  exact (rivals_nodup ..).length_le_of_subset (r.low_must ok)

theorem low_extra (ok : T.IndexSound l u n) (read : h ∈ (T.run l).2) :
    p+q+1 ≤ T.cost l := by
  have nd : (h :: rivals l u n h).Nodup :=
    List.nodup_cons.mpr ⟨by simp [mem_rivals], rivals_nodup ..⟩
  rw [← r.total]
  exact nd.length_le_of_subset (List.cons_subset.mpr ⟨read, r.low_must ok⟩)

theorem inside (j : Nat) : Inside l u (high l u h j) n := by
  intro i hi
  have := r.box i hi
  unfold high
  split <;> omega

theorem leader (choice : j = h ∨ j ∈ middle l u n h) :
    Top (high l u h j) n h := by
  refine ⟨r.top.1, fun i hi => ?_⟩
  by_cases same : i = h
  · subst i; unfold Leads wins; omega
  have le := r.top.2 i hi
  have bound := r.box h r.top.1
  have safe : i = j → i ≠ h → ¬ wins (u i) i (u h) h := by
    rintro rfl ne win
    exact (mem_middle.mp (choice.resolve_left ne)).2 (mem_rivals.mpr ⟨hi, ne, win⟩)
  simp only [Leads, high, true_or, ↓reduceIte]
  split
  · rename_i raised
    exact safe (raised.resolve_left same) same
  · unfold Leads wins at *
    omega

theorem high_cert (choice : j = h ∨ j ∈ middle l u n h) :
    IndexCertificate l u (high l u h j) n (h :: above u n h) h := by
  apply (alternatives (r.inside j) (r.leader choice)).mpr
  left
  intro i mem
  simpa [List.mem_cons, mem_rivals, above, high] using mem

theorem high_cost (pos : 0 < q) (ok : T.IndexSound l u n)
    (choice : j = h ∨ j ∈ middle l u n h) : p+1 ≤ T.cost (high l u h j) := by
  have cert := Tree.index_certificate ok (r.inside j) (r.leader choice)
  rcases (alternatives (r.inside j) (r.leader choice)).mp cert with hit | ⟨_, miss⟩
  · have sub : h :: above u n h ⊆ (T.run (high l u h j)).2 := by
      intro i mem
      apply hit
      simpa [List.mem_cons, mem_rivals, above, high] using mem
    have nd : (h :: above u n h).Nodup :=
      List.nodup_cons.mpr ⟨by simp [above, mem_rivals], rivals_nodup ..⟩
    rw [← r.upper]
    exact nd.length_le_of_subset sub
  · have bound := (rivals_nodup ..).length_le_of_subset miss
    rw [r.total] at bound
    unfold Tree.cost
    omega

/-- Raising a middle row forces a read of h and each upper rival.
Any middle rows read on the way to that decision are additional. -/
theorem high_extra (ok : T.IndexSound l u n) (mid : j ∈ middle l u n h)
    {rows : List Nat} (nd : rows.Nodup) (sub : rows ⊆ middle l u n h)
    (reads : rows ⊆ (T.run (high l u h j)).2) :
    p+1+rows.length ≤ T.cost (high l u h j) := by
  have win := r.leader (.inr mid)
  have cert := Tree.index_certificate ok (r.inside j) win
  have strong := mem_rivals.mp (mem_middle.mp mid).1
  have must : h :: above u n h ⊆ (T.run (high l u h j)).2 := by
    rcases (alternatives (r.inside j) win).mp cert with hit | ⟨weak, _⟩
    · intro i mem
      apply hit
      simpa [List.mem_cons, mem_rivals, above, high] using mem
    · have := weak j strong.1 strong.2.1
      simp [high, strong.2.2] at this
  have distinct : ((h :: above u n h) ++ rows).Nodup := by
    refine List.nodup_append.mpr
      ⟨List.nodup_cons.mpr ⟨by simp [above, mem_rivals], rivals_nodup ..⟩, nd, ?_⟩
    rintro a ha b hb rfl
    obtain ⟨rival, outside⟩ := mem_middle.mp (sub hb)
    exact (List.mem_cons.mp ha).elim (mem_rivals.mp rival).2.1 outside
  have bound := distinct.length_le_of_subset (List.append_subset.mpr ⟨must, reads⟩)
  rwa [List.length_append, List.length_cons, r.upper] at bound

end Ranks

/-- Follow the low trace until the last distinct query from a nonempty
list. Raising h and that row together changes no earlier reply. This
makes no assumption about the order, duplicates, or intervening probes. -/
theorem last_middle {rows : List Nat} (miss : h ∉ (T.run l).2)
    (read : rows ⊆ (T.run l).2) (live : 0 < rows.length) (u : Scores) :
    ∃ j ∈ rows, rows ⊆ (T.run (high l u h j)).2 := by
  induction T generalizing rows with
  | leaf =>
    obtain ⟨j, mem⟩ := List.exists_mem_of_length_pos live
    have := read mem
    simp [Tree.run] at this
  | probe i next ih =>
    simp only [Tree.run, List.mem_cons, not_or] at miss
    let rest := rows.filter fun j => decide (j ≠ i)
    have other (j : Nat) : j ∈ rest ↔ j ∈ rows ∧ j ≠ i := by simp [rest]
    by_cases pos : 0 < rest.length
    · have later : rest ⊆ ((next (l i)).run l).2 := by
        intro j mem
        have ha := (other j).mp mem
        exact (List.mem_cons.mp (read ha.1)).resolve_left ha.2
      obtain ⟨j, mem, cover⟩ := ih (l i) miss.2 later pos
      have step : high l u h j i = l i := by
        simp [high, Ne.symm miss.1, Ne.symm ((other j).mp mem).2]
      refine ⟨j, ((other j).mp mem).1, ?_⟩
      intro a ha
      simp only [Tree.run, step, List.mem_cons]
      by_cases e : a = i
      · exact .inl e
      · exact .inr (cover ((other a).mpr ⟨ha, e⟩))
    · obtain ⟨j, mem⟩ := List.exists_mem_of_length_pos live
      refine ⟨j, mem, ?_⟩
      intro k hk
      by_cases e : k = i
      · simp [Tree.run, e]
      · exact False.elim (pos (List.length_pos_of_mem ((other k).mpr ⟨hk, e⟩)))

namespace Ranks

variable (r : Ranks l u n h p q)
include r

theorem raised (ok : T.IndexSound l u n) (miss : h ∉ (T.run l).2)
    (mid : j ∈ middle l u n h) : p+2 ≤ T.cost (high l u h j) := by
  have sub : [j] ⊆ (T.run l).2 :=
    List.cons_subset.mpr ⟨r.low_must ok (mem_middle.mp mid).1, List.nil_subset _⟩
  obtain ⟨k, mem, later⟩ := last_middle miss sub (by simp) u
  have eq := List.mem_singleton.mp mem
  subst k
  exact r.high_extra ok mid (by simp : [j].Nodup)
    (List.cons_subset.mpr ⟨mid, List.nil_subset _⟩) later

/-- A high input that forces a full pass through the middle rows.
The lifted row can depend on the strategy in this lemma. -/
theorem full (pos : 0 < q) (ok : T.IndexSound l u n) (miss : h ∉ (T.run l).2) :
    ∃ j ∈ middle l u n h, p+1+q ≤ T.cost (high l u h j) := by
  have sub : middle l u n h ⊆ (T.run l).2 := fun _ mem =>
    r.low_must ok (mem_middle.mp mem).1
  obtain ⟨j, mem, later⟩ := last_middle miss sub (by rw [r.middle_size]; exact pos) u
  refine ⟨j, mem, ?_⟩
  have b := r.high_extra ok mem (rows := middle l u n h)
    ((rivals_nodup ..).filter _) (fun _ x => x) later
  rwa [r.middle_size] at b

/-- Two fixed high inputs expose the cost of avoiding h on the low
input. For one middle row use it twice. For two, one input forces both
rows. From three onward it suffices to raise just h twice. -/
theorem pair (pos : 0 < q) :
    ∃ i j, (i = h ∨ i ∈ middle l u n h) ∧ (j = h ∨ j ∈ middle l u n h) ∧
      ∀ T : Tree, T.IndexSound l u n → h ∉ (T.run l).2 →
        2*(p+1) + delta q ≤ T.cost (high l u h i) + T.cost (high l u h j) := by
  have len := r.middle_size
  rcases show q = 1 ∨ q = 2 ∨ 3 ≤ q by omega with rfl | rfl | wide
  · obtain ⟨j, mem⟩ := List.exists_mem_of_length_pos (show 0 < (middle l u n h).length by omega)
    refine ⟨j, j, .inr mem, .inr mem, ?_⟩
    intro T ok miss
    have := r.raised ok miss mem
    change 2*(p+1) + 2 ≤ _
    omega
  · obtain ⟨i, j, eq⟩ : ∃ i j, middle l u n h = [i,j] := by
      exact ⟨_, _, List.eq_getElem_of_length_eq_two _ len⟩
    have left : i ∈ middle l u n h := by simp [eq]
    have right : j ∈ middle l u n h := by simp [eq]
    refine ⟨i, j, .inr left, .inr right, ?_⟩
    intro T ok miss
    have a := r.raised ok miss left
    have b := r.raised ok miss right
    obtain ⟨k, mem, bound⟩ := r.full pos ok miss
    change 2*(p+1) + 3 ≤ _
    simp [eq] at mem
    rcases mem with rfl | rfl <;> omega
  · refine ⟨h, h, .inl rfl, .inl rfl, ?_⟩
    intro T ok miss
    have same : T.cost (high l u h h) = T.cost l := by
      unfold Tree.cost
      rw [T.same (s := l) (t := high l u h h) (by
        intro i mem
        have ne : i ≠ h := fun e => miss (e ▸ mem)
        simp [high, ne])]
    have := r.low_cost ok
    rw [same]
    unfold delta excess
    split <;> omega

end Ranks
end AsIf.Head.Box.Index
