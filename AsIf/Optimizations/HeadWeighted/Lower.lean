import AsIf.Optimizations.HeadWeighted.Bounds

/-!
A price-sensitive adversary independent of the candidate algorithm. The
winner is h on all witnesses. Correctness on the entire box nevertheless
forces the queries below. In particular, any repetitions cost the tree
at least as much as the first visit to each distinct row.
-/

namespace AsIf.Head.Box.Index.Weighted

variable {l u : Scores} {n h p q j : Nat} {t : Tree} {rows : List Nat}

variable (r : Ranks l u n h p q) (c : Prices)
include r

theorem floor_cost (ok : t.IndexSound l u n) :
    let base := bill c (above u n h) + bill c (middle l u n h)
    base ≤ price c l t ∧ (h ∈ (t.run l).2 → c h + base ≤ price c l t) := by
  dsimp only
  rw [← bill.append, bill.perm c (partition r.box r.top.1)]
  refine ⟨bill.mono c (rivals_nodup ..) (r.low_must ok), fun hit => ?_⟩
  have nd : (h :: rivals l u n h).Nodup :=
    List.nodup_cons.mpr ⟨by simp [mem_rivals], rivals_nodup ..⟩
  exact bill.mono c nd (List.cons_subset.mpr ⟨hit, r.low_must ok⟩)

/-- A raised rival can beat h's floor. Hence h itself and all the
upper rivals are mandatory, in addition to any middle probes on the path. -/
theorem raised_cost (ok : t.IndexSound l u n) (mid : j ∈ middle l u n h)
    (sub : rows ⊆ middle l u n h) (nd : rows.Nodup)
    (reads : rows ⊆ (t.run (high l u h j)).2) :
    bill c (above u n h) + c h + bill c rows ≤ price c (high l u h j) t := by
  have win := r.leader (.inr mid)
  have cert := Tree.index_certificate ok (r.inside j) win
  have strong := mem_rivals.mp (mem_middle.mp mid).1
  have must : h :: above u n h ⊆ (t.run (high l u h j)).2 := by
    rcases (alternatives (r.inside j) win).mp cert with hit | ⟨weak, _⟩
    · intro i mem
      apply hit
      simpa [List.mem_cons, mem_rivals, above, high] using mem
    · have := weak j strong.1 strong.2.1
      simp [high, strong.2.2] at this
  have distinct : ((h :: above u n h) ++ rows).Nodup := by
    refine List.nodup_append.mpr
      ⟨List.nodup_cons.mpr ⟨by simp [above, mem_rivals], rivals_nodup ..⟩, nd, ?_⟩
    rintro _ ha _ hb rfl
    obtain ⟨rival, outside⟩ := mem_middle.mp (sub hb)
    exact (List.mem_cons.mp ha).elim (mem_rivals.mp rival).2.1 outside
  have bound := bill.mono c distinct (List.append_subset.mpr ⟨must, reads⟩)
  rwa [bill.append, bill, Nat.add_comm (c h)] at bound

theorem leader_cost (ok : t.IndexSound l u n)
    (small : c h ≤ bill c (middle l u n h)) :
    bill c (above u n h) + c h ≤ price c (high l u h h) t := by
  have seen := Tree.index_certificate ok (r.inside h) (r.leader (.inl rfl))
  rcases (alternatives (r.inside h) (r.leader (.inl rfl))).mp seen with hit | ⟨_, sub⟩
  · have must : h :: above u n h ⊆ (t.run (high l u h h)).2 := by
      intro i mem
      apply hit
      simpa [List.mem_cons, mem_rivals, above, high] using mem
    have nd : (h :: above u n h).Nodup :=
      List.nodup_cons.mpr ⟨by simp [above, mem_rivals], rivals_nodup ..⟩
    rw [Nat.add_comm]
    exact bill.mono c nd must
  · have le := bill.mono c (rivals_nodup ..) sub
    rw [← bill.perm c (partition r.box r.top.1), bill.append] at le
    exact Nat.le_trans (Nat.add_le_add_left small _) le

end AsIf.Head.Box.Index.Weighted
