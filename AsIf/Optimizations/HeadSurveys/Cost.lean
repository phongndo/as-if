import AsIf.Optimizations.HeadSurveys.Full

/-!
For a strong input every tree must reveal the score certificate.
It must also follow any weak trial through the first changed rival
when the weak trace skips h. A resumed survey pays exactly for this
union. The part of the prefix below the winning rank is the extra cost.
-/

namespace AsIf.Head.Box.Index.Resume.Surveys

variable {l u v s : Scores} {n h w i : Nat} {m : Mask} {t : Tree} {ps : Mixture}

/-- Rivals that score search alone can omit when w wins with score a. -/
def below (u : Scores) (w : Nat) (a : Int) : Mask := fun i => decide (wins a w (u i) i)

theorem Middle.uncertain (b : Middle l u n h) (mem : i ∈ rivals l u n h) : l i < u i := by
  obtain ⟨hi, _, can⟩ := mem_rivals.mp mem
  have no := b.floor.2 i hi
  unfold Leads wins at *
  omega

theorem Middle.has_leader (b : Middle l u n h) (hs : Inside l u s n) :
    h ∈ ((search n l u n).run s).2 := by
  have hn := Nat.zero_lt_of_lt b.floor.1
  have top := best_top s hn
  apply (trace_iff hs top h).mpr
  have key := b.box h b.floor.1
  have gap := b.variable
  exact ⟨b.floor.1, by omega,
    (prune_iff _ _ _ _).mp (b.peak.2 _ top.1) _ (hs _ top.1).2⟩

theorem Middle.need (b : Middle l u n h) (hs : Inside l u s n) (hw : Top s n w)
    (mem : i ∈ rivals l u n h) :
    i ∈ ((search n l u n).run s).2 ↔ below u w (s w) i = false := by
  rw [trace_iff hs hw]
  simp [Need, (mem_rivals.mp mem).1, b.uncertain mem, below]

theorem Leader.read (first : Leader n h l u t) (s : Scores) : h ∈ (t.run s).2 := by
  obtain ⟨_, rfl, _⟩ := first
  exact List.mem_cons_self ..

theorem raised_top (hh : Top l n h) {a : Int} (le : l h ≤ a) :
    Top (put l h a) n h := by
  refine ⟨hh.1, fun j hj => ?_⟩
  have old := hh.2 j hj
  simp only [Leads, put, ite_true]
  split <;> unfold Leads wins at * <;> omega

theorem Leader.cost (first : Leader n h l u t) (hh : Top l n h) (hs : Inside l u s n)
    (hw : Top s n w) {seen : List Nat} (cert : IndexCertificate l u s n seen w) (hit : h ∈ seen) :
    t.cost s ≤ seen.length := by
  obtain ⟨next, rfl, eq⟩ := first
  have keep := (List.perm_cons_erase hit).length_eq
  rw [List.length_cons] at keep
  rw [Tree.cost_probe, eq _ (hs h hh.1), keep]
  exact Nat.add_le_add_right (fixed_leader (after_probe hs h) hw
    (raised_top hh (hs h hh.1).1) (by simp [put]) (residual hs hw hh.1 cert)) 1

theorem Leader.score (first : Leader n h l u t) (b : Middle l u n h) (hs : Inside l u s n) :
    t.cost s ≤ (search n l u n).cost s := by
  have hn := Nat.zero_lt_of_lt b.floor.1
  have ok : (search n l u n).IndexSound l u n := fun r hr => (search_sound l u hn r hr).1
  exact first.cost b.floor hs (best_top s hn) (Tree.index_certificate ok hs (best_top s hn))
    (b.has_leader hs)

def Active (xs : List Nat) (m : Mask) := ∃ i ∈ xs, m i = true

theorem Trial.winner (r : Trial l u v s n h m) (b : Middle l u n h)
    (live : Active (rivals l u n h) m) (hw : Top s n w) (ok : t.IndexSound l u n) :
    w ∈ (t.run s).2 := by
  obtain ⟨i, mem, hit⟩ := live
  apply Classical.byContradiction
  intro miss
  have all := (omitted r.box hw b.floor (Tree.index_certificate ok r.box hw) miss).2.2
  exact all i mem ((r.marks i mem).mp hit)

private theorem follow (agree : ∀ j ∈ (t.run v).2, m j = false → s j = v j) :
    takeHit m (t.run v).2 ⊆ (t.run s).2 := by
  induction t with
  | leaf => exact List.nil_subset _
  | probe j next ih =>
    simp only [Tree.run, takeHit]
    apply List.cons_subset.mpr
    refine ⟨List.mem_cons_self .., ?_⟩
    cases key : m j with
    | true => exact List.nil_subset _
    | false =>
      rw [agree j (List.mem_cons_self ..) key]
      exact fun _ hit => List.mem_cons_of_mem _
        (ih (v j) (fun k hk => agree k (List.mem_cons_of_mem _ hk)) hit)

theorem Trial.lower (r : Trial l u v s n h m) (b : Middle l u n h)
    (live : Active (rivals l u n h) m) (hw : Top s n w) (ok : t.IndexSound l u n)
    (clean : Clean v h (rivals l u n h) t) :
    (search n l u n).cost s + ((path v h m t).filter (below u w (s w))).length ≤ t.cost s := by
  have hn := Nat.zero_lt_of_lt hw.1
  let rows := ((search n l u n).run s).2
  let extra := (path v h m t).filter (below u w (s w))
  have must : rows ⊆ (t.run s).2 := by
    have cert := Tree.index_certificate ok r.box hw
    exact List.Subset.trans (index_bound r.box hw cert).1
      (List.cons_subset.mpr ⟨r.winner b live hw ok, List.Subset.refl _⟩)
  have before : path v h m t ⊆ (t.run s).2 := by
    unfold path
    split
    · exact List.nil_subset _
    · have perm := clean ‹_›
      exact follow (fun i hi => r.held i (perm.mem_iff.mp hi))
  obtain ⟨nd, sub⟩ := clean.trace (rivals_nodup ..) m
  have distinct : (rows ++ extra).Nodup := by
    refine List.nodup_append.mpr
      ⟨(optimal r.box hn (search_sound l u hn)).1, nd.filter _, ?_⟩
    rintro i hi j hj rfl
    obtain ⟨inside, out⟩ := List.mem_filter.mp hj
    have yes := (b.need r.box hw (sub inside)).mp hi
    simp [out] at yes
  have cap := distinct.length_le_of_subset
    (List.append_subset.mpr ⟨must, fun _ hit => before (List.mem_filter.mp hit).1⟩)
  rwa [List.length_append] at cap

theorem Trial.upper (r : Trial l u v s n h m) (b : Middle l u n h) (hw : Top s n w)
    (policy : Leader n h l u t ∨ Full n h l u t) :
    t.cost s ≤ (search n l u n).cost s + ((path v h m t).filter (below u w (s w))).length := by
  rcases policy with first | full
  · exact Nat.le_trans (first.score b r.box) (Nat.le_add_right _ _)
  obtain ⟨nd, sub⟩ := full.trace r
  have perm := full.weak r.weak
  have miss : h ∉ (t.run v).2 := by rw [perm.mem_iff]; simp [mem_rivals]
  rw [path, ite_eq_right miss]
  rw [Tree.cost, Tree.cost, ← List.length_append]
  apply nd.length_le_of_subset
  intro j hit
  rcases List.mem_append.mp (sub hit) with early | needed
  · have mem := perm.mem_iff.mp ((takeHit.initial m _).subset early)
    cases on : below u w (s w) j with
    | true => exact List.mem_append.mpr (.inr (List.mem_filter.mpr ⟨early, on⟩))
    | false => exact List.mem_append.mpr (.inl ((b.need r.box hw mem).mpr on))
  · exact List.mem_append.mpr (.inl needed)

/-- A candidate is compared against one distribution on the whole box.
The two distributions have already been scaled to the same mass. -/
structure Contest (l u : Scores) (n h : Nat) (ps qs : Mixture) : Prop where
  state : Middle l u n h
  candidate : OnSupport ps (fun t => Leader n h l u t ∨ Full n h l u t)
  sound : OnSupport qs (fun t => t.IndexSound l u n)
  massEq : mass ps = mass qs
  bound : ∀ s, Inside l u s n → work s qs ≤ work s ps

variable {qs : Mixture}

theorem Contest.costs (c : Contest l u n h ps qs) (r : Trial l u v s n h m)
    (live : Active (rivals l u n h) m) (hw : Top s n w)
    (clean : Tidy v h (rivals l u n h) qs) :
    work s ps ≤ mass ps * (search n l u n).cost s + charge v h ps (below u w (s w)) m ∧
    mass qs * (search n l u n).cost s + charge v h qs (below u w (s w)) m ≤ work s qs := by
  constructor
  · have le := (total.lower (ps := ps) (f := fun t => t.cost s)
      (g := fun t => (search n l u n).cost s +
        ((path v h m t).filter (below u w (s w))).length)
      (fun x t inc pos => r.upper c.state hw (c.candidate x t inc pos))).1
    rwa [total.cost, total.plus, total.constant] at le
  · have le := (total.lower (ps := qs) (g := fun t => t.cost s)
      (f := fun t => (search n l u n).cost s +
        ((path v h m t).filter (below u w (s w))).length)
      (fun x t inc pos => r.lower c.state live hw (c.sound x t inc pos) (clean x t inc pos))).1
    rwa [total.cost, total.plus, total.constant] at le

theorem Contest.fewer (c : Contest l u n h ps qs) (r : Trial l u v s n h m)
    (live : Active (rivals l u n h) m) (hw : Top s n w)
    (clean : Tidy v h (rivals l u n h) qs) :
    charge v h qs (below u w (s w)) m ≤ charge v h ps (below u w (s w)) m := by
  obtain ⟨hi, lo⟩ := c.costs r live hw clean
  have cap := c.bound s r.box
  rw [c.massEq] at hi
  omega

end AsIf.Head.Box.Index.Resume.Surveys
