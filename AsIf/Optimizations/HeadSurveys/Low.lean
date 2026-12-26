import AsIf.Optimizations.HeadSurveys.Cost

/-!
On the weak input every rival has to be read. On the upper endpoints
h alone suffices and is compulsory. Adding the two cost inequalities
leaves no slack for repeats, irrelevant queries or a change in the
mass skipping h on the weak input.
-/

namespace AsIf.Head.Box.Index.Resume.Surveys

variable {l u v s : Scores} {n h : Nat} {m : Mask} {t : Tree} {ps qs : Mixture}

theorem Full.miss (full : Full n h l u t) (weak : Weak l u v n h) : h ∉ (t.run v).2 := by
  rw [(full.weak weak).mem_iff]
  simp [mem_rivals]

private theorem Weak.pay (low : Weak l u v n h) (ok : t.IndexSound l u n) :
    (rivals l u n h).length + 1 ≤ t.cost v + skip v h t := by
  have sub := low.must ok
  unfold skip
  split
  · have nd : (h :: rivals l u n h).Nodup :=
      List.nodup_cons.mpr ⟨by simp [mem_rivals], rivals_nodup ..⟩
    exact nd.length_le_of_subset (List.cons_subset.mpr ⟨‹_›, sub⟩)
  · exact Nat.add_le_add_right ((rivals_nodup ..).length_le_of_subset sub) 1

private theorem Weak.cap (low : Weak l u v n h) (hh : Top l n h)
    (policy : Leader n h l u t ∨ Full n h l u t) :
    t.cost v + skip v h t ≤ (rivals l u n h).length + 1 := by
  rcases policy with first | full
  · have cert : IndexCertificate l u v n (h :: rivals l u n h) h := by
      apply (alternatives low.box low.top).mpr
      right
      exact ⟨fun _ hi _ => low.behind hi, fun _ mem => List.mem_cons_of_mem _ mem⟩
    rw [skip, ite_eq_left (first.read v)]
    exact first.cost hh low.box low.top cert (List.mem_cons_self ..)
  · rw [skip, ite_eq_right (full.miss low), Tree.cost, (full.weak low).length_eq]
    exact Nat.le_refl _

private theorem Middle.top_cost (b : Middle l u n h) : (search n l u n).cost u ≤ 1 := by
  have hu : Inside l u u n := fun i hi => ⟨(b.box i hi).2, Int.le_refl _⟩
  have hn := Nat.zero_lt_of_lt b.floor.1
  apply (optimal hu hn (search_sound l u hn)).1.length_le_of_subset (l₂ := [h])
  intro i mem
  have need := (trace_iff hu b.peak i).mp mem
  have ahead := b.peak.2 i need.1
  apply List.mem_singleton.mpr
  unfold Leads at ahead
  unfold Need wins at *
  omega

private theorem Middle.trial (b : Middle l u n h) (low : Weak l u v n h) :
    Trial l u v u n h (fun _ => true) :=
  ⟨low, fun i hi => ⟨(b.box i hi).2, Int.le_refl _⟩,
    fun i mem => ⟨fun _ => (mem_rivals.mp mem).2.2, fun _ => rfl⟩, by simp⟩

private theorem Middle.pay (b : Middle l u n h) (low : Weak l u v n h)
    (ok : t.IndexSound l u n) : 1 + skip v h t ≤ t.cost u := by
  obtain ⟨i, mem⟩ := b.live
  have read := (b.trial low).winner b ⟨i, mem, rfl⟩ b.peak ok
  unfold skip
  split
  · exact List.length_pos_of_mem read
  · rename_i miss
    cases t with
    | leaf => simp [Tree.run] at read
    | probe j next =>
      have ne : h ≠ j := fun eq => miss (List.mem_cons.mpr (.inl eq))
      rw [Tree.cost_probe]
      exact Nat.succ_le_succ (List.length_pos_of_mem ((List.mem_cons.mp read).resolve_left ne))

private theorem Middle.cap (b : Middle l u n h) (low : Weak l u v n h)
    (policy : Leader n h l u t ∨ Full n h l u t) : t.cost u ≤ 1 + skip v h t := by
  apply Nat.le_trans ((b.trial low).upper b b.peak policy)
  apply Nat.add_le_add b.top_cost
  apply Nat.le_trans (List.length_filter_le _ _)
  unfold path skip
  split
  · exact Nat.le_refl _
  · cases (t.run v).2 <;> simp [takeHit]

structure Layout (v : Scores) (h : Nat) (xs : List Nat) (ps qs : Mixture) : Prop where
  left : Tidy v h xs ps
  right : Tidy v h xs qs
  same : total (skip v h) ps = total (skip v h) qs

theorem Contest.layout (c : Contest l u n h ps qs) (low : Weak l u v n h) :
    Layout v h (rivals l u n h) ps qs := by
  have lo := total.lower (ps := qs) (f := fun _ => (rivals l u n h).length + 1)
    (g := fun t => t.cost v + skip v h t) (fun x d mem pos => low.pay (c.sound x d mem pos))
  have a := lo.1
  have b := (total.lower (ps := ps) (g := fun _ => (rivals l u n h).length + 1)
    (f := fun t => t.cost v + skip v h t)
    (fun x d mem pos => low.cap c.state.floor (c.candidate x d mem pos))).1
  have d := (total.lower (ps := qs) (f := fun t => 1 + skip v h t)
    (g := fun t => t.cost u) (fun x d mem pos => c.state.pay low (c.sound x d mem pos))).1
  have e := (total.lower (ps := ps) (g := fun t => 1 + skip v h t)
    (f := fun t => t.cost u) (fun x d mem pos => c.state.cap low (c.candidate x d mem pos))).1
  simp only [total.plus, total.constant, total.cost, c.massEq] at a b d e
  have first := c.bound v low.box
  have second := c.bound u (c.state.trial low).box
  have tight := lo.2 (by
    rw [total.plus, total.cost, total.constant, Nat.mul_add, Nat.mul_one]
    omega)
  refine ⟨?_, ?_, by omega⟩
  · intro x t mem pos miss
    rcases c.candidate x t mem pos with lead | full
    · exact False.elim (miss (lead.read v))
    · exact full.weak low
  · intro x t mem pos miss
    have cap := tight x t mem pos
    simp only [skip, ite_eq_right miss] at cap
    exact (Rigid.packed (rivals_nodup ..) (low.must (c.sound x t mem pos))
      (Nat.le_of_succ_le_succ cap)).symm

private theorem empty_cost {xs : List Nat} (tidy : Tidy v h xs ps) (empty : ¬ Active xs m) :
    lengths v h ps m = total (skip v h) ps * xs.length := by
  unfold lengths
  rw [← total.times]
  apply total.congr
  intro x t mem pos
  unfold path skip
  split
  · simp
  · have perm := tidy x t mem pos ‹_›
    rw [takeHit.none, perm.length_eq, Nat.one_mul]
    intro i hit
    cases key : m i
    · rfl
    · exact False.elim (empty ⟨i, perm.mem_iff.mp hit, key⟩)

def high (v u : Scores) (h : Nat) (m : Mask) : Scores :=
  fun i => if i = h ∨ m i = true then u i else v i

private theorem Middle.peakTrial (b : Middle l u n h) (low : Weak l u v n h) (m : Mask) :
    Trial l u v (high v u h m) n h m ∧ Top (high v u h m) n h := by
  have inside : Inside l u (high v u h m) n := by
    intro i hi
    have := low.box i hi
    unfold Surveys.high
    split <;> omega
  have top : Dominates u n h (u h) := fun i hi _ => b.peak.2 i hi
  refine ⟨⟨low, inside, ?_, ?_⟩, top.top b.floor.1 (by simp [Surveys.high])
    (fun i hi => (inside i hi).2)⟩
  · intro i mem
    obtain ⟨hi, ne, win⟩ := mem_rivals.mp mem
    cases key : m i <;> simp [Surveys.high, key, ne, win, low.behind hi]
  · intro i mem key
    simp [Surveys.high, key, (mem_rivals.mp mem).2.1]

private theorem high_length (b : Middle l u n h) (layout : Tidy v h (rivals l u n h) ps)
    (m : Mask) : charge v h ps (below u h (high v u h m h)) m = lengths v h ps m := by
  apply total.congr
  intro x t mem pos
  apply List.length_filter_eq_length_iff.mpr
  intro i hit
  have live := ((layout x t mem pos).trace (rivals_nodup ..) m).2 hit
  obtain ⟨hi, ne, _⟩ := mem_rivals.mp live
  have le := b.peak.2 i hi
  simp only [below, high, true_or, ite_true, decide_eq_true_eq]
  unfold Leads wins at *
  omega

theorem Contest.lengths (c : Contest l u n h ps qs) (low : Weak l u v n h)
    (ok : Within (rivals l u n h) m) : Surveys.lengths v h qs m = Surveys.lengths v h ps m := by
  have layout := c.layout low
  apply same_lengths layout.left layout.right (rivals_nodup ..) layout.same _ ok
  intro r _
  by_cases live : Active (rivals l u n h) r
  · obtain ⟨trial, top⟩ := c.state.peakTrial low r
    have le := c.fewer trial live top layout.right
    rwa [high_length c.state layout.right, high_length c.state layout.left] at le
  · rw [empty_cost layout.left live, empty_cost layout.right live, layout.same]
    exact Nat.le_refl _

private theorem unchanged {v s : Scores} (same : ∀ i, i ≠ h → s i = v i)
    (miss : h ∉ (t.run v).2) : t.run s = t.run v :=
  (t.same (s := v) (t := s) (fun i mem => (same i (by rintro rfl; exact miss mem)).symm)).symm

/-- On a weak input the leader may differ from its floor. Trees that
skipped h have exactly the same trace. The others spend at least the
score cost, which the leader-first component attains. -/
theorem Contest.weak_cost (c : Contest l u n h ps qs) (low : Weak l u v n h)
    (hs : Inside l u s n) (same : ∀ i, i ≠ h → s i = v i) : work s qs = work s ps := by
  have layout := c.layout low
  let q := (rivals l u n h).length
  let a := (search n l u n).cost s
  have hw : Top s n h := by
    refine ⟨low.top.1, fun j hj => ?_⟩
    by_cases eq : j = h
    · subst j; unfold Leads wins; omega
    have key := low.behind hj
    have floor := hs h low.top.1
    rw [Leads, same j eq]
    unfold wins at *
    omega
  have charge (t : Tree) (ok : t.IndexSound l u n) (read : h ∈ (t.run s).2) : a ≤ t.cost s := by
    have cert := Tree.index_certificate ok hs hw
    have need := (index_bound hs hw cert).1
    have hn := Nat.zero_lt_of_lt hw.1
    exact (optimal hs hn (search_sound _ _ hn)).1.length_le_of_subset
      (List.Subset.trans need (List.cons_subset.mpr ⟨read, List.Subset.refl _⟩))
  let cost := fun t => t.cost s + skip v h t * a
  let base := fun t => a + skip v h t * q
  have left : OnSupport ps (fun t => cost t ≤ base t) := by
    intro x t mem pos
    rcases c.candidate x t mem pos with first | full
    · simpa [cost, base, skip, first.read v, a] using first.score c.state hs
    · have miss := full.miss low
      simp only [cost, base, skip, ite_eq_right miss, Nat.one_mul, Tree.cost,
        unchanged same miss, (full.weak low).length_eq, q]
      omega
  have right : OnSupport qs (fun t => base t ≤ cost t) := by
    intro x t mem pos
    by_cases hit : h ∈ (t.run v).2
    · have read : h ∈ (t.run s).2 := by
        apply Classical.byContradiction
        intro miss
        rw [unchanged (fun i ne => (same i ne).symm) miss] at hit
        exact miss hit
      simpa [base, cost, skip, hit] using charge t (c.sound x t mem pos) read
    · have perm := layout.right x t mem pos hit
      simp only [base, cost, skip, ite_eq_right hit, Nat.one_mul, Tree.cost,
        unchanged same hit, perm.length_eq, q]
      omega
  have lft := (total.lower left).1
  have rgt := (total.lower right).1
  simp only [cost, base, total.plus, total.cost, total.constant, total.times,
    layout.same, c.massEq] at lft rgt
  exact Nat.le_antisymm (c.bound s hs) (by omega)

end AsIf.Head.Box.Index.Resume.Surveys
