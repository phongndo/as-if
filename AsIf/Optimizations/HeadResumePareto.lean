import AsIf.Optimizations.HeadResumeRigidity

/-!
An improving mixture cannot change the first question of a resumed
adaptive survey. With an upper rival, the upper-endpoint input forces
that question. With only middle rivals, the low input forces all their
probes and no others. Raising the leader and the first rival then
forces the first query to be that rival. The argument repeats after
every possible weak answer. A strong answer fixes a new leader.
-/

namespace AsIf.Head.Box.Index.Resume

variable {l u : Scores} {n h i p : Nat} {rows : List Nat} {ps : Mixture} {d : Tree}

theorem upper_forces (hv : Inside l u l n) (hh : Top l n h) (hk : Top u n i)
    (ne : i ≠ h) (ok : OnSupport ps (fun t => t.IndexSound l u n))
    (fast : work u ps ≤ mass ps * 1) : OnSupport ps (Rigid.Starts i) := by
  have hu : Inside l u u n := fun j hj => ⟨(hv j hj).2, Int.le_refl _⟩
  have must (x t) (mem : (x,t) ∈ ps) (pos : 0 < x) : i ∈ (t.run u).2 :=
    compulsory hu hk hh hk ne (Tree.index_certificate (ok x t mem pos) hu hk)
  have upper := Rigid.tight (ps := ps) (s := u) (k := 1)
    (fun x t mem pos => List.length_pos_of_mem (must x t mem pos)) fast
  intro x t mem pos
  have only := Rigid.packed (by simp : [i].Nodup)
    (List.cons_subset.mpr ⟨must x t mem pos, List.nil_subset _⟩) (upper x t mem pos)
  cases t with
  | leaf => simp [Tree.run] at only
  | probe j next =>
    have eq := List.mem_singleton.mp (only.mem_iff.mpr (List.mem_cons_self ..))
    exact ⟨next, by rw [eq]⟩

/-- With no upper rival the two witnesses suffice even against trees
that can repeat a probe or ask about rows outside the box. -/
private theorem middle_forces (hv : Inside l u l n) (hh : Top l n h) (hu : Top u n h)
    (mem : i ∈ rivals l u n h) (low : d.cost l ≤ (rivals l u n h).length)
    (fast : d.cost (high l u h i) ≤ 2) (ok : OnSupport ps (fun t => t.IndexSound l u n))
    (bound : NoCostlier l u n ps d) : OnSupport ps (Rigid.Starts i) := by
  have away (j : Nat) : j ∉ above u n h := by
    intro e
    obtain ⟨hj, _, ahead⟩ := mem_rivals.mp e
    exact hu.2 j hj ahead
  have zero : (above u n h).length = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro pos
    obtain ⟨j, inc⟩ := List.exists_mem_of_length_pos pos
    exact away j inc
  have r : Ranks l u n h 0 (rivals l u n h).length := ⟨hv, hh, zero, by simp⟩
  have mid := mem_middle.mpr ⟨mem, away i⟩
  have lowBound := Rigid.tight (ps := ps) (s := l) (k := (rivals l u n h).length)
    (fun x t inc pos => by simpa using r.low_cost (ok x t inc pos))
    (Nat.le_trans (bound l hv) (Nat.mul_le_mul_left _ low))
  have exactLow (x t) (inc : (x,t) ∈ ps) (pos : 0 < x) :
      (rivals l u n h).Perm (t.run l).2 :=
    Rigid.packed (rivals_nodup ..) (r.low_must (ok x t inc pos)) (lowBound x t inc pos)
  have miss (x t) (inc : (x,t) ∈ ps) (pos : 0 < x) : h ∉ (t.run l).2 := by
    rw [← (exactLow x t inc pos).mem_iff]
    simp [mem_rivals]
  have highBound := Rigid.tight (ps := ps) (s := high l u h i) (k := 2)
    (fun x t inc pos => r.raised (ok x t inc pos) (miss x t inc pos) mid)
    (Nat.le_trans (bound _ (r.inside i)) (Nat.mul_le_mul_left _ fast))
  intro x t inc pos
  have ask : [i] ⊆ (t.run l).2 :=
    List.cons_subset.mpr ⟨(exactLow x t inc pos).mem_iff.mp mem, List.nil_subset _⟩
  obtain ⟨k, which, read⟩ := last_middle (miss x t inc pos) ask (by simp) u
  have eq := List.mem_singleton.mp which
  subst k
  cases t with
  | leaf => simp [Tree.run] at ask
  | probe j next =>
    by_cases eq : j = i
    · exact ⟨next, by rw [eq]⟩
    have first := (exactLow x _ inc pos).mem_iff.mpr (List.mem_cons_self ..)
    have sub : [j,i] ⊆ middle l u n h := List.cons_subset.mpr
      ⟨mem_middle.mpr ⟨first, away j⟩, List.cons_subset.mpr ⟨mid, List.nil_subset _⟩⟩
    have extra := r.high_extra (ok x _ inc pos) mid (by simp [eq] : [j,i].Nodup)
      sub (List.cons_subset.mpr ⟨List.mem_cons_self .., read⟩)
    have cheap := highBound x _ inc pos
    simp only [List.length_cons, List.length_nil] at extra
    omega

private theorem remaining (perm : (i :: rows).Perm (rivals l u n h)) {a : Int}
    (weak : ¬ wins a i (l h) h) :
    rows.Perm (rivals (put l i a) (put u i a) n h) := by
  have mem := perm.mem_iff.mp (List.mem_cons_self ..)
  have ne := (mem_rivals.mp mem).2.1
  have nd := List.nodup_cons.mp (perm.nodup_iff.mpr (rivals_nodup ..))
  apply (List.perm_ext_iff_of_nodup nd.2 (rivals_nodup ..)).mpr
  intro j
  by_cases e : i = j
  · subst j
    simp [nd.1, mem_rivals, put, ne, weak]
  · have same := perm.mem_iff (a := j)
    simpa [mem_rivals, put, e, Ne.symm e, ne] using same

/-- Every order of the middle rivals is undominated. The upper-leader
hypothesis is essential for a scan without the compulsory prefix. -/
theorem survey_rigid (hv : Inside l u l n) (hh : Top l n h) (hu : Top u n h)
    (perm : rows.Perm (rivals l u n h)) : Rigid l u n (survey n h l u rows) := by
  induction rows generalizing l u with
  | nil =>
    unfold survey
    split
    · exact Rigid.fixed hh ‹_›
    · exact Rigid.leaf h 0
  | cons i rest ih =>
    have mem := perm.mem_iff.mp (List.mem_cons_self ..)
    obtain ⟨hi, ne, ahead⟩ := mem_rivals.mp mem
    have openTop : l h ≠ u h := fun e => hu.2 i hi (e ▸ ahead)
    have low : (Survey.scan l u n h (i :: rest)).cost l = (rivals l u n h).length := by
      rw [Survey.all_weak, perm.length_eq]
      exact fun j hj => hh.2 j (mem_rivals.mp (perm.mem_iff.mp hj)).1
    have highTop : Dominates u n h (high l u h i h) := by
      simp only [high, true_or, ↓reduceIte]
      exact fun j hj _ => hu.2 j hj
    have fast : (Survey.scan l u n h (i :: rest)).cost (high l u h i) ≤ 2 :=
      Survey.through highTop (i := i) (l := l) (by simpa [high] using ahead) [] rest
    have inBox : Inside l u (high l u h i) n := by
      intro j hj
      have := hv j hj
      unfold high
      split <;> omega
    have start (qs : Mixture) := middle_forces (ps := qs)
      (d := survey n h l u (i :: rest)) hv hh hu mem
      (Nat.le_trans (survey_improves hv hh perm).cost (Nat.le_of_eq low))
      (Nat.le_trans (survey_improves inBox hh perm).cost fast)
    rw [survey, ite_eq_right openTop, scan] at start ⊢
    apply Rigid.probe hi start
    intro a ha
    dsimp only
    split
    · exact Rigid.fixed (new_leader hh hi ‹_›) (by simp [put])
    · rename_i weak
      have safe := (prune_iff _ _ _ _).mp (hu.2 i hi) (a i) (ha i hi).2
      have tail := ih (valid (after_probe ha i)) (same_leader hh ne weak)
        (same_leader hu ne safe) (remaining perm weak)
      simpa only [survey, put, ite_eq_right ne, ite_eq_right openTop] using tail

theorem first_cost (hk : Top u n i) (s : Scores) :
    (search n (put l i (u i)) (put u i (u i)) n).cost s = 0 := by
  have same : put u i (u i) = u := by
    funext j
    by_cases eq : i = j <;> simp [put, eq]
  have key := (best_top u (Nat.zero_lt_of_lt hk.1)).unique hk
  rw [same]
  cases n <;> simp [search, key, put]

theorem top_if_empty (hh : h < n) (size : (above u n h).length = 0) : Top u n h := by
  refine ⟨hh, fun j hj ahead => ?_⟩
  have ne : j ≠ h := by rintro rfl; unfold wins at ahead; omega
  have inc : j ∈ above u n h := mem_rivals.mpr ⟨hj, ne, ahead⟩
  have := List.length_pos_of_mem inc
  omega

/-- Every positive-weight component of any pointwise competitor must
use the very same probes, up to permutation on each realized input. -/
theorem adaptive_rigid (hv : Inside l u l n) (hh : Top l n h)
    (size : (above u n h).length = p) (back : Bool) :
    Rigid l u n (adaptive back n h l u p) := by
  induction p generalizing l u with
  | zero =>
    rw [adaptive_base hh]
    apply survey_rigid hv hh (top_if_empty hh.1 size)
    cases back <;> simp [order, List.reverse_perm]
  | succ p ih =>
    by_cases known : l h = u h
    · rw [adaptive, fixed hh known]
      exact Rigid.fixed hh known
    let k := best u n
    have hk : Top u n k := best_top u (Nat.zero_lt_of_lt hh.1)
    have mem := top_above hk hh.1 (by omega : 0 < (above u n h).length)
    have ne := (mem_rivals.mp mem).2.1
    have ahead := (mem_rivals.mp (above_subset hv hh.1 mem)).2.2
    rw [adaptive_step hv hh known size]
    dsimp only
    apply Rigid.probe hk.1
    · intro qs ok bound
      have hu : Inside l u u n := fun j hj => ⟨(hv j hj).2, Int.le_refl _⟩
      apply upper_forces hv hh hk ne ok
      apply Nat.le_trans (bound u hu) (Nat.mul_le_mul_left _ _)
      rw [Tree.cost_probe, ite_eq_left ahead, first_cost hk]
      exact Nat.le_refl _
    intro a ha
    split
    · exact Rigid.fixed (new_leader hh hk.1 ‹_›) (by simp [put])
    · rename_i weak
      change ¬ wins (a k) k (l h) h at weak
      have floor := hv h hh.1
      have drop := delete_rival (a := a k) mem (by unfold wins at *; omega)
      apply ih (valid (after_probe ha k)) (same_leader hh ne weak)
      unfold above at size ⊢
      omega

/-- The resumed adaptive survey is sound and Pareto-undominated even
among finite mixtures. Clearing the common denominator covers every
finite rational distribution. -/
theorem adaptive_pareto (hv : Inside l u l n) (hh : Top l n h)
    (size : (above u n h).length = p) (back : Bool) :
    let strategy := adaptive back n h l u p
    strategy.IndexSound l u n ∧
      ∀ qs, Sound l u n qs → NoCostlier l u n qs strategy →
        ∀ s, Inside l u s n → work s qs = mass qs * strategy.cost s :=
  ⟨sound (adapt_sound hh size back),
    fun _ ok bound _ hs => (adaptive_rigid hv hh size back).equal_work ok bound hs⟩

end AsIf.Head.Box.Index.Resume
