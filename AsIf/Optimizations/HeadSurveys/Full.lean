import AsIf.Optimizations.HeadSurveys.Diagram
import AsIf.Optimizations.HeadResumePareto

/-!
A full survey may select a different remaining rival after every weak
reply. No order or distribution on orders is specified. A strong reply
fixes the new lower leader, so the continuation is ordinary residual
score search. The rules constrain only replies possible in the box.
-/

namespace AsIf.Head.Box.Index.Resume.Surveys

variable {l u s v : Scores} {n h i j : Nat} {t : Tree} {m : Mask}

/-- After all upper rivals have been eliminated, at least one middle
rival still contests h's floor. -/
structure Middle (l u : Scores) (n h : Nat) : Prop where
  box : Inside l u l n
  floor : Top l n h
  peak : Top u n h
  live : ∃ i, i ∈ rivals l u n h

theorem Middle.variable (b : Middle l u n h) : l h ≠ u h := by
  obtain ⟨i, mem⟩ := b.live
  obtain ⟨hi, _, win⟩ := mem_rivals.mp mem
  exact fun eq => b.peak.2 i hi (eq ▸ win)

/-- Hold the leader at its floor and choose arbitrary weak answers. -/
structure Weak (l u v : Scores) (n h : Nat) : Prop where
  box : Inside l u v n
  top : Top v n h
  low : v h = l h

/-- The marked rivals are the strong answers. Unmarked rivals must
agree with the weak input. The leader's own answer is unrestricted. -/
structure Trial (l u v s : Scores) (n h : Nat) (m : Mask) : Prop where
  weak : Weak l u v n h
  box : Inside l u s n
  marks : ∀ i ∈ rivals l u n h, m i = true ↔ wins (s i) i (l h) h
  held : ∀ i ∈ rivals l u n h, m i = false → s i = v i

theorem Weak.behind (low : Weak l u v n h) (hi : i < n) : ¬ wins (v i) i (l h) h := by
  rw [← low.low]
  exact low.top.2 i hi

theorem Weak.must (low : Weak l u v n h) (ok : t.IndexSound l u n) :
    rivals l u n h ⊆ (t.run v).2 := by
  have cert := Tree.index_certificate ok low.box low.top
  rcases (alternatives low.box low.top).mp cert with hit | miss
  · simpa only [rivals, low.low] using (List.cons_subset.mp hit).2
  · exact miss.2

theorem Weak.next (low : Weak l u v n h) (ne : i ≠ h) :
    Weak (put l i (v i)) (put u i (v i)) v n h :=
  ⟨after_probe low.box i, low.top, by simpa [put, ne] using low.low⟩

private theorem update {a : Int} (mem : i ∈ rivals l u n h)
    (behind : ¬ wins a i (l h) h) :
    (i :: rivals (put l i a) (put u i a) n h).Perm (rivals l u n h) := by
  have ne := (mem_rivals.mp mem).2.1
  have once : i ∉ rivals (put l i a) (put u i a) n h := by
    simp [mem_rivals, put, ne, behind]
  apply (List.perm_ext_iff_of_nodup (List.nodup_cons.mpr ⟨once, rivals_nodup ..⟩)
    (rivals_nodup ..)).mpr
  intro k
  by_cases eq : i = k
  · subst k; simp [mem]
  · simp [mem_rivals, put, ne, eq, Ne.symm eq]

private theorem Trial.next (trial : Trial l u v s n h m) (mem : i ∈ rivals l u n h)
    (off : m i = false) : Trial (put l i (s i)) (put u i (s i)) v s n h m := by
  obtain ⟨hi, ne, _⟩ := mem_rivals.mp mem
  have same := trial.held i mem off
  have perm := update mem (trial.weak.behind hi)
  have sub : rivals (put l i (s i)) (put u i (s i)) n h ⊆ rivals l u n h := by
    rw [same]
    exact fun _ hit => perm.mem_iff.mp (List.mem_cons_of_mem _ hit)
  refine ⟨by rw [same]; exact trial.weak.next ne, after_probe trial.box i, ?_,
    fun j hit => trial.held j (sub hit)⟩
  intro j hit
  simpa [put, ne] using trial.marks j (sub hit)

/-- The decision at a weak reply can depend on the whole observed
history. The constructor never exposes an unobserved row to the policy. -/
inductive Full (n h : Nat) : Scores → Scores → Tree → Prop where
  | done {l u : Scores} (safe : Dominates u n h (l h)) : Full n h l u (.leaf h 0)
  | ask {l u : Scores} {i : Nat} {next : Int → Tree} (mem : i ∈ rivals l u n h)
      (stop : ∀ a, l i ≤ a ∧ a ≤ u i → wins a i (l h) h →
        next a = search n (put l i a) (put u i a) n)
      (more : ∀ a, l i ≤ a ∧ a ≤ u i → ¬ wins a i (l h) h →
        Full n h (put l i a) (put u i a) (next a)) : Full n h l u (.probe i next)

/-- The leader option also restarts immediately on its observed value. -/
def Leader (n h : Nat) (l u : Scores) (t : Tree) :=
  ∃ next, t = Tree.probe h next ∧ ∀ a, l h ≤ a ∧ a ≤ u h →
    next a = search n (put l h a) (put u h a) n

theorem Leader.sound (lead : Leader n h l u t) (hh : Top l n h) : t.IndexSound l u n := by
  obtain ⟨next, rfl, eq⟩ := lead
  intro a ha
  simp only [Tree.run, eq _ (ha h hh.1)]
  exact (search_sound _ _ (Nat.zero_lt_of_lt hh.1) a (after_probe ha h)).1

theorem Full.sound (full : Full n h l u t) (hh : Top l n h) : t.IndexSound l u n := by
  induction full with
  | done safe =>
    intro a ha
    exact safe.top hh.1 (ha _ hh.1).1 (fun j hj => (ha j hj).2)
  | @ask l u i next mem stop more ih =>
    intro a ha
    obtain ⟨hi, ne, _⟩ := mem_rivals.mp mem
    simp only [Tree.run]
    by_cases win : wins (a i) i (l h) h
    · rw [stop (a i) (ha i hi) win]
      exact (search_sound _ _ (Nat.zero_lt_of_lt hh.1) a (after_probe ha i)).1
    exact ih (a i) (ha i hi) win (same_leader hh ne win) a (after_probe ha i)

/-- Any predetermined permutation is an instance of the adaptive rules. -/
theorem Full.scan {rows : List Nat} (perm : rows.Perm (rivals l u n h)) :
    Full n h l u (Resume.scan n h l u rows) := by
  induction rows generalizing l u with
  | nil =>
    apply Full.done
    intro i hi ne win
    exact List.not_mem_nil (perm.mem_iff.mpr (mem_rivals.mpr ⟨hi, ne, win⟩))
  | cons i rest ih =>
    have mem := perm.mem_iff.mp (List.mem_cons_self ..)
    rw [Resume.scan]
    apply Full.ask mem
    · intro a _ win
      exact ite_eq_left win
    · intro a _ weak
      rw [ite_eq_right weak]
      exact ih (perm.trans (update mem weak).symm).cons_inv

theorem Full.weak (full : Full n h l u t) (low : Weak l u v n h) :
    (t.run v).2.Perm (rivals l u n h) := by
  induction full with
  | @done l u safe =>
    have nil : rivals l u n h = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro i mem
      obtain ⟨hi, ne, ahead⟩ := mem_rivals.mp mem
      exact safe i hi ne ahead
    rw [nil]
    exact .refl _
  | @ask l u i next mem stop more ih =>
    obtain ⟨hi, ne, _⟩ := mem_rivals.mp mem
    have behind := low.behind hi
    have tail := ih (v i) (low.box i hi) behind (low.next ne)
    exact (List.Perm.cons i tail).trans (update mem behind)

private theorem residual_score (hs : Inside l u s n) (hn : 0 < n) (i : Nat)
    (mem : j ∈ ((search n (put l i (s i)) (put u i (s i)) n).run s).2) :
    i ≠ j ∧ j ∈ ((search n l u n).run s).2 := by
  have hw := best_top s hn
  obtain ⟨hj, gap, cap⟩ := (trace_iff (after_probe hs i) hw j).mp mem
  have ne : i ≠ j := by rintro rfl; simp [put] at gap
  exact ⟨ne, (trace_iff hs hw j).mpr ⟨hj, by simpa [put, ne] using gap,
    by simpa [put, ne] using cap⟩⟩

/-- Every query belongs to the prefix through the first strong answer
or to the original score certificate. There are no repeated queries. -/
theorem Full.trace (full : Full n h l u t) (trial : Trial l u v s n h m) :
    (t.run s).2.Nodup ∧
    (t.run s).2 ⊆ takeHit m (t.run v).2 ++ ((search n l u n).run s).2 := by
  induction full with
  | done => exact ⟨by simp [Tree.run], List.nil_subset _⟩
  | @ask l u i next mem stop more ih =>
    obtain ⟨hi, ne, _⟩ := mem_rivals.mp mem
    have hn := Nat.zero_lt_of_lt hi
    have bound := trial.box i hi
    simp only [Tree.run, takeHit]
    cases on : m i with
    | true =>
      rw [stop _ bound ((trial.marks i mem).mp on)]
      have nd := (optimal (after_probe trial.box i) hn (search_sound _ _ hn)).1
      refine ⟨List.nodup_cons.mpr ⟨fun hit => (residual_score trial.box hn i hit).1 rfl, nd⟩, ?_⟩
      exact List.cons_subset.mpr ⟨List.mem_cons_self .., fun _ hit =>
        List.mem_cons_of_mem _ (residual_score trial.box hn i hit).2⟩
    | false =>
      have same := trial.held i mem on
      have weak : ¬ wins (s i) i (l h) h := by rw [same]; exact trial.weak.behind hi
      have sub := trial.next mem on
      obtain ⟨nd, cover⟩ := ih (s i) bound weak sub
      have low := Full.weak (more (s i) bound weak) sub.weak
      have fresh : i ∉ ((next (s i)).run v).2 := by
        rw [low.mem_iff]
        simp [mem_rivals, put, ne, weak]
      have step (j : Nat) (hit : j ∈ ((next (s i)).run s).2) :
          i ≠ j ∧ j ∈ takeHit m ((next (s i)).run v).2 ++ ((search n l u n).run s).2 := by
        rcases List.mem_append.mp (cover hit) with early | late
        · refine ⟨?_, List.mem_append.mpr (.inl early)⟩
          rintro rfl
          exact fresh ((takeHit.initial m _).subset early)
        · have prev := residual_score trial.box hn i late
          exact ⟨prev.1, List.mem_append.mpr (.inr prev.2)⟩
      rw [← same]
      refine ⟨List.nodup_cons.mpr ⟨fun hit => (step i hit).1 rfl, nd⟩, ?_⟩
      exact List.cons_subset.mpr ⟨List.mem_cons_self .., fun j hit =>
        List.mem_cons_of_mem _ (step j hit).2⟩

end AsIf.Head.Box.Index.Resume.Surveys
