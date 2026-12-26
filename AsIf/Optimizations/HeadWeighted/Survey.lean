import AsIf.Optimizations.HeadWeighted.Rotation

/-!
The compulsory prefix and one survey order. First take the greatest
outstanding upper rival. Any strong answer fixes the lower leader of the
residual box, so ordinary score search is optimal from there. Weak answers
remove whole rows without changing the middle set.
-/

namespace AsIf.Head.Box.Index.Weighted

variable {l u s : Scores} {n h i j w p : Nat} {rows seen : List Nat}

theorem partition (hv : Inside l u l n) (hh : h < n) :
    (above u n h ++ middle l u n h).Perm (rivals l u n h) := by
  have nd : (above u n h ++ middle l u n h).Nodup := by
    refine List.nodup_append.mpr
      ⟨rivals_nodup .., (rivals_nodup ..).filter _, ?_⟩
    rintro a ha _ hb rfl
    exact (mem_middle.mp hb).2 ha
  apply (List.perm_ext_iff_of_nodup nd (rivals_nodup ..)).mpr
  intro k
  rw [List.mem_append, mem_middle]
  constructor
  · exact fun m => m.elim (fun a => above_subset hv hh a) And.left
  · intro m
    by_cases upper : k ∈ above u n h
    · exact .inl upper
    · exact .inr ⟨m, upper⟩

theorem popped {a : Int} (mem : i ∈ above u n h) (weak : ¬ wins a i (u h) h) :
    (above u n h).Perm (i :: above (put u i a) n h) := by
  have ne := (mem_rivals.mp mem).2.1
  have nd : (i :: above (put u i a) n h).Nodup :=
    List.nodup_cons.mpr ⟨by simp [above, mem_rivals, put, ne, weak], rivals_nodup ..⟩
  apply (List.perm_ext_iff_of_nodup (rivals_nodup ..) nd).mpr
  intro j
  by_cases e : j = i
  · subst j; exact ⟨fun _ => List.mem_cons_self .., fun _ => mem⟩
  · simp [above, mem_rivals, e, Ne.symm e, put, ne]

theorem unchanged {a : Int} (mem : i ∈ above u n h) (weak : ¬ wins a i (l h) h) :
    middle (put l i a) (put u i a) n h = middle l u n h := by
  have ne := (mem_rivals.mp mem).2.1
  simp only [middle, rivals, List.filter_filter]
  apply List.filter_congr
  intro j _
  by_cases e : i = j
  · subst j; simp [mem, put, ne, weak]
  · simp [above, mem_rivals, put, ne, e]

/-- The order parameter is a permutation of the middle rivals. -/
def survey (n h : Nat) (rows : List Nat) (l u : Scores) : Nat → Tree
  | 0 => Resume.scan n h l u rows
  | p+1 =>
    let i := best u n
    .probe i fun a =>
      let floor := put l i a
      let ceiling := put u i a
      if wins a i (l h) h then search n floor ceiling n
      else survey n h rows floor ceiling p

def ordered (l u : Scores) (n h : Nat) (rows : List Nat) :=
  survey n h rows l u (above u n h).length

def ValidOrder (n h : Nat) (rows : List Nat) :=
  ∀ i ∈ rows, i < n ∧ i ≠ h

theorem allowed (p : rows.Perm (rivals l u n h)) : ValidOrder n h rows := by
  intro i hi
  obtain ⟨lt, ne, _⟩ := mem_rivals.mp (p.mem_iff.mp hi)
  exact ⟨lt, ne⟩

theorem scan_sound (hs : Inside l u s n) (hw : Top s n w) (hh : Top l n h)
    (ok : ValidOrder n h rows) (live : w = h ∨ w ∈ rows) :
    ((Resume.scan n h l u rows).run s).1.1 = w := by
  induction rows generalizing l u with
  | nil => simpa [Resume.scan, Tree.run] using (live.resolve_right (by simp)).symm
  | cons i rows ih =>
    obtain ⟨hi, ne⟩ := ok _ (List.mem_cons_self ..)
    simp only [Resume.scan, Tree.run]
    split
    · exact (search_sound _ _ (Nat.zero_lt_of_lt hw.1) _ (after_probe hs i)).1.unique hw
    · rename_i weak
      refine ih (after_probe hs i) (same_leader hh ne weak)
        (fun _ m => ok _ (List.mem_cons_of_mem _ m)) ?_
      rcases live with e | e
      · exact .inl e
      rcases List.mem_cons.mp e with rfl | m
      · have lower := hs h hh.1
        have lead := hw.2 h hh.1
        unfold Leads wins at *
        omega
      · exact .inr m

theorem survey_correct (hs : Inside l u s n) (hw : Top s n w) (hh : Top l n h)
    (size : (above u n h).length = p) (order : rows.Perm (middle l u n h)) :
    ((survey n h rows l u p).run s).1.1 = w := by
  induction p generalizing l u with
  | zero =>
    have part := partition (valid hs) hh.1
    rw [List.length_eq_zero_iff.mp size, List.nil_append] at part
    have perm := order.trans part
    exact scan_sound hs hw hh (allowed perm)
      ((winner_mem hs hw hh.1).imp_right perm.mem_iff.mpr)
  | succ p ih =>
    let k := best u n
    have hn := Nat.zero_lt_of_lt hw.1
    have mem : k ∈ above u n h := top_above (best_top u hn) hh.1 (by omega)
    have ne := (mem_rivals.mp mem).2.1
    simp only [survey, Tree.run]
    split
    · exact (search_sound _ _ hn _ (after_probe hs k)).1.unique hw
    · rename_i weak
      change ¬wins (s k) k (l h) h at weak
      have bound := hs h hh.1
      have drop := (popped (a := s k) mem (by unfold wins at *; omega)).length_eq
      rw [size, List.length_cons] at drop
      exact ih (after_probe hs k) (same_leader hh ne weak)
        (Nat.succ.inj drop.symm) (by rw [unchanged mem weak]; exact order)

theorem ordered_sound (hh : Top l n h) (order : rows.Perm (middle l u n h)) :
    (ordered l u n h rows).IndexSound l u n := by
  intro s hs
  have hw := best_top s (Nat.zero_lt_of_lt hh.1)
  rw [ordered, survey_correct hs hw hh rfl order]
  exact hw

theorem all_weak (ok : ValidOrder n h rows)
    (weak : ∀ i ∈ rows, ¬wins (s i) i (l h) h) (c : Prices) :
    price c s (Resume.scan n h l u rows) = bill c rows := by
  induction rows generalizing l u with
  | nil => rfl
  | cons i rows ih =>
    have first := weak _ (List.mem_cons_self ..)
    have ne := (ok _ (List.mem_cons_self ..)).2
    rw [Resume.scan, price_probe, ite_eq_right first, bill]
    apply congrArg (c i + ·)
    apply ih (fun _ m => ok _ (List.mem_cons_of_mem _ m))
    intro j m
    simpa only [put, ite_eq_right ne] using weak j (List.mem_cons_of_mem _ m)

/-- An arbitrary strong row bounds the cost before resumption. Any
certificate for the original input remains sufficient in the residual box. -/
theorem strong_bound (hs : Inside l u s n) (hw : Top s n w) (hh : Top l n h)
    (ok : ValidOrder n h rows) (cert : IndexCertificate l u s n seen w)
    (mem : j ∈ rows) (strong : wins (s j) j (l h) h) (c : Prices) :
    price c s (Resume.scan n h l u rows) ≤ bill c seen + through c j rows := by
  induction rows generalizing l u seen with
  | nil => contradiction
  | cons i rows ih =>
    obtain ⟨hi, ne⟩ := ok _ (List.mem_cons_self ..)
    have tail := residual hs hw hi cert
    have erase := bill.erase_le c seen i
    simp only [Resume.scan, price_probe, through]
    by_cases hit : wins (s i) i (l h) h
    · rw [ite_eq_left hit]
      have bound := fixed_le (after_probe hs i) hw (new_leader hh hi hit)
        (by simp [put]) tail c
      omega
    · have diff : i ≠ j := by rintro rfl; contradiction
      have rest := ih (after_probe hs i) (same_leader hh ne hit)
        (fun _ m => ok _ (List.mem_cons_of_mem _ m)) tail
        ((List.mem_cons.mp mem).resolve_left (Ne.symm diff))
        (by simpa [put, ne] using strong)
      rw [ite_eq_right hit, ite_eq_right diff]
      omega

end AsIf.Head.Box.Index.Weighted
