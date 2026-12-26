import AsIf.Optimizations.HeadPolicy

/-!
Split the rivals of the lower-endpoint leader h into two groups. Those
above even h's upper rank have to be considered first. The greatest of
them is mandatory on every input. Observing that row either fixes the
new lower leader or reduces the first group by one, leaving the number
of rivals between h's endpoints unchanged.
-/

namespace AsIf.Head.Box.Index

variable {l u s : Scores} {n h k w : Nat} {seen : List Nat}

/-- Rivals whose upper rank beats the upper rank of h. -/
def above (u : Scores) (n h : Nat) : List Nat := rivals u u n h

theorem above_subset (hv : Inside l u l n) (hh : h < n) :
    above u n h ⊆ rivals l u n h := by
  intro i mem
  obtain ⟨hi, ne, high⟩ := mem_rivals.mp mem
  have := hv h hh
  exact mem_rivals.mpr ⟨hi, ne, by unfold wins at *; omega⟩

theorem valid (hs : Inside l u s n) : Inside l u l n :=
  fun i hi => ⟨Int.le_refl _, Int.le_trans (hs i hi).1 (hs i hi).2⟩

theorem top_above (hk : Top u n k) (hh : h < n) (pos : 0 < (above u n h).length) :
    k ∈ above u n h := by
  have lead := hk.2 h hh
  have ne : k ≠ h := by
    intro e
    subst k
    obtain ⟨i, mem⟩ := List.exists_mem_of_length_pos pos
    obtain ⟨hi, _, ahead⟩ := mem_rivals.mp mem
    exact hk.2 i hi ahead
  exact mem_rivals.mpr ⟨hk.1, ne, by unfold Leads wins at *; omega⟩

/-- A highest upper rival must be probed even if its score turns out
to be small. If it wins, it cannot win on the lower endpoints alone. -/
theorem compulsory (hs : Inside l u s n) (hw : Top s n w) (hh : Top l n h)
    (hk : Top u n k) (ne : k ≠ h) (cert : IndexCertificate l u s n seen w) :
    k ∈ seen := by
  by_cases e : k = w
  · subst k
    exact Classical.byContradiction fun miss => ne (omitted hs hw hh cert miss).1
  have lead := hk.2 w hw.1
  have := hs w hw.1
  rcases (alternatives hs hw).mp cert with sub | ⟨_, sub⟩
  · apply sub
    exact List.mem_cons_of_mem _ (mem_rivals.mpr ⟨hk.1, e, by unfold Leads wins at *; omega⟩)
  · exact sub (mem_rivals.mpr ⟨hk.1, e, by unfold Leads wins at *; omega⟩)

theorem after_probe (hs : Inside l u s n) (k : Nat) :
    Inside (put l k (s k)) (put u k (s k)) s n := by
  intro i hi
  by_cases e : k = i
  · subst i; simp [put]
  · simpa [put, e] using hs i hi

theorem residual (hs : Inside l u s n) (hw : Top s n w) (hk : k < n)
    (cert : IndexCertificate l u s n seen w) :
    IndexCertificate (put l k (s k)) (put u k (s k)) s n (seen.erase k) w := by
  rw [index_iff hw] at cert ⊢
  intro t ht agree
  apply cert t
  · intro i hi
    have ht' := ht i hi
    by_cases e : k = i
    · subst i
      simp [put] at ht'
      have := hs k hi
      omega
    · simpa [put, e] using ht'
  · intro i mem
    -- Certificates can include irrelevant out-of-range probes. k is
    -- known to be in range whenever we remove its occurrence.
    by_cases e : i = k
    · subst i
      have eq : s k = t k := by
        have h := ht k hk
        simp [put] at h
        omega
      exact eq
    · exact agree i ((List.mem_erase_of_ne e).mpr mem)

theorem new_leader (hh : Top l n h) (hk : k < n) {a : Int}
    (strong : wins a k (l h) h) : Top (put l k a) n k := by
  refine ⟨hk, fun i hi => ?_⟩
  have := hh.2 i hi
  simp only [Leads, put, ite_true]
  split <;> unfold Leads wins at * <;> omega

theorem same_leader (hh : Top l n h) (ne : k ≠ h) {a : Int}
    (weak : ¬ wins a k (l h) h) : Top (put l k a) n h := by
  refine ⟨hh.1, fun i hi => ?_⟩
  have := hh.2 i hi
  simp only [Leads, put, ite_eq_right ne]
  split
  · subst i; exact weak
  · exact this

/-- Replacing a rival by a value at or below the leader deletes it. -/
theorem delete_rival {a : Int} (mem : k ∈ rivals l u n h)
    (weak : ¬ wins a k (l h) h) :
    (rivals l u n h).length =
      (rivals (put l k a) (put u k a) n h).length + 1 := by
  have ne := (mem_rivals.mp mem).2.1
  have same (i : Nat) :
      i ∈ rivals l u n h ↔ i ∈ k :: rivals (put l k a) (put u k a) n h := by
    by_cases e : i = k
    · subst i; simp [mem]
    · simp [mem_rivals, e, Ne.symm e, put, ne]
  have nd : (k :: rivals (put l k a) (put u k a) n h).Nodup :=
    List.nodup_cons.mpr ⟨by simp [mem_rivals, put, ne, weak], rivals_nodup ..⟩
  exact Nat.le_antisymm
    ((rivals_nodup ..).length_le_of_subset (fun i hi => (same i).mp hi))
    (nd.length_le_of_subset (fun i hi => (same i).mpr hi))

/-- When the lower leader has a singleton interval the ordinary score
search is already optimal even for the weaker index observation. -/
theorem fixed_leader (hs : Inside l u s n) (hw : Top s n w) (hh : Top l n h)
    (fixed : l h = u h) (cert : IndexCertificate l u s n seen w) :
    (search n l u n).cost s ≤ seen.length := by
  have hn := Nat.zero_lt_of_lt hw.1
  apply (optimal hs hn (search_sound l u hn)).1.length_le_of_subset
  intro i asked
  rcases List.mem_cons.mp ((index_bound hs hw cert).1 asked) with rfl | mem
  · apply Classical.byContradiction
    intro miss
    obtain ⟨rfl, _, _⟩ := omitted hs hw hh cert miss
    exact (Int.ne_of_lt ((trace_iff hs hw _).mp asked).2.1) fixed
  · exact mem

end AsIf.Head.Box.Index
