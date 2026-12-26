import AsIf.Optimizations.HeadSurveys.Low

/-!
Sweep rival ceilings from highest to lowest. To expose row i, only
raise rows that can give a strong answer at or below i's ceiling.
This restriction matters even on integer boxes with just two score
levels. Rows removed by that projection were already handled.
-/

namespace AsIf.Head.Box.Index.Resume.Surveys

variable {l u v s : Scores} {n h i j w : Nat} {m : Mask} {ps qs : Mixture}

/-- The least strong integer score, including ties won by index. -/
private def threshold (l : Scores) (h j : Nat) := if j < h then l h else l h + 1

private theorem threshold_wins (l : Scores) (h j : Nat) :
    wins (threshold l h j) j (l h) h := by
  unfold threshold wins
  split <;> omega

private theorem least {a : Int} (win : wins a j (l h) h) : threshold l h j ≤ a := by
  unfold threshold
  unfold wins at win
  split <;> omega

private theorem admissible (b : Middle l u n h) (mem : j ∈ rivals l u n h) :
    l j ≤ threshold l h j ∧ threshold l h j ≤ u j := by
  obtain ⟨hj, _, possible⟩ := mem_rivals.mp mem
  have floor := b.floor.2 j hj
  have strong := threshold_wins l h j
  exact ⟨by unfold Leads wins at *; omega, least possible⟩

/-- Eligibility is relative to the tested rival's ceiling. -/
def eligible (l u : Scores) (h i : Nat) : Mask :=
  fun j => decide (¬ wins (threshold l h j) j (u i) i)

private theorem self (b : Middle l u n h) (mem : i ∈ rivals l u n h) :
    eligible l u h i i = true := by
  have := admissible b mem
  apply decide_eq_true
  unfold wins
  omega

private theorem higher {k : Nat} (ahead : wins (u j) j (u i) i)
    (yes : eligible l u h i k = true) : eligible l u h j k = true := by
  have no : ¬ wins (threshold l h k) k (u i) i := of_decide_eq_true yes
  apply decide_eq_true
  unfold wins at no ahead ⊢
  omega

private theorem earlier (b : Middle l u n h) (mem : j ∈ rivals l u n h)
    (out : complement (eligible l u h i) j = true) : wins (u j) j (u i) i := by
  have := admissible b mem
  simp [complement, eligible, wins] at out
  unfold wins
  omega

private theorem precedes (hj : j < n) (ahead : wins (u j) j (u i) i) :
    (above u n j).length < (above u n i).length := by
  have nd : (j :: above u n j).Nodup :=
    List.nodup_cons.mpr ⟨by simp [above, mem_rivals], rivals_nodup ..⟩
  have sub : j :: above u n j ⊆ above u n i := by
    intro k mem
    rcases List.mem_cons.mp mem with rfl | more
    · exact mem_rivals.mpr ⟨hj, by rintro rfl; unfold wins at ahead; omega, ahead⟩
    · obtain ⟨hk, _, win⟩ := mem_rivals.mp more
      apply mem_rivals.mpr
      unfold wins at *
      exact ⟨hk, by rintro rfl; omega, by omega⟩
  exact nd.length_le_of_subset sub

private theorem with_self (b : Middle l u n h) (mem : i ∈ rivals l u n h)
    (valid : Within ((rivals l u n h).filter (eligible l u h i)) m) :
    Within ((rivals l u n h).filter (eligible l u h i)) (mark i m) := by
  intro k yes
  by_cases eq : k = i
  · subst k; exact List.mem_filter.mpr ⟨mem, self b mem⟩
  · exact valid k (by simpa [mark, eq] using yes)

private theorem unfilter {xs : List Nat} {p : Mask} (valid : Within (xs.filter p) m) :
    Within xs m := fun i hit => (List.mem_filter.mp (valid i hit)).1

/-- At ceiling i, keep the leader and unmarked weak answers fixed.
Other marks take the least strong score. -/
private def test (l u v : Scores) (h i : Nat) (m : Mask) : Scores := fun j =>
  if j = i then u i else if m j then threshold l h j else v j

private theorem expose (b : Middle l u n h) (low : Weak l u v n h)
    (mem : i ∈ rivals l u n h)
    (valid : Within ((rivals l u n h).filter (eligible l u h i)) m) :
    Trial l u v (test l u v h i m) n h (mark i m) ∧ Top (test l u v h i m) n i := by
  obtain ⟨hi, ne, win⟩ := mem_rivals.mp mem
  have ok := unfilter valid
  refine ⟨⟨low, ?_, ?_, ?_⟩, hi, ?_⟩
  · intro j hj
    by_cases eq : j = i
    · subst j; simp [test, (b.box i hi).2]
    cases yes : m j with
    | true => simpa [test, eq, yes] using admissible b (ok j yes)
    | false => simpa [test, eq, yes] using low.box j hj
  · intro j rival
    by_cases eq : j = i
    · subst j; simp [test, mark, win]
    cases yes : m j <;> simp [test, mark, eq, yes, threshold_wins,
      low.behind (mem_rivals.mp rival).1]
  · intro j _ no
    by_cases eq : j = i
    · simp [mark, eq] at no
    · simp [test, eq, show m j = false by simpa [mark, eq] using no]
  · intro j hj
    simp only [Leads, test, ite_true]
    by_cases eq : j = i
    · subst j; simp [wins]
    rw [ite_eq_right eq]
    split
    · rename_i yes
      exact of_decide_eq_true (List.mem_filter.mp (valid j yes)).2
    · have weak := low.behind hj
      unfold wins at *
      omega

private theorem complement_equal {keep : Mask}
    (length : Surveys.lengths v h qs m = Surveys.lengths v h ps m)
    (same : charge v h qs (complement keep) m = charge v h ps (complement keep) m) :
    charge v h qs keep m = charge v h ps keep m := by
  have a := charge_parts v h ps keep m
  have b := charge_parts v h qs keep m
  omega

namespace Contest

variable (c : Contest l u n h ps qs) (low : Weak l u v n h)

include c low

/-- At i's ceiling the mandatory rivals are i and its predecessors in
the sweep. Cancel those predecessors to bound the mass reaching i. -/
private theorem reach_bound (mem : i ∈ rivals l u n h)
    (valid : Within ((rivals l u n h).filter (eligible l u h i)) m)
    (prior : ∀ j ∈ rivals l u n h, wins (u j) j (u i) i →
      reaches v h qs j (mark i m) = reaches v h ps j (mark i m)) :
    reaches v h ps i (mark i m) ≤ reaches v h qs i (mark i m) := by
  have layout := c.layout low
  obtain ⟨trial, top⟩ := expose c.state low mem valid
  have active : Active (rivals l u n h) (mark i m) := ⟨i, mem, by simp [mark]⟩
  have cheap := c.fewer trial active top layout.right
  rw [show test l u v h i m i = u i by simp [test]] at cheap
  have len := c.lengths low (unfilter (with_self c.state mem valid))
  let keep := complement (below u i (u i))
  have mandatory : charge v h ps keep (mark i m) ≤ charge v h qs keep (mark i m) := by
    have one := charge_parts v h ps (below u i (u i)) (mark i m)
    have two := charge_parts v h qs (below u i (u i)) (mark i m)
    unfold keep
    omega
  have past : charge v h qs (fun j => decide (j ≠ i) && keep j) (mark i m) =
      charge v h ps (fun j => decide (j ≠ i) && keep j) (mark i m) := by
    apply same_charge layout.left layout.right (rivals_nodup ..)
    intro j hit yes
    apply prior j hit
    simp [keep, complement, below, wins] at yes
    unfold wins
    omega
  have on : keep i = true := by simp [keep, complement, below, wins]
  rw [charge_one layout.left (rivals_nodup ..) mem _ on,
      charge_one layout.right (rivals_nodup ..) mem _ on, past] at mandatory
  omega

private theorem sweep (k : Nat) (mem : i ∈ rivals l u n h)
    (room : (above u n i).length < k)
    (valid : Within ((rivals l u n h).filter (eligible l u h i)) m) :
    reaches v h qs i m = reaches v h ps i m := by
  induction k generalizing i m with
  | zero => omega
  | succ k ih =>
    have layout := c.layout low
    have previous (r : Mask) (ok : Within ((rivals l u n h).filter (eligible l u h i)) r)
        (j : Nat) (hit : j ∈ rivals l u n h) (ahead : wins (u j) j (u i) i) :
        reaches v h qs j (mark i r) = reaches v h ps j (mark i r) := by
      have before := precedes (mem_rivals.mp hit).1 ahead
      apply ih hit (by omega)
      intro w live
      obtain ⟨inside, yes⟩ := List.mem_filter.mp (with_self c.state mem ok w live)
      exact List.mem_filter.mpr ⟨inside, higher ahead yes⟩
    apply same_reaches layout.left layout.right (rivals_nodup ..) layout.same
      (List.mem_filter.mpr ⟨mem, self c.state mem⟩) _ _ valid
    · intro r ok
      apply complement_equal (c.lengths low (unfilter (with_self c.state mem ok)))
      exact same_charge layout.left layout.right (rivals_nodup ..)
        (fun j hit absent => previous r ok j hit (earlier c.state hit absent))
    · intro r ok
      exact c.reach_bound low mem ok (previous r ok)

theorem strong (r : Trial l u v s n h m) (valid : Within (rivals l u n h) m)
    (live : Active (rivals l u n h) m) (hw : Top s n w) : work s qs = work s ps := by
  have layout := c.layout low
  have eq : charge v h qs (below u w (s w)) m = charge v h ps (below u w (s w)) m := by
    apply complement_equal (c.lengths low valid)
    apply same_charge layout.left layout.right (rivals_nodup ..)
    intro i hit yes
    apply c.sweep low ((above u n i).length + 1) hit (Nat.lt_succ_self _)
    intro j mark
    have inBox := valid j mark
    have lower := least ((r.marks j inBox).mp mark)
    have upper := hw.2 j (mem_rivals.mp inBox).1
    apply List.mem_filter.mpr
    refine ⟨inBox, ?_⟩
    simp [complement, below] at yes
    apply decide_eq_true
    unfold Leads wins at *
    omega
  obtain ⟨hi, lo⟩ := c.costs r live hw layout.right
  rw [c.massEq, ← eq] at hi
  exact Nat.le_antisymm (c.bound s r.box) (Nat.le_trans hi lo)

end Contest

/-- Any actual input has a weak shadow preserving all its weak answers.
The low component associated to the shadow can vary with the input. -/
theorem Contest.equal (c : Contest l u n h ps qs) (hs : Inside l u s n) :
    work s qs = work s ps := by
  let v := fun j => if j = h ∨ wins (s j) j (l h) h then l j else s j
  let m : Mask := fun j => decide (j ∈ rivals l u n h ∧ wins (s j) j (l h) h)
  have floor : v h = l h := by simp [v]
  have weak : Weak l u v n h := by
    refine ⟨?_, ⟨c.state.floor.1, ?_⟩, floor⟩
    · intro i hi
      have := hs i hi
      unfold v
      split <;> omega
    · intro i hi
      rw [Leads, floor]
      unfold v
      split
      · exact c.state.floor.2 i hi
      · exact fun win => ‹¬ (i = h ∨ wins (s i) i (l h) h)› (.inr win)
  have valid : Within (rivals l u n h) m :=
    fun i hit => (of_decide_eq_true hit).1
  by_cases active : Active (rivals l u n h) m
  · have r : Trial l u v s n h m := by
      refine ⟨weak, hs, fun i mem => by simp [m, mem], ?_⟩
      intro i mem off
      have ne := (mem_rivals.mp mem).2.1
      simp [m, mem] at off
      simp [v, ne, off]
    exact c.strong weak r valid active (best_top s (Nat.zero_lt_of_lt c.state.floor.1))
  · let base := put s h (l h)
    have same (i : Nat) (ne : i ≠ h) : s i = base i := by simp [base, put, Ne.symm ne]
    have low : Weak l u base n h := by
      refine ⟨?_, ⟨c.state.floor.1, ?_⟩, by simp [base, put]⟩
      · intro i hi
        by_cases e : i = h
        · subst i; simpa [base, put] using c.state.box h hi
        · rw [← same i e]; exact hs i hi
      · intro i hi
        by_cases e : i = h
        · subst i; unfold Leads wins; omega
        rw [Leads, ← same i e, show base h = l h by simp [base, put]]
        intro winsNow
        have possible : wins (u i) i (l h) h := by
          have := hs i hi
          unfold wins at *
          omega
        have mem := mem_rivals.mpr ⟨hi, e, possible⟩
        exact active ⟨i, mem, by simp [m, mem, winsNow]⟩
    exact c.weak_cost low hs same

end AsIf.Head.Box.Index.Resume.Surveys
