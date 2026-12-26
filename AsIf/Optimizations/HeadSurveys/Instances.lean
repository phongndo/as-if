import AsIf.Optimizations.HeadSurveys.Policy

/-!
Check the probes and continuations of the existing score and adaptive
components, including how much fuel the score tree needs. The example
changes order in response to a weak observation.
-/

namespace AsIf.Head.Box.Index.Resume.Surveys

variable {l u : Scores} {n h p fuel : Nat}

theorem Policy.adaptive (hv : Inside l u l n) (hh : Top l n h)
    (size : (above u n h).length = p) (back : Bool) :
    Policy n h l u p (Resume.adaptive back n h l u p) := by
  induction p generalizing l u with
  | zero =>
    rw [Policy]
    split
    · rw [Resume.adaptive, fixed hh ‹_›]
    · rename_i openTop
      rw [adaptive_base hh, survey, ite_eq_right openTop]
      split
      · rename_i safe
        have nil : rivals l u n h = [] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro i mem
          obtain ⟨hi, ne, ahead⟩ := mem_rivals.mp mem
          exact safe i hi ne ahead
        simp [nil, order, scan]
      · right
        apply Full.scan
        cases back <;> simp [order, List.reverse_perm]
  | succ p ih =>
    rw [Policy]
    split
    · rw [Resume.adaptive, fixed hh ‹_›]
    · rename_i openTop
      rw [adaptive_step hv hh openTop size]
      dsimp only
      refine ⟨_, rfl, ?_⟩
      intro a range
      split
      · rfl
      · rename_i weak
        obtain ⟨fresh, len⟩ := reduced hv hh size weak
        refine ih ?_ fresh len
        intro j hj
        by_cases eq : best u n = j
        · subst j; simp [put]
        · simpa [put, eq] using hv j hj

/-- The transformation of ordinary score search is in the class for
every fuel sufficient to reach the middle stage. -/
theorem Policy.score (hv : Inside l u l n) (hh : Top l n h)
    (size : (above u n h).length = p) (live : p < fuel) :
    Policy n h l u p (tree n l u (search n l u fuel)) := by
  induction p generalizing fuel l u with
  | zero =>
    rw [Policy]
    split
    · exact fixed hh ‹_› _
    · rename_i openTop
      split
      · exact stop hh openTop ‹_› _
      · rename_i contested
        left
        cases fuel with
        | zero => omega
        | succ fuel =>
          have key := (best_top u (Nat.zero_lt_of_lt hh.1)).unique (top_if_empty hh.1 size)
          rw [search]
          dsimp only
          rw [key, ite_eq_right openTop, query hh openTop contested hh.1 openTop]
          refine ⟨_, rfl, ?_⟩
          intro a range
          exact fixed (raised_top hh range.1) (by simp [put]) _
  | succ p ih =>
    rw [Policy]
    split
    · exact fixed hh ‹_› _
    · rename_i openTop
      cases fuel with
      | zero => omega
      | succ fuel =>
        have key := best_top u (Nat.zero_lt_of_lt hh.1)
        have mem := above_subset hv hh.1 (top_above key hh.1 (by omega))
        obtain ⟨hi, _, ahead⟩ := mem_rivals.mp mem
        have variableRow : l (best u n) ≠ u (best u n) := by
          intro eq
          exact hh.2 _ hi (by rwa [eq])
        rw [search]
        dsimp only
        rw [ite_eq_right variableRow, probe hh openTop mem]
        refine ⟨_, rfl, ?_⟩
        intro a range
        split
        · exact strong hh key.1 ‹_› _
        · rename_i weak
          obtain ⟨fresh, len⟩ := reduced hv hh size weak
          refine ih ?_ fresh len (by omega)
          intro j hj
          by_cases eq : best u n = j
          · subst j; simp [put]
          · simpa [put, eq] using hv j hj

section Example

private def floor4 : Scores := fun i => if i = 1 then -1 else 0
private def cap4 : Scores := fun _ => 1
private def zeros : Scores := fun _ => 0

private def vary : Tree := .probe 1 fun a =>
  let left := put floor4 1 a
  let right := put cap4 1 a
  if wins a 1 (floor4 0) 0 then search 4 left right 4
  else scan 4 0 left right (if a = -1 then [2,3] else [3,2])

set_option maxRecDepth 2048 in
/-- One deterministic tree changes order after a weak reply. Both
inputs use the same box and the leader is omitted on both paths. -/
theorem changing_order :
    Inside floor4 cap4 floor4 4 ∧ Inside floor4 cap4 zeros 4 ∧
    Admissible floor4 cap4 4 [(1, vary)] ∧
    (vary.run floor4).2 = [1,2,3] ∧ (vary.run zeros).2 = [1,3,2] := by
  have full : Full 4 0 floor4 cap4 vary := by
    unfold vary
    apply Full.ask (by decide +kernel)
    · intro a _ win
      exact ite_eq_left win
    · intro a range weak
      simp only [ite_eq_right weak]
      apply Full.scan
      simp [floor4, cap4, wins] at range weak
      rcases show a = -1 ∨ a = 0 by omega with rfl | rfl
      · exact .refl _
      · exact List.reverse_perm [2,3]
  refine ⟨by unfold Inside; decide +kernel, by unfold Inside; decide +kernel, ?_,
    by decide +kernel, by decide +kernel⟩
  intro e mem
  obtain rfl := List.mem_singleton.mp mem
  change Policy 4 0 floor4 cap4 0 vary
  rw [Policy, ite_eq_right (by decide : floor4 0 ≠ cap4 0),
    ite_eq_right (by decide : ¬ Dominates cap4 4 0 (floor4 0))]
  exact .inr full

end Example

end AsIf.Head.Box.Index.Resume.Surveys
