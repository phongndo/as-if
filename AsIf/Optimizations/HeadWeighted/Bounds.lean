import AsIf.Optimizations.HeadWeighted.Survey

/-!
There are only two ways a survey can overspend. It can finish all
middle probes when the leader alone would have sufficed after the
compulsory prefix. Or it can pay for a prefix through a strong reply
that ordinary score search could have omitted. One strong rival works
as an upper bound simultaneously for every order.
-/

namespace AsIf.Head.Box.Index.Weighted

variable {l u s : Scores} {n h w i j p : Nat} {c : Prices} {seen rows : List Nat}

def SurveyCharge (c : Prices) (h w : Nat) (seen : List Nat) (p : Nat)
    (rows : List Nat) (cost : List Nat → Nat) : Prop :=
  let k := bill c seen
  (∀ r, r.Perm rows → cost r ≤ k) ∨
  (w ∈ seen ∧ p + c h ≤ k ∧
    ((∀ r, r.Perm rows → cost r ≤ k + (bill c rows - c h)) ∨
     ∃ j ∈ rows, ∀ r, r.Perm rows → cost r ≤ k + through c j r))

private theorem SurveyCharge.prepend {charge : List Nat → Nat}
    (mem : i ∈ seen)
    (later : SurveyCharge c h w (seen.erase i) p rows charge) :
    SurveyCharge c h w seen (c i + p) rows (fun r => c i + charge r) := by
  unfold SurveyCharge at *
  rw [bill.erase c mem]
  rcases later with exactAll | ⟨hit, bound, rest⟩
  · exact .inl fun r perm => Nat.add_le_add_left (exactAll r perm) _
  refine .inr ⟨List.erase_subset hit, by omega, ?_⟩
  rcases rest with all | ⟨j, target, single⟩
  · left
    intro r perm
    have := all r perm
    dsimp only
    omega
  · refine .inr ⟨j, target, fun r perm => ?_⟩
    have := single r perm
    dsimp only
    omega

private theorem pay_leader (hs : Inside l u s n) (hw : Top s n w)
    (hh : Top l n h) (empty : (above u n h).length = 0)
    (cert : IndexCertificate l u s n seen w) (hit : w ∈ seen) (c : Prices) :
    c h ≤ bill c seen := by
  have mem : h ∈ seen := by
    by_cases eq : w = h
    · exact eq ▸ hit
    have top : ¬wins (u w) w (u h) h := by
      intro win
      have clash : w ∈ above u n h := mem_rivals.mpr ⟨hw.1, eq, win⟩
      have := List.length_pos_of_mem clash
      omega
    have range := hs w hw.1
    rcases (alternatives hs hw).mp cert with sub | ⟨_, sub⟩
    · exact sub (List.mem_cons_of_mem _
        (mem_rivals.mpr ⟨hh.1, Ne.symm eq, by unfold wins at *; omega⟩))
    · exact sub (mem_rivals.mpr ⟨hh.1, Ne.symm eq, by unfold wins at *; omega⟩)
  rw [bill.erase c mem]
  omega

private theorem initial (hs : Inside l u s n) (hw : Top s n w) (hh : Top l n h)
    (empty : (above u n h).length = 0) (cert : IndexCertificate l u s n seen w)
    (c : Prices) :
    SurveyCharge c h w seen 0 (middle l u n h)
      (fun r => price c s (Resume.scan n h l u r)) := by
  have part := partition (valid hs) hh.1
  rw [List.length_eq_zero_iff.mp empty, List.nil_append] at part
  by_cases strong : ∃ j ∈ middle l u n h, wins (s j) j (l h) h
  · obtain ⟨j, mem, win⟩ := strong
    have hit : w ∈ seen := Classical.byContradiction fun miss =>
      (omitted hs hw hh cert miss).2.2 j (part.mem_iff.mp mem) win
    refine .inr ⟨hit, by simpa using pay_leader hs hw hh empty cert hit c,
      .inr ⟨j, mem, ?_⟩⟩
    intro r perm
    exact strong_bound hs hw hh (allowed (perm.trans part)) cert
      (perm.mem_iff.mpr mem) win c
  have spent (r) (perm : r.Perm (middle l u n h)) :
      price c s (Resume.scan n h l u r) = bill c (middle l u n h) :=
    (all_weak (allowed (perm.trans part))
      (fun j m win => strong ⟨j, perm.mem_iff.mp m, win⟩) c).trans (bill.perm c perm)
  by_cases hit : w ∈ seen
  · have le := pay_leader hs hw hh empty cert hit c
    refine .inr ⟨hit, by simpa using le, .inl ?_⟩
    intro r perm
    dsimp only
    rw [spent r perm]
    omega
  left
  intro r perm
  dsimp only
  rw [spent r perm, bill.perm c part]
  exact bill.mono c (rivals_nodup ..) (omitted hs hw hh cert hit).2.1

/-- Apply the same alternative to all orders after the mandatory probes.
The price p in SurveyCharge is a total. The survey's fuel counts rows. -/
theorem survey_charge (hs : Inside l u s n) (hw : Top s n w) (hh : Top l n h)
    (size : (above u n h).length = p) (cert : IndexCertificate l u s n seen w)
    (c : Prices) :
    SurveyCharge c h w seen (bill c (above u n h)) (middle l u n h)
      (fun r => price c s (survey n h r l u p)) := by
  induction p generalizing l u seen with
  | zero =>
    rw [List.length_eq_zero_iff.mp size]
    exact initial hs hw hh size cert c
  | succ p ih =>
    let k := best u n
    have top : Top u n k := best_top u (Nat.zero_lt_of_lt hw.1)
    have mem := top_above top hh.1 (by omega)
    have ne := (mem_rivals.mp mem).2.1
    have must := compulsory hs hw hh top ne cert
    have tail := residual hs hw top.1 cert
    by_cases win : wins (s k) k (l h) h
    · left
      intro r _
      have bound := fixed_le (after_probe hs k) hw (new_leader hh top.1 win)
        (by simp [put]) tail c
      simp only [survey, price_probe, ← show k = best u n from rfl, ite_eq_left win]
      rw [bill.erase c must]
      exact Nat.add_le_add_left bound _
    have lim := hs h hh.1
    have perm := popped (a := s k) mem (by unfold wins at *; omega)
    have drop := perm.length_eq
    rw [size, List.length_cons] at drop
    have result := (ih (after_probe hs k) (same_leader hh ne win)
      (Nat.succ.inj drop.symm) tail).prepend must
    rw [unchanged mem win] at result
    rw [bill.perm c perm, bill]
    simp only [survey, price_probe, ← show k = best u n from rfl, ite_eq_right win]
    exact result

theorem all_rivals (hs : Inside l u s n) (hw : Top s n w) (hh : Top l n h)
    (cert : IndexCertificate l u s n seen w) (miss : w ∉ seen) (c : Prices) :
    bill c (above u n h) + bill c (middle l u n h) ≤ bill c seen := by
  rw [← bill.append, bill.perm c (partition (valid hs) hh.1)]
  exact bill.mono c (rivals_nodup ..) (omitted hs hw hh cert miss).2.1

end AsIf.Head.Box.Index.Weighted
