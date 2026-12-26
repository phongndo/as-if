import AsIf.Optimizations.HeadWeighted.Representation

/-!
The finite game is exact. For any realized input and certificate, choose
one test for *all* actions. Thus an adversary need not choose its test
after seeing a policy's random draw.
-/

namespace AsIf.Head.Box.Index.Weighted.Game

variable {l u s : Scores} {n h p q w : Nat} {a : Action} {i : Test} {seen : List Nat}

def Action.tree (l u : Scores) (n h : Nat) : Action → Tree
  | .score => search n l u n
  | .scan order => ordered l u n h order

theorem Action.sound (hh : Top l n h) (legal : a.legal (middle l u n h)) :
    (a.tree l u n h).IndexSound l u n := by
  cases a with
  | score => exact fun s hs => (search_sound _ _ (Nat.zero_lt_of_lt hh.1) s hs).1
  | scan order => exact ordered_sound hh legal

theorem Test.certificate (r : Ranks l u n h p q) (c : Prices)
    (ok : i.admitted c h (middle l u n h)) :
    let s := i.input l u h
    Inside l u s n ∧ Top s n h ∧
    ∃ xs, IndexCertificate l u s n xs h ∧
      bill c xs = i.base c (bill c (above u n h)) h (middle l u n h) := by
  cases i with
  | floor =>
    refine ⟨r.box, r.top, _, r.low_cert, ?_⟩
    rw [← bill.perm c (partition r.box r.top.1), bill.append]
    rfl
  | alone =>
    refine ⟨r.inside h, r.leader (.inl rfl), _, r.high_cert (.inl rfl), ?_⟩
    exact Nat.add_comm ..
  | rival j =>
    refine ⟨r.inside j, r.leader (.inr ok), _, r.high_cert (.inr ok), ?_⟩
    exact Nat.add_comm ..

/-- The cost of the same distribution of actions on any input is bounded
by a column of the game, plus the price of the certificate. When every
action already stays within the certificate, no column is needed. -/
theorem cover (hs : Inside l u s n) (hw : Top s n w) (hh : Top l n h)
    (cert : IndexCertificate l u s n seen w) (c : Prices) :
    let rows := middle l u n h
    let k := bill c seen
    (∀ a : Action, a.legal rows → price c s (a.tree l u n h) ≤ k) ∨
    ∃ i : Test, i.admitted c h rows ∧ i.base c (bill c (above u n h)) h rows ≤ k ∧
      ∀ a : Action, a.legal rows → price c s (a.tree l u n h) ≤ k + extra c h rows i a := by
  have score := score_le hs hw cert c
  have surveys := survey_charge hs hw hh rfl cert c
  change SurveyCharge _ _ _ _ _ _ (fun r => price c s (ordered l u n h r)) at surveys
  rcases surveys with cheap | ⟨hit, past, all | ⟨j, mem, early⟩⟩
  · by_cases hit : w ∈ seen
    · left
      rintro (_ | order) legal
      · exact score.2 hit
      · exact cheap order legal
    · refine .inr ⟨.floor, trivial, all_rivals hs hw hh cert hit c, ?_⟩
      rintro (_ | order) legal
      · have bound := score.1
        rw [(omitted hs hw hh cert hit).1, Nat.add_comm] at bound
        exact bound
      · exact cheap order legal
  · by_cases small : c h ≤ bill c (middle l u n h)
    · refine .inr ⟨.alone, small, past, ?_⟩
      rintro (_ | order) legal
      · exact score.2 hit
      · exact all order legal
    · left
      rintro (_ | order) legal
      · exact score.2 hit
      · have bound := all order legal
        rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge small)] at bound
        exact bound
  · refine .inr ⟨.rival j, mem, past, ?_⟩
    rintro (_ | order) legal
    · exact score.2 hit
    · exact early order legal

end AsIf.Head.Box.Index.Weighted.Game
