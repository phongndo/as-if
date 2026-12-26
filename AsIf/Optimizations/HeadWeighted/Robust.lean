import AsIf.Optimizations.HeadWeighted.Prices

/-!
For a fixed list of multiplicities, reduce an entire product of price
intervals to the floor test at its leader maximum and the raised tests
at its rivals maximum. A change of implementation is allowed. Testing
a given program at both price vectors does not validate that program
at the other vectors.
-/

namespace AsIf.Head.Box.Index.Weighted

def Uniform (lo hi : Prices) (l u : Scores) (n b : Nat) (f : Nat → Nat) (ps : Mixture) :=
  Sound l u n ps ∧ 0 < mass ps ∧ ∀ c, Between lo hi c → Fits c l u n b f ps

namespace Game

variable {l u : Scores} {n h b : Nat} {lo hi c : Prices} {f : Nat → Nat}
  {d : Schedule} {ps : Mixture}

theorem throughout (ok : Trial (leaderMax lo hi h) (rivalsMax lo hi (middle l u n h))
      (above u n h) (middle l u n h) h b f d)
    (good : Legal (middle l u n h) d) (inc : Increasing f) (range : Between lo hi c) :
    Constraints l u n h c b f d := by
  apply transfer ok good inc
  · apply Nat.add_le_add <;> apply bill.le <;> intro i mem
    · have ne := (mem_rivals.mp mem).2.1
      simpa [leaderMax, ne] using (range i).1
    · have ne := (mem_rivals.mp (mem_middle.mp mem).1).2.1
      simpa [leaderMax, ne] using (range i).1
  · apply Nat.add_le_add
    · apply bill.le
      intro i mem
      have no : i ∉ middle l u n h := fun mid => (mem_middle.mp mid).2 mem
      simpa [rivalsMax, no] using (range i).1
    · simpa [rivalsMax, mem_middle, mem_rivals] using (range h).1
  · simpa [rivalsMax, leaderMax, mem_middle, mem_rivals] using range h
  · intro i mem
    simpa [rivalsMax, mem] using (range i).2

theorem realize (hh : Top l n h) (inc : Increasing f)
    (good : Legal (middle l u n h) d) (pos : 0 < (d.map Prod.fst).sum)
    (ok : Trial (leaderMax lo hi h) (rivalsMax lo hi (middle l u n h))
      (above u n h) (middle l u n h) h b f d) :
    Uniform lo hi l u n b f (implement l u n h d) :=
  ⟨implement_sound hh good, by rwa [same_mass],
    fun _ range => lift hh good inc (throughout ok good inc range)⟩

theorem endpoints (hv : Inside l u l n) (hh : Top l n h) (valid : ∀ i, lo i ≤ hi i)
    (ok : Uniform lo hi l u n b f ps) :
    ∃ d : Schedule, d.map Prod.fst = ps.map Prod.fst ∧
      Legal (middle l u n h) d ∧
      Trial (leaderMax lo hi h) (rivalsMax lo hi (middle l u n h))
        (above u n h) (middle l u n h) h b f d := by
  have size := (partition hv hh.1).length_eq
  rw [List.length_append] at size
  have r : Ranks l u n h (above u n h).length (middle l u n h).length :=
    ⟨hv, hh, rfl, size.symm⟩
  obtain ⟨d,eq,good,bound⟩ := reduce r ok.1
  exact ⟨d,eq,good,combine
    (bound _ b f (ok.2.2 _ (leaderMax.valid valid _)))
    (bound _ b f (ok.2.2 _ (rivalsMax.valid valid _)))⟩

/-- The product of price intervals costs no extra tests in the reduced
game. Even the exact number of tickets assigned to each draw is preserved. -/
theorem robust_draws (hv : Inside l u l n) (hh : Top l n h) (valid : ∀ i, lo i ≤ hi i)
    (xs : List Nat) (inc : Increasing f) :
    (∃ ps : Mixture, ps.map Prod.fst = xs ∧ Uniform lo hi l u n b f ps) ↔
    (∃ d : Schedule, d.map Prod.fst = xs ∧ 0 < xs.sum ∧ Legal (middle l u n h) d ∧
      Trial (leaderMax lo hi h) (rivalsMax lo hi (middle l u n h))
        (above u n h) (middle l u n h) h b f d) := by
  constructor
  · rintro ⟨ps,wt,ok⟩
    obtain ⟨d,eq,good,bound⟩ := endpoints hv hh valid ok
    exact ⟨d,eq.trans wt, by rw [← wt, weights]; exact ok.2.1, good, bound⟩
  · rintro ⟨d,wt,pos,good,bound⟩
    exact ⟨_, (same_weights ..).trans wt, realize hh inc good (by rwa [wt]) bound⟩

end Game

end AsIf.Head.Box.Index.Weighted
