import AsIf.Optimizations.HeadMinimax

/-!
What changes when randomness can select at most two policies? On the
low input a tree either pays to probe h or avoids h. A single avoiding
tree has a particular high input forcing it to pay q extra queries.
With three trees the two avoiding trees can put their worst cases on
different inputs. The loss from using one fewer tree is exact.
-/

namespace AsIf.Head.Box.Index

variable {l u s : Scores} {n h w p q b x y : Nat} {f : Nat → Nat}
    {S T : Tree} {seen : List Nat}

/-- Zero weights and repeated trees allow a single deterministic tree. -/
def Two (l u : Scores) (n b : Nat) (f : Nat → Nat) :=
  ∃ (S T : Tree) (x y : Nat), S.IndexSound l u n ∧ T.IndexSound l u n ∧
    0 < x+y ∧ WithinBudget l u n b f [(x,S), (y,T)]

def One (l u : Scores) (n b : Nat) (f : Nat → Nat) :=
  ∃ T : Tree, T.IndexSound l u n ∧ WithinBudget l u n b f [(1,T)]

private theorem allowance {a d : Nat}
    (fits : WithinBudget l u n b f [(x,S), (y,T)])
    (hs : Inside l u s n) (hw : Top s n w)
    (cert : IndexCertificate l u s n seen w)
    (first : seen.length + a ≤ S.cost s) (second : seen.length + d ≤ T.cost s) :
    b * (x*a + y*d) ≤ (x+y) * f seen.length := by
  have upper := fits s seen w hs hw cert
  have lower := Nat.mul_le_mul_left b
    (Nat.add_le_add (Nat.mul_le_mul_left x first) (Nat.mul_le_mul_left y second))
  simp only [work, mass, Nat.add_zero, Nat.add_mul, Nat.mul_add, Nat.mul_left_comm] at lower upper ⊢
  omega

namespace Ranks

variable (r : Ranks l u n h p q)
include r

/-- Equal behavior on the low input precludes saving even a fraction
of the one extra probe at certificate size p+q. -/
theorem same_choice (pos : 0 < q) (inc : Increasing f)
    (good : S.IndexSound l u n) (ok : T.IndexSound l u n) (total : 0 < x+y)
    (fits : WithinBudget l u n b f [(x,S), (y,T)])
    (agree : h ∈ (S.run l).2 ↔ h ∈ (T.run l).2) : b ≤ f (p+q) := by
  have cancel {k : Nat} (le : b * (x*1+y*1) ≤ (x+y) * f k) : b ≤ f k := by
    rw [Nat.mul_one, Nat.mul_one, Nat.mul_comm] at le
    exact Nat.le_of_mul_le_mul_left le total
  by_cases read : h ∈ (S.run l).2
  · have le := allowance (a := 1) (d := 1) fits r.box r.top r.low_cert
      (by rw [r.total]; exact r.low_extra good read)
      (by rw [r.total]; exact r.low_extra ok (agree.mp read))
    rw [r.total] at le
    exact cancel le
  · have len := r.middle_size
    obtain ⟨j, mem⟩ := List.exists_mem_of_length_pos (show 0 < (middle l u n h).length by omega)
    have choice : j = h ∨ j ∈ middle l u n h := .inr mem
    have le := allowance (a := 1) (d := 1) fits (r.inside j) (r.leader choice)
      (r.high_cert choice)
      (by rw [List.length_cons, r.upper]; exact r.raised good read mem)
      (by rw [List.length_cons, r.upper]; exact r.raised ok (mt agree.mpr read) mem)
    rw [List.length_cons, r.upper] at le
    exact Nat.le_trans (cancel le) (inc (by omega))

theorem different_choices (pos : 0 < q)
    (good : S.IndexSound l u n) (ok : T.IndexSound l u n) (total : 0 < x+y)
    (fits : WithinBudget l u n b f [(x,S), (y,T)])
    (read : h ∈ (S.run l).2) (miss : h ∉ (T.run l).2) :
    b*q ≤ q*f (p+q) + f (p+1) := by
  have low := allowance (a := 1) (d := 0) fits r.box r.top r.low_cert
    (by rw [r.total]; exact r.low_extra good read)
    (by rw [r.total]; exact r.low_cost ok)
  obtain ⟨j, mem, extra⟩ := r.full pos ok miss
  have choice : j = h ∨ j ∈ middle l u n h := .inr mem
  have up := allowance (a := 0) (d := q) fits (r.inside j) (r.leader choice)
    (r.high_cert choice)
    (by rw [List.length_cons, r.upper]; exact r.high_cost pos good choice)
    (by rw [List.length_cons, r.upper]; exact extra)
  rw [r.total] at low
  rw [List.length_cons, r.upper] at up
  have sum := Nat.add_le_add (Nat.mul_le_mul_left q low) up
  apply Nat.le_of_mul_le_mul_left _ total
  simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero, Nat.mul_one, Nat.mul_add,
    Nat.add_mul, Nat.mul_left_comm, Nat.mul_comm] at sum ⊢
  omega

end Ranks

private theorem ranks (hv : Inside l u l n) (hn : 0 < n)
    (params : splitCounts l u n = (p,q)) : Ranks l u n (best l n) p q := by
  obtain ⟨size, len⟩ := shape hv (best_top l hn) params
  exact ⟨hv, best_top l hn, size, len⟩

private theorem survey_sound (l u : Scores) (hn : 0 < n)
    (params : splitCounts l u n = (p,q)) :
    (adapt false n (best l n) l u p).IndexSound l u n := by
  intro s hs
  have hw := best_top s hn
  have hh := best_top l hn
  rw [adapt_correct hs hw hh (shape hs hh params).1]
  exact hw

private theorem score_sound (l u : Scores) (hn : 0 < n) :
    (search n l u n).IndexSound l u n := fun s hs => (search_sound l u hn s hs).1

private theorem repeat_fits (fits : WithinBudget l u n b f [(1,T)]) :
    WithinBudget l u n b f [(1,T), (0,T)] := by
  intro s seen w hs hw cert
  simpa [mass, work] using fits s seen w hs hw cert

/-- A deterministic method must be able to afford one whole extra
query at size p+q whenever a middle row exists. -/
theorem one_iff (hv : Inside l u l n) (hn : 0 < n)
    (params : splitCounts l u n = (p,q)) (inc : Increasing f) :
    One l u n b f ↔ q = 0 ∨ b ≤ f (p+q) := by
  constructor
  · rintro ⟨T, ok, fits⟩
    by_cases empty : q = 0
    · exact .inl empty
    · exact .inr ((ranks hv hn params).same_choice (by omega) inc ok ok (by decide)
        (repeat_fits fits) Iff.rfl)
  · rintro (rfl | enough)
    · refine ⟨_, survey_sound l u hn params, ?_⟩
      intro s seen w hs hw cert
      have bound : (adapt false n (best l n) l u p).cost s ≤ seen.length := by
        rcases costs hs hw params cert with ⟨_, d, _⟩ | ⟨_, _, d, _⟩ | ⟨_, _, d, _⟩ <;> exact d
      simp only [work, mass, Nat.add_zero, Nat.one_mul]
      exact Nat.le_trans (Nat.mul_le_mul_left _ bound) (Nat.le_add_right _ _)
    · refine ⟨_, score_sound l u hn, ?_⟩
      intro s seen w hs hw cert
      simp only [work, mass, Nat.add_zero, Nat.one_mul]
      rcases costs hs hw params cert with ⟨a, _⟩ | ⟨past, a, _⟩ | ⟨_, a, _⟩
      · exact Nat.le_trans (Nat.mul_le_mul_left _ a) (Nat.le_add_right _ _)
      · apply Nat.le_trans (Nat.mul_le_mul_left b a)
        rw [Nat.mul_add, Nat.mul_one]
        exact Nat.add_le_add_left (Nat.le_trans enough (inc past)) _
      · exact Nat.le_trans (Nat.mul_le_mul_left _ a) (Nat.le_add_right _ _)

private theorem two_upper (hv : Inside l u l n) (hn : 0 < n)
    (params : splitCounts l u n = (p,q)) (den : 0 < b) (inc : Increasing f)
    (room : b*q ≤ q*f (p+q) + f (p+1)) : Two l u n b f := by
  by_cases empty : q = 0
  · obtain ⟨T, ok, fits⟩ := (one_iff (b := b) hv hn params inc).mpr (.inl empty)
    exact ⟨T, T, 1, 0, ok, ok, by decide, repeat_fits fits⟩
  let x := q*f (p+q)
  let y := f (p+1)
  refine ⟨_, _, x, y, score_sound l u hn, survey_sound l u hn params,
    Nat.lt_of_lt_of_le (Nat.mul_pos den (by omega)) room, ?_⟩
  intro s seen w hs hw cert
  simp only [work, mass, Nat.add_zero]
  rcases costs hs hw params cert with ⟨a, d, _⟩ | ⟨past, a, d, _⟩ | ⟨past, a, d, _⟩
  · have bound := Nat.add_le_add (Nat.mul_le_mul_left x a) (Nat.mul_le_mul_left y d)
    rw [← Nat.add_mul] at bound
    apply Nat.le_trans (Nat.mul_le_mul_left _ bound)
    rw [Nat.mul_left_comm, Nat.mul_add]
    exact Nat.le_add_right _ _
  · apply charge_bound inc room _ past
    have bound := Nat.add_le_add (Nat.mul_le_mul_left x a) (Nat.mul_le_mul_left y d)
    rw [Nat.mul_add x, Nat.mul_one, Nat.add_right_comm, ← Nat.add_mul] at bound
    exact bound
  · apply charge_bound inc room _ past
    have bound := Nat.add_le_add (Nat.mul_le_mul_left x a) (Nat.mul_le_mul_left y d)
    rw [Nat.mul_add y, ← Nat.add_assoc, ← Nat.add_mul, Nat.mul_comm y q] at bound
    exact bound

/-- Sharp frontier for at most two trees, with arbitrary natural weights. -/
theorem two_iff (hv : Inside l u l n) (hn : 0 < n)
    (params : splitCounts l u n = (p,q)) (den : 0 < b) (inc : Increasing f) :
    Two l u n b f ↔ b*q ≤ q*f (p+q) + f (p+1) := by
  refine ⟨?_, two_upper hv hn params den inc⟩
  rintro ⟨S, T, x, y, good, ok, total, fits⟩
  by_cases empty : q = 0
  · simp [empty]
  have pos : 0 < q := by omega
  have r := ranks hv hn params
  by_cases agree : (best l n ∈ (S.run l).2 ↔ best l n ∈ (T.run l).2)
  · have budget := r.same_choice pos inc good ok total fits agree
    rw [Nat.mul_comm b]
    exact Nat.le_trans (Nat.mul_le_mul_left q budget) (Nat.le_add_right _ _)
  by_cases read : best l n ∈ (S.run l).2
  · exact r.different_choices pos good ok total fits read
      (fun mem => agree (iff_of_true read mem))
  · have rev : WithinBudget l u n b f [(y,T), (x,S)] := by
      intro s seen w hs hw cert
      have bound := fits s seen w hs hw cert
      simp only [mass, work, Nat.add_zero] at bound ⊢
      rwa [Nat.add_comm y, Nat.add_comm (y * T.cost s)]
    have hit := Classical.byContradiction fun miss => agree (iff_of_false read miss)
    exact r.different_choices pos ok good (by omega) rev hit read

end AsIf.Head.Box.Index
