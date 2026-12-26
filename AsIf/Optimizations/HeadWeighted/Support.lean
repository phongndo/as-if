import AsIf.Optimizations.HeadWeighted.Schedule

/-!
A finite test for an arbitrary randomization constraint. Specify a list
of multiplicities, or quantify over lists of length at most a given
bound. No optimization over decision trees remains on the right.
-/

namespace AsIf.Head.Box.Index.Weighted.Game

/-- At most q + 2 inequalities for a price list, where q is the number
of middle rivals. Losses are relative to a certificate in the original box. -/
def Constraints (l u : Scores) (n h : Nat) (c : Prices) (b : Nat) (f : Nat → Nat)
    (d : Schedule) : Prop :=
  let rows := middle l u n h
  ∀ i : Test, i.admitted c h rows →
    b * charge (extra c h rows i) d ≤
      (d.map Prod.fst).sum * f (i.base c (bill c (above u n h)) h rows)

variable {l u : Scores} {n h p q b : Nat} {c : Prices} {f : Nat → Nat}
  {ps : Mixture} {d : Schedule}

theorem reduce (r : Ranks l u n h p q) (ok : Sound l u n ps) :
    ∃ d : Schedule, d.map Prod.fst = ps.map Prod.fst ∧ Legal (middle l u n h) d ∧
      ∀ (c : Prices) (b : Nat) (f : Nat → Nat),
        Fits c l u n b f ps → Constraints l u n h c b f d := by
  obtain ⟨d,wt,good,bound⟩ := extract r ok
  refine ⟨d, wt, good, ?_⟩
  intro c b f fits i valid
  obtain ⟨inside,win,xs,cert,eq⟩ := Test.certificate r c valid
  have le := Nat.le_trans (Nat.mul_le_mul_left b (bound c i valid)) (fits _ _ _ inside win cert)
  rw [eq, Nat.mul_add b, Nat.mul_left_comm b, Nat.mul_add (mass ps)] at le
  rw [wt, weights]
  exact Nat.le_of_add_le_add_left le

theorem lift (hh : Top l n h) (good : Legal (middle l u n h) d)
    (inc : Increasing f) (ok : Constraints l u n h c b f d) :
    Fits c l u n b f (implement l u n h d) := by
  intro s seen w hs hw cert
  rw [same_mass, Nat.mul_add, Nat.mul_left_comm _ b]
  rcases cover hs hw hh cert c with exactAll | ⟨i,valid,past,all⟩
  · have le := execute (c := c) (s := s) (k := bill c seen) (g := fun _ => 0) good exactAll
    rw [charge_zero, Nat.add_zero] at le
    exact Nat.le_trans (Nat.mul_le_mul_left b le) (Nat.le_add_right ..)
  · have le := Nat.mul_le_mul_left b
      (execute (c := c) (s := s) (k := bill c seen) (g := extra c h (middle l u n h) i) good all)
    rw [Nat.mul_add] at le
    exact Nat.le_trans le (Nat.add_le_add_left
      (Nat.le_trans (ok i valid) (Nat.mul_le_mul_left _ (inc past))) _)

/-- Simultaneous guarantees under arbitrarily many possible price lists
and nondecreasing allowances. The *same* draw weights and actions must
work in all cases. The left side permits any adaptive sound trees. -/
theorem fixed_draws (hv : Inside l u l n) (hh : Top l n h)
    (xs : List Nat) (request : Prices → Nat → (Nat → Nat) → Prop)
    (monotone : ∀ c b f, request c b f → Increasing f) :
    (∃ ps : Mixture, ps.map Prod.fst = xs ∧ 0 < mass ps ∧ Sound l u n ps ∧
      ∀ c b f, request c b f → Fits c l u n b f ps) ↔
    (∃ d : Schedule, d.map Prod.fst = xs ∧ 0 < xs.sum ∧ Legal (middle l u n h) d ∧
      ∀ c b f, request c b f → Constraints l u n h c b f d) := by
  constructor
  · rintro ⟨ps,wt,pos,ok,fits⟩
    have size := (partition hv hh.1).length_eq
    rw [List.length_append] at size
    have r : Ranks l u n h (above u n h).length (middle l u n h).length :=
      ⟨hv, hh, rfl, size.symm⟩
    obtain ⟨d,eq,good,bound⟩ := reduce r ok
    exact ⟨d, eq.trans wt, by rwa [← wt, weights], good,
      fun c b f need => bound c b f (fits c b f need)⟩
  · rintro ⟨d,wt,pos,good,bound⟩
    exact ⟨implement l u n h d, (same_weights ..).trans wt,
      by rwa [same_mass, wt], implement_sound hh good,
      fun c b f need => lift hh good (monotone c b f need) (bound c b f need)⟩

/-- At most k deterministic trees in a finite rational mixture.
Repeated actions can be merged and zero-weight entries dropped. -/
theorem limited (hv : Inside l u l n) (hh : Top l n h) (k : Nat) (inc : Increasing f) :
    (∃ ps : Mixture, ps.length ≤ k ∧ 0 < mass ps ∧ Sound l u n ps ∧ Fits c l u n b f ps) ↔
    (∃ d : Schedule, d.length ≤ k ∧ 0 < (d.map Prod.fst).sum ∧
      Legal (middle l u n h) d ∧ Constraints l u n h c b f d) := by
  constructor
  · rintro ⟨ps,size,pos,ok,fits⟩
    have count := (partition hv hh.1).length_eq
    rw [List.length_append] at count
    have r : Ranks l u n h (above u n h).length (middle l u n h).length :=
      ⟨hv, hh, rfl, count.symm⟩
    obtain ⟨d,eq,good,bound⟩ := reduce r ok
    have same := congrArg List.length eq
    simp only [List.length_map] at same
    exact ⟨d, by rwa [same], by rwa [eq, weights], good, bound c b f fits⟩
  · rintro ⟨d,size,pos,good,bound⟩
    exact ⟨implement l u n h d, by simpa only [implement, List.length_map] using size,
      by rwa [same_mass], implement_sound hh good, lift hh good inc bound⟩

end AsIf.Head.Box.Index.Weighted.Game
