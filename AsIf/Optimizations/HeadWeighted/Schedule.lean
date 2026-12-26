import AsIf.Optimizations.HeadWeighted.Game

/-!
Keep the list of natural multiplicities fixed in both directions of
the reduction. An equal-sized sample space, or even an unequal list of
allowed probabilities, need not be enlarged to use this game.
-/

namespace AsIf.Head.Box.Index.Weighted.Game

abbrev Schedule := List (Nat × Action)

def Legal (rows : List Nat) (d : Schedule) :=
  ∀ e ∈ d, e.2.legal rows

def charge (g : Action → Nat) : Schedule → Nat
  | [] => 0
  | (x,a) :: rest => x * g a + charge g rest

def implement (l u : Scores) (n h : Nat) (d : Schedule) : Mixture :=
  d.map fun e => (e.1, e.2.tree l u n h)

variable {l u s : Scores} {n h p q k : Nat} {c : Prices}
  {ps : Mixture} {d : Schedule} {g : Action → Nat}

theorem weights (ps : Mixture) : (ps.map Prod.fst).sum = mass ps := by
  induction ps with
  | nil => rfl
  | cons head tail ih => cases head; simp [mass, ih]

theorem same_weights (l u : Scores) (n h : Nat) (d : Schedule) :
    (implement l u n h d).map Prod.fst = d.map Prod.fst := by
  rw [implement, List.map_map]; rfl

theorem same_mass (l u : Scores) (n h : Nat) (d : Schedule) :
    mass (implement l u n h d) = (d.map Prod.fst).sum := by
  rw [← weights, same_weights]

theorem implement_sound (hh : Top l n h) (good : Legal (middle l u n h) d) :
    Sound l u n (implement l u n h d) := by
  intro e mem
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp mem
  exact Action.sound hh (good a ha)

/-- Extract once. Both the schedule and its probabilities work for every
price vector. The input under test is independent of the draw. -/
theorem extract (r : Ranks l u n h p q) (ok : Sound l u n ps) :
    let rows := middle l u n h
    ∃ d : Schedule, d.map Prod.fst = ps.map Prod.fst ∧ Legal rows d ∧
      ∀ (c : Prices) (i : Test), i.admitted c h rows →
        mass ps * i.base c (bill c (above u n h)) h rows + charge (extra c h rows i) d ≤
          spend c (i.input l u h) ps := by
  induction ps with
  | nil =>
    refine ⟨[], rfl, by simp [Legal], ?_⟩
    intros
    simp [mass, charge, spend, Resume.total]
  | cons head tail ih =>
    obtain ⟨x,t⟩ := head
    obtain ⟨a,good,lower⟩ := represent r (t := t) (ok _ (List.mem_cons_self ..))
    obtain ⟨d,wt,valid,rest⟩ := ih (fun _ mem => ok _ (List.mem_cons_of_mem _ mem))
    refine ⟨(x,a) :: d, by simp [wt], ?_, ?_⟩
    · intro e mem
      rcases List.mem_cons.mp mem with rfl | hd
      · exact good
      · exact valid e hd
    intro c i admitted
    have le := Nat.add_le_add (Nat.mul_le_mul_left x (lower c i admitted)) (rest c i admitted)
    simp only [spend, Resume.total, mass, charge, Nat.add_mul, Nat.mul_add] at le ⊢
    omega

theorem execute (good : Legal (middle l u n h) d)
    (bound : ∀ a : Action, a.legal (middle l u n h) → price c s (a.tree l u n h) ≤ k + g a) :
    spend c s (implement l u n h d) ≤ (d.map Prod.fst).sum * k + charge g d := by
  induction d with
  | nil => simp [implement, spend, Resume.total, charge]
  | cons head tail ih =>
    obtain ⟨x,a⟩ := head
    have le := Nat.add_le_add (Nat.mul_le_mul_left x (bound a (good _ (List.mem_cons_self ..))))
      (ih (fun _ mem => good _ (List.mem_cons_of_mem _ mem)))
    simp only [spend, Resume.total, charge, implement, List.map_cons, List.sum_cons,
      Nat.add_mul, Nat.mul_add] at le ⊢
    omega

theorem charge_zero (d : Schedule) : charge (fun _ => 0) d = 0 := by
  induction d with
  | nil => rfl
  | cons head tail ih => cases head; simp [charge, ih]

end AsIf.Head.Box.Index.Weighted.Game
