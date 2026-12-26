import AsIf.Optimizations.HeadWeighted.Support

/-!
The price of each row is fixed but unknown, even after a probe. All
vectors in a product of intervals are possible. The two special vectors
agree on the cheapest prices for all compulsory rows. One makes score
search expensive, the other makes the surveys expensive.
-/

namespace AsIf.Head.Box.Index.Weighted

def Between (lo hi c : Prices) := ∀ i, lo i ≤ c i ∧ c i ≤ hi i

/-- Expensive leader and cheap rivals. -/
def leaderMax (lo hi : Prices) (h : Nat) : Prices := fun i => if i = h then hi i else lo i

/-- Cheap leader and expensive middle rows. -/
def rivalsMax (lo hi : Prices) (rows : List Nat) : Prices :=
  fun i => if i ∈ rows then hi i else lo i

variable {l u : Scores} {n h : Nat} {lo hi c : Prices}

theorem leaderMax.valid (valid : ∀ i, lo i ≤ hi i) (h : Nat) :
    Between lo hi (leaderMax lo hi h) := by
  intro i
  unfold leaderMax
  split <;> simp [valid i]

theorem rivalsMax.valid (valid : ∀ i, lo i ≤ hi i) (rows : List Nat) :
    Between lo hi (rivalsMax lo hi rows) := by
  intro i
  unfold rivalsMax
  split <;> simp [valid i]

theorem through_mono {xs : List Nat} {a b : Prices} (j : Nat)
    (le : ∀ i ∈ xs, a i ≤ b i) : through a j xs ≤ through b j xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons i xs ih =>
    rw [through, through]
    apply Nat.add_le_add (le i (List.mem_cons_self ..))
    split
    · exact Nat.le_refl _
    · exact ih (fun _ h => le _ (List.mem_cons_of_mem _ h))

namespace Game

/-- The floor inequality from a, and all raised inequalities from z.
The leader-alone inequality is automatic when z h exceeds the survey
price. The same legal actions and weights must satisfy all inequalities. -/
structure Trial (a z : Prices) (upper rows : List Nat) (h b : Nat) (f : Nat → Nat)
    (d : Schedule) : Prop where
  floor : b * charge (extra a h rows .floor) d ≤
    (d.map Prod.fst).sum * f (bill a upper + bill a rows)
  alone : b * charge (extra z h rows .alone) d ≤
    (d.map Prod.fst).sum * f (bill z upper + z h)
  rival : ∀ j ∈ rows, b * charge (extra z h rows (.rival j)) d ≤
    (d.map Prod.fst).sum * f (bill z upper + z h)

variable {a z : Prices} {b : Nat} {f : Nat → Nat} {d : Schedule}

theorem combine (first : Constraints l u n h a b f d) (last : Constraints l u n h z b f d) :
    Trial a z (above u n h) (middle l u n h) h b f d := by
  refine ⟨first .floor trivial, ?_, fun j mem => last (.rival j) mem⟩
  by_cases small : z h ≤ bill z (middle l u n h)
  · exact last .alone small
  · have empty : extra z h (middle l u n h) .alone = fun _ => 0 := by
      funext action
      cases action <;> simp [extra, Nat.sub_eq_zero_of_le (Nat.le_of_not_ge small)]
    rw [empty, charge_zero, Nat.mul_zero]
    exact Nat.zero_le _

theorem charge_mono {rows : List Nat} {g g' : Action → Nat}
    (good : Legal rows d) (le : ∀ i : Action, i.legal rows → g i ≤ g' i) :
    charge g d ≤ charge g' d := by
  induction d with
  | nil => exact Nat.le_refl _
  | cons head tail ih =>
    obtain ⟨x,i⟩ := head
    exact Nat.add_le_add (Nat.mul_le_mul_left x (le i (good _ (List.mem_cons_self ..))))
      (ih (fun _ mem => good _ (List.mem_cons_of_mem _ mem)))

/-- For the floor, all extra cost is at h. For a raised input,
the only extra costs are prefixes of a permutation of the middle rows
or a whole survey minus the price of h. These vary in opposite directions. -/
theorem transfer (ok : Trial a z (above u n h) (middle l u n h) h b f d)
    (good : Legal (middle l u n h) d) (inc : Increasing f)
    (first : bill a (above u n h) + bill a (middle l u n h) ≤
      bill c (above u n h) + bill c (middle l u n h))
    (last : bill z (above u n h) + z h ≤ bill c (above u n h) + c h)
    (leader : z h ≤ c h ∧ c h ≤ a h) (mid : ∀ i ∈ middle l u n h, c i ≤ z i) :
    Constraints l u n h c b f d := by
  intro i valid
  cases i with
  | floor =>
    refine Nat.le_trans (Nat.mul_le_mul_left _ (charge_mono good ?_))
      (Nat.le_trans ok.floor (Nat.mul_le_mul_left _ (inc first)))
    rintro (_ | order) _
    · exact leader.2
    · exact Nat.le_refl _
  | alone =>
    refine Nat.le_trans (Nat.mul_le_mul_left _ (charge_mono good ?_))
      (Nat.le_trans ok.alone (Nat.mul_le_mul_left _ (inc last)))
    rintro (_ | order) _
    · exact Nat.le_refl _
    · have := bill.le mid
      rw [extra, extra]
      omega
  | rival j =>
    refine Nat.le_trans (Nat.mul_le_mul_left _ (charge_mono good ?_))
      (Nat.le_trans (ok.rival j valid) (Nat.mul_le_mul_left _ (inc last)))
    rintro (_ | order) perm
    · exact Nat.le_refl _
    · change order.Perm _ at perm
      exact through_mono j fun _ mem => mid _ (perm.mem_iff.mp mem)

end Game

end AsIf.Head.Box.Index.Weighted
