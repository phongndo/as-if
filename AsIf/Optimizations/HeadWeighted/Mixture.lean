import AsIf.Optimizations.HeadWeighted.Budget

/-!
A matching construction. Take one score search with mass x and rotate
one fixed survey, assigning its starts in proportion to the largest
possible middle prices. No chosen order depends on an observed price.
-/

namespace AsIf.Head.Box.Index.Weighted.Game

def cycles (z : Prices) (y : Nat) : List Nat → List Nat → Schedule
  | [], _ => []
  | i :: tail, back =>
    (y * z i, .scan (i :: (tail ++ back))) :: cycles z y tail (back ++ [i])

variable {a z : Prices} {h b x y : Nat} {upper rows : List Nat} {f : Nat → Nat}

namespace cycles

theorem length (z : Prices) (y : Nat) (front back : List Nat) :
    (cycles z y front back).length = front.length := by
  induction front generalizing back with
  | nil => rfl
  | cons _ _ ih => rw [cycles, List.length_cons, List.length_cons, ih]

theorem weight (z : Prices) (y : Nat) (front back : List Nat) :
    ((cycles z y front back).map Prod.fst).sum = y * bill z front := by
  induction front generalizing back with
  | nil => simp [cycles, bill]
  | cons _ _ ih => rw [cycles, List.map_cons, List.sum_cons, bill, ih, Nat.mul_add]

theorem cost (z : Prices) (y : Nat) (g : Action → Nat) (front back : List Nat) :
    charge g (cycles z y front back) =
      y * spin z (fun r => g (.scan r)) front back := by
  induction front generalizing back with
  | nil => simp [cycles, charge, spin]
  | cons _ _ ih => rw [cycles, charge, ih, spin, Nat.mul_add, Nat.mul_assoc]

theorem legal {front back : List Nat} (perm : (front ++ back).Perm rows) (z : Prices) (y : Nat) :
    Legal rows (cycles z y front back) := by
  induction front generalizing back with
  | nil => intro _ mem; contradiction
  | cons i tail ih =>
    intro entry mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact perm
    · refine ih (back := back ++ [i]) ?_ entry later
      rw [← List.append_assoc]
      exact (List.perm_append_singleton i _).trans perm

end cycles

def mix (z : Prices) (rows : List Nat) (x y : Nat) : Schedule :=
  (x,.score) :: cycles z y rows []

theorem mix_weight (z : Prices) (rows : List Nat) (x y : Nat) :
    ((mix z rows x y).map Prod.fst).sum = x + y * bill z rows := by
  rw [mix, List.map_cons, List.sum_cons, cycles.weight]

theorem mix_legal (z : Prices) (rows : List Nat) (x y : Nat) :
    Legal rows (mix z rows x y) := by
  intro e mem
  rcases List.mem_cons.mp mem with rfl | rest
  · trivial
  · exact cycles.legal (front := rows) (back := []) (by simp) z y _ rest

theorem mix_trial (nd : rows.Nodup)
    (low : b * (x * a h) ≤ (x + y * bill z rows) * f (bill a upper + bill a rows))
    (high : b * (y * risk z h rows) ≤ (x + y * bill z rows) * f (bill z upper + z h)) :
    Trial a z upper rows h b f (mix z rows x y) := by
  constructor <;> rw [mix_weight]
  · simpa only [mix, charge, cycles.cost, extra, spin.constant, Nat.mul_zero, Nat.add_zero]
      using low
  · rw [mix, charge, cycles.cost]
    simp only [extra, Nat.mul_zero, Nat.zero_add, spin.constant]
    exact Nat.le_trans (Nat.mul_le_mul_left b
      (Nat.mul_le_mul_left y (Nat.le_max_left ..))) high
  · intro j mem
    rw [mix, charge, cycles.cost]
    simp only [extra, Nat.mul_zero, Nat.zero_add, spin.equal z nd mem]
    exact Nat.le_trans (Nat.mul_le_mul_left b
      (Nat.mul_le_mul_left y (Nat.le_max_right ..))) high

/-- Natural multiplicities avoid division by total price or total risk.
If all surveys are free of *excess*, select one of them outright. -/
def plan (a z : Prices) (h : Nat) (upper rows : List Nat) (f : Nat → Nat) : Schedule :=
  if bill z rows = 0 then [(1,.scan rows)]
  else if a h = 0 then [(1,.score)]
  else mix z rows (risk z h rows * f (bill a upper + bill a rows))
    (a h * f (bill z upper + z h))

theorem plan_length (a z : Prices) (h : Nat) (upper rows : List Nat) (f : Nat → Nat) :
    (plan a z h upper rows f).length ≤ rows.length + 1 := by
  unfold plan
  split
  · simp
  split
  · simp
  simp [mix, cycles.length]

theorem through_le (c : Prices) (j : Nat) (xs : List Nat) :
    through c j xs ≤ bill c xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons i tail ih =>
    rw [through, bill]
    apply Nat.add_le_add_left
    split
    · exact Nat.zero_le _
    · exact ih

/-- These multiplicities meet all the inequalities. Every nonfree case
has positive total mass because the assumed allowance can pay the risk. -/
theorem sufficient (nd : rows.Nodup) (den : 0 < b)
    (room : b * (risk z h rows * a h) ≤ reserve a z h upper rows f) :
    let d := plan a z h upper rows f
    Legal rows d ∧ 0 < (d.map Prod.fst).sum ∧ Trial a z upper rows h b f d := by
  dsimp only [plan]
  split
  · rename_i free
    refine ⟨?_, by simp, ?_⟩
    · intro e mem
      rw [List.mem_singleton.mp mem]
      exact List.Perm.refl _
    · have empty (j : Nat) : through z j rows = 0 := by
        have := through_le z j rows
        omega
      constructor <;> simp [extra, charge, free, empty]
  rename_i priced
  split
  · rename_i free
    refine ⟨?_, by simp, ?_⟩
    · intro e mem
      rw [List.mem_singleton.mp mem]
      trivial
    · constructor <;> simp [extra, charge, free]
  rename_i paid
  refine ⟨mix_legal z rows _ _, ?_, mix_trial nd ?_ ?_⟩
  · rw [mix_weight]
    have pos : 0 < risk z h rows :=
      Nat.lt_of_lt_of_le (triangle_pos z (Nat.pos_of_ne_zero priced)) (Nat.le_max_right ..)
    exact Nat.lt_of_lt_of_le (Nat.mul_pos den (Nat.mul_pos pos (Nat.pos_of_ne_zero paid))) room
  · rw [Nat.mul_right_comm (risk z h rows), ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ room
  · rw [Nat.mul_comm (a h * _) (risk ..), ← Nat.mul_assoc (risk ..), ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ room

end AsIf.Head.Box.Index.Weighted.Game
