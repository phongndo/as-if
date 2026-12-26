import AsIf.Optimizations.HeadRivals

/-!
A second policy for finding an index. Scan the rivals of the strongest
lower endpoint h. If none beats that endpoint, h wins without a probe.
Otherwise a single score may settle the contest. If both tests fail,
read the remaining rivals and keep the best score seen.
-/

namespace AsIf.Head.Box

def Tree.cost (p : Tree) (s : Scores) := (p.run s).2.length

@[simp] theorem Tree.cost_probe (i : Nat) (next : Int → Tree) (s : Scores) :
    (Tree.probe i next).cost s = (next (s i)).cost s + 1 := by
  simp [cost, run]

@[simp] theorem Tree.cost_leaf (i : Nat) (a : Int) (s : Scores) :
    (Tree.leaf i a).cost s = 0 := rfl

namespace Survey

/-- Only the index field of each leaf is observable. -/
def finish (j : Nat) (a : Int) : List Nat → Tree
  | [] => .leaf j 0
  | i :: rest => .probe i fun b =>
    if wins b i a j then finish i b rest else finish j a rest

def scan (l u : Scores) (n h : Nat) : List Nat → Tree
  | [] => .leaf h 0
  | i :: rest => .probe i fun a =>
    if wins a i (l h) h then
      if Dominates u n i a then .leaf i 0
      else .probe h fun b =>
        if Dominates u n h b then .leaf h 0
        else if wins a i b h then finish i a rest else finish h b rest
    else scan l u n h rest

variable {l u s : Scores} {n h w i j : Nat} {rows : List Nat}

private theorem finish_eq (hw : Top s n w) (hj : j < n)
    (valid : ∀ i ∈ rows, i < n) (live : w = j ∨ w ∈ rows) :
    ((finish j (s j) rows).run s).1.1 = w := by
  induction rows generalizing j with
  | nil => simpa [finish, Tree.run] using (live.resolve_right (by simp)).symm
  | cons i tail ih =>
    have hi := valid i (by simp)
    have ok (k : Nat) (hk : k ∈ tail) := valid k (List.mem_cons_of_mem i hk)
    simp only [finish, Tree.run]
    simp only [List.mem_cons] at live
    split
    · rename_i ahead
      refine ih hi ok ?_
      rcases live with rfl | post
      · exact False.elim ((hw.2 i hi) ahead)
      · exact post
    · rename_i behind
      refine ih hj ok ?_
      rcases live with rfl | rfl | later
      · exact .inl rfl
      · have lead := hw.2 j hj
        unfold Leads wins at *
        omega
      · exact .inr later

theorem scan_eq (hs : Inside l u s n) (hw : Top s n w) (hh : h < n)
    (valid : ∀ i ∈ rows, i < n) (live : w = h ∨ w ∈ rows) :
    ((scan l u n h rows).run s).1.1 = w := by
  induction rows with
  | nil => simpa [scan, Tree.run] using (live.resolve_right (by simp)).symm
  | cons i tail ih =>
    have hi := valid i (by simp)
    have ok (k : Nat) (hk : k ∈ tail) := valid k (List.mem_cons_of_mem i hk)
    have ub (k : Nat) (r : k < n) := (hs k r).2
    simp only [scan, Tree.run]
    simp only [List.mem_cons] at live
    split
    · split
      · rename_i d
        exact (d.top hi (Int.le_refl _) ub).unique hw
      · simp only [Tree.run]
        split
        · rename_i d
          exact (d.top hh (Int.le_refl _) ub).unique hw
        · split
          · rename_i ahead
            refine finish_eq hw hi ok ?_
            exact live.resolve_left fun eq => (hw.2 i hi) (eq.symm ▸ ahead)
          · rename_i behind
            refine finish_eq hw hh ok ?_
            rcases live with rfl | rfl | later
            · exact .inl rfl
            · have lead := hw.2 h hh
              unfold Leads wins at *
              omega
            · exact .inr later
    · rename_i weak
      refine ih ok ?_
      rcases live with rfl | rfl | later
      · exact .inl rfl
      · have lead := hw.2 h hh
        have := hs h hh
        unfold Leads wins at *
        omega
      · exact .inr later

private theorem finish_cost (j : Nat) (a : Int) (rows : List Nat) :
    (finish j a rows).cost s = rows.length := by
  induction rows generalizing j a with
  | nil => rfl
  | cons i is ih =>
    simp only [finish, Tree.cost_probe, List.length_cons]
    split <;> rw [ih]

theorem scan_cost (l u : Scores) (n h : Nat) (rows : List Nat) :
    (scan l u n h rows).cost s ≤ rows.length + 1 := by
  induction rows with
  | nil => exact Nat.zero_le _
  | cons i rest ih =>
    simp only [scan, Tree.cost_probe, List.length_cons]
    split
    · split
      · simp
      · rw [Tree.cost_probe]
        split
        · simp
        · split <;> simp [finish_cost]
    · omega

theorem all_weak (weak : ∀ i ∈ rows, ¬ wins (s i) i (l h) h) :
    (scan l u n h rows).cost s = rows.length := by
  induction rows with
  | nil => rfl
  | cons i tail ih =>
    rw [scan, Tree.cost_probe, ite_eq_right (weak i (by simp)), ih]
    · rfl
    · exact fun j hj => weak j (List.mem_cons_of_mem _ hj)

/-- A winning first rival settles the result with one probe. -/
theorem first (strong : Dominates u n i (s i)) (ahead : wins (s i) i (l h) h) :
    (scan l u n h (i :: rows)).cost s = 1 := by
  simp [scan, ahead, strong]

/-- If h settles the answer, scanning through *any* one rival whose
score challenges the lower endpoint suffices, plus the probe of h. -/
theorem through (strong : Dominates u n h (s h))
    (ahead : wins (s i) i (l h) h) (left right : List Nat) :
    (scan l u n h (left ++ i :: right)).cost s ≤ left.length + 2 := by
  induction left with
  | nil =>
    simp only [List.nil_append, scan, Tree.cost_probe, ahead, ↓reduceIte]
    split <;> simp [strong]
  | cons j tail ih =>
    simp only [List.cons_append, List.length_cons, scan, Tree.cost_probe]
    split
    · split <;> simp [strong]
    · omega

end Survey
end AsIf.Head.Box
