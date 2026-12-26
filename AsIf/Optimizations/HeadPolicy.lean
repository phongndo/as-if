import AsIf.Optimizations.HeadSurvey

/-!
A distribution over deterministic trees fixed before the scores are
revealed. Natural multiplicities encode exact rational probabilities.
The policy has at most three support points, independent of box size.
Only calls to the exact score oracle count.
-/

namespace AsIf.Head.Box.Index

abbrev Mixture := List (Nat × Tree)

def mass : Mixture → Nat
  | [] => 0
  | (a,_) :: ps => a + mass ps

def work (s : Scores) : Mixture → Nat
  | [] => 0
  | (a,p) :: ps => a * p.cost s + work s ps

def Sound (l u : Scores) (n : Nat) (ps : Mixture) :=
  ∀ entry ∈ ps, entry.2.IndexSound l u n

/-- Two bounds on the excess work of the two surveys together.
The first accounts for no challenger, the second for a challenger
found by scanning in opposite directions. -/
def excess (m : Nat) : Nat := max (2 * (m-1)) (m+1)

def weight (m : Nat) := m * excess m

def count (l u : Scores) (n : Nat) := (rivals l u n (best l n)).length

/-- If one rival could settle the result alone, try it first.
Otherwise use opposite orders to bound the cost of reaching a challenger. -/
def order (h k : Nat) (rows : List Nat) (back : Bool) :=
  if k = h then (if back then rows.reverse else rows) else k :: rows.erase k

def policy (l u : Scores) (n : Nat) : Mixture :=
  let h := best l n
  let rows := rivals l u n h
  let survey := fun back => Survey.scan l u n h (order h (best u n) rows back)
  if rows.isEmpty then [(2, .leaf h 0)]
  else [(weight rows.length, search n l u n), (1, survey false), (1, survey true)]

variable {l u s : Scores} {n h k w : Nat} {rows seen : List Nat}

private theorem perm (hk : k = h ∨ k ∈ rows) (back : Bool) :
    (order h k rows back).Perm rows := by
  unfold order
  split
  · cases back <;> simp
  · exact (List.perm_cons_erase (hk.resolve_left ‹_›)).symm

private theorem key (hl : Inside l u s n) (hn : 0 < n) :
    best u n = best l n ∨ best u n ∈ rivals l u n (best l n) :=
  winner_mem (s := u) (fun i hi => ⟨Int.le_trans (hl i hi).1 (hl i hi).2, Int.le_refl _⟩)
    (best_top u hn) (best_top l hn).1

theorem policy_mass (l u : Scores) (n : Nat) :
    mass (policy l u n) = weight (count l u n) + 2 := by
  unfold policy count
  dsimp only
  split
  · rename_i empty
    rw [List.isEmpty_iff.mp empty]
    rfl
  · rfl

theorem policy_sound (l u : Scores) (hn : 0 < n) :
    Sound l u n (policy l u n) := by
  intro p hp s hs
  let h := best l n
  let k := best u n
  let rows := rivals l u n h
  have hh := best_top l hn
  have hw := best_top s hn
  have live : best s n = h ∨ best s n ∈ rows := winner_mem hs hw hh.1
  have ok (back : Bool) : Top s n
      ((Survey.scan l u n h (order h k rows back)).run s).1.1 := by
    have permuted := perm (key hs hn) back
    rw [Survey.scan_eq hs hw hh.1
      (fun _ mem => (mem_rivals.mp (permuted.mem_iff.mp mem)).1)
      (live.imp_right permuted.mem_iff.mpr)]
    exact hw
  unfold policy at hp
  dsimp only at hp
  split at hp
  · rename_i empty
    have eq : rows = [] := List.isEmpty_iff.mp empty
    have e := live.resolve_right (by simp [eq])
    simp only [List.mem_singleton] at hp
    subst p
    change Top s n h
    rw [← e]
    exact hw
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact (search_sound l u hn s hs).1
    · exact ok false
    · exact ok true

theorem survey_pair (hs : Inside l u s n) (hw : Top s n w)
    (cert : IndexCertificate l u s n [w] w) (hh : Top l n h)
    (rows : List Nat) :
    let probe := fun b => (Survey.scan l u n h (order h (best u n) rows b)).cost s
    probe false + probe true ≤ excess rows.length + 2 := by
  obtain ⟨strong, k⟩ := single hs hw cert
  dsimp only
  rw [k]
  clear k
  by_cases e : w = h
  · subst w
    simp only [order, ↓reduceIte, Bool.false_eq_true]
    by_cases positive : ∃ i ∈ rows, wins (s i) i (l h) h
    · obtain ⟨i, mem, ahead⟩ := positive
      obtain ⟨left, right, rfl⟩ := List.append_of_mem mem
      have a := Survey.through strong ahead left right
      have b := Survey.through strong ahead right.reverse left.reverse
      rw [List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append]
      simp only [List.length_append, List.length_cons, List.length_reverse, excess] at *
      omega
    · have weak : ∀ i ∈ rows, ¬ wins (s i) i (l h) h := fun i mem a => positive ⟨i,mem,a⟩
      rw [Survey.all_weak weak, Survey.all_weak (fun j mem => weak j (List.mem_reverse.mp mem)),
        List.length_reverse]
      unfold excess
      omega
  · have lead := hw.2 h hh.1
    have bound := hs h hh.1
    have win : wins (s w) w (l h) h := by unfold Leads wins at *; omega
    simp [order, e, Survey.first strong win]

private theorem policy_cost (hs : Inside l u s n) (hw : Top s n w)
    (cert : IndexCertificate l u s n seen w) (hh : Top l n h)
    (eq : rows = rivals l u n h) (hk : best u n = h ∨ best u n ∈ rows) :
    let m := rows.length
    let a := (search n l u n).cost s
    let b := fun back => (Survey.scan l u n h (order h (best u n) rows back)).cost s
    weight m * a + (b false + b true) ≤ (weight m + 2 + excess m) * seen.length := by
  have hn := Nat.zero_lt_of_lt hw.1
  have bounds := index_bound hs hw cert
  have ordered (back : Bool) := perm hk back
  dsimp only
  by_cases read : w ∈ seen
  · have distinct := (optimal hs hn (search_sound l u hn)).1
    have sub : w :: seen ⊆ seen := List.cons_subset.mpr ⟨read, List.Subset.refl _⟩
    have primary : (search n l u n).cost s ≤ seen.length :=
      distinct.length_le_of_subset (bounds.1.trans sub)
    rw [Nat.add_assoc, Nat.add_mul]
    apply Nat.add_le_add (Nat.mul_le_mul_left _ primary)
    by_cases short : seen = [w]
    · subst seen
      rw [List.length_singleton, Nat.mul_one, Nat.add_comm 2]
      exact survey_pair hs hw cert hh rows
    have two : 2 ≤ seen.length := by
      cases seen with
      | nil => simp at read
      | cons i rest =>
        cases rest with
        | nil => simp_all
        | cons => simp
    have late (back : Bool) := Survey.scan_cost (s := s) l u n h (order h (best u n) rows back)
    have first := late false
    have second := late true
    rw [(ordered false).length_eq] at first
    rw [(ordered true).length_eq] at second
    apply Nat.le_trans _ (Nat.mul_le_mul_left _ two)
    unfold excess
    omega
  · obtain ⟨_, sub, weak⟩ := omitted hs hw hh cert read
    rw [← eq] at sub weak
    have small : rows.length ≤ seen.length :=
      (eq.symm ▸ rivals_nodup l u n h).length_le_of_subset sub
    have cheap (back : Bool) :
        (Survey.scan l u n h (order h (best u n) rows back)).cost s = rows.length :=
      (Survey.all_weak (fun i mem => weak i ((ordered back).mem_iff.mp mem))).trans
        (ordered back).length_eq
    rw [cheap false, cheap true]
    have primary : (search n l u n).cost s ≤ seen.length + 1 := bounds.2
    apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ primary) (Nat.add_le_add small small))
    rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.add_mul, Nat.two_mul]
    have extra : weight rows.length ≤ excess rows.length * seen.length := by
      rw [weight, Nat.mul_comm]
      exact Nat.mul_le_mul_left _ small
    omega

/-- For a nonempty box let m be the number of rivals and d be
`excess m`. The expected number of exact probes is at most
`(1 + d/(m*d+2)) * K` for *any* index certificate of size K.
The integer inequality also covers K = 0 without division. -/
theorem upper (hs : Inside l u s n) (hw : Top s n w)
    (cert : IndexCertificate l u s n seen w) :
    let ps := policy l u n
    work s ps ≤ (mass ps + excess (count l u n)) * seen.length := by
  have hn := Nat.zero_lt_of_lt hw.1
  dsimp only
  rw [policy_mass]
  unfold policy
  dsimp only
  split
  · simp [work]
  · simp only [work, Nat.one_mul, Nat.add_zero]
    exact policy_cost hs hw cert (best_top l hn) rfl (key hs hn)

end AsIf.Head.Box.Index
