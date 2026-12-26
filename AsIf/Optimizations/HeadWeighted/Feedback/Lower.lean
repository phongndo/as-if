import AsIf.Optimizations.HeadWeighted.Feedback.Core

/-!
A sharp lower bound for relative excess with integer prices in [1,R]
when no rival beats the leader at its upper endpoint. The adversary
charges R for the low leader or a raised rival, 1 everywhere else.
All tests thus expose a common permutation on the low rival replies.
-/

namespace AsIf.Head.Box.Index.Weighted.Feedback.Integral

open Game

/-- Twice the larger survey loss. Missing every target costs q−1.
Finding an expensive target costs R plus its number of predecessors,
whose mean over targets is (q−1)/2 for every permutation. -/
def twice (R q : Nat) := max (2 * (q - 1)) (2 * R + (q - 1))

/-- Total draw weight of score search and two opposite surveys. -/
def tickets (R q : Nat) := q * twice R q + 2 * R

variable {R h n j a b : Nat} {rows : List Nat} {d : Schedule}

private def marked (R j : Nat) : Prices := fun i => if i = j then R else 1

private theorem marked_through (low : 0 < R) (mem : j ∈ rows) :
    through (marked R j) j rows = through (fun _ => 1) j rows + (R - 1) := by
  induction rows with
  | nil => contradiction
  | cons i tail ih =>
    by_cases eq : i = j
    · simp [through, marked, eq]
      omega
    · have rest := ih ((List.mem_cons.mp mem).resolve_left (Ne.symm eq))
      rw [through, through, ite_eq_right eq, ite_eq_right eq, rest]
      simp [marked, eq, Nat.add_assoc]

private theorem marked_charge (low : 0 < R) (mem : j ∈ rows) (good : Legal rows d) :
    charge (extra (marked R j) h rows (.rival j)) d =
      charge (extra (fun _ => 1) h rows (.rival j)) d + surveys d * (R - 1) := by
  induction d with
  | nil => simp [charge,surveys]
  | cons head tail ih =>
    obtain ⟨x,act⟩ := head
    have rest := ih (fun _ m => good _ (List.mem_cons_of_mem _ m))
    cases act with
    | score => simpa [charge,surveys,extra] using rest
    | scan order =>
      have perm : order.Perm rows := good _ (List.mem_cons_self ..)
      have step := marked_through low (perm.mem_iff.mpr mem)
      simp only [charge,surveys,extra,step,Nat.mul_add,Nat.add_mul,Nat.mul_one] at rest ⊢
      omega

private theorem constant (k : Nat) (xs : List Nat) :
    bill (fun _ => k) xs = xs.length * k := by
  simpa only [Nat.one_mul,bill.unit] using bill.mul (fun _ => 1) k xs

/-- Average over the q possible locations of a single expensive target.
The charge for that target is the unit-price charge plus R−1 exactly
once for each survey, even when the policy would stop on its price. -/
private theorem target_bound (low : 0 < R) (pos : 0 < rows.length)
    (nd : rows.Nodup) (good : Legal rows d) {budget : Nat}
    (rival : ∀ j ∈ rows, b * charge (extra (marked R j) h rows (.rival j)) d ≤ budget) :
    b * (surveys d * (2 * R + (rows.length - 1))) ≤ 2 * budget := by
  let cost := fun j => charge (extra (fun _ => 1) h rows (.rival j)) d
  have sum : bill (fun j => (cost j + surveys d * (R - 1)) * b) rows ≤
      bill (fun _ => budget) rows := by
    apply bill.le
    intro j mem
    have bound := rival j mem
    rw [marked_charge low mem good, Nat.mul_comm b] at bound
    exact bound
  have avg := at_rivals (fun _ => 1) h nd good
  simp only [Nat.one_mul] at avg
  unfold cost at sum
  rw [bill.mul,bill.add,avg,constant,constant] at sum
  have tri := triangle_twice (fun _ => 1) rows
  simp only [Nat.one_mul,bill.unit] at tri
  have identity : rows.length * (2 * R + (rows.length - 1)) =
      2 * (triangle (fun _ => 1) rows + rows.length * (R - 1)) := by
    rw [show 2 * R + (rows.length - 1) = rows.length + 1 + 2 * (R - 1) by omega,
      Nat.mul_add, Nat.mul_add rows.length rows.length, Nat.mul_one, ← tri,
      Nat.mul_left_comm rows.length 2, ← Nat.mul_add]
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.mul_left_comm rows.length b, Nat.mul_left_comm rows.length (surveys d), identity]
  have le := Nat.mul_le_mul_left 2 sum
  simp only [Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] at le ⊢
  exact le

private theorem combine (low : 0 < R) (pos : 0 < rows.length)
    (nd : rows.Nodup) (good : Legal rows d) (mass : 0 < (d.map Prod.fst).sum)
    (floor : b * (leaders d * R) ≤ (d.map Prod.fst).sum * (a * rows.length))
    (alone : b * (surveys d * (rows.length - 1)) ≤ (d.map Prod.fst).sum * a)
    (rival : ∀ j ∈ rows, b * charge (extra (marked R j) h rows (.rival j)) d ≤
      (d.map Prod.fst).sum * a) :
    b * (R * twice R rows.length) ≤ a * tickets R rows.length := by
  have survey : b * (surveys d * twice R rows.length) ≤ 2 * ((d.map Prod.fst).sum * a) := by
    unfold twice
    rcases Nat.le_total (2 * (rows.length - 1)) (2 * R + (rows.length - 1)) with le | ge
    · rw [Nat.max_eq_right le]
      exact target_bound low pos nd good rival
    · rw [Nat.max_eq_left ge,Nat.mul_left_comm (surveys d),Nat.mul_left_comm b]
      exact Nat.mul_le_mul_left _ alone
  have bound := Nat.add_le_add (Nat.mul_le_mul_left (twice R rows.length) floor)
    (Nat.mul_le_mul_left R survey)
  apply Nat.le_of_mul_le_mul_left _ mass
  rw [← Game.count d] at bound ⊢
  simp only [tickets,Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    at bound ⊢
  omega

variable {l u : Scores} {ps : Draws}

private def tariff (R h : Nat) (l : Scores) (i : Nat) (x : Int) :=
  if i = h then if x = l i then R else 1 else if x = l i then 1 else R

/-- The hard price vector depends on the score row but never on the
private draw. Each price depends only on the score at the same index. -/
theorem lower (hv : Inside l u l n) (hh : Top l n h) (empty : above u n h = [])
    (pos : 0 < (rivals l u n h).length) (low : 0 < R)
    (ok : Guarantee (fun _ => 1) (fun _ => R) l u n b (fun k => a * k) ps) :
    let q := (rivals l u n h).length
    b * (R * twice R q) ≤ a * tickets R q := by
  let rows := rivals l u n h
  have rank : Ranks l u n h 0 rows.length := ⟨hv,hh,by simp [empty],by simp [rows]⟩
  have valid (s : Scores) : Between (fun _ => 1) (fun _ => R)
      (fun i => tariff R h l i (s i)) := by
    intro i
    dsimp only [tariff]
    split <;> split <;> omega
  obtain ⟨d,wt,good,check⟩ := test_prices rank ok (tariff R h l) (fun s _ => valid s)
  have eq : middle l u n h = rows := by simp [middle,rows,empty]
  rw [eq] at good check
  have diff : l h ≠ u h := by
    intro fixed
    have nil : rows = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro i mem
      have hit : i ∈ above u n h := by
        simpa [above,rows,mem_rivals,fixed] using mem
      rw [empty] at hit
      contradiction
    exact Nat.ne_of_gt pos (congrArg List.length nil)
  refine combine (d := d) (h := h) low pos (rivals_nodup ..) good (by rw [wt]; exact ok.1)
    ?_ ?_ ?_
  · have base : bill (fun i => tariff R h l i (l i)) rows = rows.length := by
      have same (i) (mem : i ∈ rows) : tariff R h l i (l i) = 1 := by
        simp [tariff,(mem_rivals.mp mem).2.1]
      rw [← bill.unit]
      exact Nat.le_antisymm (bill.le fun i m => Nat.le_of_eq (same i m))
        (bill.le fun i m => Nat.le_of_eq (same i m).symm)
    have bound := check .floor trivial
    simp only [Test.input,at_floor,Test.base,empty,bill,Nat.zero_add,base] at bound
    simpa [tariff] using bound
  · have same : (fun i => tariff R h l i (high l u h h i)) = (fun _ => 1) := by
      funext i
      by_cases e : i = h
      · subst i
        simp [tariff,high,Ne.symm diff]
      · simp [tariff,high,e]
    have bound := check .alone
    simp only [Test.input,same] at bound
    simp only [Test.admitted,at_leader,Test.base,empty,Nat.mul_one,bill.unit,List.length_nil,
      Nat.zero_add] at bound
    exact bound pos
  · intro j mem
    obtain ⟨lt,ne,win⟩ := mem_rivals.mp mem
    have moved : l j ≠ u j := by
      intro fixed
      exact hh.2 j lt (by rwa [fixed])
    have same : (fun i => tariff R h l i (high l u h j i)) = marked R j := by
      funext i
      by_cases e : i = h
      · subst i
        simp [tariff,marked,high,Ne.symm diff,Ne.symm ne]
      by_cases e' : i = j
      · subst i
        simp [tariff,marked,high,ne,Ne.symm moved]
      · simp [tariff,marked,high,e,e']
    have bound := check (.rival j) mem
    simp only [Test.input,same] at bound
    simp only [Test.base,empty,bill,Nat.zero_add] at bound
    simpa [marked,Ne.symm ne] using bound

end AsIf.Head.Box.Index.Weighted.Feedback.Integral
