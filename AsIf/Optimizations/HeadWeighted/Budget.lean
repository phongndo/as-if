import AsIf.Optimizations.HeadWeighted.Robust

/-!
The lower bound in the reduced game. Price every possible target by
its own probe cost. The resulting sum over the columns is identical
for every permutation, including permutations chosen by adaptive trees.
-/

namespace AsIf.Head.Box.Index.Weighted

/-- A full unsuccessful survey, or a price-weighted target. Both costs
are scaled by the total price of the middle rows. -/
def risk (z : Prices) (h : Nat) (rows : List Nat) :=
  max (bill z rows * (bill z rows - z h)) (triangle z rows)

def reserve (a z : Prices) (h : Nat) (upper rows : List Nat) (f : Nat → Nat) :=
  risk z h rows * f (bill a upper + bill a rows) + (a h * f (bill z upper + z h)) * bill z rows

variable {order rows : List Nat}

theorem completion_sum (c : Prices) (nd : rows.Nodup) (perm : order.Perm rows) :
    bill (fun j => c j * through c j order) rows = triangle c rows := by
  rw [← bill.perm _ perm, ← triangle_perm c perm]
  replace nd := perm.symm.nodup nd
  clear perm
  induction order with
  | nil => rfl
  | cons i tail ih =>
    have fresh := List.nodup_cons.mp nd
    have eq : bill (fun j => c j * through c j (i :: tail)) tail =
        bill (fun j => c j * c i + c j * through c j tail) tail := by
      have same : ∀ j ∈ tail, c j * through c j (i :: tail) =
          c j * c i + c j * through c j tail := by
        intro j mem
        have ne : i ≠ j := by rintro rfl; exact fresh.1 mem
        rw [through, ite_eq_right ne, Nat.mul_add]
      exact Nat.le_antisymm (bill.le fun j m => Nat.le_of_eq (same j m))
        (bill.le fun j m => Nat.le_of_eq (same j m).symm)
    rw [bill, eq, bill.add, bill.mul, ih fresh.2, triangle, through, ite_eq_left rfl,
      Nat.add_zero, Nat.mul_add, Nat.mul_comm (bill ..), Nat.add_assoc]

namespace Game

def leaders (d : Schedule) : Nat := charge (fun | .score => 1 | .scan _ => 0) d

def surveys (d : Schedule) : Nat := charge (fun | .score => 0 | .scan _ => 1) d

theorem count (d : Schedule) : leaders d + surveys d = (d.map Prod.fst).sum := by
  induction d with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨x,act⟩ := head
    cases act <;> simp [leaders, surveys, charge] at ih ⊢ <;> omega

theorem at_floor (c : Prices) (h : Nat) (rows : List Nat) (d : Schedule) :
    charge (extra c h rows .floor) d = leaders d * c h := by
  induction d with
  | nil => exact (Nat.zero_mul _).symm
  | cons head tail ih =>
    obtain ⟨x,act⟩ := head
    cases act <;> simp [leaders, charge, extra, ih, Nat.add_mul] at *

theorem at_leader (c : Prices) (h : Nat) (rows : List Nat) (d : Schedule) :
    charge (extra c h rows .alone) d = surveys d * (bill c rows - c h) := by
  induction d with
  | nil => exact (Nat.zero_mul _).symm
  | cons head tail ih =>
    obtain ⟨x,act⟩ := head
    cases act <;> simp [surveys, charge, extra, ih, Nat.add_mul] at *

variable {d : Schedule} {a z : Prices} {h b : Nat} {f : Nat → Nat} {upper : List Nat}

theorem at_rivals (c : Prices) (h : Nat) (nd : rows.Nodup) (good : Legal rows d) :
    bill (fun j => c j * charge (extra c h rows (.rival j)) d) rows =
      surveys d * triangle c rows := by
  induction d with
  | nil =>
    simp only [surveys, charge, Nat.zero_mul]
    rw [bill.mul, Nat.mul_zero]
  | cons head tail ih =>
    obtain ⟨x,act⟩ := head
    have rest := ih (fun _ mem => good _ (List.mem_cons_of_mem _ mem))
    cases act with
    | score =>
      simp only [surveys, charge, extra, Nat.mul_zero, Nat.zero_add] at rest ⊢
      exact rest
    | scan order =>
      have perm : order.Perm rows := good _ (List.mem_cons_self ..)
      simp only [charge, extra, Nat.mul_add]
      rw [bill.add, rest]
      have price : bill (fun j => c j * (x * through c j order)) rows = triangle c rows * x := by
        simp only [← Nat.mul_assoc, Nat.mul_right_comm (c _) x]
        rw [bill.mul, completion_sum c nd perm]
      rw [price]
      simp only [surveys, charge, Nat.one_mul, Nat.add_mul, Nat.mul_comm x]

theorem survey_budget (ok : Trial a z upper rows h b f d)
    (nd : rows.Nodup) (good : Legal rows d) :
    b * (surveys d * risk z h rows) ≤
      (d.map Prod.fst).sum * f (bill z upper + z h) * bill z rows := by
  unfold risk
  rcases Nat.le_total (triangle z rows) (bill z rows * (bill z rows - z h)) with large | small
  · rw [Nat.max_eq_left large, Nat.mul_left_comm (surveys d), Nat.mul_left_comm b,
      ← at_leader, Nat.mul_comm (bill ..)]
    exact Nat.mul_le_mul_right _ ok.alone
  · rw [Nat.max_eq_right small, ← at_rivals z h nd good, Nat.mul_comm b, ← bill.mul,
      Nat.mul_comm _ (bill ..), ← bill.mul]
    apply bill.le
    intro j mem
    rw [Nat.mul_assoc, Nat.mul_comm _ b]
    exact Nat.mul_le_mul_left _ (ok.rival j mem)

/-- The two price vectors may even be unrelated. No monotonicity
assumption is needed for this implication. -/
theorem necessary (ok : Trial a z upper rows h b f d)
    (nd : rows.Nodup) (good : Legal rows d) (pos : 0 < (d.map Prod.fst).sum) :
    b * (risk z h rows * a h) ≤ reserve a z h upper rows f := by
  have floor := ok.floor
  rw [at_floor] at floor
  have bound := Nat.add_le_add (Nat.mul_le_mul_left (risk z h rows) floor)
    (Nat.mul_le_mul_left (a h) (survey_budget ok nd good))
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [← count d] at bound ⊢
  simp only [reserve, Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm,
    Nat.mul_left_comm] at bound ⊢
  omega

end Game

end AsIf.Head.Box.Index.Weighted
