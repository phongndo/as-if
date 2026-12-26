import AsIfReal.Causal
import AsIfReal.BlockMessage

/-!
With q possible tags and only q-1 public labels at a marked position,
the time at which a field must be fixed can change the exact cost.
The receiver reads the entire record after the producer is done. These
are deadlines on the producer, not bounds on decoding latency.
-/

namespace AsIfReal.Causal.Fields

open Fintype (card)

variable {p s t : Nat} (pos : 0 < p)

def field {p : Nat} (hp : 0 < p) : Stage := ⟨p+1,p,Nat.succ_pos _,hp⟩

include pos in
private theorem small (nz : 0 < s) (le : s ≤ p) :
    next (field pos) s = s+1 := by
  have hi : next (field pos) s ≤ s+1 := by
    rw [next_le]
    change s*(p+1) ≤ p*(s+1)
    rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_comm s]
    omega
  have lo : ¬next (field pos) s ≤ s := by
    rw [next_le]
    change ¬s*(p+1) ≤ p*s
    rw [Nat.mul_succ, Nat.mul_comm s]
    omega
  omega

include pos in
private theorem large (gt : p < s) :
    s+2 ≤ next (field pos) s := by
  have lo : ¬next (field pos) s ≤ s+1 := by
    rw [next_le]
    change ¬s*(p+1) ≤ p*(s+1)
    rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_comm s]
    omega
  omega

include pos in
private theorem medium (gt : p < s) (le : s ≤ 2*p) :
    next (field pos) s = s+2 := by
  have hi : next (field pos) s ≤ s+2 := by
    rw [next_le]
    change s*(p+1) ≤ p*(s+2)
    rw [Nat.mul_succ, Nat.mul_add, Nat.mul_comm s]
    omega
  exact le_antisymm hi (large pos gt)

include pos in
theorem immediate_steps (nz : 0 < s) (room : s+t ≤ p+1) :
    demand (List.replicate t (field pos)) s = s+t := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    rw [List.replicate_succ, demand, small pos nz (by omega), ih (by omega) (by omega)]
    omega

include pos in
theorem buffered_steps (gt : p < s) (room : s+2*t ≤ 2*p) :
    demand (List.replicate t (field pos)) s = s+2*t := by
  induction t generalizing s with
  | zero => simp [demand]
  | succ t ih =>
    rw [List.replicate_succ, demand, medium pos gt (by omega), ih (by omega) (by omega)]
    omega

include pos in
theorem buffered_lower (gt : p < s) :
    s+2*t ≤ demand (List.replicate t (field pos)) s := by
  induction t generalizing s with
  | zero => simp [demand]
  | succ t ih =>
    rw [List.replicate_succ, demand]
    have inc := large pos gt
    exact le_trans (by omega : s+2*(t+1) ≤ next (field pos) s + 2*t) (ih (by omega))

/-- No fields can be delayed. Each may depend on all preceding tags. -/
theorem immediate (m : Nat) (short : t ≤ p) :
    Feasible (List.replicate t (field pos)) Unit (Fin m) ↔ t+1 ≤ m := by
  rw [price, Fintype.card_unit, Fintype.card_fin, immediate_steps pos (by decide) (by omega),
    Nat.add_comm 1]

/-- The first tag is already known when the remaining t tags arrive.
The first field can be written at the end. Even one bit is necessary
for the first tag alone. -/
theorem header (m : Nat) (room : 2*(t+1) ≤ p+1) :
    Feasible (List.replicate t (field pos)) (Fin (p+1)) (Fin p × Fin m) ↔ 2 ≤ m := by
  rw [price, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
    buffered_steps pos (Nat.lt_succ_self _) (by omega)]
  constructor
  · intro enough
    by_contra notEnough
    have := Nat.mul_le_mul_left p (show m ≤ 1 by omega)
    rw [Nat.mul_one] at this
    omega
  intro enough
  exact le_trans (by omega : p+1+2*t ≤ p*2) (Nat.mul_le_mul_left p enough)

/-- The sufficient condition on block size in the one-bit construction
is also necessary for every encoder under this output schedule. -/
theorem threshold (t : Nat) :
    Feasible (List.replicate t (field pos)) (Fin (p+1)) (Fin p × Bool) ↔
    2*(t+1) ≤ p+1 := by
  rw [price, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_bool]
  constructor
  · intro ok
    have := (buffered_lower pos (Nat.lt_succ_self p)).trans ok
    omega
  intro room
  rw [buffered_steps pos (Nat.lt_succ_self _) (by omega)]
  omega

/-- Read all t tags before fixing any public label. -/
theorem joint (p t m : Nat) :
    Feasible [] (Fin ((p+1)^t)) (Fin (p^t) × Fin m) ↔ (p+1)^t ≤ p^t*m := by
  rw [feasible_iff, capacity, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin]

/-- A packet can fit in two copies of the label space even when a
single deferred field is insufficient. Split into two groups and use
the missing-symbol bound on each, avoiding enormous powers in proofs. -/
private theorem modest {p n : Nat} (h : 7*n ≤ 2*(p+1)) :
    5*(p+1)^n ≤ 7*p^n := by
  have estimate := BlockMessage.missing p n
  have short := Nat.mul_le_mul_right ((p+1)^n) h
  rw [Nat.mul_assoc, Nat.mul_assoc] at short
  apply Nat.le_of_mul_le_mul_left _ (show 0 < p+1 by omega)
  rw [Nat.mul_left_comm _ 5, Nat.mul_left_comm _ 7]
  omega

theorem bulk {a b : Nat} (left : 7*a ≤ 2*(p+1)) (right : 7*b ≤ 2*(p+1)) :
    (p+1)^(a+b) ≤ p^(a+b) * 2 := by
  have h := Nat.mul_le_mul (modest left) (modest right)
  rw [mul_mul_mul_comm, mul_mul_mul_comm 7, ← pow_add, ← pow_add] at h
  omega

/-- On the binary32 alphabet, even the first infeasible length for the
delayed header still fits with one bit when outputs may be deferred. -/
theorem first_gap :
    let p := 2^23-1
    Feasible [] (Fin ((p+1)^(2^22+1))) (Fin (p^(2^22+1)) × Fin 2) ∧
    ¬Feasible (List.replicate (2^22) (field (by decide : 0 < p))) (Fin (p+1))
      (Fin p × Bool) := by
  intro p
  constructor
  · apply (joint p _ _).mpr
    rw [show 2^22+1 = 2^21+(2^21+1) by decide]
    exact bulk (p := p) (a := 2^21) (b := 2^21+1) (by decide) (by decide)
  intro ok
  exact (show ¬2*(2^22+1) ≤ p+1 by decide) ((threshold (by decide : 0 < p) _).mp ok)

theorem separation :
    Feasible [] (Fin (8^5)) (Fin (7^5) × Fin 2) ∧
    ¬Feasible (List.replicate 4 (field (by decide : 0 < 7))) (Fin 8) (Fin 7 × Bool) := by
  exact ⟨(joint 7 5 2).mpr (by decide), fun h => by
    have := (threshold (by decide : 0 < 7) 4).mp h
    omega⟩

end AsIfReal.Causal.Fields
