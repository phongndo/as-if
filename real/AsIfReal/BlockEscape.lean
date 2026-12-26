import AsIfReal.BlockMessage

/-!
A small explicit encoder for a nonempty marked block. It uses one
private bit, never emits a zero public field and does not materialize
a packet-wide integer. Any zero position and absent small positive
tag will work. Thus an implementation may choose the first of each.
-/

namespace AsIfReal.BlockMessage.Escape

open Fintype (card)

variable {t q : Nat}

abbrev Group (t : Nat) := Fin t → Nat

def Fits (q : Nat) (x : Group t) : Prop := ∀ i, x i < q

def Public (q : Nat) (x : Group t) : Prop := ∀ i, 0 < x i ∧ x i < q

/-- At least one of the first t+1 symbols is absent. -/
theorem absent (x : Group t) (j : Fin t) (zero : x j = 0) :
    ∃ c, 0 < c ∧ c ≤ t ∧ ∀ i, x i ≠ c := by
  by_contra none
  have all (c : Fin (t+1)) : ∃ i, x i = c.val := by
    by_cases h : c.val = 0
    · exact ⟨j, zero.trans h.symm⟩
    by_contra no
    exact none ⟨c.val, by omega, by omega, fun i hi => no ⟨i,hi⟩⟩
  choose f eq using all
  have inj : Function.Injective f := by
    intro a b h
    exact Fin.ext ((eq a).symm.trans ((congrArg x h).trans (eq b)))
  have bad := Fintype.card_le_of_injective _ inj
  simp at bad

def replace (c u : Nat) := if u = 0 then c else u

def escaped (z j : Fin t) (c : Nat) (x : Group t) : Group t := fun i =>
  if i = z then j.val * (t+1) + c
  else replace c (if i = j then x z else x i)

/-- z is the first marked position. Its original value can move to j.
For a valid header the quotient recovers j, the remainder recovers c. -/
def decode (z : Fin t) (labels : Group t) (bit : Bool) : Group t := fun i =>
  if bit then
    if h : labels z / (t+1) < t then
      let j : Fin t := ⟨labels z / (t+1), h⟩
      let c := labels z % (t+1)
      let u := if i = z then labels j else labels i
      if i = j ∨ u = c then 0 else u
    else 0
  else labels i

theorem in_range (z j : Fin t) (x : Group t) (bound : Fits q x)
    (room : t*(t+1) ≤ q) {c : Nat} (pos : 0 < c) (small : c ≤ t) :
    Public q (escaped z j c x) := by
  have lt : j.val*(t+1) + c < q := by
    apply lt_of_lt_of_le _ (le_trans (Nat.mul_le_mul_right (t+1) j.isLt) room)
    rw [Nat.succ_mul]
    omega
  intro i
  have := bound i
  have := bound z
  unfold escaped replace
  split_ifs <;> omega

theorem left_inverse (z j : Fin t) (x : Group t) (zero : x j = 0)
    {c : Nat} (small : c ≤ t) (gone : ∀ i, x i ≠ c) :
    decode z (escaped z j c x) true = x := by
  have head : escaped z j c x z = j.val * (t+1) + c := by simp [escaped]
  have div : escaped z j c x z / (t+1) = j.val := by
    rw [head, Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos _),
      Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have rem : escaped z j c x z % (t+1) = c := by
    rw [head, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  funext i
  have inv (a : Fin t) : (if replace c (x a) = c then 0 else replace c (x a)) = x a := by
    by_cases h : x a = 0 <;> simp [replace, h, gone a]
  simp only [decode, ite_true, rem, div, dite_eq_left j.isLt, Fin.eta]
  by_cases same : i = j
  · subst i
    simp [zero]
  by_cases first : i = z
  · subst i
    simpa [escaped, same, Ne.symm same] using inv z
  simpa [escaped, first, same] using inv i

/-- An exact escape code exists for every in-range input. The false
bit can preserve the fields verbatim whenever no zero occurs. -/
theorem encode (z : Fin t) (x : Group t) (bound : Fits q x) (room : t*(t+1) ≤ q) :
    ∃ (labels : Group t) (bit : Bool), Public q labels ∧ decode z labels bit = x := by
  by_cases h : ∃ j, x j = 0
  · obtain ⟨j,zero⟩ := h
    obtain ⟨c,pos,small,gone⟩ := absent x j zero
    exact ⟨_, true, in_range z j x bound room pos small,
      left_inverse z j x zero small gone⟩
  exact ⟨x,false,fun i => ⟨Nat.pos_of_ne_zero (fun e => h ⟨i,e⟩),bound i⟩,rfl⟩

end AsIfReal.BlockMessage.Escape
