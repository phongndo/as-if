import AsIfReal.NaNPacket

/-!
A linear view cannot isolate the ordinary symbol in the exceptional
exponent slice. Count distinct NaN tags in the public class of negative
infinity. The quiet bit need not be in the kernel.
-/

namespace AsIfReal.NaNMessage.Packet

open AsIfReal.SparseCode
open Fintype (card)

attribute [local instance] wordFintype

variable {V M F R : Type} {v : Word → V}
  {dev host : F → Word → R} {n r : Nat} {s : Input n r → M}

namespace Slice

abbrev Point := Tag × Bool

def word (x : Point) : Word := (x.1.1, 255, x.2, x.1.2)

abbrev Class (v : Word → V) := {x : Point // v (word x) = v negInf}

/-- Translate y to negative infinity, applying the same XOR to x. -/
def move (x y : Point) : Point :=
  ((!(x.1.1 ^^ y.1.1), x.1.2 ^^^ y.1.2), x.2 ^^ y.2)

private theorem displacement (x y : Point) :
    diff (word x) (word y) = diff (word (move x y)) negInf := by
  simp [diff, word, negInf, move]

private theorem cancel (y : Point) : Function.Injective (fun x => move x y) := by
  have back (x : Point) : move (move x y) y = x := by
    rcases x with ⟨⟨a,b⟩,c⟩
    rcases y with ⟨⟨u,w⟩,t⟩
    cases u <;> cases t <;> simp [move, BitVec.xor_assoc]
  intro x z eq
  exact (back x).symm.trans ((congrArg (fun t => move t y) eq).trans (back z))

/-- An injection avoids assuming every public label is occupied. -/
theorem large [Fintype V] [DecidableEq V] (lin : LinearView v) :
    2^24 ≤ card V * card (Class v) := by
  classical
  let origin (u : V) :=
    if h : ∃ y, v (word y) = u then h.choose else ((false, 0), false)
  have same (x : Point) : v (word x) = v (word (origin (v (word x)))) := by
    unfold origin
    have exists_x : ∃ y, v (word y) = v (word x) := ⟨x, rfl⟩
    rw [dite_eq_left exists_x]
    exact exists_x.choose_spec.symm
  let f (x : Point) : V × Class v :=
    (v (word x), ⟨move x (origin (v (word x))), lin _ _ _ _ (displacement _ _) (same x)⟩)
  have inj : Function.Injective f := by
    intro x y eq
    obtain ⟨a,b⟩ := Prod.mk.inj eq
    have g := congrArg Subtype.val b
    change move x (origin (v (word x))) = move y (origin (v (word y))) at g
    rw [a] at g
    exact cancel _ g
  have h := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_prod, tag_card, Fintype.card_prod, Fintype.card_bool] at h
  exact h

def Used (v : Word → V) (t : Tag) : Prop :=
  ∃ q, v (word (t,q)) = v negInf ∧ nan (word (t,q)) = true

abbrev Tags (v : Word → V) := {t : Tag // Used v t}

noncomputable def samples (v : Word → V) : Samples (Tags v) where
  word t := word (t.val,t.property.choose)
  valid t := t.property.choose_spec.2
  unique := fun _ _ h => Subtype.ext h

private theorem paired (lin : LinearView v) (h : v negInf = v (quiet (true, 0))) :
    ∀ x : Class v, Used v x.val.1 := by
  rintro ⟨⟨t,q⟩, hx⟩
  refine ⟨true, ?_, by simp [nan, word]⟩
  cases q with
  | true => exact hx
  | false =>
    exact (lin _ _ _ _ (by simp [diff, negInf, quiet, word] :
      diff negInf (quiet (true,0)) = diff (word (t,true)) (word (t,false))) h).trans hx

private theorem single (lin : LinearView v) (h : v negInf ≠ v (quiet (true, 0))) :
    Function.Injective (fun x : Class v => x.val.1) := by
  rintro ⟨⟨t,q⟩, ht⟩ ⟨⟨u,p⟩, hu⟩ eq
  change t = u at eq
  subst u
  cases q <;> cases p
  · rfl
  · exact (h (lin _ _ _ _ (by simp [word, negInf, diff, quiet]) (ht.trans hu.symm))).elim
  · exact (h (lin _ _ _ _ (by simp [word, negInf, diff, quiet]) (ht.trans hu.symm))).elim
  · rfl

/-- Without a quiet-bit collision, the only missing tags can be the
ones on the two infinities. -/
private theorem missing (x : Class v) (h : ¬Used v x.val.1) : x.val.1.2 = 0 := by
  by_contra ne
  exact h ⟨x.val.2, x.property, by simp [nan, word]; exact Or.inr ne⟩

theorem alternatives [DecidableEq V] [Fintype (Tags v)] (lin : LinearView v) :
    card (Class v) ≤ card (Tags v) * 2 ∨ card (Class v) ≤ card (Tags v) + 2 := by
  classical
  by_cases h : v negInf = v (quiet (true,0))
  · left
    let f (x : Class v) : Tags v × Bool := (⟨x.val.1, paired lin h x⟩, x.val.2)
    have inj : Function.Injective f := by
      intro x y eq
      obtain ⟨a,b⟩ := Prod.mk.inj eq
      exact Subtype.ext (Prod.ext (congrArg Subtype.val a) b)
    simpa only [Fintype.card_prod, Fintype.card_bool] using Fintype.card_le_of_injective f inj
  right
  let f (x : Class v) : Tags v ⊕ Bool :=
    if e : Used v x.val.1 then .inl ⟨x.val.1,e⟩ else .inr x.val.1.1
  let read : Tags v ⊕ Bool → Tag := Sum.elim Subtype.val (fun sign => (sign, 0))
  have back (x : Class v) : read (f x) = x.val.1 := by
    unfold f
    split
    · rfl
    · rename_i e
      exact Prod.ext rfl (missing x e).symm
  have inj : Function.Injective f := by
    intro x y eq
    exact single lin h ((back x).symm.trans ((congrArg read eq).trans (back y)))
  simpa only [Fintype.card_sum, Fintype.card_bool] using Fintype.card_le_of_injective f inj

theorem tags [Fintype V] [DecidableEq V] [Fintype (Tags v)] {k : Nat}
    (size : card V ≤ 2^k) (lin : LinearView v) (small : k ≤ 22) :
    2^(23-k) ≤ card (Tags v) := by
  have cap := (large lin).trans (Nat.mul_le_mul_right _ size)
  have room : 2^(23-k) * 2 ≤ card (Class v) := by
    apply Nat.le_of_mul_le_mul_left _ (by exact Nat.two_pow_pos k)
    rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le (by omega : k ≤ 23)]
    exact cap
  have base : 2 ≤ 2^(23-k) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ 23-k)
  rcases alternatives lin with a | a <;> omega

end Slice

theorem small_lower [Fintype V] [Fintype M] {k : Nat}
    (probes : Probes dev host) (ok : Valid dev host v s)
    (size : card V ≤ 2^k) (lin : LinearView v) (small : k ≤ 22) :
    sparse (2^(23-k)) n r ≤ card M := by
  classical
  exact (sparse_mono (Slice.tags size lin small) _ _).trans
    ((Slice.samples v).lower probes ok fun t => t.property.choose_spec.1)

end AsIfReal.NaNMessage.Packet
