import AsIfReal.SparseCode
import AsIf.Semantics.Observation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option

/-!
Optimal fixed-size private messages, allowing *any* public function
per symbol. Public labels are free to merge the ordinary symbol with
some exception tags. Reusing a label in this way changes the cost
because the locations of those tags are also hidden.
-/

namespace AsIfReal.SparseCode

open AsIf.Observation (Sufficient)
open Fintype (card)

variable {α β V M : Type} {n r : Nat}

/-- The private encoder sees the entire packet. -/
def Lossless (v : Option α → V) (s : Pattern α n r → M) : Prop :=
  Sufficient (fun x => (v ∘ x.val, s x)) Subtype.val

section Classes

variable [Fintype α] [DecidableEq V] [Fintype M] {v : Option α → V}

theorem Lossless.bound {s : Pattern α n r → M} (ok : Lossless v s)
    (y : Fin n → V) : count v r y ≤ card M := by
  let forget : Class v r y → Pattern α n r := fun x => ⟨x.val, x.property.1⟩
  apply Fintype.card_le_of_injective (s ∘ forget)
  intro x z same
  have labels : v ∘ x.val = v ∘ z.val := funext fun i =>
    (x.property.2 i).trans (z.property.2 i).symm
  exact Subtype.ext (ok (forget z) (forget x) (Prod.ext labels same))

/-- Each public vector gets a separate enumeration into the *same*
private alphabet. The decoder knows which enumeration was used. -/
theorem lossless_iff :
    (∃ s : Pattern α n r → M, Lossless v s) ↔ ∀ y : Fin n → V, count v r y ≤ card M := by
  constructor
  · rintro ⟨s, h⟩
    exact h.bound
  intro room
  let code (y : Fin n → V) : Class v r y ↪ M :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (room y))
  let labels (x : Pattern α n r) := v ∘ x.val
  let pack (x : Pattern α n r) : Class v r (labels x) := ⟨x.val, x.property, fun _ => rfl⟩
  refine ⟨fun x => code _ (pack x), ?_⟩
  intro x y h
  obtain ⟨e, same⟩ := Prod.mk.inj h
  have cancel {u w : Fin n → V} (a : Class v r u) (b : Class v r w)
      (eq : u = w) (enc : code u a = code w b) : a.val = b.val := by
    subst w
    exact congrArg Subtype.val ((code u).injective enc)
  exact cancel (pack y) (pack x) e same

end Classes

/-- There are q tags and p+1 public labels. Room for d tags on the
ordinary label and b on each other label suffices exactly when every
feasible number of forced positions fits into m private symbols. -/
def Fits (q p n r m : Nat) : Prop :=
  ∃ d b : Nat, q ≤ d + p*b ∧
    ∀ a, a ≤ n → a ≤ r → b^a * sparse d (n-a) (r-a) ≤ m

section Lower

variable [Fintype α] [Fintype V] [DecidableEq V] (v : Option α → V)

private theorem room {b : Nat} (bound : ∀ u, v none ≠ u → card (Bucket v u) ≤ b) :
    card α ≤ card (Bucket v (v none)) + (card V - 1)*b := by
  let sizes := fun u => card (Bucket v u)
  let other := Finset.univ.erase (v none)
  have total : (∑ u, sizes u) = card α := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv (fun a => v (some a)))
  have small : (∑ u ∈ other, sizes u) ≤ ∑ _u ∈ other, b :=
    Finset.sum_le_sum (fun u h => bound u (Ne.symm (Finset.mem_erase.mp h).1))
  rw [Finset.sum_const] at small
  have len : other.card = card V - 1 := by simp [other]
  rw [len] at small
  rw [← total, ← Finset.add_sum_erase _ _ (Finset.mem_univ (v none))]
  exact Nat.add_le_add_left small _

theorem Lossless.fits [Fintype M] {s : Pattern α n r → M} (ok : Lossless v s) :
    Fits (card α) (card V - 1) n r (card M) := by
  let size (u : V) := if v none = u then 0 else card (Bucket v u)
  obtain ⟨u, _, big⟩ := Finset.exists_max_image Finset.univ size
    ⟨v none, Finset.mem_univ _⟩
  have bound (w : V) (h : v none ≠ w) : card (Bucket v w) ≤ size u := by
    simpa only [size, ite_eq_right h] using big w (Finset.mem_univ _)
  refine ⟨card (Bucket v (v none)), size u, room v bound, ?_⟩
  intro a ha hr
  by_cases zero : a = 0
  · subst a
    have := ok.bound (fun _ => v none)
    rw [count_ordinary] at this
    simpa using this
  by_cases eq : v none = u
  · simp [size, eq, Nat.zero_pow (Nat.pos_of_ne_zero zero)]
  obtain ⟨y, e⟩ := count_mixed v r a u eq ha hr
  have h := ok.bound y
  rw [e] at h
  simpa only [size, ite_eq_right eq] using h

end Lower

section Upper

variable {p d b : Nat}

/-- d silent tags and p disjoint banks of b audible tags. -/
abbrev Allocation (p d b : Nat) := Fin d ⊕ (Fin p × Fin b)

def label : Option (Allocation p d b) → Option (Fin p)
  | none | some (.inl _) => none
  | some (.inr (u, _)) => some u

private theorem silent : card (Bucket (@label p d b) none) = d := by
  let f : Fin d → Bucket (@label p d b) none := fun i => ⟨.inl i, rfl⟩
  have bij : Function.Bijective f := by
    constructor
    · exact fun _ _ h => Sum.inl.inj (congrArg Subtype.val h)
    · rintro ⟨i | ⟨u, j⟩, h⟩
      · exact ⟨i, rfl⟩
      · cases h
  rw [← Fintype.card_congr (Equiv.ofBijective f bij), Fintype.card_fin]

private theorem audible (u : Option (Fin p)) (ne : label (d := d) (b := b) none ≠ u) :
    card (Bucket (@label p d b) u) ≤ b := by
  cases u with
  | none => exact (ne rfl).elim
  | some u =>
    let f : Fin b → Bucket (@label p d b) (some u) := fun j => ⟨.inr (u,j), rfl⟩
    have onto : Function.Surjective f := by
      rintro ⟨i | ⟨w, j⟩, h⟩
      · cases h
      · have eq : w = u := Option.some.inj h
        subst w
        exact ⟨j, rfl⟩
    simpa using Fintype.card_le_of_surjective f onto

def translate (f : α ↪ β) (x : Pattern α n r) : Pattern β n r :=
  ⟨Option.map f ∘ x.val, by
    refine (weight_eq (y := x.val) ?_).trans_le x.property
    intro i
    cases h : x.val i <;> simp [h]⟩

theorem Lossless.restrict {v : Option β → V} {s : Pattern β n r → M}
    (ok : Lossless v s) (f : α ↪ β) :
    Lossless (v ∘ Option.map f) (s ∘ translate f) := by
  intro x y same
  have all := ok (translate f x) (translate f y) same
  funext i
  have hi : Option.map f (y.val i) = Option.map f (x.val i) := congrFun all i
  cases hy : y.val i <;> cases hx : x.val i <;> simp [hy, hx] at hi ⊢
  exact hi

theorem Fits.attainable [Fintype α] [Fintype M] (h : Fits (card α) p n r (card M)) :
    ∃ (v : Option α → Option (Fin p)) (s : Pattern α n r → M), Lossless v s := by
  obtain ⟨d,b,enough,cap⟩ := h
  have space : card α ≤ card (Allocation p d b) := by
    simpa [Allocation, Fintype.card_sum, Fintype.card_prod] using enough
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le space
  let v := @label p d b
  have sizes (y : Fin n → Option (Fin p)) : count v r y ≤ card M := by
    rw [count_eq]
    split
    · rename_i fit
      have eq : card (Bucket v (v none)) = d := silent
      rw [eq]
      exact (Nat.mul_le_mul_right _ (choices_le v audible y)).trans
        (cap _ (forced_le _ _) fit)
    · exact Nat.zero_le _
  obtain ⟨s, ok⟩ := lossless_iff.mpr sizes
  exact ⟨_, _, ok.restrict f⟩

theorem capacity_iff [Fintype α] [Fintype M] :
    (∃ (v : Option α → Option (Fin p)) (s : Pattern α n r → M), Lossless v s) ↔
    Fits (card α) p n r (card M) := by
  constructor
  · rintro ⟨v,s,ok⟩
    simpa using ok.fits v
  exact Fits.attainable

end Upper

/-- With a single exception, a volume lower bound is sharp, even
though each position uses the *same* public labeling function. -/
theorem fits_one (q p n m : Nat) :
    Fits q p n 1 m ↔ 1 + n*q ≤ (1+n*p)*m := by
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  constructor
  · rintro ⟨d,b,room,cap⟩
    have base := cap 0 (Nat.zero_le _) (Nat.zero_le _)
    rw [Nat.sub_zero, Nat.sub_zero, Nat.pow_zero, Nat.one_mul, sparse_one] at base
    by_cases empty : n = 0
    · simpa [empty] using base
    have last := cap 1 (by omega) (Nat.le_refl _)
    rw [Nat.pow_one, Nat.sub_self, sparse_zero, Nat.mul_one] at last
    calc
      _ ≤ 1 + n*(d+p*m) := Nat.add_le_add_left (Nat.mul_le_mul_left _
        (room.trans (Nat.add_le_add_left (Nat.mul_le_mul_left p last) d))) _
      _ = (1+n*d) + n*(p*m) := by rw [Nat.mul_add, Nat.add_assoc]
      _ ≤ _ := Nat.add_le_add_right base _
  intro h
  refine ⟨q - p*m, m, by omega, ?_⟩
  intro a _ hr
  have one : 1 ≤ m := by
    by_contra e
    have : m = 0 := by omega
    simp [this] at h
  have : a = 0 ∨ a = 1 := by omega
  rcases this with rfl | rfl
  · rw [Nat.sub_zero, Nat.sub_zero, Nat.pow_zero, Nat.one_mul, sparse_one, Nat.mul_sub]
    omega
  · rw [Nat.pow_one, Nat.sub_self, sparse_zero, Nat.mul_one]

end AsIfReal.SparseCode
