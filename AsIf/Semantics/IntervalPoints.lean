import AsIf.Semantics.IntervalTests

/-!
A different minimization problem on the same observations: place as few
points as possible while preserving *every* interval answer. A point in a
negative interval is forbidden. Order the remaining positions as usual.
Use the interval piercing rule on that order, even if there are holes.
-/

namespace AsIf.Observation.Hit

variable {Q : Type} (R : Q → Nat → Prop) (C : Nat → Prop)

def positions : Cover Q Nat where
  need q := hit R C q
  serves x q := ¬ forbidden R C x ∧ R q x

theorem realize_iff (xs : List Nat) :
    hit R (· ∈ xs) = hit R C ↔
      (positions R C).Covers xs ∧ ∀ x ∈ xs, ¬ forbidden R C x := by
  constructor
  · intro eq
    have ok (x) (mem : x ∈ xs) : ¬ forbidden R C x := by
      rintro ⟨q,no,in_q⟩
      apply no
      rw [← eq]
      exact ⟨x,in_q,mem⟩
    refine ⟨?_,ok⟩
    intro q h
    change hit R C q at h
    rw [← eq] at h
    obtain ⟨x,in_q,mem⟩ := h
    exact ⟨x,mem,ok x mem,in_q⟩
  · rintro ⟨cover,ok⟩
    funext q
    apply propext
    constructor
    · rintro ⟨x,in_q,mem⟩
      exact Classical.byContradiction (fun no => ok x mem ⟨q,no,in_q⟩)
    · intro yes
      obtain ⟨x,mem,_,in_q⟩ := cover q yes
      exact ⟨x,in_q,mem⟩

variable {R C} {n : Nat}

theorem Intervals.point_greedy (h : Intervals R n) : (positions R C).Greedy := by
  let p := positions R C
  intro used any
  let final := fun x q => p.Left used q ∧ p.serves x q ∧ ∀ y, p.serves y q → y ≤ x
  have last (q) (wait : p.Left used q) : ∃ x, final x q := by
    obtain ⟨a,inside,mem⟩ := wait.1
    obtain ⟨x,ok,bound⟩ := rightmost (want := fun y => p.serves y q)
      (fun _ hy => h.bound _ _ hy.2) ⟨a,allowed R C mem,inside⟩
    exact ⟨x,wait,ok,bound⟩
  obtain ⟨a,ha⟩ := any
  obtain ⟨b,hb⟩ := last a ha
  obtain ⟨x,⟨q,wait,ok,right⟩,first⟩ :=
    leftmost (want := fun x => ∃ q, final x q)
      (by rintro _ ⟨q,_,hit,_⟩; exact h.bound _ _ hit.2) ⟨b,a,hb⟩
  refine ⟨q,x,wait,ok,?_⟩
  intro y yq s unmet ys
  obtain ⟨z,hz⟩ := last s unmet
  exact ⟨ok.1,h.between s y x z ys.2 hz.2.1.2 (right y yq) (first z ⟨s,hz⟩)⟩

/-- The requests in `ds` need pairwise different *permitted* positions.
Their original intervals need not be disjoint on forbidden points. -/
theorem Intervals.minimum_points (h : Intervals R n) (C : Nat → Prop)
    (pool : List Q) (all : ∀ q, q ∈ pool) :
    ∃ (xs : List Nat) (ds : List Q),
      hit R (· ∈ xs) = hit R C ∧ (positions R C).Packing ds ∧ xs.length = ds.length ∧
      (∀ x ∈ xs, ∃ q, R q x) ∧
      ∀ ys : List Nat, hit R (· ∈ ys) = hit R C → xs.length ≤ ys.length := by
  obtain ⟨xs,ds,ok,many,size⟩ := (positions R C).attain
    ⟨pool,fun q _ => all q⟩ h.point_greedy
  have used := fun x (mem : x ∈ xs) => (positions R C).useful many ok size mem
  have safe (x) (mem : x ∈ xs) : ¬ forbidden R C x := by
    obtain ⟨_,_,safe,_⟩ := used x mem
    exact safe
  refine ⟨xs,ds,(realize_iff R C xs).mpr ⟨ok,safe⟩,many,size,?_,?_⟩
  · intro x mem
    obtain ⟨q,_,_,inside⟩ := used x mem
    exact ⟨q,inside⟩
  · intro ys eq
    rw [size]
    exact (positions R C).bound many ((realize_iff R C ys).mp eq).1

end AsIf.Observation.Hit
