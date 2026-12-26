import AsIf.Semantics.Observation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Find
import Mathlib.Logic.Function.Basic

/-!
Which tests distinguish every pair of different legality predicates?

An input x reaches finitely many checks that would fail. Its mask is that
set of sites. A configuration specifies which checks are waived. All
subsets are allowed and the mask is independent of the configuration.
A verdict is a single bit, including when several checks would fail.
The input and site types need not be finite.

An essential mask M contains some site i which occurs in no realizable
proper subset of M. Two configurations can disagree on exactly M, and
every disagreement includes some essential mask. This prices a test
suite, even with a required number of positions of disagreement.
The number of possible verdict functions is a different quantity.
-/

namespace AsIfReal.GuardTests

open AsIf.Observation

variable {X I P A : Type} (bad : X → Finset I)

/-- A true verdict means the input passes every check still required. -/
def verdict (waived : I → Prop) (x : X) : Prop :=
  ∀ i ∈ bad x, waived i

def Essential (m : Finset I) : Prop :=
  (∃ x, bad x = m) ∧ ∃ i ∈ m, ∀ y, i ∈ bad y → bad y ⊆ m → m ⊆ bad y

abbrev Required := {m : Finset I // Essential bad m}

/-- The masks of the accepted inputs generate the largest union contained
in the set of waivers. Removing other waivers changes no answer. -/
def support (s : I → Prop) (i : I) : Prop :=
  ∃ x, verdict bad s x ∧ i ∈ bad x

theorem same (s : I → Prop) : verdict bad (support bad s) = verdict bad s := by
  funext x
  apply propext
  constructor
  · intro h i hi
    obtain ⟨y,ok,mem⟩ := h i hi
    exact ok i mem
  · exact fun ok _ hi => ⟨x,ok,hi⟩

theorem equivalent (s t : I → Prop) :
    verdict bad s = verdict bad t ↔ support bad s = support bad t := by
  constructor
  · intro h
    unfold support
    rw [h]
  · intro h
    rw [← same bad s, h, same]

/-- One symbol per distinct union of realized masks, including the empty
union, is necessary and sufficient to answer all possible future probes. -/
theorem messages :
    (∃ send : (I → Prop) → A, Sufficient send (verdict bad)) ↔
    Nonempty ({s : I → Prop // support bad s = s} ↪ A) := by
  constructor
  · rintro ⟨send,ok⟩
    refine ⟨⟨fun s => send s.val, ?_⟩⟩
    intro s t h
    apply Subtype.ext
    rw [← s.property, ← t.property]
    exact (equivalent bad _ _).mp (ok _ _ h)
  · rintro ⟨code⟩
    refine ⟨fun s => code ⟨support bad s, (equivalent bad _ _).mp (same bad s)⟩, ?_⟩
    intro s t h
    exact (equivalent bad _ _).mpr (congrArg Subtype.val (code.injective h))

theorem minimal {x : X} {i : I} (hi : i ∈ bad x) :
    ∃ m : Required bad, i ∈ m.val ∧ m.val ⊆ bad x := by
  classical
  have existsSize : ∃ n, ∃ y, i ∈ bad y ∧ bad y ⊆ bad x ∧ (bad y).card = n :=
    ⟨_,x,hi,Finset.Subset.refl _,rfl⟩
  obtain ⟨y,hy,sub,size⟩ := Nat.find_spec existsSize
  have least : Essential bad (bad y) := by
    refine ⟨⟨y,rfl⟩,i,hy,?_⟩
    intro z hz inc
    have lower := Nat.find_min' existsSize
      (show ∃ w, i ∈ bad w ∧ bad w ⊆ bad x ∧ (bad w).card = (bad z).card from
        ⟨z,hz,inc.trans sub,rfl⟩)
    exact (Finset.eq_of_subset_of_card_le inc (size.le.trans lower)).symm.subset
  exact ⟨⟨bad y,least⟩,hy,sub⟩

/-- Waive all of a necessary mask, then remove just its private site.
Exactly the inputs with that mask distinguish the two configurations. -/
theorem isolated (m : Required bad) :
    ∃ s t, verdict bad s ≠ verdict bad t ∧
      ∀ x, verdict bad s x ≠ verdict bad t x ↔ bad x = m.val := by
  obtain ⟨⟨y,hy⟩,i,hi,only⟩ := m.property
  let s := fun j => j ∈ m.val
  let t := fun j => s j ∧ j ≠ i
  have exactMask (x : X) : verdict bad s x ≠ verdict bad t x ↔ bad x = m.val := by
    constructor
    · intro diff
      have sub : bad x ⊆ m.val := by
        by_contra outside
        exact diff (propext ⟨fun h => False.elim (outside (fun {_} hj => h _ hj)),
          fun h j hj => (h j hj).1⟩)
      have has : i ∈ bad x := by
        by_contra missing
        exact diff (propext ⟨fun h j hj => ⟨h j hj, fun e => missing (e ▸ hj)⟩,
          fun h j hj => (h j hj).1⟩)
      exact Finset.Subset.antisymm sub (only x has sub)
    · intro eq sameAt
      have admits : verdict bad s x := by
        intro j hj
        change j ∈ m.val
        exact eq ▸ hj
      exact ((sameAt.mp admits) i (eq.symm ▸ hi)).2 rfl
  exact ⟨s,t,fun h => (exactMask y).mpr hy (congrFun h y),exactMask⟩

private theorem witness {s t : I → Prop} {x : X}
    (yes : verdict bad s x) (no : ¬ verdict bad t x) :
    ∃ m : Required bad, ∀ y, bad y = m.val → verdict bad s y ≠ verdict bad t y := by
  classical
  obtain ⟨i,mem,notIn⟩ : ∃ i ∈ bad x, ¬ t i := by
    by_contra none
    exact no (fun j hj => by
      by_contra h
      exact none ⟨j,hj,h⟩)
  obtain ⟨m,inside,sub⟩ := minimal bad mem
  refine ⟨m,?_⟩
  intro y eq h
  have ok : verdict bad s y := fun j hj => yes j (sub (eq ▸ hj))
  exact notIn ((h.mp ok) i (eq.symm ▸ inside))

theorem distinction {s t : I → Prop} (diff : verdict bad s ≠ verdict bad t) :
    ∃ m : Required bad, ∀ x, bad x = m.val → verdict bad s x ≠ verdict bad t x := by
  classical
  obtain ⟨x,h⟩ : ∃ x, verdict bad s x ≠ verdict bad t x := by
    by_contra none
    exact diff (funext fun x => by
      by_contra clash
      exact none ⟨x,clash⟩)
  by_cases hs : verdict bad s x
  · exact witness bad hs (fun ht => h (propext (iff_of_true hs ht)))
  have ht : verdict bad t x := by
    by_contra ht
    exact h (propext (iff_of_false hs ht))
  obtain ⟨m,all⟩ := witness bad ht hs
  exact ⟨m,fun y eq => (all y eq).symm⟩

def sample (p : P → X) (s : I → Prop) : P → Prop :=
  fun j => verdict bad s (p j)

/-- A suite identifies the entire verdict function exactly when it
visits each required mask. One input may exercise many sites. -/
theorem complete (p : P → X) :
    Sufficient (sample bad p) (verdict bad) ↔
    ∀ m : Required bad, ∃ j, bad (p j) = m.val := by
  classical
  constructor
  · intro ok m
    obtain ⟨s,t,diff,h⟩ := isolated bad m
    by_contra none
    apply diff
    apply ok
    funext j
    by_contra neq
    exact none ⟨j,(h _).mp neq⟩
  · intro cover s t h
    by_contra neq
    obtain ⟨m,all⟩ := distinction bad neq
    obtain ⟨j,hit⟩ := cover m
    exact all (p j) hit (congrFun h j)

/-- Distinct answer functions must disagree in at least d positions.
Repetitions of a test are permitted at different positions. -/
def Distance (p : P → X) (d : Nat) : Prop :=
  ∀ s t, verdict bad s ≠ verdict bad t →
    ∃ f : Fin d ↪ P, ∀ j, verdict bad s (p (f j)) ≠ verdict bad t (p (f j))

theorem distance_iff (p : P → X) (d : Nat) :
    Distance bad p d ↔
    ∀ m : Required bad, ∃ f : Fin d ↪ P, ∀ j, bad (p (f j)) = m.val := by
  constructor
  · intro ok m
    obtain ⟨s,t,diff,h⟩ := isolated bad m
    obtain ⟨f,all⟩ := ok s t diff
    exact ⟨f,fun j => (h _).mp (all j)⟩
  · intro cover s t diff
    obtain ⟨m,h⟩ := distinction bad diff
    obtain ⟨f,all⟩ := cover m
    exact ⟨f,fun j => h _ (all j)⟩

/-- Exact cost, expressed as an injection to cover infinite sets too.
Take `d = 1` for a complete fixed suite with no damaged answers. -/
theorem budget (d : Nat) [Nonempty X] :
    (∃ p : P → X, Distance bad p d) ↔ Nonempty (Required bad × Fin d ↪ P) := by
  classical
  constructor
  · rintro ⟨p,h⟩
    choose f hits using (distance_iff bad p d).mp h
    refine ⟨⟨fun q => f q.1 q.2, ?_⟩⟩
    rintro ⟨m,i⟩ ⟨n,j⟩ eq
    change f m i = f n j at eq
    have e : m = n := Subtype.ext ((hits m i).symm.trans (by rw [eq, hits]))
    subst n
    exact congrArg (Prod.mk m) ((f m).injective eq)
  · rintro ⟨code⟩
    choose input h using (fun m : Required bad => m.property.1)
    let p := Function.extend code (fun q => input q.1) (fun _ => Classical.arbitrary X)
    refine ⟨p, (distance_iff bad p d).mpr ?_⟩
    intro m
    refine ⟨⟨fun j => code (m,j), fun _ _ e => congrArg Prod.snd (code.injective e)⟩, ?_⟩
    intro j
    change bad (p (code (m,j))) = m.val
    unfold p
    rw [Function.Injective.extend_apply code.injective]
    exact h m

end AsIfReal.GuardTests
