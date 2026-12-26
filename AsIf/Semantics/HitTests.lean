import AsIf.Semantics.GreedyCover
import AsIf.Semantics.Observation

/-!
An unknown subset of points. A probe reports whether its set contains
any point of that subset. Which probes certify a given full answer vector?

`complete_iff` gives two exact requirements. First cover each forbidden
point with a negative test. Then each positive answer must contain some
tested positive set after deleting forbidden points. The proof gives
explicit rival subsets when either requirement fails. No assumption of
convexity is needed here.
-/

namespace AsIf.Observation.Hit

variable {Q P : Type} (R : Q → P → Prop) (C : P → Prop)

def hit (q : Q) := ∃ x, R q x ∧ C x

def forbidden (x : P) := ∃ q, ¬ hit R C q ∧ R q x

/-- All candidate sets that agree on the inspected coordinates. -/
def possible (tests : List Q) (candidate : P → Prop) :=
  ∀ q ∈ tests, hit R candidate q ↔ hit R C q

def Complete (tests : List Q) :=
  Forces (possible R C tests) (hit R) (hit R C)

/-- Negative demands are individual points to exclude. A positive demand
can be met by any positive test whose remaining set is contained in it. -/
def requirements : Cover (Sum P Q) Q where
  need
    | .inl x => forbidden R C x
    | .inr q => hit R C q
  serves t
    | .inl x => ¬ hit R C t ∧ R t x
    | .inr q => hit R C t ∧ ∀ x, ¬ forbidden R C x → R t x → R q x

theorem allowed {x : P} (h : C x) : ¬ forbidden R C x := by
  rintro ⟨q, no, inside⟩
  exact no ⟨x, inside, h⟩

theorem complete_iff (tests : List Q) :
    Complete R C tests ↔ (requirements R C).Covers tests := by
  classical
  constructor
  · intro full demand
    cases demand with
    | inl x =>
      intro banned
      change ∃ t ∈ tests, ¬ hit R C t ∧ R t x
      -- If no negative test notices x, add it to the reference set.
      by_cases done : ∃ t ∈ tests, ¬ hit R C t ∧ R t x
      · exact done
      let more := fun y => C y ∨ y = x
      have agree : possible R C tests more := by
        intro t mem
        constructor
        · rintro ⟨y, inside, prior | rfl⟩
          · exact ⟨y,inside,prior⟩
          · exact Classical.byContradiction fun no => done ⟨t,mem,no,inside⟩
        · rintro ⟨y, inside, prior⟩
          exact ⟨y,inside,.inl prior⟩
      obtain ⟨q,miss,within⟩ := banned
      exact False.elim (miss ((congrFun (full more agree) q) ▸
        (show hit R more q from ⟨x,within,.inr rfl⟩)))
    | inr q =>
      intro pos
      -- Otherwise keep every allowed point outside the disputed set.
      let outside := fun x => ¬ forbidden R C x ∧ ¬ R q x
      apply Classical.byContradiction
      intro absent
      have agree : possible R C tests outside := by
        intro t mem
        constructor
        · rintro ⟨x, inside,ok,_⟩
          exact Classical.byContradiction fun no => ok ⟨t,no,inside⟩
        · intro yes
          apply Classical.byContradiction
          intro no
          refine absent ⟨t,mem,yes,fun x ok inside => ?_⟩
          exact Classical.byContradiction fun miss => no ⟨x,inside,ok,miss⟩
      have here : hit R outside q := by rw [full outside agree]; exact pos
      obtain ⟨_, inside, _, miss⟩ := here
      exact miss inside
  · intro cover candidate agree
    have valid {x : P} (h : candidate x) : ¬ forbidden R C x := by
      intro banned
      obtain ⟨t,mem,miss,inside⟩ := cover (.inl x) banned
      exact miss ((agree t mem).mp ⟨x,inside,h⟩)
    funext q
    apply propext
    constructor
    · rintro ⟨x,inside,h⟩
      exact Classical.byContradiction fun no => valid h ⟨q,no,inside⟩
    · intro pos
      obtain ⟨t,mem,yes,sub⟩ := cover (.inr q) pos
      obtain ⟨x,inside,h⟩ := (agree t mem).mpr yes
      exact ⟨x,sub x (valid h) inside,h⟩

/-- Every sufficient encoding distinguishes any two point sets that
give different answers, even if it retains other distinctions too. -/
theorem sufficient_iff {T : Type} (encode : (P → Prop) → T) :
    Sufficient encode (hit R) ↔
      ∀ X Y, encode X = encode Y → ∀ q, hit R X q ↔ hit R Y q := by
  constructor
  · intro h X Y e q
    exact Iff.of_eq (congrFun (h Y X e) q)
  · intro h Y X e
    exact funext fun q => propext (h X Y e q)

end AsIf.Observation.Hit
