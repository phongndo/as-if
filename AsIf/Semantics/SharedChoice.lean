import AsIf.Semantics.Observation

/-!
One source choice can feed many observations. A target may instead make
an independent choice for each group. Exactly which groups preserve the
set of possible traces?

This is Cartesian factorization of a relation (Olteanu, Koch and Antova,
World-set Decompositions, arXiv:0705.4442v2, Proposition 10). The proof
below uses Boolean cuts. Only the set of observed positions has to be
finite. No enumeration of the relation or equality on results is needed.
-/

namespace AsIf.Observation.Shared

variable {X I A G : Type} {allowed : X → Prop} {read : X → I → A}

def choices (allowed : X → Prop) (f : G → X) := ∀ g, allowed (f g)

def split (read : X → I → A) (group : I → G) (f : G → X) (i : I) :=
  read (f (group i)) i

/-- A legal cut permits swapping the indicated positions of any two
complete source traces. Other positions must still agree with the second. -/
def Cut (allowed : X → Prop) (read : X → I → A) (p : I → Bool) :=
  ∀ x y, allowed x → allowed y → ∃ z, allowed z ∧
    ∀ i, read z i = if p i then read x i else read y i

/-- Two positions must stay together when no legal cut separates them. -/
def Linked (allowed : X → Prop) (read : X → I → A) (i j : I) :=
  ∀ p, Cut allowed read p → p i = p j

theorem linked_equivalence (allowed : X → Prop) (read : X → I → A) :
    Equivalence (Linked allowed read) :=
  ⟨fun _ _ _ => rfl, fun h p hp => (h p hp).symm,
    fun h k p hp => (h p hp).trans (k p hp)⟩

theorem Cut.flip {p : I → Bool} (hp : Cut allowed read p) :
    Cut allowed read (fun i => !p i) := by
  intro x y hx hy
  obtain ⟨z,hz,eq⟩ := hp y x hy hx
  refine ⟨z,hz,fun i => ?_⟩
  rw [eq i]
  rcases Bool.eq_false_or_eq_true (p i) with e | e <;> simp [e]

theorem Cut.inter {p q : I → Bool} (hp : Cut allowed read p) (hq : Cut allowed read q) :
    Cut allowed read (fun i => p i && q i) := by
  intro x y hx hy
  obtain ⟨s,hs,first⟩ := hq x y hx hy
  obtain ⟨z,hz,last⟩ := hp s y hs hy
  refine ⟨z,hz,fun i => ?_⟩
  rw [last i, first i]
  rcases Bool.eq_false_or_eq_true (p i) with e | e <;> simp [e]

variable {group : I → G}

/-- Splitting safely requires that a cut around each group be legal. -/
theorem necessary (ok : Refines (choices allowed) (split read group) allowed read) :
    ∀ i j, Linked allowed read i j → group i = group j := by
  classical
  intro i j together
  let p := fun k => decide (group i = group k)
  have legal : Cut allowed read p := by
    intro x y hx hy
    let f := fun g => if group i = g then x else y
    have good : choices allowed f := by
      intro g
      unfold f
      split <;> assumption
    obtain ⟨z,hz,eq⟩ := ok f good
    refine ⟨z,hz,fun k => ?_⟩
    rw [← eq]
    by_cases same : group i = group k <;> simp [split, f, p, same]
  exact of_decide_eq_true ((together p legal).symm.trans (decide_eq_true rfl))

/-- Intersect one separating cut per excluded position. -/
private theorem neighborhood (keep : ∀ i j, Linked allowed read i j → group i = group j)
    (i : I) (is : List I) :
    ∃ p, Cut allowed read p ∧ p i = true ∧ ∀ j ∈ is, p j = true → group i = group j := by
  induction is with
  | nil => exact ⟨fun _ => true, fun x _ hx _ => ⟨x,hx,fun _ => rfl⟩, rfl, by simp⟩
  | cons j is ih =>
    obtain ⟨p,hp,hit,rest⟩ := ih
    by_cases same : group i = group j
    · refine ⟨p,hp,hit,?_⟩
      intro k mem yes
      rcases List.mem_cons.mp mem with rfl | m
      · exact same
      · exact rest k m yes
    have separate : ∃ q, Cut allowed read q ∧ q i = true ∧ q j = false := by
      apply Classical.byContradiction
      intro no
      apply same
      apply keep
      intro q hq
      cases a : q i <;> cases b : q j
      · rfl
      · exact False.elim (no ⟨_,hq.flip,by simp [a],by simp [b]⟩)
      · exact False.elim (no ⟨q,hq,a,b⟩)
      · rfl
    obtain ⟨q,hq,t,f⟩ := separate
    refine ⟨_,hp.inter hq, by simp [hit,t], ?_⟩
    intro k mem yes
    rcases List.mem_cons.mp mem with rfl | m
    · simp [f] at yes
    · exact rest k m (Bool.and_eq_true_iff.mp yes).1

/-- A finite list of observed positions suffices. It may repeat positions
or even be empty. The available choices must form a nonempty set. -/
theorem criterion (inhabited : ∃ x, allowed x) (is : List I) (all : ∀ i, i ∈ is) :
    Refines (choices allowed) (split read group) allowed read ↔
      ∀ i j, Linked allowed read i j → group i = group j := by
  refine ⟨necessary, ?_⟩
  intro keep f good
  have build (xs : List I) : ∃ x, allowed x ∧ ∀ i ∈ xs, split read group f i = read x i := by
    induction xs with
    | nil =>
      obtain ⟨x,hx⟩ := inhabited
      exact ⟨x,hx,by simp⟩
    | cons i xs ih =>
      obtain ⟨x,hx,eq⟩ := ih
      obtain ⟨p,hp,hit,sub⟩ := neighborhood keep i is
      obtain ⟨z,hz,readout⟩ := hp _ x (good (group i)) hx
      refine ⟨z,hz,?_⟩
      intro j mem
      rw [readout j]
      split
      · rename_i yes
        rw [sub j (all j) yes]
        rfl
      · rename_i no
        exact eq j ((List.mem_cons.mp mem).resolve_left (by rintro rfl; contradiction))
  obtain ⟨x,hx,eq⟩ := build is
  exact ⟨x,hx,funext fun i => eq i (all i)⟩

end AsIf.Observation.Shared
