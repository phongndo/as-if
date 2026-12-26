import AsIfReal.GuardTests

/-!
A certificate for one configuration may be smaller than a suite for
arbitrary pairs. Its passing probes must cover all exposed sites. For
each failed probe, waiving its remaining sites must change at least
one tested failure to a pass.

Here each position can contain several observations. Distance counts
different positions, even if one position witnesses many conditions.
-/

namespace AsIfReal.GuardTarget

open GuardTests

variable {X I P E : Type} (bad : X → Finset I) (suite : P → E → X)

def row (s : I → Prop) (j : P) (e : E) : Prop :=
  verdict bad s (suite j e)

/-- Separate the intended configuration from every observably different
one. The special case `d = 1` is a certificate with uncorrupted replies. -/
def Certifies (s : I → Prop) (d : Nat) : Prop :=
  ∀ t, verdict bad s ≠ verdict bad t →
    ∃ f : Fin d ↪ P, ∀ j, row bad suite s (f j) ≠ row bad suite t (f j)

/-- A passing test exposes every site in its mask. -/
def Shows (s : I → Prop) (i : I) (x : X) : Prop :=
  verdict bad s x ∧ i ∈ bad x

/-- Relative to the exposed sites, the failure at y is contained in the
one at x. This includes equality of the remaining sets. -/
def Obstructs (s : I → Prop) (x y : X) : Prop :=
  ¬ verdict bad s y ∧ ∀ i ∈ bad y, support bad s i ∨ i ∈ bad x

def Covers (s : I → Prop) (d : Nat) : Prop :=
  (∀ i, support bad s i →
    ∃ f : Fin d ↪ P, ∀ j, ∃ e, Shows bad s i (suite (f j) e)) ∧
  (∀ x, ¬ verdict bad s x →
    ∃ f : Fin d ↪ P, ∀ j, ∃ e, Obstructs bad s x (suite (f j) e))

private theorem difference {α : Type} {f g : α → Prop} (ne : f ≠ g) :
    ∃ a, f a ≠ g a := by
  classical
  by_contra h
  exact ne (funext fun a => by
    by_contra h'
    exact h ⟨a,h'⟩)

private theorem less {u v : Prop} (ne : u ≠ v) (le : v → u) : u ∧ ¬ v := by
  classical
  have no : ¬ v := fun hv => ne (propext ⟨fun _ => hv,le⟩)
  exact ⟨by by_contra h; exact ne (propext ⟨fun hu => False.elim (h hu),le⟩), no⟩

private theorem necessary (s : I → Prop) (d : Nat) (cert : Certifies bad suite s d) :
    Covers bad suite s d := by
  classical
  constructor
  · intro i hi
    obtain ⟨x,pass,hit⟩ := hi
    let t := fun k => s k ∧ k ≠ i
    have diff : verdict bad s ≠ verdict bad t :=
      fun h => (((congrFun h x).mp pass) i hit).2 rfl
    obtain ⟨f,all⟩ := cert t diff
    refine ⟨f,fun j => ?_⟩
    obtain ⟨e,ne⟩ := difference (all j)
    let y := suite (f j) e
    change verdict bad s y ≠ verdict bad t y at ne
    obtain ⟨ok,no⟩ := less ne (fun h k hk => (h k hk).1)
    refine ⟨e,ok,?_⟩
    by_contra absent
    exact no (fun k hk => ⟨ok k hk,fun eq => absent (eq ▸ hk)⟩)
  · intro x fail
    let t := fun i => support bad s i ∨ i ∈ bad x
    have diff : verdict bad s ≠ verdict bad t :=
      fun h => fail ((congrFun h x).mpr fun _ hi => Or.inr hi)
    obtain ⟨f,all⟩ := cert t diff
    refine ⟨f,fun j => ?_⟩
    obtain ⟨e,ne⟩ := difference (all j)
    let y := suite (f j) e
    change verdict bad s y ≠ verdict bad t y at ne
    obtain ⟨ok,no⟩ := less ne.symm (fun h _ hi => Or.inl ⟨y,h,hi⟩)
    exact ⟨e,no,ok⟩

/-- Matching replies on all the passing probes force any competing
configuration to waive the whole support. It then suffices to test
one failure inside each rejected residual. With finite masks, it is
enough to consider inclusion-minimal nonempty residuals. -/
theorem certifies_iff (s : I → Prop) (d : Nat) :
    Certifies bad suite s d ↔ Covers bad suite s d := by
  classical
  refine ⟨necessary bad suite s d,?_⟩
  rintro ⟨pass,fail⟩ t diff
  by_cases inside : ∀ i, support bad s i → t i
  · have yes (x : X) (h : verdict bad s x) : verdict bad t x :=
      fun i hi => inside i ⟨x,h,hi⟩
    obtain ⟨x,ne⟩ := difference diff
    obtain ⟨ok,no⟩ := less ne.symm (yes x)
    obtain ⟨f,all⟩ := fail x no
    refine ⟨f,fun j eq => ?_⟩
    obtain ⟨e,obstruct,sub⟩ := all j
    apply obstruct
    apply (congrFun eq e).mpr
    exact fun i hi => (sub i hi).elim (inside i) (ok i)
  · obtain ⟨i,supported,required⟩ : ∃ i, support bad s i ∧ ¬ t i := by
      by_contra h
      exact inside (fun i hi => by
        by_contra no
        exact h ⟨i,hi,no⟩)
    obtain ⟨f,all⟩ := pass i supported
    refine ⟨f,fun j eq => ?_⟩
    obtain ⟨e,ok,hit⟩ := all j
    exact required (((congrFun eq e).mp ok) i hit)

end AsIfReal.GuardTarget
