import AsIf.Semantics.Pruning
import AsIf.Semantics.SharedChoice

/-!
Refinement for *every* possible set of choices. The implementation cannot
inspect the set itself. It can read independent representatives. A fixed
input, shared across all queries to a token, may differ from the input of
any other token. Arbitrary subsets are essential for extracting a strategy.
-/

namespace AsIf.Observation

variable {X A G Q R V : Type} {f : X → A} {compute : (G → X) → A}

/-- Universal refinement is the selector condition. Taking the range of
a profile as the source rules out justifying a result by a hidden extra
state. -/
def Universal (f : X → A) (compute : (G → X) → A) :=
  ∀ p, (∃ x, p x) → Refines (Shared.choices p) compute p f

theorem universal_iff [Nonempty G] :
    Universal f compute ↔ ∀ v, ∃ i, compute v = f (v i) := by
  constructor
  · intro ok v
    obtain ⟨i⟩ := ‹Nonempty G›
    obtain ⟨_,⟨j,rfl⟩,eq⟩ := ok (fun x => ∃ j, v j = x) ⟨_,i,rfl⟩ v (fun k => ⟨k,rfl⟩)
    exact ⟨j,eq⟩
  · intro sel p _ v hv
    obtain ⟨i,eq⟩ := sel v
    exact ⟨_,hv i,eq⟩

/-- No noninteractive collection of insufficient views can substitute
for one sufficient view. A different state may supply each view. -/
theorem one_sufficient [Nonempty G] {view : G → X → V}
    (decode : (G → V) → A)
    (ok : Universal f (fun v => decode (fun i => view i (v i)))) :
    ∃ i, Sufficient (view i) f := by
  apply Classical.byContradiction
  intro none
  have clash (i : G) : ∃ x, ∀ a, ∃ y, view i y = view i x ∧ a ≠ f y := by
    apply Classical.byContradiction
    intro no
    apply none
    refine ⟨i, ?_⟩
    intro x y same
    apply Classical.byContradiction
    intro ne
    apply no
    refine ⟨x, fun a => ?_⟩
    by_cases hit : a = f x
    · exact ⟨y,same,hit.symm ▸ Ne.symm ne⟩
    · exact ⟨x,rfl,hit⟩
  let data := fun i => view i (Classical.choose (clash i))
  have miss (i : G) := Classical.choose_spec (clash i) (decode data)
  let v := fun i => Classical.choose (miss i)
  obtain ⟨i,hit⟩ := universal_iff.mp ok v
  have eq : (fun j => view j (v j)) = data :=
    funext fun j => (Classical.choose_spec (miss j)).1
  rw [eq] at hit
  exact (Classical.choose_spec (miss i)).2 hit

namespace Protocol

variable [DecidableEq G] [Nonempty G] [Nonempty X]
  {reply : G → Q → X → R} {t : Protocol G Q R A}

/-- The property may charge prices, restrict depth, forbid a probe, or
depend on the sequence of replies. It is local to a token and its input.
It need not be monotone under deletion of probes. -/
theorem universal_budget (ok : Universal f (fun v => run reply v t))
    (budget : G → X → List (Q × R) → A → Prop)
    (fits : ∀ v i, budget i (v i) (trace i reply v t) (run reply v t)) :
    ∃ i s, Prune i t s ∧ Only i s ∧ ∀ x,
      let u := fun _ : G => x
      run reply u s = f x ∧ budget i x (trace i reply u s) (f x) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have win : Wins reply (fun _ y a => a = f y) (fun _ _ => True) t :=
    fun v _ => universal_iff.mp ok v
  obtain ⟨i,s,sol⟩ := extract ⟨fun _ => x,fun _ => trivial⟩ win
  refine ⟨i,s,sol.prune,sol.prune.only,?_⟩
  intro y
  obtain ⟨eq,v,_,same,value,path⟩ := sol.live y trivial
  refine ⟨eq,?_⟩
  have property := fits v i
  rw [same,path,value,eq] at property
  exact property

end Protocol

end AsIf.Observation
