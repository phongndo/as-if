import AsIf.Semantics.Independent

/-!
The implementation sees a profile of token states, never the environment
from which they were chosen. A source state can allow several answers.
What promises on the hidden environment still force the answer to be
valid for at least one of the actual token states?

The necessity direction quantifies over all functions of the profile.
For a restricted menu of probes, coverage still suffices, but a missing
profile need not be distinguishable by any program with those probes.
-/

namespace AsIf.Observation.Environment

variable {X A G : Type} {valid : X → A → Prop} {H : (X → Prop) → Prop}
  {compute : (G → X) → A} {f : X → A}

/-- Each permitted nonempty environment must contain a source witness.
For a deterministic source `valid x a := a = f x` this is refinement. -/
def Passes (H : (X → Prop) → Prop) (valid : X → A → Prop) (compute : (G → X) → A) :=
  ∀ p, H p → (∃ x, p x) → ∀ v, Shared.choices p v → ∃ x, p x ∧ valid x (compute v)

def Agrees (valid : X → A → Prop) (compute : (G → X) → A) :=
  ∀ v, ∃ i, valid (v i) (compute v)

theorem Agrees.passes (ok : Agrees valid compute) : Passes H valid compute := by
  intro p _ _ v hv
  obtain ⟨i,hit⟩ := ok v
  exact ⟨_,hv i,hit⟩

/-- The largest environment in which answer `a` is impossible. -/
def Bad (valid : X → A → Prop) (a : A) (x : X) := ¬ valid x a

/-- Every profile missing a witness for `a` fits in a permitted environment
that still rejects `a`. For a finite nonempty set of k tokens the profile
ranges are exactly the nonempty sets of at most k states. -/
def Covers (G : Type) (H : (X → Prop) → Prop) (valid : X → A → Prop) :=
  ∀ a (v : G → X), Shared.choices (Bad valid a) v →
    ∃ p, H p ∧ Shared.choices p v ∧ ∀ x, p x → Bad valid a x

section Coverage

variable [Nonempty G]

theorem Covers.agrees (cover : Covers G H valid) (ok : Passes H valid compute) :
    Agrees valid compute := by
  intro v
  apply Classical.byContradiction
  intro miss
  obtain ⟨p,hp,here,bad⟩ := cover (compute v) v (fun i hit => miss ⟨i,hit⟩)
  obtain ⟨j⟩ := ‹Nonempty G›
  obtain ⟨x,hx,yes⟩ := ok p hp ⟨_,here j⟩ v here
  exact bad x hx yes

/-- It suffices to test one maximal bad environment per answer.
Empty ones impose no tests. -/
theorem bad_iff :
    Passes (fun p => ∃ a, p = Bad valid a) valid compute ↔ Agrees valid compute := by
  have cover : Covers G (fun p => ∃ a, p = Bad valid a) valid :=
    fun a _ miss => ⟨_,⟨a,rfl⟩,miss,fun _ h => h⟩
  exact ⟨cover.agrees, Agrees.passes⟩

theorem all_iff : Passes (fun _ => True) valid compute ↔ Agrees valid compute := by
  refine ⟨fun ok => bad_iff.mp ?_, Agrees.passes⟩
  exact fun p _ => ok p trivial

/-- Necessity needs only one passing implementation. Replace its answer
on a single uncovered profile. Every permitted environment containing
this profile must then accept the replacement via some extra state. -/
theorem covers_iff_of_passes {base : (G → X) → A} (passes : Passes H valid base) :
    Covers G H valid ↔ ∀ compute : (G → X) → A, Passes H valid compute → Agrees valid compute := by
  classical
  refine ⟨fun cover _ => cover.agrees, ?_⟩
  intro force a v miss
  apply Classical.byContradiction
  intro absent
  let change := fun w => if w = v then a else base w
  have ok : Passes H valid change := by
    intro p hp inhabited w here
    by_cases eq : w = v
    · subst w
      simp only [change, ite_eq_left rfl]
      apply Classical.byContradiction
      intro no
      exact absent ⟨p,hp,here,fun x hx hit => no ⟨x,hx,hit⟩⟩
    · simpa only [change, ite_eq_right eq] using passes p hp inhabited w here
  obtain ⟨i,hit⟩ := force change ok v
  exact miss i (by simpa [change] using hit)

/-- With a total source relation, answering for one fixed token gives
the initial implementation. No finiteness or decidable equality is needed. -/
theorem covers_iff (total : ∀ x, ∃ a, valid x a) :
    Covers G H valid ↔ ∀ compute : (G → X) → A, Passes H valid compute → Agrees valid compute := by
  obtain ⟨i⟩ := ‹Nonempty G›
  have ok : Agrees valid (fun v : G → X => Classical.choose (total (v i))) :=
    fun v => ⟨i,Classical.choose_spec (total (v i))⟩
  exact covers_iff_of_passes ok.passes

/-- The exact criterion for a restricted family to imply Universal
for every implementation of a deterministic source observation. -/
theorem covers_iff_universal :
    Covers G H (fun x a => a = f x) ↔
      ∀ compute : (G → X) → A,
        (∀ p, H p → (∃ x, p x) → Refines (Shared.choices p) compute p f) →
          Universal f compute := by
  simp only [universal_iff]
  exact covers_iff (fun x => ⟨f x,rfl⟩)

/-- For a Boolean source it suffices to respect unanimous profiles.
These are precisely the tests on the two monochromatic fibers. -/
theorem boolean_iff {f : X → Bool} {compute : (G → X) → Bool} :
    Universal f compute ↔ ∀ b v, (∀ i, f (v i) = b) → compute v = b := by
  rw [universal_iff]
  constructor
  · intro ok b v same
    obtain ⟨i,hit⟩ := ok v
    exact hit.trans (same i)
  · intro unanimous v
    apply Classical.byContradiction
    intro miss
    have opposite (i) : f (v i) = !(compute v) :=
      (show ∀ x y : Bool, x ≠ y → x = !y by decide) _ _ (fun h => miss ⟨i,h.symm⟩)
    exact (show ∀ x : Bool, x ≠ !x by decide) _ (unanimous _ v opposite)

end Coverage

section Adaptive

open Protocol

variable {Q R : Type} {reply : G → Q → X → R} {t : Protocol G Q R A}
  {cell : G → X → Prop} {v : G → X} {a : A}

/-- Each path to a leaf imposes a separate cell of possible states on
each token. Repeated questions constrain the same state. A dead path
can have an empty cell. -/
inductive Leaf (reply : G → Q → X → R) :
    Protocol G Q R A → A → (G → X → Prop) → Prop
  | done (a : A) : Leaf reply (.done a) a (fun _ _ => True)
  | ask {g q next a cell} (r : R) (child : Leaf reply (next r) a cell) :
      Leaf reply (.ask g q next) a (fun i x => cell i x ∧ (i = g → reply g q x = r))

theorem Leaf.run_eq (leaf : Leaf reply t a cell) (here : Inside cell v) :
    run reply v t = a := by
  induction leaf with
  | done => rfl
  | @ask g q next a cell r child ih =>
    rw [run, (here g).2 rfl]
    exact ih (fun i => (here i).1)

theorem reached (reply : G → Q → X → R) (t : Protocol G Q R A) (v : G → X) :
    ∃ cell, Leaf reply t (run reply v t) cell ∧ Inside cell v := by
  induction t with
  | done a => exact ⟨_,.done a,fun _ => trivial⟩
  | ask g q next ih =>
    obtain ⟨cell,child,here⟩ := ih (reply g q (v g))
    refine ⟨_,.ask _ child,fun i => ⟨here i,?_⟩⟩
    rintro rfl
    rfl

variable [Nonempty G]

/-- The exact test for a particular protocol. A violation needs one
permitted environment rejecting the leaf's answer and meeting all the
leaf's cells. Each intersection may supply a different token state. -/
theorem passes_iff_leaves :
    Passes H valid (fun v => run reply v t) ↔
      ∀ a cell, Leaf reply t a cell → ∀ p, H p → (∀ x, p x → Bad valid a x) →
        ¬ ∀ i, ∃ x, p x ∧ cell i x := by
  constructor
  · intro ok a cell leaf p hp bad hits
    let v := fun i => Classical.choose (hits i)
    have both (i) : p (v i) ∧ cell i (v i) := Classical.choose_spec (hits i)
    obtain ⟨j⟩ := ‹Nonempty G›
    obtain ⟨x,hx,yes⟩ := ok p hp ⟨_,(both j).1⟩ v (fun i => (both i).1)
    exact bad x hx ((leaf.run_eq (v := v) (fun i => (both i).2)) ▸ yes)
  · intro safe p hp _ v here
    obtain ⟨cell,leaf,inside⟩ := reached reply t v
    apply Classical.byContradiction
    intro miss
    exact safe _ _ leaf p hp (fun x hx ok => miss ⟨x,hx,ok⟩) (fun i => ⟨_,here i,inside i⟩)

/-- Coverage lets the unrestricted pruning theorem apply. Its witnesses
are completions by arbitrary states, not necessarily in one prescribed p. -/
theorem Covers.extract [Nonempty X] [DecidableEq G] (cover : Covers G H valid)
    (passes : Passes H valid (fun v => run reply v t)) :
    ∃ i s, Solves reply (fun _ => valid) (fun _ _ => True) i t s := by
  obtain ⟨x⟩ := ‹Nonempty X›
  exact Protocol.extract ⟨fun _ => x,fun _ => trivial⟩ (fun v _ => cover.agrees passes v)

end Adaptive

/-- The nonempty products of two Boolean subsets are exactly the bit
subcubes. Including empty products does not change any test. -/
def Subcube (p : Bool × Bool → Prop) :=
  ∃ u w : Bool → Prop, ∀ x, p x ↔ u x.1 ∧ w x.2

/-- One token reveals only the first bit, the other only the second.
Their mixed pair is legal in every subcube. On the diagonal 00,11
the two states agree on XOR but the mixed answer is the opposite. -/
theorem xor_subcubes :
    let view := fun (i : Bool) (x : Bool × Bool) => if i then x.2 else x.1
    let f := fun x : Bool × Bool => xor x.1 x.2
    let t : Protocol Bool Unit Bool Bool :=
      .ask false () fun a => .ask true () fun b => .done (xor a b)
    let compute := fun v => Protocol.run (fun i _ => view i) v t
    (∀ p, Subcube p → Refines (Shared.choices p) compute p f) ∧
    ¬ Universal f compute ∧ ∀ i, ¬ Sufficient (view i) f := by
  intro view f t compute
  refine ⟨?_,?_,?_⟩
  · rintro p ⟨u,w,product⟩ v here
    exact ⟨((v false).1,(v true).2), (product _).mpr
      ⟨((product _).mp (here false)).1,((product _).mp (here true)).2⟩,rfl⟩
  · intro ok
    obtain ⟨⟨a,b⟩,eq,hit⟩ := ok (fun x => x.1 = x.2) ⟨(false,false),rfl⟩
      (fun i => (i,i)) (fun _ => rfl)
    change a = b at eq
    subst b
    cases a <;> contradiction
  · intro i enough
    cases i
    · have := enough (false,false) (false,true) rfl
      contradiction
    · have := enough (false,false) (true,false) rfl
      contradiction

end AsIf.Observation.Environment
