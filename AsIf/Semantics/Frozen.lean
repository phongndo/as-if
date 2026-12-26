import AsIf.Semantics.Observation

/-!
# When can one choice stand for several reads?

Fix a public input and prestate. A comparison observes one Boolean. If its
strict source is poison, either defined answer refines it. Otherwise a
single legal source execution must produce the answer. The caller must
justify strictness and the set of joint choices, and separately rule out
target poison. This file has no LLVM instruction semantics.
-/

namespace AsIf.Observation.Frozen

variable {T R W : Type}

/-- Defined answers permitted by a strict source, for a given set of legal
operand occurrences. Keeping the occurrences together preserves correlations. -/
def answers (poison : Prop) (reads : R → Prop) (test : R → Bool) (b : Bool) : Prop :=
  poison ∨ ∃ r, reads r ∧ test r = b

/-- Resolve all occurrences from one target execution. The source need not
make the same choices on its other executions. -/
theorem resolve {target : T → Prop} {run : T → Bool} {poison : Prop}
    {reads : R → Prop} {test : R → Bool} (pick : T → R)
    (legal : ∀ t, target t → ¬poison → reads (pick t))
    (same : ∀ t, target t → ¬poison → run t = test (pick t)) :
    Refines target run (answers poison reads test) id := by
  intro t ht
  refine ⟨run t, ?_, rfl⟩
  by_cases h : poison
  · exact .inl h
  · exact .inr ⟨pick t, legal t ht h, (same t ht h).symm⟩

/-- A proposed assembly of operand occurrences works uniformly over all
Boolean consumers exactly when every assembled tuple is legal or the source
is poison. A particular consumer may hide an illegal tuple. -/
theorem uniform (target : T → Prop) (poison : Prop) (reads : R → Prop) (pick : T → R) :
    (∀ test : R → Bool, Refines target (test ∘ pick) (answers poison reads test) id) ↔
      ∀ t, target t → ¬poison → reads (pick t) := by
  classical
  constructor
  · intro safe t ht hp
    obtain ⟨b,possible,eq⟩ := safe (fun r => decide (reads r)) t ht
    obtain ⟨r,hr,rfl⟩ := possible.resolve_left hp
    exact of_decide_eq_true (eq.trans (decide_eq_true hr))
  · exact fun h _ => resolve pick h (fun _ _ _ => rfl)

/-- A sign and magnitude, for example, may come from independent reads
precisely for sets closed under recombining those two fields. -/
theorem splice {A B : Type} (allowed : A × B → Prop) :
    (∀ test : A × B → Bool,
      Refines (fun p : (A × B) × (A × B) => allowed p.1 ∧ allowed p.2)
        (fun p => test (p.1.1, p.2.2)) (answers False allowed test) id) ↔
      ∀ x y, allowed x → allowed y → allowed (x.1, y.2) := by
  refine (uniform (fun p : (A × B) × (A × B) => allowed p.1 ∧ allowed p.2)
    False allowed (fun p => (p.1.1, p.2.2))).trans ?_
  exact ⟨fun h x y hx hy => h (x,y) ⟨hx,hy⟩ id, fun h p hp _ => h _ _ hp.1 hp.2⟩

inductive Input (W : Type) where
  | fixed (w : W)
  | undef
  | poison

def permits : Input W → W → Prop
  | .fixed w, a => a = w
  | .undef, _ => True
  | .poison, _ => True

/-- One frozen word per argument role, reused for the whole target. -/
def choices (x y : Input W) (p : W × W) := permits x p.1 ∧ permits y p.2

theorem active [Nonempty W] (x y : Input W) : ∃ p, choices x y p := by
  have h (i : Input W) : ∃ a, permits i a := by
    obtain ⟨w⟩ := ‹Nonempty W›
    cases i with
    | fixed a => exact ⟨a,rfl⟩
    | undef | poison => exact ⟨w,trivial⟩
  obtain ⟨a,ha⟩ := h x
  obtain ⟨b,hb⟩ := h y
  exact ⟨(a,b),ha,hb⟩

/-- The source may read `x` twice, as in `x / (y - x)`. A two-read
source can ignore the last argument. This specialization assumes independent
arguments with no pre-existing constraint besides their fixed words. -/
def source (x y : Input W) (test : W → W → W → Bool) :=
  answers (x = .poison ∨ y = .poison)
    (fun r : W × W × W => permits x r.1 ∧ permits y r.2.1 ∧ permits x r.2.2)
    (fun r => test r.1 r.2.1 r.2.2)

def Correct (run : W → W → Bool) (test : W → W → W → Bool) : Prop :=
  ∀ x y, Refines (choices x y) (fun p => run p.1 p.2) (source x y test) id

/-- For a deterministic target on two frozen words, refinement at every input
is equivalent to just the defined-word equation on the diagonal. -/
theorem once {run : W → W → Bool} {test : W → W → W → Bool} :
    Correct run test ↔ ∀ a b, run a b = test a b a := by
  constructor
  · intro h a b
    obtain ⟨v,hv,eq⟩ := h (.fixed a) (.fixed b) (a,b) ⟨rfl,rfl⟩
    rcases hv with (h | h) | ⟨⟨u,t,w⟩,⟨hu,ht,hw⟩,h⟩
    · contradiction
    · contradiction
    · change u = a at hu
      change t = b at ht
      change w = a at hw
      subst u t w
      exact eq.trans h.symm
  · intro same x y
    exact resolve (fun p => (p.1,p.2,p.1)) (fun _ h _ => ⟨h.1,h.2,h.1⟩)
      (fun _ _ _ => same _ _)

/-- The denominator is now read by two independent freezes. -/
def Split (run : W → W → W → Bool) (test : W → W → W → Bool) : Prop :=
  ∀ x y, Refines
    (fun r : W × W × W => permits x r.1 ∧ permits y r.2.1 ∧ permits y r.2.2)
    (fun r => run r.1 r.2.1 r.2.2) (source x y test) id

/-- The first proof can be reused if the two choices can be represented
by one word. Idempotence preserves a fixed input. Closure is automatic
for the other constructors of Input. See `splice` for restricted sets. -/
theorem merge {run : W → W → Bool} {test split : W → W → W → Bool}
    (correct : Correct run test) (join : W → W → W) (fixed : ∀ v, join v v = v)
    (same : ∀ x y z, split x y z = run x (join y z)) : Split split test := by
  intro x y
  apply Refines.trans (h := correct x y)
  rintro ⟨a,b,c⟩ ⟨ha,hb,hc⟩
  refine ⟨(a,join b c),⟨ha,?_⟩,same a b c⟩
  cases y with
  | fixed v =>
    change b = v at hb
    change c = v at hc
    subst b c
    exact fixed v
  | undef | poison => trivial

/-- Recombine disjoint fields of two choices. -/
def fields (mask a b : BitVec n) := (a &&& mask) ||| (b &&& ~~~mask)

theorem fields_same (m a : BitVec n) : fields m a a = a := by
  rw [fields, ← BitVec.and_or_distrib_left, BitVec.or_not_self, BitVec.and_allOnes]

theorem fields_left (m a b : BitVec n) : fields m a b &&& m = a &&& m := by
  simp [fields, BitVec.and_or_distrib_right, BitVec.and_assoc]

theorem fields_right (m a b : BitVec n) : fields m a b &&& ~~~m = b &&& ~~~m := by
  simp [fields, BitVec.and_or_distrib_right, BitVec.and_assoc]

end AsIf.Observation.Frozen
