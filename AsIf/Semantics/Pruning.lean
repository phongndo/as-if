import AsIf.Semantics.Observation

/-!
Adaptive access to independently chosen states. Every question addresses
one token. The reply depends only on its choice and the question asked.
The same token keeps its choice, and answers may influence all subsequent
questions, including which token to use next.

A result is legal if one of the tokens can justify it. Even under this
weak condition, a correct tree contains a complete strategy for one
fixed token. The strategy is obtained by pruning at the other probes.

The induction adapts Beimel, Ben Daniel, Kushilevitz and Weinreb,
§6, Lemma 6.1 of their 2011 manuscript. We track the realized private
trace for each retained state. See docs/choice-sharing.md.
-/

namespace AsIf.Observation

inductive Protocol (G Q R A : Type) where
  | done (answer : A)
  | ask (g : G) (q : Q) (next : R → Protocol G Q R A)

namespace Protocol

variable {G Q R A X : Type}

def run (reply : G → Q → X → R) (v : G → X) : Protocol G Q R A → A
  | .done a => a
  | .ask g q next => run reply v (next (reply g q (v g)))

/-- Preserve every branch at a question addressed to i. Elsewhere one
may select a child, possibly a different child at different nodes. -/
inductive Prune (i : G) : Protocol G Q R A → Protocol G Q R A → Prop
  | done (a : A) : Prune i (.done a) (.done a)
  | keep {q next rest} (children : ∀ r, Prune i (next r) (rest r)) :
      Prune i (.ask i q next) (.ask i q rest)
  | skip {g q next s} (diff : i ≠ g) (r : R) (child : Prune i (next r) s) :
      Prune i (.ask g q next) s

/-- The extracted tree can ask questions only of its selected token. -/
def Only (i : G) : Protocol G Q R A → Prop
  | .done _ => True
  | .ask g _ next => g = i ∧ ∀ r, Only i (next r)

theorem Prune.only {i : G} {t s : Protocol G Q R A} (h : Prune i t s) : Only i s := by
  induction h with
  | done => trivial
  | keep _ ih => exact ⟨rfl,ih⟩
  | skip _ _ _ ih => exact ih

variable [DecidableEq G]

def trace (i : G) (reply : G → Q → X → R) (v : G → X) :
    Protocol G Q R A → List (Q × R)
  | .done _ => []
  | .ask g q next =>
    let r := reply g q (v g)
    let rest := trace i reply v (next r)
    if i = g then (q,r) :: rest else rest

/-- Used only off the reachable part of the tree. -/
private theorem any_pruning (i : G) (r : R) (t : Protocol G Q R A) :
    ∃ s, Prune i t s := by
  induction t with
  | done a => exact ⟨_, .done a⟩
  | ask g q next ih =>
    by_cases same : i = g
    · subst g
      exact ⟨_, .keep fun j => Classical.choose_spec (ih j)⟩
    · exact ⟨_, .skip same r (Classical.choose_spec (ih r))⟩

variable {reply : G → Q → X → R} {valid : G → X → A → Prop} {region : G → X → Prop}
  {t s : Protocol G Q R A} {i g : G} {q : Q} {r : R} {v : G → X}

def Inside (region : G → X → Prop) (v : G → X) := ∀ j, region j (v j)

def Wins (reply : G → Q → X → R) (valid : G → X → A → Prop)
    (region : G → X → Prop) (t : Protocol G Q R A) :=
  ∀ v, Inside region v → ∃ i, valid i (v i) (run reply v t)

/-- Besides correctness, retain an actual execution of t witnessing
the answer and the whole local transcript on each selected input. -/
structure Solves (reply : G → Q → X → R) (valid : G → X → A → Prop)
    (region : G → X → Prop) (i : G) (t s : Protocol G Q R A) : Prop where
  prune : Prune i t s
  live : ∀ x, region i x →
    let u := fun _ : G => x
    valid i x (run reply u s) ∧
    ∃ v, Inside region v ∧ v i = x ∧
      run reply v t = run reply u s ∧ trace i reply v t = trace i reply u s

private def after (region : G → X → Prop) (reply : G → Q → X → R) (g : G) (q : Q) (r : R)
    (j : G) (x : X) := region j x ∧ (j = g → reply g q x = r)

private theorem update (here : Inside region v) {x : X} (possible : region g x)
    (reply : G → Q → X → R) (q : Q) :
    ∃ w, Inside (after region reply g q (reply g q x)) w := by
  refine ⟨fun j => if j = g then x else v j, ?_⟩
  intro j
  by_cases same : j = g
  · subst j
    exact ⟨by simpa using possible, by simp⟩
  · exact ⟨by simpa [same] using here j, fun e => False.elim (same e)⟩

omit [DecidableEq G] in
private theorem branch {next : R → Protocol G Q R A}
    (ok : Wins reply valid region (.ask g q next)) (r : R) :
    Wins reply valid (after region reply g q r) (next r) := by
  intro v hv
  have win := ok v (fun j => (hv j).1)
  rwa [run, (hv g).2 rfl] at win

private theorem skip {next : R → Protocol G Q R A}
    (away : i ≠ g) (sol : Solves reply valid (after region reply g q r) i (next r) s) :
    Solves reply valid region i (.ask g q next) s := by
  refine ⟨.skip away r sol.prune, ?_⟩
  intro x hx
  obtain ⟨ok,v,hv,e,a,b⟩ := sol.live x ⟨hx,fun eq => False.elim (away eq)⟩
  refine ⟨ok,v,fun j => (hv j).1,e,?_,?_⟩
  · rwa [run, (hv g).2 rfl]
  · simp only [trace, (hv g).2 rfl, ite_eq_right away, b]

private theorem keep {next : R → Protocol G Q R A}
    (here : Inside region v)
    (children : ∀ r, ∃ s, Prune g (next r) s ∧
      ((∃ w, Inside (after region reply g q r) w) →
        Solves reply valid (after region reply g q r) g (next r) s)) :
    ∃ s, Solves reply valid region g (.ask g q next) s := by
  let rest := fun r => Classical.choose (children r)
  have spec := fun r => Classical.choose_spec (children r)
  refine ⟨.ask g q rest,.keep (fun r => (spec r).1),?_⟩
  intro x hx
  let r := reply g q x
  have sol := (spec r).2 (update here hx reply q)
  obtain ⟨ok,w,hw,eq,a,b⟩ := sol.live x ⟨hx,fun _ => rfl⟩
  refine ⟨ok,w,fun j => (hw j).1,eq,?_,?_⟩
  · rw [run, run, eq]
    exact a
  · simp only [trace, eq, ite_eq_left, List.cons.injEq, true_and]
    exact b

/-- Adaptive extraction. Different possible replies may justify different
tokens. If any child can solve an untouched token, its projection already
works on that token's entire domain. Otherwise all live children solve the
probed token and can be joined by keeping the question. -/
theorem extract (nonempty : ∃ v, Inside region v) (ok : Wins reply valid region t) :
    ∃ i s, Solves reply valid region i t s := by
  induction t generalizing region with
  | done a =>
    have forced : ∃ i, ∀ x, region i x → valid i x a := by
      apply Classical.byContradiction
      intro no
      have bad (i : G) : ∃ x, region i x ∧ ¬ valid i x a := by
        apply Classical.byContradiction
        intro none
        exact no ⟨i, fun x hx => Classical.byContradiction fun ne => none ⟨x,hx,ne⟩⟩
      obtain ⟨i,yes⟩ := ok (fun j => Classical.choose (bad j))
        (fun j => (Classical.choose_spec (bad j)).1)
      exact (Classical.choose_spec (bad i)).2 yes
    obtain ⟨i,validAt⟩ := forced
    obtain ⟨v,hv⟩ := nonempty
    refine ⟨i, _, .done a, ?_⟩
    intro x hx
    refine ⟨validAt x hx,fun j => if j = i then x else v j,?_,by simp,rfl,rfl⟩
    intro j
    by_cases eq : j = i
    · subst j
      simpa using hx
    · simpa [eq] using hv j
  | ask g q next ih =>
    by_cases other : ∃ i r s, i ≠ g ∧
        Solves reply valid (after region reply g q r) i (next r) s
    · obtain ⟨i,r,s,away,sol⟩ := other
      exact ⟨i,s,skip away sol⟩
    obtain ⟨v,hv⟩ := nonempty
    refine ⟨g,keep hv ?_⟩
    intro r
    by_cases live : ∃ w, Inside (after region reply g q r) w
    · obtain ⟨i,s,sol⟩ := ih r live (branch ok r)
      have eq : i = g := Classical.byContradiction fun ne => other ⟨i,r,s,ne,sol⟩
      subst i
      exact ⟨s,sol.prune,fun _ => sol⟩
    · obtain ⟨s,sub⟩ := any_pruning g r (next r)
      exact ⟨s,sub,fun hit => False.elim (live hit)⟩

end Protocol

end AsIf.Observation
