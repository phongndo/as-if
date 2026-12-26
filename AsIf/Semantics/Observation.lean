/-!
An observation is what a caller can distinguish. The set `possible` describes
what the implementation still knows about the reference state. It may be an
overapproximation. A negative result is then relative to that information.
-/

namespace AsIf.Observation

variable {α β γ : Type} {possible : α → Prop} {observe : α → β} {answer : β}

/-- A certificate for one answer. The caller must separately show that the
actual state is possible. This also excludes a vacuous certificate. -/
def Forces (possible : α → Prop) (observe : α → β) (answer : β) : Prop :=
  ∀ x, possible x → observe x = answer

/-- Every target execution has a source execution giving the same observation.
Fix the public inputs and prestate, or return them as part of the observation.
The witness may depend on the entire target execution. Keep jointly observable
uses together. Inclusion alone constrains neither progress nor probabilities. -/
def Refines (target : γ → Prop) (run : γ → β)
    (source : α → Prop) (reference : α → β) : Prop :=
  ∀ y, target y → ∃ x, source x ∧ run y = reference x

variable {target : γ → Prop} {run : γ → β} {δ : Type}

theorem Refines.post (h : Refines target run possible observe) (f : β → δ) :
    Refines target (f ∘ run) possible (f ∘ observe) := by
  intro y hy
  obtain ⟨x,hx,eq⟩ := h y hy
  exact ⟨x,hx,congrArg f eq⟩

theorem Refines.trans {next : δ → Prop} {out : δ → β}
    (g : Refines next out target run) (h : Refines target run possible observe) :
    Refines next out possible observe := by
  intro z hz
  obtain ⟨y,hy,e⟩ := g z hz
  obtain ⟨x,hx,f⟩ := h y hy
  exact ⟨x,hx,e.trans f⟩

theorem Refines.transfer (h : Refines target run possible observe)
    (cert : Forces possible observe answer) : Forces target run answer := by
  intro y hy
  obtain ⟨x,hx,eq⟩ := h y hy
  exact eq.trans (cert x hx)

/-- Recording the input in both traces is equivalent to comparing the two
programs separately at each input. A single input can include the prestate. -/
theorem refines_per_input (given : γ → δ) (original : α → δ) :
    Refines target (fun y => (given y, run y)) possible (fun x => (original x, observe x)) ↔
    ∀ i, Refines (fun y => target y ∧ given y = i) run
      (fun x => possible x ∧ original x = i) observe := by
  constructor
  · intro h i y hy
    obtain ⟨x,hx,eq⟩ := h y hy.1
    obtain ⟨same,out⟩ := Prod.mk.inj eq
    exact ⟨x,⟨hx,same.symm.trans hy.2⟩,out⟩
  · intro h y hy
    obtain ⟨x,hx,out⟩ := h (given y) y ⟨hy,rfl⟩
    exact ⟨x,hx.1,Prod.ext hx.2.symm out⟩

/-- One completed call has an outcome. Model every failure to return
(including divergence, if applicable) by none. This lemma assumes the
execution space actually includes all those behaviors. -/
theorem returns_iff (outcome : γ → Option β) :
    ((∃ y, target y) ∧ Refines target outcome possible (some ∘ observe)) ↔
    ((∃ y, target y) ∧ (∀ y, target y → outcome y ≠ none)) ∧
      Refines (fun p : γ × β => target p.1 ∧ outcome p.1 = some p.2) Prod.snd
        possible observe := by
  constructor
  · rintro ⟨existsRun,h⟩
    refine ⟨⟨existsRun,?_⟩,?_⟩
    · intro y hy
      obtain ⟨x,_,eq⟩ := h y hy
      rw [eq]
      exact Option.some_ne_none _
    · rintro ⟨y,v⟩ ⟨hy,eq⟩
      obtain ⟨x,hx,e⟩ := h y hy
      exact ⟨x,hx,Option.some.inj (eq.symm.trans e)⟩
  · rintro ⟨⟨existsRun,total⟩,h⟩
    refine ⟨existsRun,?_⟩
    intro y hy
    cases eq : outcome y with
    | none => exact False.elim (total y hy eq)
    | some v =>
      obtain ⟨x,hx,e⟩ := h (y,v) ⟨hy,eq⟩
      exact ⟨x,hx,congrArg some e⟩

/-- A single Boolean test can witness any failure of refinement.
This quantifies over arbitrary postprocessing, including predicates
that a particular client might never use. -/
theorem refines_iff :
    Refines target run possible observe ↔
      ∀ test : β → Bool, Forces possible (test ∘ observe) true →
        Forces target (test ∘ run) true := by
  constructor
  · exact fun h test => (h.post test).transfer
  · classical
    intro all y hy
    let test := fun b => decide (∃ x, possible x ∧ b = observe x)
    have cert : Forces possible (test ∘ observe) true :=
      fun x hx => decide_eq_true ⟨x,hx,rfl⟩
    exact of_decide_eq_true (all test cert y hy)

/-- More information or fewer observations preserve a positive certificate. -/
theorem Forces.map (h : Forces possible observe answer)
    {refined : α → Prop} (inside : ∀ x, refined x → possible x) (post : β → γ) :
    Forces refined (fun x => post (observe x)) (post answer) :=
  fun x hx => congrArg post (h x (inside x hx))

/-- Two completions of the same information refute *every* proposed answer. -/
theorem collision {x y : α} (hx : possible x) (hy : possible y)
    (diff : observe x ≠ observe y) :
    ¬ ∃ b, Forces possible observe b := by
  rintro ⟨b, h⟩
  exact diff ((h x hx).trans (h y hy).symm)

/-- Sound on acceptance and unable to decide any more cases using only
`possible`. Completeness needs a nonempty set when the answer type has
more than one element. -/
def Exact (possible : α → Prop) (observe : α → β) (result : Option β) : Prop :=
  ∀ b, result = some b ↔ Forces possible observe b

/-- Two representative executions suffice when every observation matches
one of them. Both must be possible. The observations may coincide. -/
theorem exact_two [DecidableEq β] {left right : β}
    (cover : ∀ x, possible x → observe x = left ∨ observe x = right)
    (first : ∃ x, possible x ∧ observe x = left)
    (second : ∃ x, possible x ∧ observe x = right) :
    Exact possible observe (if left = right then some left else none) := by
  intro b
  constructor
  · split
    · rename_i same
      intro result x hx
      rcases cover x hx with h | h
      · exact h.trans (Option.some.inj result)
      · exact h.trans (same.symm.trans (Option.some.inj result))
    · intro result
      contradiction
  · intro forced
    obtain ⟨x,hx,l⟩ := first
    obtain ⟨y,hy,r⟩ := second
    rw [← l, ← r, forced x hx, forced y hy, ite_eq_left rfl]

/-- A complete guard transfers across equality of observable ranges.
The underlying sets of executions can have different types and sizes. -/
theorem Exact.transport {r : Option β} (h : Exact possible observe r)
    (forward : Refines target run possible observe)
    (backward : Refines possible observe target run) : Exact target run r :=
  fun b => (h b).trans ⟨forward.transfer, backward.transfer⟩

theorem Exact.reject_iff {result : Option β} (h : Exact possible observe result)
    {x : α} (hx : possible x) :
    result = none ↔ ∃ y, possible y ∧ observe x ≠ observe y := by
  constructor
  · intro empty
    apply Classical.byContradiction
    intro no
    have eq : Forces possible observe (observe x) := by
      intro y hy
      exact (Classical.byContradiction fun ne => no ⟨y, hy, ne⟩).symm
    have := (h _).mpr eq
    simp [empty] at this
  · rintro ⟨y, hy, diff⟩
    cases e : result with
    | none => rfl
    | some b => exact False.elim (collision hx hy diff ⟨b, (h b).mp e⟩)

/-- Keep the fallback lazy. No law about its cost or its side effects is assumed. -/
def finish (result : Option β) (fallback : Unit → β) : β :=
  match result with
  | some b => b
  | none => fallback ()

theorem Exact.finish_eq {result : Option β} (h : Exact possible observe result)
    {x : α} (hx : possible x) :
    finish result (fun _ => observe x) = observe x := by
  cases e : result with
  | none => rfl
  | some b => exact ((h b).mp e x hx).symm

/-- A view carries enough information to recover the observation. -/
def Sufficient (view : α → γ) (observe : α → β) : Prop :=
  ∀ x, Forces (fun y => view y = view x) observe (observe x)

theorem sufficient_of_decoder {view : α → γ} (decode : γ → β)
    (correct : ∀ x, decode (view x) = observe x) : Sufficient view observe := by
  intro x y same
  rw [← correct y, same, correct]

variable {σ : Type}

/-- With the same main result, these two side inputs may require
different answers. They must receive different messages. -/
def Confusable (main : α → γ) (side : α → σ) (observe : α → β) (a b : σ) : Prop :=
  ∃ x y, side x = a ∧ side y = b ∧ main x = main y ∧ observe x ≠ observe y

/-- A side encoder works exactly when it properly colors the graph.
Only the message is constrained to depend on the side input alone. -/
theorem sufficient_iff_coloring {main : α → γ} {side : α → σ} {send : σ → δ} :
    Sufficient (fun x => (main x, send (side x))) observe ↔
      ∀ a b, Confusable main side observe a b → send a ≠ send b := by
  constructor
  · rintro enough _ _ ⟨x,y,rfl,rfl,same,diff⟩ eq
    exact diff (enough y x (Prod.ext same eq))
  · intro proper x y eq
    exact Classical.byContradiction fun diff => proper (side y) (side x)
      ⟨y,x,rfl,rfl,congrArg Prod.fst eq,diff⟩ (congrArg Prod.snd eq)

/-- A clique in the confusability graph bounds the alphabet of any
message computed from the side input *alone*. -/
theorem alphabet {main : α → γ} {side : α → σ} {n : Nat} {send : σ → Fin n}
    (enough : Sufficient (fun x => (main x, send (side x))) observe)
    {xs : List σ} (pairs : xs.Pairwise (Confusable main side observe)) :
    xs.length ≤ n := by
  have distinct : (xs.map (fun a => (send a).val)).Nodup := by
    apply List.pairwise_map.mpr
    apply pairs.imp
    intro a b edge eq
    exact (sufficient_iff_coloring (send := send) (side := side)).mp enough
      a b edge (Fin.ext eq)
  have bound := distinct.length_le_of_subset (l₂ := List.range n) (by
    intro i mem
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp mem
    exact List.mem_range.mpr (send a).isLt)
  simpa using bound

end AsIf.Observation
