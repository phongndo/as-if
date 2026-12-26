import AsIfReal.GuardSharp

/-!
Counting edges cut by an adaptive protocol.

Orient a changing edge of the Boolean cube from one to zero. On the
input at its tail, a question mentioning that bit must have succeeded.
When a query would cover m fresh sites, at most one in 2^m of the
inputs reaching it pass. Earlier negative replies destroy independence
but preserve downward closure outside the known ones. This bounds
the uniform mean sensitivity by the uniform mean number of queries.
-/

namespace AsIfReal.GuardPositive

open AsIf.Observation GuardMean QuestionFibers Finset

variable {I Q Y Z : Type} (asks : Q → Finset I)

private theorem passed {q : Q} {x : Word I} :
    passes asks q x = true ↔ ∀ i ∈ asks q, x i = true := by
  simp only [passes, decide_eq_true_eq]

/-- s is the population reaching this node. The questions answered yes
have established the ones in p. Earlier negative replies leave the
population closed under changing any remaining ones to zeros. -/
private structure Closed (s : Finset (Word I)) (p : Finset I) : Prop where
  on : ∀ x ∈ s, ∀ i ∈ p, x i = true
  down : ∀ x ∈ s, ∀ y : Word I,
    (∀ i, y i = true → x i = true) → (∀ i ∈ p, y i = true) → y ∈ s

private theorem closed_no {s : Finset (Word I)} {p : Finset I}
    (h : Closed s p) (q : Q) :
    Closed (s.filter fun x => passes asks q x ≠ true) p := by
  refine ⟨fun x hx => h.on x (mem_filter.mp hx).1,?_⟩
  intro x hx y lower on
  obtain ⟨inside,no⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨h.down x inside y lower on,fun yes => no ((passed asks).mpr ?_)⟩
  exact fun i hi => lower i ((passed asks).mp yes i hi)

variable [DecidableEq I]

private theorem closed_yes {s : Finset (Word I)} {p : Finset I}
    (h : Closed s p) (q : Q) :
    Closed (s.filter fun x => passes asks q x = true) (asks q ∪ p) := by
  constructor
  · intro x hx i hi
    obtain ⟨inside,yes⟩ := mem_filter.mp hx
    rcases mem_union.mp hi with asked | old
    · exact (passed asks).mp yes i asked
    · exact h.on x inside i old
  · intro x hx y lower on
    exact mem_filter.mpr ⟨h.down x (mem_filter.mp hx).1 y lower
      (fun i hi => on i (mem_union_right _ hi)),
      (passed asks).mpr (fun i hi => on i (mem_union_left _ hi))⟩

-- Overwrite only the new bits of a passing input with an arbitrary pattern.
-- The input is recoverable since those bits started as ones.
private theorem capacity {s : Finset (Word I)} {p : Finset I}
    (h : Closed s p) (q : Q) :
    (s.filter fun x => passes asks q x = true).card * 2^(asks q \ p).card ≤ s.card := by
  let m := asks q \ p
  let u := s.filter fun x => passes asks q x = true
  let put : (↥u × (↥m → Bool)) → Word I :=
    fun z i => if hi : i ∈ m then z.2 ⟨i,hi⟩ else z.1.val i
  have forced (z : ↥u) (i) (hi : i ∈ m) : z.val i = true :=
    (passed asks).mp (mem_filter.mp z.property).2 i (mem_sdiff.mp hi).1
  have inside (z) : put z ∈ s := by
    apply h.down z.1.val (mem_filter.mp z.1.property).1
    · intro i on
      by_cases hi : i ∈ m
      · exact forced _ _ hi
      · simpa [put, hi] using on
    · intro i hi
      have out : i ∉ m := fun hm => (mem_sdiff.mp hm).2 hi
      simpa [put, out] using h.on z.1.val (mem_filter.mp z.1.property).1 i hi
  let encode : (↥u × (↥m → Bool)) → ↥s := fun z => ⟨put z, inside z⟩
  have inj : Function.Injective encode := by
    intro z w same
    have eq : put z = put w := congrArg Subtype.val same
    refine Prod.ext (Subtype.ext (funext fun i => ?_)) (funext fun i => ?_)
    · by_cases hi : i ∈ m
      · exact (forced z.1 i hi).trans (forced w.1 i hi).symm
      · simpa [put,hi] using congrFun eq i
    · simpa [put,i.property] using congrFun eq i.val
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_coe] using Fintype.card_le_of_injective encode inj

private theorem credit (m : Nat) : 2 * m ≤ 2^m := by
  induction m with
  | zero => decide
  | succ m ih =>
    cases m with
    | zero => decide
    | succ m => rw [pow_succ]; omega

variable [Fintype I]

noncomputable def edges (f : Word I → Z) (x : Word I) : Finset I := by
  classical
  exact univ.filter fun i => x i = true ∧ f (Function.update x i false) ≠ f x

theorem mem_edges {f : Word I → Z} {x : Word I} {i : I} :
    i ∈ edges f x ↔ x i = true ∧ f (Function.update x i false) ≠ f x := by
  classical
  unfold edges
  exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_univ _, h⟩⟩

private theorem account (f : Word I → Z) (t : Tree Q Y)
    (s : Finset (Word I)) (p : Finset I) (h : Closed s p)
    (ok : ∀ x ∈ s, ∀ y ∈ s, answer asks t x = answer asks t y → f x = f y) :
    ∑ x ∈ s, 2 * (edges f x).card ≤
      (∑ x ∈ s, cost asks t x) + s.card * (2 * p.card) := by
  induction t generalizing p s with
  | done a =>
    have covered (x) (hx : x ∈ s) : edges f x ⊆ p := by
      intro i hi
      by_contra out
      apply (mem_edges.mp hi).2
      refine ok _ ?_ x hx rfl
      apply h.down x hx
      · intro j hj
        by_cases e : j = i
        · simp [e] at hj
        · simpa [e] using hj
      · intro j hj
        have ne : j ≠ i := fun e => out (e ▸ hj)
        simpa [ne] using h.on x hx j hj
    calc
      _ ≤ ∑ _x ∈ s, 2 * p.card := Finset.sum_le_sum fun x hx =>
        Nat.mul_le_mul_left _ (Finset.card_le_card (covered x hx))
      _ ≤ _ := by simp
  | ask g q next ih =>
    cases g
    let b := fun x => passes asks q x = true
    let u := s.filter b
    let v := s.filter fun x => ¬ b x
    have child (a : Bool) (r : Finset (Word I)) (sub : r ⊆ s)
        (same : ∀ x ∈ r, passes asks q x = a) :
        ∀ x ∈ r, ∀ y ∈ r, answer asks (next a) x = answer asks (next a) y → f x = f y := by
      intro x hx y hy eq
      apply ok x (sub hx) y (sub hy)
      rw [answer_ask,answer_ask,same x hx,same y hy]
      exact eq
    have yes (x) (hx : x ∈ u) : passes asks q x = true := (mem_filter.mp hx).2
    have no (x) (hx : x ∈ v) : passes asks q x = false :=
      Bool.eq_false_iff.mpr (mem_filter.mp hx).2
    have pass := ih true u (asks q ∪ p) (closed_yes asks h q)
      (child _ u (filter_subset _ _) yes)
    have fail := ih false v p (closed_no asks h q) (child _ v (filter_subset _ _) no)
    have paid : u.card * (2 * (asks q \ p).card) ≤ s.card :=
      (Nat.mul_le_mul_left _ (credit _)).trans (capacity asks h q)
    have split : u.card + v.card = s.card := card_filter_add_card_filter_not b
    have total : (∑ x ∈ s, cost asks (.ask () q next) x) =
        (∑ x ∈ u, cost asks (next true) x) +
        (∑ x ∈ v, cost asks (next false) x) + s.card := by
      simp only [cost_ask, sum_add_distrib, sum_const, Nat.nsmul_eq_mul, Nat.mul_one]
      rw [← Finset.sum_filter_add_sum_filter_not s b]
      congr 2
      · exact Finset.sum_congr rfl fun x hx => by rw [yes x hx]
      · exact Finset.sum_congr rfl fun x hx => by rw [no x hx]
    have gain : u.card * (2 * (asks q ∪ p).card) + v.card * (2 * p.card) =
        u.card * (2 * (asks q \ p).card) + s.card * (2 * p.card) := by
      rw [← card_sdiff_add_card, ← split]
      ring
    rw [total, ← Finset.sum_filter_add_sum_filter_not s b]
    change (∑ x ∈ u, 2 * (edges f x).card) + (∑ x ∈ v, 2 * (edges f x).card) ≤ _
    refine (Nat.add_le_add pass fail).trans ?_
    rw [add_add_add_comm, gain, ← add_assoc]
    exact Nat.add_le_add_right (Nat.add_le_add_left paid _) _

/-- Each edge is counted once from its endpoint with value true.
Multiplying by two counts changing single-bit flips on both endpoints. -/
noncomputable def changes (f : Word I → Z) : Nat := ∑ x, 2 * (edges f x).card

/-- Uniform mean sensitivity is at most the mean number of questions.
The input count is the common denominator. The result type is arbitrary. -/
theorem sensitivity (f : Word I → Z) (t : Tree Q Y)
    (ok : Sufficient (answer asks t) f) : changes f ≤ ∑ x, cost asks t x := by
  have start : Closed (univ : Finset (Word I)) ∅ :=
    ⟨fun _ _ _ h => (notMem_empty _ h).elim, fun _ _ _ _ _ => mem_univ _⟩
  simpa only [changes,card_empty,Nat.mul_zero,Nat.add_zero] using
    account asks f t univ ∅ start (fun x _ y _ => ok y x)

/-- For a conjunction table we can count downward changing edges by
taking the union of the masks that passed. -/
theorem support {x : Word I} {i : I} :
    i ∈ edges (GuardSharp.table asks) x ↔
      GuardTests.support asks (fun j => x j = true) i := by
  rw [mem_edges]
  constructor
  · rintro ⟨_,diff⟩
    by_contra absent
    apply diff
    funext q
    rw [Bool.eq_iff_iff,GuardSharp.yes,GuardSharp.yes]
    constructor
    · intro pass j hj
      by_cases eq : j = i
      · have := pass j hj
        simp [eq] at this
      · simpa [eq] using pass j hj
    · intro pass j hj
      have ne : j ≠ i := fun eq => absent ⟨q,pass,eq ▸ hj⟩
      simpa [ne] using pass j hj
  · rintro ⟨q,pass,hi⟩
    refine ⟨pass i hi,?_⟩
    intro same
    have ok := (congrFun same q).trans ((GuardSharp.yes asks).mpr pass)
    have contradiction := (GuardSharp.yes asks).mp ok i hi
    simp at contradiction

end AsIfReal.GuardPositive
