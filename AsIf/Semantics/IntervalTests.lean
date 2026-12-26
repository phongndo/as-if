import AsIf.Semantics.HitTests

/-!
Minimum tests for a specified vector of interval answers. Probe sets may
coincide, overlap, or be empty. Candidate point sets are unrestricted.
A point is forbidden if it belongs to any target-negative interval.
Use negative probes to cover those points and positive probes to force
the remaining answers.
-/

namespace AsIf.Observation.Hit

variable {Q : Type}

/-- A preorder on a finite, nonempty set has a minimal element. -/
private theorem minimal {want : Q → Prop} {le : Q → Q → Prop}
    (trans : ∀ {a b c}, le a b → le b c → le a c)
    (pool : List Q) (full : ∀ a, want a → a ∈ pool) (some : ∃ a, want a) :
    ∃ a, want a ∧ ∀ b, want b → le b a → le a b := by
  classical
  have pick (xs : List Q) (exists_here : ∃ a ∈ xs, want a) :
      ∃ a, want a ∧ ∀ b ∈ xs, want b → le b a → le a b := by
    induction xs with
    | nil => simp at exists_here
    | cons a xs ih =>
      by_cases rest : ∃ b ∈ xs, want b
      · obtain ⟨b,hb,small⟩ := ih rest
        by_cases better : want a ∧ le a b ∧ ¬ le b a
        · refine ⟨a,better.1,?_⟩
          intro c mem hc ca
          rcases List.mem_cons.mp mem with rfl | inside
          · exact ca
          · have bc := small c inside hc (trans ca better.2.1)
            exact False.elim (better.2.2 (trans bc ca))
        · refine ⟨b,hb,?_⟩
          intro c mem hc cb
          rcases List.mem_cons.mp mem with rfl | inside
          · exact Classical.byContradiction (fun no => better ⟨hc,cb,no⟩)
          · exact small c inside hc cb
      · obtain ⟨b,mem,hb⟩ := exists_here
        have eq (d) (in_list : d ∈ a :: xs) (wd : want d) : d = a :=
          (List.mem_cons.mp in_list).resolve_right fun h => rest ⟨d,h,wd⟩
        rw [eq b mem hb] at hb
        refine ⟨a,hb,?_⟩
        intro d hd wd da
        rw [eq d hd wd] at da ⊢
        exact da
  obtain ⟨c,hc⟩ := some
  obtain ⟨a,ha,best⟩ := pick pool ⟨c,full c hc,hc⟩
  exact ⟨a,ha,fun b h => best b (full b h) h⟩

theorem leftmost {want : Nat → Prop} {n} (bounded : ∀ x, want x → x < n)
    (any : ∃ x, want x) : ∃ x, want x ∧ ∀ y, want y → x ≤ y := by
  obtain ⟨x,w,h⟩ := minimal (le := (· ≤ ·)) (Nat.le_trans)
    (List.range n) (fun a b => List.mem_range.mpr (bounded a b)) any
  exact ⟨x,w,fun y wy => (Nat.le_total x y).elim id (h y wy)⟩

theorem rightmost {want : Nat → Prop} {n} (bounded : ∀ x, want x → x < n)
    (any : ∃ x, want x) : ∃ x, want x ∧ ∀ y, want y → y ≤ x := by
  obtain ⟨x,w,h⟩ := minimal (le := fun x y => y ≤ x) (fun a b => Nat.le_trans b a)
    (List.range n) (fun a b => List.mem_range.mpr (bounded a b)) any
  exact ⟨x,w,fun y wy => (Nat.le_total y x).elim id (h y wy)⟩

/-- Natural-number intervals with a common strict upper bound. -/
structure Intervals (R : Q → Nat → Prop) (n : Nat) : Prop where
  bound : ∀ q x, R q x → x < n
  between : ∀ q a b c, R q a → R q c → a ≤ b → b ≤ c → R q b

variable {R : Q → Nat → Prop} {C : Nat → Prop} {n : Nat}

/-- Cover the first still-unexcluded point by a negative interval reaching
as far right as possible. A later unmet point in any competing interval
then lies in the chosen one. -/
private theorem negative (h : Intervals R n) (used : Q → Prop)
    (any : ∃ x, (requirements R C).Left used (.inl x)) :
    ∃ d t, (requirements R C).Left used d ∧ (requirements R C).serves t d ∧
      ∀ u, (requirements R C).serves u d → ∀ e, (requirements R C).Left used e →
        (requirements R C).serves u e → (requirements R C).serves t e := by
  obtain ⟨x,left,first⟩ := leftmost (n := n) (want := fun x =>
    (requirements R C).Left used (.inl x)) (fun x need => by
      obtain ⟨q,_,inside⟩ := need.1
      exact h.bound _ _ inside) any
  obtain ⟨q,neg,qx⟩ := left.1
  let reach := fun y => ∃ t, ¬ hit R C t ∧ R t x ∧ R t y
  obtain ⟨y,⟨t,no,tx,ty⟩,last⟩ := rightmost (n := n) (want := reach)
    (by rintro z ⟨_,_,_,w⟩; exact h.bound _ _ w) ⟨x,q,neg,qx,qx⟩
  refine ⟨.inl x,t,left,⟨no,tx⟩,?_⟩
  intro u ux e wait ue
  cases e with
  | inl z =>
    exact ⟨no,h.between t x z y tx ty (first z wait) (last z ⟨u,ux.1,ux.2,ue.2⟩)⟩
  | inr _ => exact False.elim (ux.1 ue.1)

/-- For a positive demand choose a minimal remaining support. If a still
smaller positive probe had already been forced by the tests, transitivity
would force the chosen answer too. This part works for arbitrary sets. -/
private theorem positive (pool : List Q) (all : ∀ q, q ∈ pool) (used : Q → Prop)
    (any : ∃ q, (requirements R C).Left used (.inr q)) :
    ∃ d t, (requirements R C).Left used d ∧ (requirements R C).serves t d ∧
      ∀ u, (requirements R C).serves u d → ∀ e, (requirements R C).Left used e →
        (requirements R C).serves u e → (requirements R C).serves t e := by
  let sub := fun q t => ∀ x, ¬ forbidden R C x → R q x → R t x
  have trans {a b c} (ab : sub a b) (bc : sub b c) : sub a c :=
    fun x ok ax => bc x ok (ab x ok ax)
  obtain ⟨q,left,small⟩ := minimal (le := sub)
    (want := fun q => (requirements R C).Left used (.inr q)) trans pool (fun q _ => all q) any
  refine ⟨.inr q,q,left,⟨left.1,fun _ _ x => x⟩,?_⟩
  intro u uq e _ ue
  have wait : (requirements R C).Left used (.inr u) := by
    refine ⟨uq.1,?_⟩
    intro t mem tu
    exact left.2 t mem ⟨tu.1,trans tu.2 uq.2⟩
  cases e with
  | inl _ => exact False.elim (ue.1 uq.1)
  | inr _ => exact ⟨left.1,trans (small u wait uq.2) ue.2⟩

theorem Intervals.test_greedy (h : Intervals R n) (pool : List Q) (all : ∀ q, q ∈ pool) :
    (requirements R C).Greedy := by
  classical
  intro used some
  by_cases first : ∃ x, (requirements R C).Left used (.inl x)
  · exact negative h used first
  apply positive pool all used
  obtain ⟨d,need⟩ := some
  cases d with
  | inl x => exact False.elim (first ⟨x,need⟩)
  | inr q => exact ⟨q,need⟩

/-- Minimum test count for a specified target, including the certificate
that no shorter list suffices. Positive and negative tests are priced alike. -/
theorem Intervals.minimum_tests (h : Intervals R n) (C : Nat → Prop)
    (pool : List Q) (all : ∀ q, q ∈ pool) :
    ∃ (ts : List Q) (ds : List (Sum Nat Q)),
      Complete R C ts ∧ (requirements R C).Packing ds ∧ ts.length = ds.length ∧
      ∀ us, Complete R C us → ts.length ≤ us.length := by
  have finite : ∃ ds : List (Sum Nat Q), ∀ d, (requirements R C).need d → d ∈ ds := by
    refine ⟨(List.range n).map Sum.inl ++ pool.map Sum.inr,?_⟩
    rintro (x|q) need
    · obtain ⟨_,_,inside⟩ := need
      exact List.mem_append_left _ (List.mem_map.mpr ⟨x,List.mem_range.mpr
        (h.bound _ _ inside),rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨q,all q,rfl⟩)
  obtain ⟨ts,ds,ok,many,size⟩ :=
    (requirements R C).attain finite (h.test_greedy pool all)
  refine ⟨ts,ds,(complete_iff R C ts).mpr ok,many,size,?_⟩
  intro us complete
  rw [size]
  exact (requirements R C).bound many ((complete_iff R C us).mp complete)

end AsIf.Observation.Hit
