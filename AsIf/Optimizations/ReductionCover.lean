import AsIf.Optimizations.ReductionTree

/-!
Pair incident internal edges in postorder. An even-size subtree leaves
its incoming edge available to the parent. With one such child, use the
edge to that child and the current incoming edge together. At the root
there is no incoming edge, so the remaining test just uses three leaves.
-/

namespace AsIf.Reduction
open Tree

inductive Pattern where
  | triple (a b c : Nat)
  | comb (a b c d : Nat)
  | fork (a b c d : Nat)
  deriving Repr

def Pattern.accepts (r : Test) : Pattern → Prop
  | .triple a b c => r a b c
  | .comb a b c d => r a b c ∧ r a c d
  | .fork a b c d => r a b c ∧ r c d a

def Pass (ps : List Pattern) (r : Test) := ∀ p ∈ ps, p.accepts r

def Tree.other : Tree → Nat
  | .tip i => i
  | .join _ b => b.rep

def spine (a b : Tree) : Option Nat → Pattern
  | none => .triple a.rep a.other b.rep
  | some i => .comb a.rep a.other b.rep i

def bundle (a b : Tree) (outside : Option Nat) : List Pattern :=
  if a.size % 2 = 0 then
    if b.size % 2 = 0 then [.fork a.rep a.other b.rep b.other]
    else [spine a b outside]
  else
    if b.size % 2 = 0 then [spine b a outside]
    else []

def plan : Tree → Option Nat → List Pattern
  | .tip _, _ => []
  | .join a b, outside =>
    plan a (some b.rep) ++ plan b (some a.rep) ++ bundle a b outside

theorem count (t : Tree) (o : Option Nat) : (plan t o).length = (t.size - 1) / 2 := by
  induction t generalizing o with
  | tip => simp [size, plan]
  | join a b ha hb =>
    have l := a.positive
    have r := b.positive
    simp only [plan, size, List.length_append, ha, hb, bundle]
    split <;> split <;> simp only [List.length_cons, List.length_nil] <;> omega

namespace Tree

def Incoming (a : Tree) (i : Nat) (r : Test) :=
  1 < a.size → r a.rep a.other i

theorem incoming_link {a b : Tree} {r : Test} (h : a.Incoming b.rep r) : a.Link b r := by
  cases a with
  | tip => trivial
  | join x y =>
    have px := x.positive
    have py := y.positive
    exact ⟨_,_,_,x.nonempty,y.nonempty,b.nonempty,h (by rw [size]; omega)⟩

theorem Shows.flip {a : Tree} {x y z : Nat} (h : a.Shows x y z) : a.Shows y x z := by
  induction a with
  | tip => exact False.elim h
  | join t v ht hv =>
    simp only [Shows] at *
    grind

end Tree

private theorem links (a b : Tree) (o : Option Nat) {v : Tree}
    (ha : a.size % 2 = 1 → a.Incoming b.rep v.Shows)
    (hb : b.size % 2 = 1 → b.Incoming a.rep v.Shows)
    (hp : Pass (bundle a b o) v.Shows) :
    a.Link b v.Shows ∧ b.Link a v.Shows ∧
      ∀ k, o = some k → (join a b).size % 2 = 1 → (join a b).Incoming k v.Shows := by
  unfold bundle at hp
  split at hp <;> split at hp
  · have h := hp _ (List.mem_singleton_self _)
    exact ⟨incoming_link (fun _ => h.1),incoming_link (fun _ => h.2),
           fun _ _ g => by rw [size] at g; omega⟩
  · have h := hp _ (List.mem_singleton_self _)
    cases o with
    | none =>
      exact ⟨incoming_link (fun _ => h),incoming_link (hb (by omega)),fun _ e => by cases e⟩
    | some k =>
      refine ⟨incoming_link (fun _ => h.1),incoming_link (hb (by omega)),?_⟩
      intro i e _ _
      cases e
      exact h.2
  · have h := hp _ (List.mem_singleton_self _)
    cases o with
    | none =>
      exact ⟨incoming_link (ha (by omega)),incoming_link (fun _ => h),fun _ e => by cases e⟩
    | some k =>
      refine ⟨incoming_link (ha (by omega)),incoming_link (fun _ => h.1),?_⟩
      intro i e _ _
      cases e
      exact h.2.flip
  · exact ⟨incoming_link (ha (by omega)),incoming_link (hb (by omega)),
           fun _ _ g => by rw [size] at g; omega⟩

theorem covers (t : Tree) (o : Option Nat) {v : Tree}
    (h : Pass (plan t o) v.Shows) :
    t.Covers v.Shows ∧ ∀ k, o = some k → t.size % 2 = 1 → t.Incoming k v.Shows := by
  induction t generalizing o with
  | tip => exact ⟨True.intro,fun _ _ _ bad => by simp [size] at bad⟩
  | join a b ha hb =>
    rw [plan] at h
    have l := ha (some b.rep)
      (fun p hp => h p (List.mem_append_left _ (List.mem_append_left _ hp)))
    have r := hb (some a.rep)
      (fun p hp => h p (List.mem_append_left _ (List.mem_append_right _ hp)))
    have m := links a b o (l.2 _ rfl) (r.2 _ rfl)
      (fun p hp => h p (List.mem_append_right _ hp))
    exact ⟨⟨l.1,r.1,m.1,m.2.1⟩,m.2.2⟩

theorem verify {t v : Tree} (ht : t.Valid) (hv : v.Valid) (h : t.Same v)
    (ok : Pass (plan t none) v.Shows) : t.Aligned v :=
  identify ht hv h (covers t none ok).1


/-- Extra inequalities for pairs not already forced distinct by the
displayed triples. A pair x,x is allowed in the recursive Shows relation. -/
def Pattern.cherries : Pattern → Prop
  | .triple a b _ => a ≠ b
  | .comb a b _ _ => a ≠ b
  | .fork a b c d => a ≠ b ∧ c ≠ d

namespace Tree

theorem other_mem (a : Tree) : a.Has a.other := by
  cases a with
  | tip => exact rfl
  | join x y => exact Or.inr y.nonempty

theorem apart {a : Tree} (ha : a.Valid) (even : a.size % 2 = 0) : a.rep ≠ a.other := by
  cases a with
  | tip => simp [size] at even
  | join x y =>
    intro h
    exact ha.2.2 _ x.nonempty (by rw [show x.rep = y.rep from h]; exact y.nonempty)

theorem Shows.outside {t : Tree} {x y z : Nat} (h : t.Shows x y z) (ht : t.Valid) : x ≠ z := by
  induction t with
  | tip => exact False.elim h
  | join a b ha hb =>
    intro e
    subst z
    rcases h with h|h|h|h
    · exact ht.2.2 _ h.1 h.2.2
    · exact ht.2.2 _ h.2.2 h.1
    · exact ha h ht.1 rfl
    · exact hb h ht.2.1 rfl

end Tree

private def Above (t v : Tree) (o : Option Nat) :=
  ∀ i, o = some i → ∀ x y, t.Has x → t.Has y → v.Shows x y i

private theorem correct (t v : Tree) (o : Option Nat) (ht : t.Valid)
    (lift : ∀ x y z, t.Shows x y z → v.Shows x y z)
    (above : Above t v o) :
    ∀ p ∈ plan t o, p.cherries ∧ p.accepts v.Shows := by
  induction t generalizing o with
  | tip => simp [plan]
  | join a b ha hb =>
    have l : Above a v (some b.rep) := by
      intro i h x y hx hy
      cases h
      exact lift _ _ _ (Or.inl ⟨hx,hy,b.nonempty⟩)
    have r : Above b v (some a.rep) := by
      intro i h x y hx hy
      cases h
      exact lift _ _ _ (Or.inr (Or.inl ⟨hx,hy,a.nonempty⟩))
    intro p hp
    simp only [plan, List.mem_append] at hp
    rcases hp with (hp | hp) | hp
    · exact ha _ ht.1 (fun _ _ _ h => lift _ _ _ (Or.inr (Or.inr (Or.inl h)))) l p hp
    · exact hb _ ht.2.1 (fun _ _ _ h => lift _ _ _ (Or.inr (Or.inr (Or.inr h)))) r p hp
    have hl := l _ rfl _ _ a.nonempty a.other_mem
    have hr := r _ rfl _ _ b.nonempty b.other_mem
    unfold bundle at hp
    split at hp <;> split at hp <;> simp only [List.mem_singleton, List.not_mem_nil] at hp
    · subst p
      exact ⟨⟨apart ht.1 ‹_›,apart ht.2.1 ‹_›⟩,hl,hr⟩
    · subst p
      cases o with
      | none => exact ⟨apart ht.1 ‹_›,hl⟩
      | some => exact ⟨apart ht.1 ‹_›,hl,above _ rfl _ _ (Or.inl a.nonempty) (Or.inr b.nonempty)⟩
    · subst p
      cases o with
      | none => exact ⟨apart ht.2.1 ‹_›,hr⟩
      | some => exact ⟨apart ht.2.1 ‹_›,hr,above _ rfl _ _ (Or.inr b.nonempty) (Or.inl a.nonempty)⟩

theorem own {t : Tree} (ht : t.Valid) (p : Pattern) (hp : p ∈ plan t none) :
    p.cherries ∧ p.accepts t.Shows :=
  correct t t none ht (fun _ _ _ h => h) (fun _ h => by cases h) p hp

end AsIf.Reduction
