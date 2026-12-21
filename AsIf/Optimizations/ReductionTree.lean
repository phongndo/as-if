/-!
Rooted full binary trees with distinct labeled leaves. A tree is unchanged
by a swap of the operands of any binary addition. A rooted triple xy|z
says that x and y join strictly below the join with z.

One witnessed triple per internal edge suffices. This is a version of the
rooted-triple criterion used in tree reconstruction. No agreement about
the shapes of the two trees is assumed.
-/
namespace AsIf.Reduction

inductive Tree where
  | tip (label : Nat)
  | join (left right : Tree)

namespace Tree

def Has : Tree → Nat → Prop
  | .tip i, j => i = j
  | .join a b, j => a.Has j ∨ b.Has j

def size : Tree → Nat
  | .tip _ => 1
  | .join a b => a.size + b.size

def rep : Tree → Nat
  | .tip i => i
  | .join a _ => a.rep

theorem nonempty (a : Tree) : a.Has a.rep := by
  induction a with
  | tip i => exact rfl
  | join a b ih _ => exact Or.inl ih

theorem positive (a : Tree) : 0 < a.size := by
  induction a <;> simp only [size] <;> omega

def Separate (a b : Tree) := ∀ i, a.Has i → b.Has i → False

def Valid : Tree → Prop
  | .tip _ => True
  | .join a b => a.Valid ∧ b.Valid ∧ Separate a b

def InTree (a b : Tree) := ∀ ⦃i⦄, a.Has i → b.Has i
def Same (a b : Tree) := ∀ i, a.Has i ↔ b.Has i

inductive Aligned : Tree → Tree → Prop where
  | atom (i) : Aligned (.tip i) (.tip i)
  | direct {a b c d} : Aligned a c → Aligned b d → Aligned (.join a b) (.join c d)
  | swapped {a b c d} : Aligned a d → Aligned b c → Aligned (.join a b) (.join c d)

abbrev Test := Nat → Nat → Nat → Prop

def Shows : Tree → Test
  | .tip _ => fun _ _ _ => False
  | .join a b => fun x y z =>
    (a.Has x ∧ a.Has y ∧ b.Has z) ∨ (b.Has x ∧ b.Has y ∧ a.Has z) ∨
    a.Shows x y z ∨ b.Shows x y z

/-- For an edge from (join a b) to a, pick a leaf from each child of
a and one from b. No constraint for edges ending in a leaf. -/
def Link : Tree → Tree → Test → Prop
  | .tip _, _, _ => True
  | .join a b, c, r => ∃ x y z, a.Has x ∧ b.Has y ∧ c.Has z ∧ r x y z

def Covers : Tree → Test → Prop
  | .tip _, _ => True
  | .join a b, r => a.Covers r ∧ b.Covers r ∧ Link a b r ∧ Link b a r

variable {a b c d t v : Tree} {x y z : Nat} {r s : Test}

theorem Shows.inside (h : t.Shows x y z) : t.Has x ∧ t.Has y ∧ t.Has z := by
  induction t with
  | tip i => exact False.elim h
  | join a b ha hb =>
    simp only [Shows, Has] at *
    rcases h with h|h|h|h
    · exact ⟨Or.inl h.1,Or.inl h.2.1,Or.inr h.2.2⟩
    · exact ⟨Or.inr h.1,Or.inr h.2.1,Or.inl h.2.2⟩
    · exact ⟨Or.inl (ha h).1,Or.inl (ha h).2.1,Or.inl (ha h).2.2⟩
    · exact ⟨Or.inr (hb h).1,Or.inr (hb h).2.1,Or.inr (hb h).2.2⟩

theorem Shows.pair (h : (join a b).Shows x y z) :
    (a.Has x ∧ a.Has y) ∨ (b.Has x ∧ b.Has y) := by
  rcases h with h|h|h|h
  · exact Or.inl ⟨h.1,h.2.1⟩
  · exact Or.inr ⟨h.1,h.2.1⟩
  · exact Or.inl ⟨h.inside.1,h.inside.2.1⟩
  · exact Or.inr ⟨h.inside.1,h.inside.2.1⟩

theorem Separate.symm (h : Separate a b) : Separate b a := fun i x y => h i y x

private theorem restrict_left (h : Separate c d) (hx : c.Has x)
    (hz : c.Has z) (ht : (join c d).Shows x y z) : c.Shows x y z := by
  rcases ht with ht|ht|ht|ht
  · exact False.elim (h z hz ht.2.2)
  · exact False.elim (h x hx ht.1)
  · exact ht
  · exact False.elim (h x hx ht.inside.1)

theorem Shows.swap (h : (join c d).Shows x y z) : (join d c).Shows x y z := by
  simp only [Shows] at *
  grind

private theorem link_map (h : Link a b r)
    (f : ∀ i j k, a.Has i → b.Has k → r i j k → s i j k) : Link a b s := by
  cases a with
  | tip => trivial
  | join t u =>
    obtain ⟨i,j,k,hi,hj,hk,g⟩ := h
    exact ⟨i,j,k,hi,hj,hk,f i j k (Or.inl hi) hk g⟩

theorem Covers.map (h : t.Covers r)
    (f : ∀ i j k, t.Has i → t.Has k → r i j k → s i j k) : t.Covers s := by
  induction t with
  | tip => trivial
  | join a b ha hb =>
    exact ⟨ha h.1 (fun i j k hi hk => f i j k (Or.inl hi) (Or.inl hk)),
      hb h.2.1 (fun i j k hi hk => f i j k (Or.inr hi) (Or.inr hk)),
      link_map h.2.2.1 (fun i j k hi hk => f i j k (Or.inl hi) (Or.inr hk)),
      link_map h.2.2.2 (fun i j k hi hk => f i j k (Or.inr hi) (Or.inl hk))⟩

private theorem pick (h : Separate c d) (g : InTree a c ∨ InTree a d)
    (hx : a.Has x) (hc : c.Has x) : InTree a c := by
  cases g with
  | inl g => exact g
  | inr g => exact False.elim (h x hc (g hx))

/-- The witness for the incoming edge forces the two already-connected
children to be on the same side of the proposed split. -/
theorem side (sep : Separate c d) (sub : InTree t (join c d))
    (w : Link t v (join c d).Shows) (h : t.Covers (join c d).Shows) :
    InTree t c ∨ InTree t d := by
  induction t generalizing v with
  | tip i =>
    cases sub (i := i) rfl with
    | inl a => exact Or.inl (fun {_} g => (show i = _ from g) ▸ a)
    | inr b => exact Or.inr (fun {_} g => (show i = _ from g) ▸ b)
  | join a b ha hb =>
    have l := ha (fun {_} ht => sub (Or.inl ht)) h.2.2.1 h.1
    have r := hb (fun {_} ht => sub (Or.inr ht)) h.2.2.2 h.2.1
    obtain ⟨i,j,k,hi,hj,_,g⟩ := w
    cases g.pair with
    | inl p =>
      exact Or.inl (fun {_} ht => Or.elim ht (fun v => pick sep l hi p.1 v) (fun v => pick sep r hj p.2 v))
    | inr p =>
      exact Or.inr (fun {_} ht =>
        Or.elim ht (fun v => pick sep.symm l.symm hi p.1 v) (fun v => pick sep.symm r.symm hj p.2 v))

private theorem same_left (h : Same (join a b) (join c d))
    (sep : Separate c d) (ha : InTree a c) (hb : InTree b d) : Same a c := by
  intro i
  refine ⟨fun x => ha x,fun x => ?_⟩
  cases (h i).mpr (Or.inl x) with
  | inl y => exact y
  | inr y => exact False.elim (sep i x (hb y))

private theorem nonsingle (h : Same (join a b) (tip x)) (g : Separate a b) : False := by
  have l : x = a.rep := (h a.rep).mp (Or.inl a.nonempty)
  have r : x = b.rep := (h b.rep).mp (Or.inr b.nonempty)
  exact g _ a.nonempty (by rw [← l,r]; exact b.nonempty)

theorem identify (ht : t.Valid) (hv : v.Valid) (same : Same t v)
    (h : t.Covers v.Shows) : Aligned t v := by
  induction t generalizing v with
  | tip i =>
    cases v with
    | tip j =>
      have : i = j := (same j).mpr rfl
      subst j
      exact .atom i
    | join c d => exact False.elim (nonsingle (fun i => (same i).symm) hv.2.2)
  | join a b ha hb =>
    cases v with
    | tip x => exact False.elim (nonsingle same ht.2.2)
    | join c d =>
      have sep := hv.2.2
      have l := side sep (t := a) (fun {i} x => (same i).mp (Or.inl x)) h.2.2.1 h.1
      have r := side sep (t := b) (fun {i} x => (same i).mp (Or.inr x)) h.2.2.2 h.2.1
      rcases l with l|l <;> rcases r with r|r
      · have g := (same d.rep).mpr (Or.inr d.nonempty)
        exact False.elim (sep d.rep (Or.elim g (fun x => l x) (fun x => r x)) d.nonempty)
      · have sl := same_left same sep l r
        have sr := same_left (a:=b) (b:=a) (c:=d) (d:=c)
          (fun i => by simpa only [Has, or_comm] using same i) sep.symm r l
        exact .direct (ha ht.1 hv.1 sl (h.1.map (fun _ _ _ x z => restrict_left sep (l x) (l z))))
          (hb ht.2.1 hv.2.1 sr (h.2.1.map
            (fun _ _ _ x z g => restrict_left sep.symm (r x) (r z) g.swap)))
      · have sl := same_left (a:=a) (b:=b) (c:=d) (d:=c)
          (fun i => by simpa only [Has, or_comm] using same i) sep.symm l r
        have sr := same_left (a:=b) (b:=a) (c:=c) (d:=d)
          (fun i => by simpa only [Has, or_comm] using same i) sep r l
        exact .swapped (ha ht.1 hv.2.1 sl (h.1.map
          (fun _ _ _ x z g => restrict_left sep.symm (l x) (l z) g.swap)))
          (hb ht.2.1 hv.1 sr (h.2.1.map (fun _ _ _ x z => restrict_left sep (r x) (r z))))
      · have g := (same c.rep).mpr (Or.inl c.nonempty)
        exact False.elim (sep c.rep c.nonempty (Or.elim g (fun x => l x) (fun x => r x)))

end Tree
end AsIf.Reduction
