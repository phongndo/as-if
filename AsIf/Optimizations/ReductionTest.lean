import AsIf.Optimizations.ReductionMonitor
import AsIf.Optimizations.ReductionCover

namespace AsIf.Reduction
open Tree Monitor

namespace Tree

variable {t u : Tree} {x y z : Nat}

theorem Shows.excludes (h : t.Shows x y z) (v : t.Valid) : ¬t.Shows x z y := by
  induction t with
  | tip => exact False.elim h
  | join a b ha hb =>
    intro bad
    have d := v.2.2
    have l := ha
    have r := hb
    rcases h with h|h|h|h
    · rcases bad.pair with g|g
      · exact d _ g.2 h.2.2
      · exact d _ h.1 g.1
    · rcases bad.pair with g|g
      · exact d _ g.1 h.1
      · exact d _ h.2.2 g.2
    · have g := h.inside
      rcases bad with w|w|w|w
      · exact d _ g.2.1 w.2.2
      · exact d _ g.1 w.1
      · exact l h v.1 w
      · exact d _ g.1 w.inside.1
    · have g := h.inside
      rcases bad with w|w|w|w
      · exact d _ w.1 g.1
      · exact d _ w.2.2 g.2.1
      · exact d _ w.inside.1 g.1
      · exact r h v.2.1 w

def hit : Tree → Nat → Bool
  | .tip i, x => i == x
  | .join a b, x => a.hit x || b.hit x

theorem hit_iff (t : Tree) (x : Nat) : t.hit x = true ↔ t.Has x := by
  induction t <;> simp_all [hit, Has]

theorem hit_false (t : Tree) (x : Nat) : t.hit x = false ↔ ¬t.Has x := by
  rw [Bool.eq_false_iff, ne_eq, hit_iff]

/-- A pair can be recorded before seeing its outgroup. -/
def Mark (t : Tree) (x y z : Nat) :=
  t.Shows x y z ∨ (t.Has x ∧ t.Has y ∧ ¬t.Has z)

theorem marked (g : t.Has z) : t.Mark x y z ↔ t.Shows x y z :=
  ⟨fun h => h.resolve_right (fun e => e.2.2 g),Or.inl⟩

theorem at_join (d : Separate t u) :
    (join t u).Mark x y z ↔
    (t.Mark x y z ∨ u.Mark x y z) ∨
      ((join t u).Has x ∧ (join t u).Has y ∧ ¬(join t u).Has z) := by
  have sep := d z
  simp only [Mark, Shows, Has]
  grind

theorem at_tip (i z : Nat) (g : x ≠ y) : ¬(tip i).Mark x y z := by
  simp only [Mark, Has, Shows]
  grind

end Tree

structure Labels where
  k : Shape
  a : Nat
  b : Nat
  c : Nat
  d : Nat

def Pattern.labels : Pattern → Labels
  | .triple a b c => ⟨.triple,a,b,c,0⟩
  | .comb a b c d => ⟨.comb,a,b,c,d⟩
  | .fork a b c d => ⟨.fork,a,b,c,d⟩

namespace Labels

def Distinct (p : Labels) :=
  p.a ≠ p.b ∧ p.a ≠ p.c ∧ p.b ≠ p.c ∧
  (p.k ≠ .triple → p.a ≠ p.d ∧ p.b ≠ p.d ∧ p.c ≠ p.d)

def Here (p : Labels) (t : Tree) :=
  t.Has p.a ∧ t.Has p.b ∧ t.Has p.c ∧ (p.k ≠ .triple → t.Has p.d)

def mask (p : Labels) (t : Tree) : Mask :=
  ⟨t.hit p.a,t.hit p.b,t.hit p.c,(p.k != .triple) && t.hit p.d⟩

theorem complete {p : Labels} {t : Tree} (g : p.Here t) : p.mask t = full p.k := by
  have a := (hit_iff _ _).mpr g.1
  have b := (hit_iff _ _).mpr g.2.1
  have c := (hit_iff _ _).mpr g.2.2.1
  by_cases e : p.k = .triple
  · simp [mask, full, e, a, b, c]
  · simp [mask, full, a, b, c, (hit_iff _ _).mpr (g.2.2.2 e)]

theorem one {p : Labels} (i : Nat) (g : p.Distinct) :
    p.mask (tip i) = zero ∨ p.mask (tip i) ∈ singletons p.k := by
  unfold Distinct at g
  by_cases e : p.k = .triple
  · have h := g.1
    have l := g.2.1
    have r := g.2.2.1
    by_cases a : i = p.a
    · simp [mask, singletons, e, hit, a, h, l, A]
    by_cases b : i = p.b
    · subst i
      simp [mask, singletons, e, hit, a, r, B]
    by_cases c : i = p.c
    · subst i
      simp [mask, singletons, e, hit, a, b, C]
    · simp [mask, e, hit, a, b, c, zero]
  · obtain ⟨h,l,r,q⟩ := g
    obtain ⟨j,k,m⟩ := q e
    by_cases a : i = p.a
    · simp [mask, singletons, e, hit, a, h, l, j, A]
    by_cases b : i = p.b
    · subst i
      simp [mask, singletons, e, hit, a, r, k, B]
    by_cases c : i = p.c
    · subst i
      simp [mask, singletons, e, hit, a, b, m, C]
    by_cases d : i = p.d
    · subst i
      simp [mask, singletons, e, hit, a, b, c, D, bne_iff_ne]
    · simp [mask, e, hit, a, b, c, d, zero]

theorem disjoint (p : Labels) {t u : Tree} (h : Separate t u) :
    (p.mask t).disjoint (p.mask u) := by
  have a := h p.a
  have b := h p.b
  have c := h p.c
  have d := h p.d
  unfold Mask.disjoint
  rw [Bool.not_eq_true', Bool.eq_false_iff]
  simp only [ne_eq, mask, Bool.and_eq_true, Bool.or_eq_true, hit_iff]
  grind

theorem union (p : Labels) (t u : Tree) :
    (p.mask t).union (p.mask u) = p.mask (join t u) := by
  simp only [mask, Mask.union, hit, Bool.and_or_distrib_left]

def run (p : Labels) (s : Style) : Tree → State
  | .tip i => atom s p.k (p.mask (tip i))
  | .join a b => step p.k (run p s a) (run p s b)

theorem records (p : Labels) (s : Style) (t : Tree) : (p.run s t).mask = p.mask t := by
  induction t with
  | tip => rfl
  | join a b ha hb => simp only [run, step, ha, hb, union]

theorem reaches {p : Labels} (s : Style) {t : Tree} (g : p.Distinct) (h : t.Valid) :
    p.run s t ∈ states s p.k := by
  induction t with
  | tip i => exact single _ _ (one i g)
  | join a b ha hb =>
    exact closed (ha h.1) (hb h.2.1) (by rw [records,records]; exact disjoint _ h.2.2)


def extra (p : Labels) (t : Tree) : Prop :=
  match p.k with
  | .triple => False
  | .comb => t.Mark p.a p.c p.d
  | .fork => t.Mark p.c p.d p.a

theorem first {p : Labels} (s : Style) {t : Tree} (g : p.Distinct) (h : t.Valid) :
    (p.run s t).first = true ↔ t.Mark p.a p.b p.c := by
  induction t with
  | tip i => exact iff_of_false (by simp [run, atom]) (at_tip i _ g.1)
  | join a b ha hb =>
    rw [at_join h.2.2]
    simp only [run, step, records, union, Bool.or_eq_true, ha h.1, hb h.2.1]
    simp [mask, hit_iff, hit_false, and_assoc]

theorem second {p : Labels} (s : Style) {t : Tree} (g : p.Distinct) (h : t.Valid) :
    (p.run s t).second = true ↔ p.extra t := by
  induction t with
  | tip i =>
    refine iff_of_false (by simp [run, atom]) ?_
    unfold extra
    split
    · exact id
    · exact at_tip i _ g.2.1
    · exact at_tip i _ (g.2.2.2 (by grind)).2.2
  | join a b ha hb =>
    simp only [run, step, records, union, Bool.or_eq_true, ha h.1, hb h.2.1, extra]
    cases e : p.k <;> simp [mask, hit_iff, hit_false, e, at_join h.2.2, and_assoc]

end Labels

namespace Pattern

theorem admissible {p : Pattern} {t : Tree} (ht : t.Valid) (u : p.cherries)
    (g : p.accepts t.Shows) : p.labels.Distinct ∧ p.labels.Here t := by
  cases p with
  | triple a b c =>
    change t.Shows a b c at g
    exact ⟨⟨u,g.outside ht,g.flip.outside ht,fun bad => False.elim (bad rfl)⟩,
      g.inside.1,g.inside.2.1,g.inside.2.2,fun bad => False.elim (bad rfl)⟩
  | comb a b c d =>
    change t.Shows a b c ∧ t.Shows a c d at g
    have bd : b ≠ d := by
      intro e
      subst d
      exact g.1.excludes ht g.2
    exact ⟨⟨u,g.1.outside ht,g.1.flip.outside ht,
      fun _ => ⟨g.2.outside ht,bd,g.2.flip.outside ht⟩⟩,
      g.1.inside.1,g.1.inside.2.1,g.1.inside.2.2,fun _ => g.2.inside.2.2⟩
  | fork a b c d =>
    change t.Shows a b c ∧ t.Shows c d a at g
    have bd : b ≠ d := by
      intro e
      subst d
      exact g.1.flip.excludes ht g.2.flip
    exact ⟨⟨u.1,g.1.outside ht,g.1.flip.outside ht,
      fun _ => ⟨Ne.symm (g.2.flip.outside ht),bd,u.2⟩⟩,
      g.1.inside.1,g.1.inside.2.1,g.1.inside.2.2,fun _ => g.2.inside.2.1⟩

theorem good_iff {p : Pattern} {t : Tree} (s : Style)
    (h : t.Valid) (g : p.labels.Distinct) (e : p.labels.Here t) :
    good p.labels.k (p.labels.run s t) = true ↔ p.accepts t.Shows := by
  simp only [good, Bool.and_eq_true, Bool.or_eq_true,
    Labels.first s g h, Labels.second s g h, marked e.2.2.1, beq_iff_eq]
  cases p with
  | triple => simp [labels, accepts]
  | comb a b c d =>
    have last : t.Has d := e.2.2.2 (by simp [labels])
    simp [labels, accepts, Labels.extra, marked last]
  | fork a b c d =>
    have fst : t.Has a := e.1
    simp [labels, accepts, Labels.extra, marked fst]

end Pattern
end AsIf.Reduction
