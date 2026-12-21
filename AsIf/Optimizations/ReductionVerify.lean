import AsIf.Optimizations.ReductionTest

/-!
The verifier uses no access to partial sums. Each query provides one
observable derived from the reduction result. Positive inputs use one
bit of binary32. Signed inputs use the high half, which the invariant
proves to be an exact BF16 representation for all alternatives.
-/

namespace AsIf.Reduction
open Monitor Tree

namespace Tree

def eval (q : Nat → Nat) : Tree → Nat
  | tip i => Probe.leaf (q i)
  | join a b => Probe.add (eval q a) (eval q b)

def active (q : Nat → Bool) : Tree → Nat
  | tip i => (q i).toNat
  | join a b => active q a + active q b

theorem Aligned.agreement {t u : Tree} (h : t.Aligned u) :
    t.Same u ∧ ∀ x y z, t.Shows x y z ↔ u.Shows x y z := by
  induction h with
  | atom => exact ⟨fun _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩
  | direct _ _ ha hb =>
    exact ⟨fun i => by simp only [Has, ha.1 i, hb.1 i],
      fun i j k => by simp only [Shows,ha.1 i,ha.1 j,ha.1 k,hb.1 i,hb.1 j,hb.1 k,
                                        ha.2 i j k,hb.2 i j k]⟩
  | swapped _ _ ha hb =>
    refine ⟨fun i => by simp only [Has, ha.1 i, hb.1 i, or_comm],?_⟩
    intro i j k
    simp only [Shows,ha.1 i,ha.1 j,ha.1 k,hb.1 i,hb.1 j,hb.1 k,ha.2 i j k,hb.2 i j k]
    grind

end Tree

def Pattern.query (p : Pattern) (s : Style) (i : Nat) :=
  term s p.labels.k (p.labels.mask (tip i))

def Pattern.accept (p : Pattern) (s : Style) (t : Tree) :=
  observe s p.labels.k (t.eval (p.query s))

theorem Pattern.word (p : Pattern) (s : Style) (t : Tree) :
    (p.labels.run s t).value = t.eval (p.query s) := by
  induction t with
  | tip => rfl
  | join a b ha hb => simp only [Labels.run, step, ha, hb, eval]

variable {t u : Tree} {p : Pattern}

theorem result (s : Style) (ht : t.Valid) (hu : u.Valid) (e : t.Same u)
    (hp : p ∈ plan t none) :
    (p.accept s u = true ↔ p.accepts u.Shows) ∧
    (u.eval (p.query s) = expected s p.labels.k ↔ p.accepts u.Shows) ∧
    (s = .signed → u.eval (p.query s) % 65536 = 0) := by
  obtain ⟨h,g⟩ := own ht _ hp
  obtain ⟨d,l⟩ := Pattern.admissible ht h g
  have m : p.labels.Here u :=
    ⟨(e _).mp l.1,(e _).mp l.2.1,(e _).mp l.2.2.1,fun z => (e _).mp (l.2.2.2 z)⟩
  have r := Labels.reaches s d hu
  have a := atRoot r ((Labels.records _ _ _).trans (Labels.complete m))
  have b := Pattern.good_iff s hu d m
  simp only [Pattern.accept, ← p.word, a.1, a.2.1, b, true_and]
  exact a.2.2

/-- Exact recognition up to child swaps. In particular, the true tree
passes its own tests. All observed words are computed by fmul/fadd. -/
theorem recognize (s : Style) (ht : t.Valid) (hu : u.Valid) (e : t.Same u) :
    (∀ p ∈ plan t none, p.accept s u = true) ↔ t.Aligned u := by
  constructor
  · intro h
    exact verify ht hu e (fun p hp => (result s ht hu e hp).1.mp (h p hp))
  · intro h p hp
    apply (result s ht hu e hp).1.mpr
    have g := (own ht p hp).2
    have a := h.agreement.2
    cases p <;> simp only [Pattern.accepts, a] at g ⊢ <;> exact g

private def weight (m : Mask) : Nat :=
  m.a.toNat + m.b.toNat + m.c.toNat + m.d.toNat

private theorem weight_union {m n : Mask} (d : m.disjoint n) :
    weight (m.union n) = weight m + weight n := by
  have bit (a b : Bool) (h : ¬(a = true ∧ b = true)) :
      (a || b).toNat = a.toNat + b.toNat := by cases a <;> cases b <;> simp_all
  unfold Mask.disjoint at d
  rw [Bool.not_eq_true',Bool.eq_false_iff] at d
  simp only [ne_eq,Bool.or_eq_true,Bool.and_eq_true] at d
  unfold weight Mask.union
  rw [bit _ _ (by grind),bit _ _ (by grind),bit _ _ (by grind),bit _ _ (by grind)]
  omega

private theorem active_count (s : Style) (g : p.labels.Distinct) (ht : t.Valid) :
    t.active (fun i => p.query s i != 0) = weight (p.labels.mask t) := by
  induction t with
  | tip i =>
    have l := Labels.one i g
    simp only [active, Pattern.query]
    generalize p.labels.mask (tip i) = m at l ⊢
    generalize p.labels.k = k at l ⊢
    cases s <;> cases k <;> simp [singletons] at l <;>
      rcases l with rfl|rfl|rfl|h <;> first | decide | subst m; decide | rcases h with rfl|rfl <;> decide
  | join a b ha hb =>
    rw [active, ha ht.1, hb ht.2.1, ← Labels.union, weight_union (Labels.disjoint _ ht.2.2)]

theorem sparse (s : Style) (ht : t.Valid) (hp : p ∈ plan t none) :
    t.active (fun i => p.query s i != 0) = if p.labels.k = .triple then 3 else 4 := by
  obtain ⟨h,g⟩ := own ht _ hp
  obtain ⟨d,l⟩ := Pattern.admissible ht h g
  rw [active_count s d ht, Labels.complete l]
  cases p.labels.k <;> decide

end AsIf.Reduction
