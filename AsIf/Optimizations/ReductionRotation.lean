import AsIf.Optimizations.ReductionBudget

namespace AsIf.Reduction.Tree

def glue : Option Tree → Option Tree → Option Tree
  | none, r => r
  | l, none => l
  | some a, some b => some (join a b)

def prune (q : Support) : Tree → Option Tree
  | tip i => if q i then some (tip i) else none
  | join a b => glue (prune q a) (prune q b)

def depth (i : Nat) : Tree → Nat
  | tip _ => 0
  | join t u => ((join t u).hit i).toNat + depth i t + depth i u

def Protected (qs : List Support) (t : Tree) :=
  ∀ u : Tree, u.Valid → t.Same u →
    (∀ q ∈ qs, t.prune q = u.prune q) → ∀ i, t.depth i = u.depth i

/-- The observer is permitted to see all selected leaves with all
ordered branch points. Even distinctions between left and right at
an internal node are available to the observer here. -/
def Determines (qs : List Support) (t : Tree) :=
  ∀ u : Tree, u.Valid → t.Same u →
    (∀ q ∈ qs, t.prune q = u.prune q) → t.Aligned u

variable {a b c t u : Tree} {qs : List Support}

theorem Same.hit_eq (g : t.Same u) (i : Nat) : t.hit i = u.hit i :=
  Bool.eq_iff_iff.mpr (by rw [hit_iff,hit_iff,g i])

theorem Aligned.depth_eq (e : t.Aligned u) (i : Nat) : t.depth i = u.depth i := by
  have h := e.agreement.1.hit_eq i
  induction e with
  | atom => rfl
  | direct x y hx hy =>
    rw [depth,depth,h,hx (x.agreement.1.hit_eq i),hy (y.agreement.1.hit_eq i)]
  | swapped x y hx hy =>
    rw [depth,depth,h,hx (x.agreement.1.hit_eq i),hy (y.agreement.1.hit_eq i)]
    omega

theorem invisible {q : Support} (h : t.active q = 0) : t.prune q = none := by
  induction t with
  | tip i =>
    cases e : q i <;> simp [prune, e, active] at h ⊢
  | join a b ha hb =>
    rw [active, Nat.add_eq_zero_iff] at h
    rw [prune, ha h.1, hb h.2]
    rfl

private theorem right_empty (p : Option Tree) : glue p none = p := by cases p <;> rfl

private theorem reassociate {x y z : Option Tree} (d : x = none ∨ y = none ∨ z = none) :
    glue (glue x y) z = glue x (glue y z) := by
  rcases d with rfl|rfl|rfl
  · rfl
  · rw [right_empty]; rfl
  · rw [right_empty,right_empty]

private theorem rotation_valid :
    (join (join a b) c).Valid ↔ (join a (join b c)).Valid := by
  simp only [Valid, Separate, Has]
  grind

private theorem rotation_same : (join (join a b) c).Same (join a (join b c)) := by
  intro i
  simp only [Has, or_assoc]

private theorem rotation_changes (ht : (join (join a b) c).Valid) :
    (join (join a b) c).depth a.rep ≠ (join a (join b c)).depth a.rep := by
  have hl : (join a b).hit a.rep = true := (hit_iff _ _).mpr (Or.inl a.nonempty)
  have hr : (join b c).hit a.rep = false :=
    (hit_false _ _).mpr (fun h =>
      (rotation_valid.mp ht).2.2 _ a.nonempty h)
  have e := (rotation_same (a:=a) (b:=b) (c:=c)).hit_eq a.rep
  rw [depth, depth, depth, depth,e,hl,hr]
  simp only [Bool.toNat_true, Bool.toNat_false]
  omega

private theorem rotation_unseen (q : Support)
    (d : a.active q = 0 ∨ b.active q = 0 ∨ c.active q = 0) :
    (join (join a b) c).prune q = (join a (join b c)).prune q := by
  simp only [prune]
  exact reassociate (d.imp invisible (fun h => h.imp invisible invisible))

private theorem pay_left (ht : (join t u).Valid) (h : (join t u).Protected qs) :
    t.inner ≤ total qs (exposes t u) := by
  cases t with
  | tip => exact Nat.zero_le _
  | join a b =>
    rw [inner]
    apply Classical.byContradiction
    intro z
    apply rotation_changes ht
    apply h _ (rotation_valid.mp ht) rotation_same
    intro q hq
    have g := total_zero (show total qs (exposes (join a b) u) = 0 by omega) q hq
    rw [exposes,branches] at g
    apply rotation_unseen
    split at g
    · split at g <;> omega
    · omega

private theorem pay_right (ht : (join t u).Valid) (h : (join t u).Protected qs) :
    u.inner ≤ total qs (exposes u t) := by
  cases u with
  | tip => exact Nat.zero_le _
  | join b c =>
    rw [inner]
    apply Classical.byContradiction
    intro z
    have g := rotation_valid.mpr ht
    apply rotation_changes g
    symm
    apply h _ g (fun i => (rotation_same i).symm)
    intro q hq
    have e := total_zero (show total qs (exposes (join b c) t) = 0 by omega) q hq
    rw [exposes,branches] at e
    symm
    apply rotation_unseen
    split at e
    · split at e <;> omega
    · omega

theorem pay (ht : t.Valid) (h : t.Protected qs) : t.Paid qs := by
  induction t with
  | tip => trivial
  | join a b ha hb =>
    refine ⟨ha ht.1 ?_, hb ht.2.1 ?_, pay_left ht h, pay_right ht h⟩
    · intro v hv e d i
      have s : Same (join a b) (join v b) := fun j => by simp only [Has,e j]
      have r := h (join v b)
        ⟨hv,ht.2.1,fun j l => ht.2.2 j ((e j).mpr l)⟩ s
        (fun q hq => by simp only [prune,d q hq]) i
      rw [depth,depth,s.hit_eq] at r
      omega
    · intro v hv e d i
      have s : Same (join a b) (join a v) := fun j => by simp only [Has,e j]
      have r := h (join a v)
        ⟨ht.1,hv,fun j l m => ht.2.2 j l ((e j).mpr m)⟩ s
        (fun q hq => by simp only [prune,d q hq]) i
      rw [depth,depth,s.hit_eq] at r
      omega

theorem obstruction (ht : t.Valid) (d : t.Determines qs) :
    t.size - 2 ≤ total qs (fun q => t.active q - 2) :=
  budget (pay ht (fun u hv e g => (d u hv e g).depth_eq))

theorem minimum (ht : t.Valid) (d : t.Determines qs)
    (k : ∀ q ∈ qs, t.active q ≤ 4) :
    (AsIf.Reduction.plan t none).length ≤ qs.length := by
  have h := Nat.le_trans (obstruction ht d) (limited k)
  rw [AsIf.Reduction.count]
  omega

end AsIf.Reduction.Tree
