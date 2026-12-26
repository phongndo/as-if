import AsIfReal.GuardAccess
import AsIfReal.QuestionFibers

/-!
A sharpness criterion for observing all conjunction verdicts.

Mark a coordinate when the observation forces its value. The expectation
of the number marked is a lower bound on the number of questions. Here
we prove an equivalence, including a protocol that works pointwise and
a converse valid for any finite mixture of layers containing the full
uniform layer. The protocol only asks the questions in the given family.
-/

namespace AsIfReal.GuardSharp

open AsIf.Observation GuardAccess GuardMean QuestionFibers Finset

variable {I Q Y : Type} (mask : Q → Finset I)

/-- The whole observable verdict table. The protocol may inspect one
entry at a time. -/
def table (x : Word I) (q : Q) := passes mask q x

theorem yes {x : Word I} {q : Q} :
    table mask x q = true ↔ ∀ i ∈ mask q, x i = true := by
  simp only [table, passes, decide_eq_true_eq]

variable [DecidableEq I]

private def word (s : Finset I) : Word I := fun i => decide (i ∈ s)

private theorem included {s : Finset I} {q : Q} :
    table mask (word s) q = true ↔ mask q ⊆ s := by
  simp only [yes, word, decide_eq_true_eq]
  rfl

/-- Removing either of two private sites gives the same whole table.
Restoring both changes the table while preserving all its forced bits. -/
theorem single_of_boxes [Fintype I] (box : Rectangular (table mask)) : Single mask := by
  intro q i j hi hj
  by_contra ne
  have swap (u v : I) (hu : u ∈ mask q) (hv : Private mask q v)
      (r : Q) (h : mask r ⊆ (mask q).erase u) : mask r ⊆ (mask q).erase v := by
    have sub := h.trans (erase_subset _ _)
    have off : v ∉ mask r := by
      intro inr
      exact notMem_erase u _ (h ((hv.2 r inr sub) hu))
    intro k hk
    exact mem_erase.mpr ⟨fun eq => off (eq ▸ hk),sub hk⟩
  let a := word ((mask q).erase i)
  let b := word ((mask q).erase j)
  have eq : table mask b = table mask a := by
    funext r
    rw [Bool.eq_iff_iff]
    exact (included mask).trans ((Iff.intro (swap j i hj.1 hi r) (swap i j hi.1 hj r)).trans
      (included mask).symm)
  have same : table mask (word (mask q)) = table mask a := by
    apply box
    intro k hk
    by_cases h : k = i
    · subst k
      rw [← mem_fixed.mp hk b eq]
      simp [b, word, ne]
    · simp [a, word, h]
  have through : table mask a q = true :=
    (congrFun same q).symm.trans ((included mask).mpr (Finset.Subset.refl _))
  exact notMem_erase i _ (((included mask).mp through) hi.1)

-- A state records just the sites already learned and their values.
private def Fits (s : Finset I) (v x : Word I) : Prop := ∀ i ∈ s, x i = v i

private def Live (s : Finset I) (v : Word I) (q : Q) : Prop :=
  (∀ i ∈ mask q, i ∈ s → v i = true) ∧ ¬ mask q ⊆ s

omit [DecidableEq I] in
/-- When every question is settled, all completions have the same table. -/
private theorem settled {s : Finset I} {v : Word I} (stop : ¬ ∃ q, Live mask s v q)
    {x : Word I} (ready : Fits s v x) : table mask x = table mask v := by
  funext q
  rw [Bool.eq_iff_iff, yes, yes]
  constructor
  · intro h
    have all (i) (hi : i ∈ mask q) (inside : i ∈ s) : v i = true :=
      (ready i inside).symm.trans (h i hi)
    have sub : mask q ⊆ s := by
      by_contra no
      exact stop ⟨q,all,no⟩
    exact fun i hi => all i hi (sub hi)
  · intro h
    have sub : mask q ⊆ s := by
      by_contra no
      exact stop ⟨q,fun i hi _ => h i hi,no⟩
    exact fun i hi => (ready i (sub hi)).trans (h i hi)

variable [Fintype I]

private def Knows (s : Finset I) (v : Word I) : Prop :=
  ∀ x, Fits s v x → s ⊆ fixed (table mask) x

private def Solves (s : Finset I) (v : Word I) (t : Tree Q (Q → Bool)) : Prop :=
  ∀ x, Fits s v x → answer mask t x = table mask x ∧
    s.card + cost mask t x = (fixed (table mask) x).card

-- A terminal state leaves all unrecorded sites genuinely free.
private theorem finish {s : Finset I} {v : Word I} (known : Knows mask s v)
    (stop : ¬ ∃ q, Live mask s v q) : Solves mask s v (.done (table mask v)) := by
  intro x ready
  have same := settled mask stop ready
  refine ⟨same.symm,?_⟩
  have exactSet : fixed (table mask) x = s := by
    refine Finset.Subset.antisymm ?_ (known x ready)
    intro i hi
    by_contra outside
    let y := Function.update x i (! x i)
    have other : Fits s v y := by
      intro j hj
      have ne : j ≠ i := fun eq => outside (eq ▸ hj)
      simp [y, ne, ready j hj]
    have contradiction := mem_fixed.mp hi y ((settled mask stop other).trans same.symm)
    simp [y] at contradiction
  rw [cost_done, Nat.add_zero, exactSet]

/-- Each fresh question has exactly one site whose value we do not
already know. The answer determines this site, and all completions at
the next node continue to satisfy the invariant. -/
private theorem next_site (one : Single mask) {s : Finset I} {v : Word I}
    (known : Knows mask s v) (live : ∃ q, Live mask s v q) :
    ∃ r i, i ∉ s ∧ (∀ x, Fits s v x → passes mask r x = x i) ∧
      ∀ b, Knows mask (insert i s) (Function.update v i b) := by
  obtain ⟨q,on,more⟩ := live
  obtain ⟨r,sub,i,hi,out,step⟩ := single_step mask one s q more
  have reads (x : Word I) (old : ∀ j ∈ s, x j = v j) : passes mask r x = x i := by
    change table mask x r = x i
    rw [Bool.eq_iff_iff, yes]
    refine ⟨fun h => h i hi,?_⟩
    intro h j hj
    rcases mem_insert.mp (step hj) with rfl | inside
    · exact h
    · exact (old j inside).trans (on j (sub hj) inside)
  refine ⟨r,i,out,reads,?_⟩
  intro b x fits
  have before : Fits s v x := by
    intro j hj
    have ne : j ≠ i := fun eq => out (eq ▸ hj)
    simpa [ne] using fits j (mem_insert_of_mem hj)
  have prev := known x before
  refine Finset.insert_subset ?_ prev
  apply mem_fixed.mpr
  intro y eq
  have back (j) (hj : j ∈ s) : y j = v j :=
    (mem_fixed.mp (prev hj) y eq).trans (before j hj)
  exact (reads y back).symm.trans ((congrFun eq r).trans (reads x before))

/-- Construct one tree for the entire cube. There are at most as many
successive strict state extensions as there are sites. Q may be infinite. -/
theorem pointwise (access : Accessible mask) :
    ∃ t : Tree Q (Q → Bool), ∀ x, answer mask t x = table mask x ∧
      cost mask t x = (fixed (table mask) x).card := by
  classical
  have one := (accessible_iff_single mask).mp access
  let goal (s : Finset I) := ∀ v, Knows mask s v → ∃ t, Solves mask s v t
  have solve : ∀ s, s.card ≤ Fintype.card I → goal s := by
    refine Finset.strongDownwardInduction (n := Fintype.card I) (p := goal) ?_
    intro s ih _ v known
    by_cases live : ∃ q, Live mask s v q
    · obtain ⟨r,i,out,reads,knows⟩ := next_site mask one known live
      have choices (b) := ih (Finset.card_le_univ (insert i s))
        (ssubset_insert out) _ (knows b)
      let k := fun b => Classical.choose (choices b)
      refine ⟨.ask () r k,?_⟩
      intro x fits
      have after : Fits (insert i s) (Function.update v i (x i)) x := by
        intro j hj
        rcases mem_insert.mp hj with rfl | inside
        · simp
        · have ne : j ≠ i := fun eq => out (eq ▸ inside)
          simp [ne, fits j inside]
      have h : Solves mask (insert i s) (Function.update v i (x i)) (k (x i)) :=
        Classical.choose_spec (choices (x i))
      obtain ⟨right,count⟩ := h x after
      rw [answer_ask, cost_ask, reads x fits]
      rw [card_insert_of_notMem out] at count
      exact ⟨right,by omega⟩
    · exact ⟨_,finish mask known live⟩
  obtain ⟨t,ok⟩ := solve ∅ (by simp) (fun _ => false) (fun _ _ => empty_subset _)
  exact ⟨t, fun x => by simpa only [card_empty, Nat.zero_add] using ok x (by simp [Fits])⟩

/-- Lower bound on a single layer, even when the protocol can ask
additional conjunctions and returns more than the table. -/
theorem layer {R : Type} (asks : R → Finset I) (t : Tree R Y)
    (ok : Sufficient (answer asks t) (table mask)) (s : Finset I) :
    (∑ x, (fixed (table mask) (clamp s x)).card) ≤ ∑ x, cost asks t (clamp s x) := by
  obtain ⟨v,_,maximal⟩ := univ.exists_max_image (cost asks t)
    ⟨fun _ => false,mem_univ _⟩
  have recovers : Recovers asks t (fixed (table mask)) :=
    fun x y eq _ hi => mem_fixed.mp hi y (ok x y eq.symm) |>.symm
  refine le_trans ?_ (lower asks s t _ recovers (cost asks t v)
    (fun x => maximal _ (mem_univ _)))
  exact Finset.sum_le_sum fun x _ => Nat.le_add_right _ _

/-- Failure of accessibility yields a nonrectangular fiber. This costs
strictly more on every full-support mixture of layers. The all-free
layer occurs precisely when the all-ones assignment has positive mass. -/
theorem strict {L R : Type} [Fintype L] (free : L → Finset I) (full : ∃ l, free l = univ)
    (bad : ¬ Accessible mask) (asks : R → Finset I) (t : Tree R Y)
    (ok : Sufficient (answer asks t) (table mask)) :
    (∑ l, ∑ x, (fixed (table mask) (clamp (free l) x)).card) <
      ∑ l, ∑ x, cost asks t (clamp (free l) x) := by
  obtain ⟨l,uniform⟩ := full
  have defect : ¬ Rectangular (table mask) := fun h =>
    bad ((accessible_iff_single mask).mpr (single_of_boxes mask h))
  refine Finset.sum_lt_sum (fun j _ => layer mask asks t ok (free j)) ⟨l,mem_univ l,?_⟩
  have id (x : Word I) : clamp (free l) x = x := by funext i; simp [clamp,uniform]
  simp only [id]
  exact QuestionFibers.gap (passes asks) (table mask) defect t ok

/-- A criterion depending only on the available masks. The sum over a
finite collection of layers also represents rational mixtures by repeating
a layer according to its weight. -/
theorem accessible_iff_attained {L : Type} [Fintype L] (free : L → Finset I)
    (full : ∃ l, free l = univ) :
    Accessible mask ↔ ∃ t : Tree Q (Q → Bool),
      (∀ x, answer mask t x = table mask x) ∧
      (∑ l, ∑ x, cost mask t (clamp (free l) x)) =
        ∑ l, ∑ x, (fixed (table mask) (clamp (free l) x)).card := by
  constructor
  · intro access
    obtain ⟨t,ok⟩ := pointwise mask access
    exact ⟨t,fun x => (ok x).1,by simp only [(ok _).2]⟩
  · rintro ⟨t,ok,exactCost⟩
    by_contra bad
    have enough : Sufficient (answer mask t) (table mask) :=
      fun x y eq => (ok y).symm.trans (eq.trans (ok x))
    exact (strict mask free full bad mask t enough).ne exactCost.symm

theorem accessible_iff_boxes : Accessible mask ↔ Rectangular (table mask) := by
  constructor
  · intro access
    obtain ⟨t,ok⟩ := pointwise mask access
    have enough : Sufficient (answer mask t) (table mask) :=
      fun x y eq => (ok y).1.symm.trans (eq.trans (ok x).1)
    by_contra missing
    have h : (∑ x, (fixed (table mask) x).card) < ∑ x, cost mask t x :=
      QuestionFibers.gap (passes mask) (table mask) missing t enough
    exact h.ne (Finset.sum_congr rfl fun x _ => (ok x).2.symm)
  · exact fun box => (accessible_iff_single mask).mpr (single_of_boxes mask box)

end AsIfReal.GuardSharp
