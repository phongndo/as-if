import AsIfReal.GuardMean

/-!
When can one question per determined coordinate be enough?

Under the uniform law an observation with a nonrectangular fiber costs
strictly more, even if the protocol may ask arbitrary binary questions.
Prove this by reserving one extra unit of Kraft mass on the branch
containing a witness. No entropy estimates or real logarithms are needed.
-/

namespace AsIfReal.QuestionFibers

open AsIf.Observation GuardMean Finset

abbrev Word (I : Type) := I → Bool

variable {I Q Y Z : Type} [Fintype I]

/-- Coordinates determined by the observation alone. Each is a direct
instance of the lab's forcing predicate. -/
noncomputable def fixed (f : Word I → Z) (x : Word I) : Finset I := by
  classical
  exact univ.filter fun i => Forces (fun y => f y = f x) (fun y => y i) (x i)

theorem mem_fixed {f : Word I → Z} {x : Word I} {i : I} :
    i ∈ fixed f x ↔ ∀ y, f y = f x → y i = x i := by
  classical
  unfold fixed
  exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_univ _, h⟩⟩

theorem fixed_eq {f : Word I → Z} {x y : Word I} (h : f x = f y) :
    fixed f x = fixed f y := by
  ext i
  rw [mem_fixed, mem_fixed]
  constructor
  · intro a z hz
    exact (a z (hz.trans h.symm)).trans (a y h.symm).symm
  · intro a z hz
    exact (a z (hz.trans h)).trans (a x h).symm

/-- Each fiber is a subcube. Any choice of the other coordinates works. -/
def Rectangular (f : Word I → Z) : Prop :=
  ∀ x y, (∀ i ∈ fixed f x, y i = x i) → f y = f x

variable [DecidableEq I]

/-- A correct leaf excludes a configuration agreeing on every coordinate
that the result determines. Put the excluded configuration back for the
volume estimate. -/
private theorem missing (f : Word I → Z) (a y : Word I)
    (agree : ∀ i ∈ fixed f a, y i = a i) (diff : f y ≠ f a)
    (s : Finset (Word I)) (same : ∀ x ∈ s, ∀ z ∈ s, f x = f z) (d : Nat) :
    (∑ x ∈ s, 2^(d + (fixed f x).card)) + (if a ∈ s then 1 else 0) ≤
      Fintype.card (Word I) * 2^d := by
  classical
  by_cases ha : a ∈ s
  · have outside : y ∉ s := fun hy => diff (same y hy a ha)
    have holds (x) (hx : x ∈ insert y s) (i) (hi : i ∈ fixed f a) : x i = a i := by
      rcases mem_insert.mp hx with rfl | hx
      · exact agree i hi
      · exact mem_fixed.mp hi x (same x hx a ha)
    have h := atLeaf (insert y s) (fun _ => fixed f a)
      (fun x hx z hz i hi => (holds x hx i hi).trans (holds z hz i hi).symm) d
    rw [sum_insert outside] at h
    rw [ite_eq_left ha, Nat.add_comm]
    refine le_trans (Nat.add_le_add (Nat.pow_pos (by decide)) ?_) h
    exact le_of_eq (Finset.sum_congr rfl fun x hx => by rw [fixed_eq (same x hx a ha)])
  · rw [ite_eq_right ha, Nat.add_zero]
    exact atLeaf s (fixed f)
      (fun x hx z hz i hi => (mem_fixed.mp hi z (same z hz x hx)).symm) d

variable (reply : Q → Word I → Bool)

/-- These two projections agree definitionally with GuardMean.answer
and GuardMean.cost when reply is the conjunction test. -/
def result (t : Tree Q Y) (x : Word I) :=
  Protocol.run (fun _ => reply) (fun _ => x) t

def length (t : Tree Q Y) (x : Word I) :=
  (Protocol.trace () (fun _ => reply) (fun _ => x) t).length

omit [Fintype I] [DecidableEq I] in
private theorem step (q : Q) (k : Bool → Tree Q Y) (x : Word I) :
    length reply (.ask () q k) x = length reply (k (reply q x)) x + 1 := rfl

omit [Fintype I] [DecidableEq I] in
private theorem follow (q : Q) (k : Bool → Tree Q Y) (x : Word I) :
    result reply (.ask () q k) x = result reply (k (reply q x)) x := rfl

private theorem reserve (f : Word I → Z) (a y : Word I)
    (agree : ∀ i ∈ fixed f a, y i = a i) (diff : f y ≠ f a)
    (t : Tree Q Y) (s : Finset (Word I)) (d : Nat)
    (ok : ∀ x ∈ s, ∀ z ∈ s, result reply t x = result reply t z → f x = f z)
    (depth : ∀ x ∈ s, length reply t x ≤ d) :
    (∑ x ∈ s, 2^(d + (fixed f x).card - length reply t x)) + (if a ∈ s then 1 else 0) ≤
      Fintype.card (Word I) * 2^d := by
  induction t generalizing s d with
  | done b =>
    exact missing f a y agree diff s (fun x hx z hz => ok x hx z hz rfl) d
  | ask g q next ih =>
    cases g
    cases d with
    | zero =>
      have empty : s = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        simpa [step] using depth x hx
      simp [empty]
    | succ d =>
      have branch (b : Bool) (u : Finset (Word I)) (sub : u ⊆ s)
          (same : ∀ x ∈ u, reply q x = b) :
          (∑ x ∈ u, 2^(d+1 + (fixed f x).card - length reply (.ask () q next) x)) +
            (if a ∈ u then 1 else 0) ≤ Fintype.card (Word I) * 2^d := by
        have child : ∀ x ∈ u, ∀ z ∈ u,
            result reply (next b) x = result reply (next b) z → f x = f z := by
          intro x hx z hz eq
          apply ok x (sub hx) z (sub hz)
          rw [follow, follow, same x hx, same z hz]
          exact eq
        have short (x) (hx : x ∈ u) : length reply (next b) x ≤ d := by
          have h := depth x (sub hx)
          rw [step, same x hx] at h
          omega
        refine le_trans (Nat.add_le_add_right ?_ _) (ih b u d child short)
        refine le_of_eq (Finset.sum_congr rfl fun x hx => ?_)
        rw [step, same x hx]
        congr 1
        omega
      have t := branch true _ (Finset.filter_subset (fun x => reply q x = true) s)
        (fun _ hx => (mem_filter.mp hx).2)
      have n := branch false _ (Finset.filter_subset (fun x => reply q x ≠ true) s)
        (fun _ hx => Bool.eq_false_iff.mpr (mem_filter.mp hx).2)
      have pay := Nat.add_le_add t n
      rw [add_add_add_comm, Finset.sum_filter_add_sum_filter_not] at pay
      have paid : Fintype.card (Word I) * 2^d + Fintype.card (Word I) * 2^d =
          Fintype.card (Word I) * 2^(d+1) := by rw [pow_succ]; ring
      rw [paid] at pay
      cases h : reply q a <;> simpa [h] using pay

/-- Any correct binary protocol, including one with unrestricted questions,
pays strictly more in total than the determined-coordinate count when
some fiber fails to be a subcube. -/
theorem gap (f : Word I → Z) (bad : ¬ Rectangular f)
    (t : Tree Q Y) (ok : Sufficient (result reply t) f) :
    ∑ x, (fixed f x).card < ∑ x, length reply t x := by
  classical
  obtain ⟨a, rest⟩ := not_forall.mp bad
  obtain ⟨y, miss⟩ := not_forall.mp rest
  obtain ⟨agree,diff⟩ := not_imp.mp miss
  obtain ⟨v,_,maximal⟩ := univ.exists_max_image (length reply t)
    ⟨a,mem_univ _⟩
  let k := fun x => (fixed f x).card
  let c := length reply t
  let d := c v
  have bound (x) : c x ≤ d := maximal x (mem_univ _)
  have room : (∑ x, 2^(d + k x - c x)) < Fintype.card (Word I) * 2^d := by
    have h := reserve reply f a y agree diff t univ d (fun x _ z _ => ok z x)
      (fun x _ => bound x)
    rw [ite_eq_left (mem_univ _)] at h
    exact h
  have scale := Nat.mul_lt_mul_of_pos_left room (show 0 < 2 by decide)
  rw [← mul_assoc, Nat.mul_comm 2 (Fintype.card (Word I))] at scale
  have strict := lt_of_le_of_lt (tangent k c d bound) (Nat.add_lt_add_left scale _)
  have total : (∑ x, (k x + extra (k x - d))) < ∑ x, c x :=
    lt_of_not_ge fun rev => (not_lt_of_ge
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ rev) _)) strict
  exact lt_of_le_of_lt (Finset.sum_le_sum fun x _ => Nat.le_add_right _ _) total

end AsIfReal.QuestionFibers
