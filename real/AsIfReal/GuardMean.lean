import AsIf.Semantics.Pruning
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-!
Cost of learning a Boolean observation by asking conjunctions.

Fix an arbitrary set of free bits. Give them the uniform distribution
and force every other bit to false. The decoder must still work outside
this support. At input x assume its result determines k(x) coordinates,
possibly different coordinates on different inputs.

We prove a Kraft bound with ordinary natural-number sums. With d an upper
bound on questions, the sum of 2^(d + k(x) - cost(x)) is at most 2^d
times the population size. A query mentioning a forced bit cannot split
the current population but may discharge one obligation to distinguish a
single-bit change. At a leaf the remaining obligations are all free bits.

The bound implies an explicit surcharge for a worst-case depth constraint.
One can sum the same inequality over layers of free bits. In particular,
a conjunction of disjoint fair input bits can be treated as one latent bit
by conditioning on all but one of its inputs.
-/

namespace AsIfReal.GuardMean

open AsIf.Observation Finset

variable {I Q Y : Type}

abbrev Tree (Q Y : Type) := Protocol Unit Q Bool Y

/-- One bit of feedback for a finite set of required waivers. -/
def passes (mask : Q → Finset I) (q : Q) (x : I → Bool) : Bool :=
  decide (∀ i ∈ mask q, x i = true)

def answer (mask : Q → Finset I) (t : Tree Q Y) (x : I → Bool) :=
  Protocol.run (fun _ => passes mask) (fun _ => x) t

def cost (mask : Q → Finset I) (t : Tree Q Y) (x : I → Bool) :=
  (Protocol.trace () (fun _ => passes mask) (fun _ => x) t).length

@[simp] theorem cost_done (mask : Q → Finset I) (a : Y) (x : I → Bool) :
    cost mask (.done a) x = 0 := rfl

theorem cost_ask (mask : Q → Finset I) (q : Q) (k : Bool → Tree Q Y) (x : I → Bool) :
    cost mask (.ask () q k) x = cost mask (k (passes mask q x)) x + 1 := rfl

theorem answer_ask (mask : Q → Finset I) (q : Q) (k : Bool → Tree Q Y) (x : I → Bool) :
    answer mask (.ask () q k) x = answer mask (k (passes mask q x)) x := rfl

variable [DecidableEq I]

def clamp (free : Finset I) (x : I → Bool) (i : I) :=
  if i ∈ free then x i else false

/-- Correctness for all configurations, including those of weight zero. -/
def Recovers (mask : Q → Finset I) (t : Tree Q Y) (visible : (I → Bool) → Finset I) :=
  ∀ x y, answer mask t x = answer mask t y → ∀ i ∈ visible x, x i = y i

private def flip (x : I → Bool) (i : I) := Function.update x i true

-- Information needed by a subtree. The local set A need only contain the
-- obligations that questions above the subtree have not already settled.
private structure Needs (mask : Q → Finset I) (free : Finset I) (t : Tree Q Y)
    (s : Finset (I → Bool)) (A : (I → Bool) → Finset I) : Prop where
  agree : ∀ x ∈ s, ∀ y ∈ s,
    answer mask t (clamp free x) = answer mask t (clamp free y) →
    ∀ i ∈ A x, i ∈ free → x i = y i
  separate : ∀ x ∈ s, ∀ i ∈ A x, i ∉ free →
    answer mask t (clamp free x) ≠ answer mask t (flip (clamp free x) i)

variable [Fintype I]

-- All words in s agree on the coordinates in a. Overwriting just those
-- positions embeds s times an arbitrary bit string on a into the full cube.
private theorem volume (s : Finset (I → Bool)) (a : Finset I)
    (fixed : ∀ x ∈ s, ∀ y ∈ s, ∀ i ∈ a, x i = y i) :
    s.card * 2^a.card ≤ Fintype.card (I → Bool) := by
  let put : (↥s × (↥a → Bool)) → (I → Bool) :=
    fun p i => if h : i ∈ a then p.2 ⟨i, h⟩ else p.1.val i
  have inj : Function.Injective put := by
    intro p q eq
    refine Prod.ext (Subtype.ext (funext fun i => ?_)) (funext fun i => ?_)
    · by_cases hi : i ∈ a
      · exact fixed _ p.1.property _ q.1.property _ hi
      · simpa [put, hi] using congrFun eq i
    · simpa [put, i.property] using congrFun eq i.val
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_coe] using Fintype.card_le_of_injective put inj

theorem atLeaf (s : Finset (I → Bool)) (A : (I → Bool) → Finset I)
    (fixed : ∀ x ∈ s, ∀ y ∈ s, ∀ i ∈ A x, x i = y i) (d : Nat) :
    ∑ x ∈ s, 2^(d + (A x).card) ≤ Fintype.card (I → Bool) * 2^d := by
  by_cases h : s.Nonempty
  · obtain ⟨x,hx,largest⟩ := s.exists_max_image (fun y => (A y).card) h
    have uniform : ∀ y ∈ s, ∀ z ∈ s, ∀ i ∈ A x, y i = z i := by
      intro y hy z hz i hi
      exact (fixed x hx y hy i hi).symm.trans (fixed x hx z hz i hi)
    calc
      _ ≤ ∑ _y ∈ s, 2^(d + (A x).card) := Finset.sum_le_sum fun y hy =>
        Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left (largest y hy) d)
      _ = s.card * 2^(A x).card * 2^d := by
        rw [sum_const, Nat.nsmul_eq_mul, pow_add]
        ring
      _ ≤ _ := Nat.mul_le_mul_right _ (volume s _ uniform)
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

variable (mask : Q → Finset I) (free : Finset I)

omit [DecidableEq I] [Fintype I] in
private theorem blocked {q : Q} {j : I} (hj : j ∈ mask q)
    (x : I → Bool) (off : x j = false) : passes mask q x = false := by
  unfold passes
  rw [decide_eq_false_iff_not]
  intro yes
  exact Bool.false_ne_true (off.symm.trans (yes j hj))

omit [Fintype I] in
private theorem unchanged {q : Q} (clean : mask q ⊆ free) (x : I → Bool)
    {i : I} (outside : i ∉ free) :
    passes mask q (flip x i) = passes mask q x := by
  have h : ∀ j ∈ mask q, flip x i j = x j := by
    intro j hj
    have ne : j ≠ i := fun e => outside (e ▸ clean hj)
    simp [flip, ne]
  unfold passes
  exact decide_eq_decide.mpr ⟨fun old j hj => (h j hj).symm.trans (old j hj),
    fun old j hj => (h j hj).trans (old j hj)⟩

/-- A Kraft inequality on a layer of the cube. Retaining the sum of
exponentials, rather than only its logarithm, will price a depth cap. -/
private theorem mass (t : Tree Q Y) (s : Finset (I → Bool)) (A : (I → Bool) → Finset I)
    (d : Nat) (ok : Needs mask free t s A)
    (depth : ∀ x ∈ s, cost mask t (clamp free x) ≤ d) :
    ∑ x ∈ s, 2^(d + (A x).card - cost mask t (clamp free x)) ≤
      Fintype.card (I → Bool) * 2^d := by
  induction t generalizing d s A with
  | done a =>
    simp only [cost_done, Nat.sub_zero]
    apply atLeaf
    intro x hx y hy i hi
    by_cases h : i ∈ free
    · exact ok.agree x hx y hy rfl i hi h
    · exact (ok.separate x hx i hi h rfl).elim
  | ask g q next ih =>
    cases g
    cases d with
    | zero =>
      have empty : s = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        simpa [cost_ask] using depth x hx
      simp [empty]
    | succ d =>
      by_cases clean : mask q ⊆ free
      · -- No forced bits in the question. Separate the two possible replies.
        let p := fun x => passes mask q (clamp free x)
        have branch (b : Bool) (u : Finset (I → Bool)) (sub : u ⊆ s)
            (same : ∀ x ∈ u, p x = b) :
            ∑ x ∈ u, 2^(d+1 + (A x).card - cost mask (.ask () q next) (clamp free x)) ≤
              Fintype.card (I → Bool) * 2^d := by
          have need : Needs mask free (next b) u A := by
            constructor
            · intro x hx y hy eq
              apply ok.agree x (sub hx) y (sub hy)
              rw [answer_ask, answer_ask, show passes mask q _ = b from same x hx,
                show passes mask q _ = b from same y hy]
              exact eq
            · intro x hx i hi out eq
              apply ok.separate x (sub hx) i hi out
              rw [answer_ask, answer_ask, unchanged mask free clean _ out,
                show passes mask q _ = b from same x hx]
              exact eq
          have short (x) (hx : x ∈ u) : cost mask (next b) (clamp free x) ≤ d := by
            have step := depth x (sub hx)
            rw [cost_ask, show passes mask q _ = b from same x hx] at step
            omega
          refine le_of_eq_of_le ?_ (ih b u A d need short)
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [cost_ask, show passes mask q _ = b from same x hx]
          congr 1
          omega
        rw [← Finset.sum_filter_add_sum_filter_not s (fun x => p x = true)]
        have a := branch true _ (Finset.filter_subset (fun x => p x = true) s)
          (fun _ hx => (mem_filter.mp hx).2)
        have b := branch false _ (Finset.filter_subset (fun x => p x ≠ true) s)
          (fun _ hx => Bool.eq_false_iff.mpr (mem_filter.mp hx).2)
        refine (Nat.add_le_add a b).trans_eq ?_
        rw [pow_succ]
        ring
      · -- The reply is fixed. Delete one forced coordinate j. Flipping
        -- any other forced coordinate still leaves this question false.
        obtain ⟨j,hj,out⟩ := Finset.not_subset.mp clean
        have no (x) : passes mask q (clamp free x) = false :=
          blocked mask hj _ (by simp [clamp, out])
        let B := fun x => (A x).erase j
        have need : Needs mask free (next false) s B := by
          constructor
          · intro x hx y hy eq i hi
            apply ok.agree x hx y hy _ i (mem_erase.mp hi).2
            rw [answer_ask, answer_ask, no, no]
            exact eq
          · intro x hx i hi off eq
            obtain ⟨ne,h⟩ := mem_erase.mp hi
            apply ok.separate x hx i h off
            have other := blocked mask hj (flip (clamp free x) i)
              (by simp [flip, Ne.symm ne, clamp, out])
            rw [answer_ask, answer_ask, no, other]
            exact eq
        have short (x) (hx : x ∈ s) : cost mask (next false) (clamp free x) ≤ d := by
          have step := depth x hx
          rw [cost_ask, no] at step
          omega
        have paid := Nat.mul_le_mul_left 2 (ih false s B d need short)
        rw [Finset.mul_sum] at paid
        refine le_trans ?_ (paid.trans_eq ?_)
        · refine Finset.sum_le_sum fun x _ => ?_
          rw [cost_ask, no, Nat.mul_comm 2, ← pow_succ]
          apply Nat.pow_le_pow_right (by decide)
          have left : (A x).card - 1 ≤ (B x).card := Finset.pred_card_le_card_erase
          omega
        · rw [pow_succ]
          ring

/-- x runs over the whole cube, so each assignment to the free coordinates
has the same number of copies. Bits outside free are held at false. -/
theorem kraft (t : Tree Q Y) (visible : (I → Bool) → Finset I)
    (ok : Recovers mask t visible) (d : Nat)
    (bound : ∀ x, cost mask t (clamp free x) ≤ d) :
    ∑ x, 2^(d + (visible (clamp free x)).card - cost mask t (clamp free x)) ≤
      Fintype.card (I → Bool) * 2^d := by
  refine mass mask free t univ (fun x => visible (clamp free x)) d ?_ (fun x _ => bound x)
  constructor
  · intro x _ y _ same i hi inside
    simpa [clamp, inside] using ok _ _ same i hi
  · intro x _ i hi outside same
    have eq := ok _ _ same i hi
    simp [clamp, outside, flip] at eq

/-- Minimal integer penalty from the exponential inequality when at
least n more coordinates than questions must be resolved on one input. -/
def extra (n : Nat) := 2 * 2^n - (n + 2)

private theorem enough (n : Nat) : n + 2 ≤ 2 * 2^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ]; omega

private theorem growing {a b : Nat} (h : a ≤ b) : extra a ≤ extra b := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
    have := enough b
    unfold extra at *
    rw [pow_succ]
    omega

-- The line through (0,1) and (-1,1/2) lies below 2^z on the integers.
-- For z ≥ n ≥ 0 the gap is at least half of extra n.
private theorem linear (k c d : Nat) (hc : c ≤ d) :
    (k + extra (k-d) + 2) * 2^d ≤ c * 2^d + 2 * 2^(d+k-c) := by
  by_cases h : c ≤ k
  · have step : k + extra (k-d) + 2 ≤ c + 2 * 2^(k-c) := by
      have inc := growing (Nat.sub_le_sub_left hc k)
      have := enough (k-c)
      unfold extra at *
      omega
    rw [show d + k - c = k - c + d by omega, pow_add, ← mul_assoc, ← add_mul]
    exact Nat.mul_le_mul_right _ step
  · rw [show extra (k-d) = 0 by rw [Nat.sub_eq_zero_of_le (by omega)]; rfl]
    by_cases near : c = k+1
    · have gap : d = d+k-c+1 := by omega
      have e : 2^d = 2 * 2^(d+k-c) := by
        conv_lhs => rw [gap, pow_succ]
        exact Nat.mul_comm _ _
      rw [← e, ← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    · exact (Nat.mul_le_mul_right _ (show k+0+2 ≤ c by omega)).trans (Nat.le_add_right _ _)

/-- Summed integer tangent bound. Keeping the exact right hand side
also lets a strict mass inequality certify a strict gap in the mean. -/
theorem tangent {X : Type} [Fintype X] (k c : X → Nat) (d : Nat)
    (bound : ∀ x, c x ≤ d) :
    (∑ x, (k x + extra (k x - d))) * 2^d + Fintype.card X * 2 * 2^d ≤
      (∑ x, c x) * 2^d + 2 * ∑ x, 2^(d + k x - c x) := by
  have h : ∑ x, (k x + extra (k x - d) + 2) * 2^d ≤
      ∑ x, (c x * 2^d + 2 * 2^(d + k x - c x)) :=
    Finset.sum_le_sum fun x _ => linear _ _ _ (bound x)
  conv_lhs at h =>
    rw [← Finset.sum_mul, Finset.sum_add_distrib, sum_const, card_univ,
      Nat.nsmul_eq_mul, add_mul]
  conv_rhs at h =>
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  exact h

/-- Sum form of the mean lower bound. The extra term survives averaging
over any finite collection of free sets, with repetitions allowed. -/
theorem lower (t : Tree Q Y) (visible : (I → Bool) → Finset I)
    (ok : Recovers mask t visible) (d : Nat)
    (bound : ∀ x, cost mask t (clamp free x) ≤ d) :
    ∑ x, ((visible (clamp free x)).card + extra ((visible (clamp free x)).card - d)) ≤
      ∑ x, cost mask t (clamp free x) := by
  let k := fun x => (visible (clamp free x)).card
  let c := fun x => cost mask t (clamp free x)
  have h := tangent k c d bound
  have capacity : ∑ x, 2^(d + k x - c x) ≤ Fintype.card (I → Bool) * 2^d :=
    kraft mask free t visible ok d bound
  have scale := Nat.mul_le_mul_left 2 capacity
  rw [← mul_assoc, Nat.mul_comm 2 (Fintype.card (I → Bool))] at scale
  have le : (∑ x, (k x + extra (k x - d))) * 2^d ≤ (∑ x, c x) * 2^d :=
    Nat.le_of_add_le_add_right (h.trans (Nat.add_le_add_left scale _))
  exact Nat.le_of_mul_le_mul_right le (Nat.pow_pos (by decide))

section Prerequisites

/-- A family of conjunctions contains, for each coordinate, a question
about just that coordinate and its prerequisites. A strict prerequisite's
own question uses only the other coordinates of this one. -/
def Principal (root : I → Q) : Prop :=
  ∀ i, i ∈ mask (root i) ∧
    ∀ j ∈ mask (root i), j ≠ i → mask (root j) ⊆ (mask (root i)).erase i

def exposed (root : I → Q) (x : I → Bool) : Finset I :=
  univ.filter fun i => ∀ j ∈ (mask (root i)).erase i, x j = true

/-- If the prerequisites pass, every equivalent configuration agrees on
the gated bit, even when it is zero. Extra questions may be arbitrary
conjunctions and need not respect the prerequisite order. -/
theorem determined (root : I → Q) (principal : Principal mask root)
    (t : Tree Q Y)
    (ok : ∀ x y, answer mask t x = answer mask t y →
      ∀ i, passes mask (root i) x = passes mask (root i) y) :
    Recovers mask t (exposed mask root) := by
  intro x y eq i hi
  have active := (mem_filter.mp hi).2
  have same (j : I) :
      (∀ k ∈ mask (root j), x k = true) ↔ (∀ k ∈ mask (root j), y k = true) := by
    simpa only [passes, decide_eq_true_eq] using Bool.eq_iff_iff.mp (ok x y eq j)
  have on (j) (hj : j ∈ mask (root i)) (ne : j ≠ i) : y j = true := by
    apply (same j).mp _ j (principal j).1
    exact fun k hk => active k ((principal i).2 j hj ne hk)
  rw [Bool.eq_iff_iff]
  constructor
  · intro one
    apply (same i).mp _ i (principal i).1
    intro j hj
    by_cases h : j = i
    · exact h.symm ▸ one
    · exact active j (mem_erase.mpr ⟨h,hj⟩)
  · intro one
    apply (same i).mpr _ i (principal i).1
    intro j hj
    by_cases h : j = i
    · exact h.symm ▸ one
    · exact on j hj h

end Prerequisites

end AsIfReal.GuardMean
