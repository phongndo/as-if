import AsIf.Float.Ordered
import AsIf.Optimizations.Preimage

/-!
Signed comparison preimages. A step computes either a square root or
`(a*x + b)/d` with exact integer arithmetic in subnormal units and a
single final nearest-even rounding. In particular `x*c + b` with two
roundings and `fma(x,c,b)` need different lists of steps. The input can
have either sign, including negative values that underflow to −0 just
before a square root. Infinity is preserved by a positive finite slope.
-/

namespace AsIf.Chain
open Grid Ordered

structure Affine where
  a : Nat
  b : Int
  d : Nat
  slope : 0 < a
  denom : 0 < d

def Affine.numerator (t : Affine) (v : Int) := v * t.a + t.b

def Affine.eval (t : Affine) (f : Format) (x : Nat) :=
  if x ≤ 1 ∨ x = top f then x
  else rounded f t.d (t.numerator (integer f x))

theorem Affine.bounded (t : Affine) (f : Format) {x : Nat} (hx : x ≤ top f) :
    t.eval f x ≤ top f := by
  unfold eval
  split
  · exact hx
  · exact (rounded_range f t.denom _).2

theorem Affine.mono (t : Affine) (f : Format) {x y : Nat} (h : x ≤ y) (hy : y ≤ top f) :
    t.eval f x ≤ t.eval f y := by
  have := (rounded_range f t.denom (t.numerator (integer f x))).2
  have := (rounded_range f t.denom (t.numerator (integer f y))).1
  unfold eval
  split <;> split
  · exact h
  · omega
  · omega
  · apply rounded_mono f t.denom
    exact Int.add_le_add_right (Int.mul_le_mul_of_nonneg_right
      (integer_mono f h) (Int.natCast_nonneg _)) _

inductive Step where
  | affine (t : Affine)
  | root

def eval (f : Format) : Step → Nat → Nat
  | .affine t, x => t.eval f x
  | .root, x => if x < zero f then 0 else zero f + RootCompare.sqrt f (x-zero f)

theorem bounded (f : Format) (s : Step) {x : Nat} (hx : x ≤ top f) :
    eval f s x ≤ top f := by
  cases s with
  | affine t => exact t.bounded f hx
  | root =>
    have h : x - zero f ≤ f.inf := by unfold top zero at *; omega
    have := Preimage.root_bound f h
    rw [eval]
    split
    · exact Nat.zero_le _
    · unfold zero top at *; omega

theorem mono (f : Format) (s : Step) {x y : Nat} (h : x ≤ y) (hy : y ≤ top f) :
    eval f s x ≤ eval f s y := by
  cases s with
  | affine t => exact t.mono f h hy
  | root =>
    rw [eval, eval]
    split
    · exact Nat.zero_le _
    rw [ite_eq_right (show ¬ y < zero f by omega)]
    have ly : y - zero f ≤ f.inf := by unfold top zero at *; omega
    have lx : x - zero f ≤ f.inf := by omega
    apply Nat.add_le_add_left
    rw [RootCompare.cut_iff f lx]
    exact Nat.le_trans (show x - zero f ≤ y - zero f by omega)
      ((RootCompare.cut_iff f ly _).mp (Nat.le_refl _))

/-- Constant work per edge even with binary64 exponents. The root case
uses an adjacent product rather than evaluating a square root. -/
def test (f : Format) : Step → Nat → Nat → Bool
  | .affine t, x, k =>
    if x ≤ 1 ∨ x = top f then decide (x ≤ k)
    else roundedLe f t.d (t.numerator (integer f x)) k
  | .root, x, k =>
    if x < zero f then true
    else if k < zero f then false
    else if x = top f then decide (x ≤ k)
    else decide (radicand f.n f.q (x-zero f) ≤ product f.n (k-zero f))

theorem test_iff (f : Format) (s : Step) {x : Nat} (hx : x ≤ top f) (k : Nat) :
    test f s x k = true ↔ eval f s x ≤ k := by
  cases s with
  | affine t =>
    rw [test, eval, Affine.eval]
    split
    · exact decide_eq_true_iff
    · exact roundedLe_iff f t.denom _ _
  | root =>
    rw [test, eval]
    split
    · simp
    split
    · simp; omega
    rw [RootCompare.sqrt]
    split
    · rename_i large
      have e : x - zero f = f.inf := by unfold top zero at *; omega
      rw [ite_eq_left e, decide_eq_true_eq]
      unfold top zero at *
      omega
    · have small : x - zero f ≤ f.last := by
        have := f.endpoint
        unfold top zero at *
        omega
      have h := (root_correct f.precision small (q := f.q) (by rw [f.endpoint]; exact f.one)).2
      rw [ite_eq_right (show x - zero f ≠ f.inf by have := f.endpoint; omega),
        decide_eq_true_eq, ← root_lt f.precision h]
      omega

/-- `i` is a proposed last input whose image has key at most `k`.
Zero is always accepted: all steps propagate NaNs. -/
def edge (f : Format) (s : Step) (k i : Nat) : Bool :=
  decide (i ≤ top f) && test f s i k && (i == top f || !test f s (i+1) k)

theorem edge_iff (f : Format) (s : Step) (k i : Nat) :
    edge f s k i = true ↔
      i ≤ top f ∧ ∀ x, x ≤ top f → (eval f s x ≤ k ↔ x ≤ i) := by
  simp only [edge, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq, Bool.not_eq_true']
  constructor
  · rintro ⟨⟨hi, lo⟩, next⟩
    refine ⟨hi, fun x hx => ⟨?_, ?_⟩⟩
    · intro accepted
      by_cases lt : i < x
      · have no := next.resolve_left (show i ≠ top f by omega)
        have yes := (test_iff f s (show i+1 ≤ top f by omega) k).mpr
          (Nat.le_trans (mono f s lt hx) accepted)
        rw [no] at yes
        contradiction
      · omega
    · intro le
      exact Nat.le_trans (mono f s le hi) ((test_iff f s hi k).mp lo)
  · rintro ⟨hi, h⟩
    refine ⟨⟨hi, (test_iff f s hi k).mpr ((h _ hi).mpr (Nat.le_refl _))⟩, ?_⟩
    rcases Nat.eq_or_lt_of_le hi with eq | lt
    · exact Or.inl eq
    · right
      rw [← Bool.not_eq_true, test_iff f s lt, h _ lt]
      omega

def search (f : Format) (s : Step) (k : Nat) :=
  bisect (fun i => decide (i < top f) && test f s (i+1) k) 0 (top f)

theorem search_ok (f : Format) (s : Step) (k : Nat) :
    edge f s k (search f s k) = true := by
  let p i := decide (i < top f) && test f s (i+1) k
  have initial : Initial p := by
    intro i j lt h
    simp only [p, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    have hi : i < top f := Nat.lt_trans lt h.1
    exact ⟨hi, (test_iff f s hi k).mpr (Nat.le_trans
      (mono f s (Nat.succ_le_succ (Nat.le_of_lt lt)) h.1) ((test_iff f s h.1 k).mp h.2))⟩
  have ⟨_, b, cut⟩ := bisect_correct initial 0 (top f) (Nat.zero_le _)
  refine (edge_iff ..).mpr ⟨b, ?_⟩
  intro x hx
  cases x with
  | zero =>
    have z : eval f s 0 = 0 := by cases s <;> simp [eval, Affine.eval, zero]
    simp [z]
  | succ i =>
    have h := cut i (Nat.zero_le _) hx
    have lt : i < top f := hx
    simp only [p, decide_eq_true lt, Bool.true_and, test_iff f s hx] at h
    exact h.symm

def run (f : Format) : List Step → Nat → Nat
  | [], x => x
  | s :: rest, x => run f rest (eval f s x)

/-- One proposed input key per step, in execution order. The final
comparison bound is the implicit last entry of the certificate. -/
def path (f : Format) (y : Nat) : List Step → List Nat → Bool
  | [], [] => true
  | s :: ops, i :: ks => edge f s (ks.headD y) i && path f y ops ks
  | _, _ => false

theorem path_sound {f : Format} {y : Nat} {ops : List Step} {ks : List Nat}
    (h : path f y ops ks = true) {x : Nat} (hx : x ≤ top f) :
    run f ops x ≤ y ↔ x ≤ ks.headD y := by
  induction ops generalizing ks x with
  | nil =>
    cases ks
    · exact Iff.rfl
    · contradiction
  | cons s ops ih =>
    cases ks with
    | nil => contradiction
    | cons i ks =>
      rw [path, Bool.and_eq_true, edge_iff] at h
      rw [run, ih h.2 (bounded f s hx)]
      exact h.1.2 x hx

def propose (f : Format) (y : Nat) : List Step → List Nat
  | [] => []
  | s :: rest =>
    let ks := propose f y rest
    search f s (ks.headD y) :: ks

theorem propose_ok (f : Format) (y : Nat) (ops : List Step) :
    path f y ops (propose f y ops) = true := by
  induction ops with
  | nil => rfl
  | cons s ops ih => simp [propose, path, search_ok, ih]

end AsIf.Chain
