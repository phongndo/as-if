import AsIf.Optimizations.OnlineSoftmax

/-!
An attention row with two homogeneous chunks and integer peaks one apart.
Start with the reduced polynomial factors (all exactly 1) and value words.
The softmax polynomial, real exponential and generated code are outside
this statement. Both reductions round after every indicated operation.
-/

namespace AsIf.OnlineSoftmax
open Grid IEEE754

/-- The result of a balanced binary tree whose 2^k inputs are all x. -/
def uniformTree (f : Format) (nan x : Nat) : Nat → Nat
  | 0 => x
  | k+1 =>
    let y := uniformTree f nan x k
    fadd f .rn nan y y

/-- Every doubling is exact until the exponent reaches the end of the grid. -/
theorem uniformTree_normal (f : Format) (nan x k : Nat)
    (hx : f.n ≤ x) (h : x + k*f.n < f.inf) :
    uniformTree f nan x k = x + k*f.n := by
  induction k with
  | zero => simp [uniformTree]
  | succ k ih =>
    rw [Nat.succ_mul] at h
    have hfin : x + k*f.n < f.inf := by omega
    rw [uniformTree, ih hfin, fadd_nonneg_rn f _ hfin hfin]
    have heq : value f.n (x + (k+1)*f.n) =
        value f.n (x + k*f.n) + value f.n (x + k*f.n) := by
      rw [value_add_mul_n f.nt hx, value_add_mul_n f.nt hx, Nat.pow_succ,
        ← Nat.mul_assoc, Nat.mul_two]
    rw [Nat.mul_comm, ← heq]
    exact round_exact f (Nat.pow_pos (by decide)) (by rw [Nat.succ_mul]; omega)

namespace Boundary

private abbrev fmt := Format.binary32
private abbrev nan := 0x7fc00000
private abbrev one := 0x3f800000
private abbrev half := 0x3f000000
private abbrev add := fadd fmt .rn nan
private abbrev mul := fmul fmt .rn nan
private abbrev inv (x : Nat) := fdiv fmt .rn nan one x
private abbrev tree (x : Nat) := uniformTree fmt nan x 4

/-- Locally all weights are one. Rebase the chunk exponents to 0 and 1. -/
def left (x : Nat) : Tile := ⟨0, tree x⟩
def right (x : Nat) : Tile := ⟨1, tree x⟩
def safe (x : Nat) : Prop := NormalSafe fmt .rn nan 1 (left x) [right x]
def combined (x : Nat) : Nat :=
  (onlineRun fmt .rn nan (left x) [right x]).val

def fromSummaries (v : Nat) : Nat :=
  mul (combined (mul one v)) (inv (combined one))

def fromLeaves (v : Nat) : Nat :=
  let numerator := add (tree (mul half v)) (tree (mul one v))
  let denominator := add (tree half) (tree one)
  mul numerator (inv denominator)

private theorem two_chunks (x : Nat) :
    combined x = add (scaleDown fmt (tree x) 1) (tree x) := by
  rfl

private theorem safe_of_sum (x : Nat)
    (hx : fmt.n + fmt.n ≤ tree x) (hf : tree x < fmt.last)
    (hn : fmt.n ≤ combined x) (hs : combined x < fmt.last) : safe x := by
  have lt : fmt.last < fmt.sign := by decide
  change 0 ≤ 1 ∧ 1 ≤ 1 ∧ fmt.n + (1-0)*fmt.n ≤ tree x % fmt.sign ∧ tree x % fmt.sign < fmt.last ∧
    fmt.n + (1-1)*fmt.n ≤ tree x % fmt.sign ∧ tree x % fmt.sign < fmt.last ∧ 1 ≤ 1 ∧
    fmt.n + (1-1)*fmt.n ≤ combined x % fmt.sign ∧ combined x % fmt.sign < fmt.last
  simp only [Nat.sub_zero, Nat.sub_self, Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rw [Nat.mod_eq_of_lt (Nat.lt_trans hf lt), Nat.mod_eq_of_lt (Nat.lt_trans hs lt)]
  exact ⟨by decide, by decide, hx, hf, by omega, hf, by decide, hn, hs⟩

private theorem first_product : mul half 0x00800001 = 0x00400000 := by
  rw [mul, fmul_nonneg_rn fmt _ (by decide) (by decide)]
  apply round_eq_of_bracket <;> (try unfold Above) <;> decide

/-- Normal inputs, normal outputs, normal scaled tile summaries, yet the
global leaf computation differs. Here the first global product underflows
at an exact tie. The two online sums satisfy the actual NormalSafe predicate. -/
theorem gap_one :
    safe one ∧ safe (mul one 0x00800001) ∧
    fromLeaves 0x00800001 = 0x00800001 ∧
    fromSummaries 0x00800001 = 0x00800002 := by
  have hprod : mul one 0x00800001 = 0x00800001 := by
    rw [mul, fmul_nonneg_rn fmt _ (by decide) (by decide)]
    apply round_eq_of_bracket <;> (try unfold Above) <;> decide
  have hdbl : add 0x00400000 0x00400000 = 0x00800000 := by
    rw [add, fadd_nonneg_rn fmt _ (by decide) (by decide)]
    apply round_eq_of_bracket <;> (try unfold Above) <;> decide
  have hsub : tree 0x00400000 = 0x02000000 := by
    change uniformTree fmt nan (add 0x00400000 0x00400000) 3 = _
    rw [hdbl, uniformTree_normal _ _ _ _ (by decide) (by decide)]
    rfl
  have tv : tree 0x00800001 = 0x02800001 :=
    uniformTree_normal fmt nan 0x00800001 4 (by decide) (by decide)
  have th : tree half = 0x41000000 :=
    uniformTree_normal fmt nan half 4 (by decide) (by decide)
  have to' : tree one = 0x41800000 :=
    uniformTree_normal fmt nan one 4 (by decide) (by decide)
  have den : add 0x41000000 0x41800000 = 0x41c00000 := by
    rw [add, fadd_nonneg_rn fmt _ (by decide) (by decide)]
    apply round_eq_of_bracket <;> (try unfold Above) <;> decide
  have reciprocal : inv 0x41c00000 = 0x3d2aaaab := by
    rw [inv, fdiv_nonneg_rn fmt _ (by decide) (by decide) (by decide) (by decide)]
    apply round_eq_of_bracket <;> (try unfold Above) <;> decide
  have d : combined one = 0x41c00000 := by
    rw [two_chunks, to']
    exact den
  have n : combined 0x00800001 = 0x02c00002 := by
    rw [two_chunks, tv]
    change add 0x02000001 0x02800001 = _
    rw [add, fadd_nonneg_rn fmt _ (by decide) (by decide)]
    apply round_eq_of_bracket <;> (try unfold Above) <;> decide
  have g : add 0x02000000 0x02800001 = 0x02c00001 := by
    rw [add, fadd_nonneg_rn fmt _ (by decide) (by decide)]
    apply round_eq_of_bracket <;> (try unfold Above) <;> decide
  rw [hprod]
  refine ⟨safe_of_sum one ?_ ?_ ?_ ?_, safe_of_sum 0x00800001 ?_ ?_ ?_ ?_, ?_, ?_⟩
  · rw [to']; decide
  · rw [to']; decide
  · rw [d]; decide
  · rw [d]; decide
  · rw [tv]; decide
  · rw [tv]; decide
  · rw [n]; decide
  · rw [n]; decide
  · have a : add (tree (mul half 0x00800001)) (tree (mul one 0x00800001)) =
        0x02c00001 := by
      rw [first_product, hprod, hsub, tv, g]
    have b : inv (add (tree half) (tree one)) = 0x3d2aaaab := by
      rw [th, to', den, reciprocal]
    unfold fromLeaves
    dsimp only
    rw [a, b]
    rw [mul, fmul_nonneg_rn fmt _ (by decide) (by decide)]
    apply round_eq_of_bracket <;> (try unfold Above) <;> decide
  · simp only [fromSummaries, hprod, n, d, reciprocal]
    rw [mul, fmul_nonneg_rn fmt _ (by decide) (by decide)]
    apply round_eq_of_bracket <;> (try unfold Above) <;> decide

end Boundary
end AsIf.OnlineSoftmax
