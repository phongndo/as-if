import AsIf.Optimizations.ActivationGate
import AsIf.Semantics.Observation

/-!
The half plateau of binary32 1 / (1 + exp(-x)) needs two floating comparisons
of the input with constants. We assume a law for exp and four output words.
The adjacencies, rounded addition, rounded division and gate are checked
here. The emitted instructions and the reference exponential at the four inputs are
tested separately. No LLVM execution semantics are assumed here.
-/

namespace AsIf.ActivationGate

open Format Ordered MonotoneCompare Observation

/-- Two adjacent pairs certify the whole equality interval. The argument
also covers unordered inputs, whose rank and image rank are both zero. -/
theorem equality_interval {f : Format} {fn : Nat → Nat} (h : MonoSpec f fn 1)
    {a b c d target : Nat}
    (start : 0 < word f a) (left : word f a + 1 = word f b)
    (right : word f c + 1 = word f d)
    (below : word f (fn a) < word f target)
    (first : word f (fn b) = word f target)
    (last : word f (fn c) = word f target)
    (above : word f target < word f (fn d)) (x : Nat) :
    ordEq f (fn x) target = (ordGt f x a && ordLe f x c) := by
  apply Bool.eq_iff_iff.mpr
  simp only [ordEq, ordGt, ordLt, ordLe, Bool.and_eq_true, decide_eq_true_eq]
  by_cases hx : word f x < 1
  · have := h.out_of_domain x hx
    omega
  by_cases lo : word f x ≤ word f a
  · have := h.mono x a (by omega) lo
    omega
  by_cases hi : word f c < word f x
  · have := h.mono d x (by omega) (by omega)
    omega
  have := h.mono b x (by omega) (by omega)
  have := h.mono x c (by omega) (by omega)
  omega

/-- These are exp(-x) values, before the rounded addition. The fields are
in increasing input order, so the arguments of exp decrease. -/
structure HalfExp (expFn : Nat → Nat) : Prop where
  mono : MonoSpec binary32 expFn 1
  nonneg : ∀ x, 1 ≤ word binary32 x → zero binary32 ≤ word binary32 (expFn x)
  below : expFn 0x343fffff = 0x3f800002
  first : expFn 0x343ffffe = 0x3f800001
  last : expFn 0xb3c00000 = 0x3f7fffff
  above : expFn 0xb3c00001 = 0x3f7ffffe

def halfInterval (x : Nat) :=
  ordGt binary32 x 0xb43fffff && ordLe binary32 x 0x33c00000

/-- Use the same defined input for both tests. This includes infinities,
both zeros and every NaN input. Only the returned Boolean is observed. -/
theorem sigmoid_eq_half {expFn : Nat → Nat} (h : HalfExp expFn) (x : Nat) :
    ordEq binary32 (ieeeSigmoid binary32 0x7fc00000 0x3f800000 expFn x) 0x3f000000 =
      halfInterval x := by
  have mono := sigmoid_monoSpec binary32 0x7fc00000 0x3f800000 expFn
    (by decide) (by decide) (by decide) h.mono h.nonneg
  apply equality_interval (b := 0xb43ffffe) (d := 0x33c00001) mono
    (by decide) (by decide) (by decide)
  · simp only [ieeeSigmoid, show fneg binary32 0xb43fffff = 0x343fffff by decide, h.below]
    decide +kernel
  · simp only [ieeeSigmoid, show fneg binary32 0xb43ffffe = 0x343ffffe by decide, h.first]
    decide +kernel
  · simp only [ieeeSigmoid, show fneg binary32 0x33c00000 = 0xb3c00000 by decide, h.last]
    decide +kernel
  · simp only [ieeeSigmoid, show fneg binary32 0x33c00001 = 0xb3c00001 by decide, h.above]
    decide +kernel

/-- The three bits distinguish less, equal, greater and unordered.
Any single floating comparison against a constant sees at most this. -/
def comparison (cut x : Nat) :=
  (ordLt binary32 x cut, ordEq binary32 x cut, ordGt binary32 x cut)

theorem one_comparison_insufficient (cut : Nat) :
    ¬ Sufficient (fun x : BitVec 32 => comparison cut x.toNat) (fun x => halfInterval x.toNat) := by
  intro ok
  by_cases low : word binary32 cut ≤ word binary32 0
  · have same : comparison cut 1 = comparison cut 0x3f800000 := by
      have pos : word binary32 0 < word binary32 1 := by decide
      have lt : word binary32 1 < word binary32 0x3f800000 := by decide
      simp only [comparison, Prod.mk.injEq, ordEq, ordGt, ordLt, decide_eq_decide]
      omega
    exact (by decide : halfInterval 1 ≠ halfInterval 0x3f800000) (ok 0x3f800000 1 same)
  · have same : comparison cut 0 = comparison cut 0xbf800000 := by
      have pos : 0 < word binary32 0xbf800000 := by decide
      have lt : word binary32 0xbf800000 < word binary32 0 := by decide
      simp only [comparison, Prod.mk.injEq, ordEq, ordGt, ordLt, decide_eq_decide]
      omega
    exact (by decide : halfInterval 0 ≠ halfInterval 0xbf800000) (ok 0xbf800000 0 same)

/-- Neither exterior neighbor satisfies the interval. Using the right
neighbor for the first test and the left for the second can return true. -/
theorem independent_tests_fail :
    let allowed := fun x : Nat => x = 0xb43fffff ∨ x = 0x33c00001
    ¬ Refines (fun p : Nat × Nat => allowed p.1 ∧ allowed p.2)
      (fun p => ordGt binary32 p.1 0xb43fffff && ordLe binary32 p.2 0x33c00000)
      allowed halfInterval := by
  intro allowed ok
  have source : Forces allowed halfInterval false := by
    rintro _ (rfl | rfl) <;> decide
  have bad := ok.transfer source (0x33c00001, 0xb43fffff) ⟨Or.inr rfl, Or.inl rfl⟩
  exact Bool.false_ne_true bad.symm

end AsIf.ActivationGate
