import AsIf.Optimizations.SamplingCDF

/-!
A two-token instance with identical implemented token frequencies and
opposite decisions for every shared draw. Only the parenthesization of
two three-term binary32 sums changes. See tests/inference/coupled.c.
-/

namespace AsIf.Sampling.Pair
open Format Grid IEEE754 CDF

def one : Nat := 0x3f800000
def half : Nat := 0x3f000000
def add := fadd binary32 .rn 0x7fc00000
def mul := fmul binary32 .rn 0x7fc00000
def divRN := fdiv binary32 .rn 0x7fc00000
def fused (a b c : Nat) := fma binary32 .rn 0x7fc00000 a b c false false

abbrev Row := Nat × Nat × Nat
abbrev Scores := Nat × Nat
def first : Row := (0x30c0,0x30c0,0x3d77)
def second : Row := (0x3d77,0x30c0,0x3080)

/-- BF16 rows, common activation (1,1,1). Exact scores in BF16
subnormal units. Both strict orderings below use numeric comparisons
on nonnegative finite encodings. -/
def realScore (row : Row) :=
  value 128 row.1 + value 128 row.2.1 + value 128 row.2.2

def projection (right : Bool) (w : Row) :=
  let a := mul (w.1 * 2^16) one
  let b := mul (w.2.1 * 2^16) one
  let c := mul (w.2.2 * 2^16) one
  if right then add a (add b c) else add (add a b) c

def scores (right : Bool) : Scores := (projection right first, projection right second)

theorem real_gap :
    realScore first = realScore second + 2^102 := by decide +kernel

set_option maxRecDepth 4096 in
theorem supplied_scores :
    scores false = (0x3d770001,0x3d770000) ∧
    scores true = (0x3d770000,0x3d770001) := by decide +kernel

/-- The concrete polynomial and FMA order in asif_exp2_poly_f32. -/
def poly (f : Nat) :=
  let f2 := mul f f
  let p23 := fused 0x3d635847 f 0x3e75fdf0
  let p45 := fused 0x3aaec3ff f 0x3c1d955b
  let p67 := fused 0x377febc9 f 0x39218499
  let p47 := fused p67 f2 p45
  let p27 := fused p47 f2 p23
  fused (fused p27 f 0x3f317218) f one

/-- Model the one-tile zero-exponent branch, rejecting inputs for
which floor(t+1/2) would differ or t+1/2 is negative or nonfinite.
The subtraction of +0 is included and scaling by 2^0 is identity. -/
def weight (x : Nat) : Option Nat :=
  let t := mul (mul x (divRN one one)) 0x3fb8aa3b
  if add t half < one then some (poly (fsub binary32 .rn 0x7fc00000 t 0))
  else none

/-- Two active slots followed by 14 zeros. Each active path through
tree16 adds a zero at distances 8, 4 and 2, then adds the two paths. -/
def padded (x : Nat) := add (add (add x 0) 0) 0

def normalized (a b : Nat) : Scores :=
  let inv := divRN one (add (padded a) (padded b))
  (mul a inv, mul b inv)

def probs (z : Scores) : Option Scores := do
  let a ← weight z.1
  let b ← weight z.2
  pure (normalized a b)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem weights :
    weight 0x3d770000 = some 0x3f87f4cb ∧
    weight 0x3d770001 = some 0x3f87f4cc := by decide +kernel

set_option maxRecDepth 4096 in
theorem probabilities :
    probs (scores false) = some (half,0x3effffff) ∧
    probs (scores true) = some (0x3effffff,half) := by
  rw [supplied_scores.1,supplied_scores.2]
  simp only [probs,weights.1,weights.2]
  decide +kernel

/-- Vocabulary and K are two. Min-P is zero and Top-P is one.
Sort by probability descending, preferring index 0 on ties. Compare
the scaled dyadic draw with the first prefix as in asif_sample_token. -/
def choose (p : Scores) (k : Nat) : Nat :=
  let id := if p.2 > p.1 then 1 else 0
  let (a,b) := if p.2 > p.1 then (p.2,p.1) else p
  let acc := add 0 a
  if one ≤ acc then id
  else if target (add acc b) k < acc then id else 1-id

def sample (right : Bool) (k : Nat) : Option Nat :=
  (probs (scores right)).map fun p => choose p k

theorem threshold (k : Nat) : target one k < half ↔ k < 2^23 := by
  rw [exact_cut (by decide : 0 < units one) (by decide : half < binary32.inf)]
  rw [show cut one half = 2^23 by decide]

theorem outcomes (k : Nat) :
    sample false k = some (if k < 2^23 then 0 else 1) ∧
    sample true k = some (if k < 2^23 then 1 else 0) := by
  unfold sample
  rw [probabilities.1,probabilities.2]
  simp only [Option.map,choose,show ¬ 0x3effffff > half by decide,
    show half > 0x3effffff by decide, ↓reduceIte, show add 0 half = half by decide +kernel,
    show ¬ one ≤ half by decide, show add half 0x3effffff = one by decide +kernel, threshold]
  trivial

theorem opposite (k : Nat) : sample false k ≠ sample true k := by
  rw [(outcomes k).1, (outcomes k).2]
  split <;> decide

theorem shared (seed req step : UInt32) :
    sample false (philoxUniform24 seed req step) ≠
    sample true (philoxUniform24 seed req step) :=
  opposite _

def exchange (k : Nat) := if k < 2^23 then k + 2^23 else k - 2^23

/-- Swapping the two halves of the uniform grid pairs identical
outputs bijectively. No randomness assumption about a given finite
sequence of Philox calls is needed for the pointwise result. -/
theorem same_law (k : Nat) (hk : k < draws) :
    exchange k < draws ∧ exchange (exchange k) = k ∧
      sample false k = sample true (exchange k) := by
  rw [(outcomes k).1,(outcomes (exchange k)).2]
  unfold draws at *
  unfold exchange
  split <;> simp only [Option.some.injEq] <;> split <;> omega

end AsIf.Sampling.Pair
