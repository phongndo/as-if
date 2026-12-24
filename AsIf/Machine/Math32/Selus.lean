import AsIf.Machine.Math32.Cube

/-!
Rules for `as_if_seluf_cr`: the product with a constant of three parts is a number, for a factor up
to 4 in absolute value.
-/

namespace AsIf.Machine.Selus

open AsIf.MathCore

open Lean Meta Elab Tactic in
/-- Proves `Span.Is e S`, with the set of a word in `e` cut into parts if needed. -/
local elab "in_parts" : tactic => withMainContext do
  let g ← getMainGoal
  let (``Span.Is, #[e, S]) := (← instantiateMVars (← g.getType)).getAppFnArgs | throwError "no set"
  let some p ← Cases.spanIn e (← Cases.setOf S) | throwError "the parts do not suffice"
  g.assign p
  replaceMainGoal []

section
variable {x : W} (h : Span.Is x [(0, 0x40800000), (0x80000000, 0xc0800000)])
include h
theorem number_la :
    isNaN32 (asif_selu_mul3_rto 0x3fe10966#32 0x32c81e06#32 0x258828b1#32 x) = false := by
  unfold asif_selu_mul3_rto
  refine Cube.rto_number ?_ ?_ ?_ <;> in_parts
theorem number_lam :
    isNaN32 (asif_selu_mul3_rto 0x3f867d5f#32 0xb3156eed#32 0x260b7e3f#32 x) = false := by
  unfold asif_selu_mul3_rto
  refine Cube.rto_number ?_ ?_ ?_ <;> in_parts
end

theorem clear_low (x : W) (h : x.toNat < 2^31) : x >>> 23 <<< 23 = x &&& 0x7f800000#32 := by
  have t : ∀ i < 23, (0x7f800000#32).getLsbD i = false := by decide
  have u : ∀ i < 31, 23 ≤ i → (0x7f800000#32).getLsbD i = true := by decide
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, decide_eq_true hi,
    Bool.true_and]
  by_cases a : i < 23
  · rw [t i a, decide_eq_true a, Bool.and_false]; rfl
  · rw [decide_eq_false a, Bool.not_false, Bool.true_and, Nat.add_sub_cancel' (Nat.not_lt.1 a)]
    by_cases b : i < 31
    · rw [u i b (Nat.not_lt.1 a), Bool.and_true]
    · rw [show i = 31 by omega, show x.getLsbD 31 = false from Nat.testBit_lt_two_pow h]
      rfl

/-- The field of the exponent of a word without sign. -/
theorem exponent_field {x : W} (h : Span.Is x [(0, 0x7fffffff)]) :
    x >>> 23 <<< 23 = x &&& 0x7f800000#32 := by
  unfold Span.Is Span.mem Span.mem at h
  rw [Bool.or_false, Span.within_iff] at h
  exact clear_low x (Nat.lt_succ_of_le h.2)

/-- The same of any word. -/
theorem exponent_field' (x : W) : x >>> 23 <<< 23 &&& 0x7f800000#32 = x &&& 0x7f800000#32 := by
  have t : ∀ i < 23, (0x7f800000#32).getLsbD i = false := by decide
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  rw [BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    decide_eq_true hi, Bool.true_and]
  by_cases a : i < 23
  · rw [t i a, Bool.and_false, Bool.and_false]
  · rw [decide_eq_false a, Bool.not_false, Bool.true_and, Nat.add_sub_cancel' (Nat.not_lt.1 a)]

end AsIf.Machine.Selus
