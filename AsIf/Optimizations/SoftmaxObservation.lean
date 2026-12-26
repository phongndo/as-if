import AsIf.Semantics.Observation
import AsIf.MathCore.Source

/-!
A direct comparison can discard information the caller needs even when
the only observation is a Boolean decision. Evaluate the generated
exponential, the rounded normalizer and both rounded quotients. The two
examples use finite binary32 logits and the least-index tie rule.
-/

namespace AsIf.SoftmaxArgmax

open Observation MathCore

/-- Two-class softmax, subtracting the same rounded maximum from each input. -/
def probabilities (x : W × W) : W × W :=
  let peak := if flt x.1 x.2 then x.2 else x.1
  let a := as_if_expf_cr (fsub x.1 peak)
  let b := as_if_expf_cr (fsub x.2 peak)
  let d := fadd a b
  (fdiv a d, fdiv b d)

def second (x : W × W) := flt x.1 x.2

set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

/-- Even a correctly rounded exponential can lose a strict comparison. -/
theorem tie :
    let x : W × W := (0x3e7fffff, 0x3e800000)
    second x = true ∧ probabilities x = (0x3f000000, 0x3f000000) ∧
    second (probabilities x) = false := by
  decide +kernel

/-- Changing only bit 1 of the smaller logit keeps the maximum, its index,
the signs, exponent fields and the peak probability. The other probability
moves by one representable step and breaks the tie. -/
theorem adjacent :
    probabilities (0x3e7ffffd, 0x3e800000) = (0x3effffff, 0x3f000000) := by
  decide +kernel

/-- No postprocessing of just the winning index recovers the winner
after rounding. All four probabilities in the witnesses are normal. -/
theorem logits_insufficient :
    ¬ Sufficient second (fun x => second (probabilities x)) := by
  intro h
  have impossible := h (0x3e7fffff, 0x3e800000) (0x3e7ffffd, 0x3e800000) (by decide +kernel)
  exact (by decide +kernel : second (probabilities (0x3e7ffffd, 0x3e800000)) ≠
    second (probabilities (0x3e7fffff, 0x3e800000))) impossible

end AsIf.SoftmaxArgmax
