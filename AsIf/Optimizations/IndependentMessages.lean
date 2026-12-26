import AsIf.Semantics.Independent
import AsIf.Optimizations.BFOne.Block
import AsIf.Optimizations.BF16Observation
import AsIf.Optimizations.SoftmaxLower
import AsIf.Optimizations.SoftmaxReciprocalPrefix

/-!
What if a decoder receives several independently evaluated messages
and only has to justify one of the possible results? Each evaluation
may use its own encoding. Under universal refinement this freedom
still cannot lower the alphabet needed by *every* individual encoder.
-/

namespace AsIf.Observation

open X86

variable {G : Type} [Nonempty G] {k m : Nat}

theorem independent_conversion (send : G → DWord → Fin k)
    (decode : (G → Word × Fin k) → Nat)
    (ok : Universal BF16.spec (fun v => decode (fun i => (neBF16 (v i),send i (v i))))) :
    129 ≤ k := by
  obtain ⟨i,enough⟩ := one_sufficient
    (view := fun i x => (neBF16 x,send i x)) decode ok
  exact BF16.Observed.necessary (send := send i) enough

section FMA
open BFOne.Message

/-- The observation is the *whole* result vector from one evaluation.
Returning a mixture of lanes from different evaluations would be weaker. -/
theorem independent_fma {n : Nat} (send : G → (Fin n → Word) → Fin k)
    (decode : (G → (Fin n → DWord) × Fin k) → Fin n → Nat)
    (ok : Universal (fun x : Fin n → Inputs => target 0x7fc00000 ∘ x)
      (fun v => decode (fun i => (wideResult 0x7fc00000 ∘ v i,send i (side ∘ v i))))) :
    55^n ≤ k := by
  obtain ⟨i,enough⟩ := one_sufficient (view := fun i x =>
    (wideResult 0x7fc00000 ∘ x,send i (side ∘ x))) decode ok
  exact vector_necessary (send := send i) enough

end FMA

section Softmax
open MathCore SoftmaxArgmax Prefix

theorem independent_division (law : AntitoneExp) (send : G → Side → Fin k)
    (decode : (G → (W × Nat × W × List W) × Fin k) → Nat)
    (ok : Universal (answer (m := m))
      (fun v => decode (fun i => (main (v i),send i (side (v i)))))) : cost m ≤ k := by
  obtain ⟨i,enough⟩ := one_sufficient
    (view := fun i (s : Stream m) => (main s,send i (side s))) decode ok
  exact minimum law (send := send i) enough

theorem independent_reciprocal (law : AntitoneExp) (send : G → Side → Fin k)
    (decode : (G → (W × Nat × W × List W) × Fin k) → Nat)
    (ok : Universal (Reciprocal.Streaming.answer (m := m))
      (fun v => decode (fun i => (main (v i),send i (side (v i)))))) :
    Reciprocal.Streaming.cost m ≤ k := by
  obtain ⟨i,enough⟩ := one_sufficient
    (view := fun i (s : Stream m) => (main s,send i (side s))) decode ok
  exact Reciprocal.Streaming.minimum law (send := send i) enough

end Softmax

end AsIf.Observation
