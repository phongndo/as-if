import AsIf.Math64.DefinedLogRound
import AsIf.Math64.Defined.Log
import AsIf.Math64.Defined.Log2

/-!
C defines every operation that `log` and `log2` of `kernels/math64` execute, for every argument.
-/

namespace AsIf.Math64
open Defined

/-- **`as_if_log_cr` executes no undefined operation**, for every word. -/
theorem as_if_log_cr_is_defined (fuel : Nat) (x : W64) : as_if_log_cr_defined fuel x = true := by
  unfold as_if_log_cr_defined
  simp only [cond_iff, implies_true, true_and]
  intro h _
  obtain ⟨d, n⟩ := normalize_significand h
  simp only [d, ln_defined n, Bool.true_and, cond_iff, implies_true, true_and]
  exact fun _ => log_exact_defined fuel _ _ _ n (.inl rfl)

/-- **`as_if_log2_cr` executes no undefined operation**, for every word. -/
theorem as_if_log2_cr_is_defined (fuel : Nat) (x : W64) : as_if_log2_cr_defined fuel x = true := by
  unfold as_if_log2_cr_defined
  simp only [cond_iff, implies_true, true_and]
  intro h
  obtain ⟨d, n⟩ := normalize_significand h
  simp only [d, ln_defined n, Bool.true_and, cond_iff, implies_true, true_and]
  exact fun _ _ => log_exact_defined fuel _ _ _ n (.inr (by unfold Mantissa; decide))

end AsIf.Math64
