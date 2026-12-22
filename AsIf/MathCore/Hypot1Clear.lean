import AsIf.MathCore.Hypot1Sweep1
import AsIf.MathCore.Hypot1Sweep2

/-! The sweeps of `sqrt(1+x^2)`. This collects the binades. -/

namespace AsIf.Hypot1
open Alg

set_option Elab.async false
set_option maxRecDepth 4000

def clearPairs : List (Nat × Nat) := [
  (114, 15), (115, 15), (116, 15), (117, 15), (118, 15), (119, 15), (120, 15), (121, 15),
  (122, 15), (123, 15), (124, 15), (125, 14), (126, 13), (127, 12), (127, 13), (128, 12),
  (128, 14), (129, 13), (129, 14), (130, 13), (130, 15), (131, 14), (131, 13), (132, 14),
  (132, 11), (133, 15), (133, 9), (134, 15), (134, 7), (135, 15), (135, 5), (136, 15), (136, 3),
  (137, 15), (137, 1), (138, 15)]

theorem clear_pairs : ∀ p ∈ clearPairs, curveClear curve p.1 p.2 runs = true := by
  unfold clearPairs
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨clear114_15, clear115_15, clear116_15, clear117_15, clear118_15, clear119_15,
    clear120_15, clear121_15, clear122_15, clear123_15, clear124_15, clear125_14, clear126_13,
    clear127_12, clear127_13, clear128_12, clear128_14, clear129_13, clear129_14, clear130_13,
    clear130_15, clear131_14, clear131_13, clear132_14, clear132_11, clear133_15, clear133_9,
    clear134_15, clear134_7, clear135_15, clear135_5, clear136_15, clear136_3, clear137_15,
    clear137_1, clear138_15⟩

theorem clear_all : runs.all (fun u => clearPairs.any fun p =>
    Nat.beq u.b p.1 && Nat.beq u.k p.2) = true := by decide +kernel

/-- Every run passes its sweep. -/
theorem clear_run {u : CurveRun} (hu : u ∈ runs) :
    u.clear (curve u.b) (Packed.moments (33+6*u.k) u.k) = true :=
  curveClear_run clear_pairs clear_all hu

end AsIf.Hypot1
