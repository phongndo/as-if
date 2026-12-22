import AsIf.MathCore.Sqrt1pm1NegSweep1
import AsIf.MathCore.Sqrt1pm1NegSweep2

/-! The sweeps of `sqrt(1+x)-1` for a negative `x`. This collects the binades. -/

namespace AsIf.Sqrt1pm1
open Alg

set_option Elab.async false
set_option maxRecDepth 4000

def negPairs : List (Nat × Nat) := [
  (102, 15), (103, 15), (104, 15), (105, 15), (105, 0), (106, 15), (106, 1), (107, 15), (107, 2),
  (108, 15), (108, 3), (109, 15), (109, 4), (110, 15), (110, 5), (111, 15), (111, 6), (112, 15),
  (112, 7), (113, 15), (113, 8), (114, 15), (114, 9), (115, 15), (115, 10), (116, 15), (116, 11),
  (117, 15), (117, 12), (118, 15), (118, 13), (119, 15), (119, 14), (120, 15), (121, 15),
  (122, 15), (123, 15), (124, 14), (125, 13), (126, 0), (126, 11), (126, 10), (126, 9), (126, 8),
  (126, 7), (126, 6), (126, 5), (126, 4), (126, 3), (126, 2), (126, 1)]

theorem neg_pairs : ∀ p ∈ negPairs, curveClear curveNeg p.1 p.2 runsNeg = true := by
  unfold negPairs
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨neg102_15, neg103_15, neg104_15, neg105_15, neg105_0, neg106_15, neg106_1, neg107_15,
    neg107_2, neg108_15, neg108_3, neg109_15, neg109_4, neg110_15, neg110_5, neg111_15, neg111_6,
    neg112_15, neg112_7, neg113_15, neg113_8, neg114_15, neg114_9, neg115_15, neg115_10,
    neg116_15, neg116_11, neg117_15, neg117_12, neg118_15, neg118_13, neg119_15, neg119_14,
    neg120_15, neg121_15, neg122_15, neg123_15, neg124_14, neg125_13, neg126_0, neg126_11,
    neg126_10, neg126_9, neg126_8, neg126_7, neg126_6, neg126_5, neg126_4, neg126_3, neg126_2,
    neg126_1⟩

theorem neg_all : runsNeg.all (fun u => negPairs.any fun p =>
    Nat.beq u.b p.1 && Nat.beq u.k p.2) = true := by decide +kernel

/-- Every run passes its sweep. -/
theorem neg_run {u : CurveRun} (hu : u ∈ runsNeg) :
    u.clear (curveNeg u.b) (Packed.moments (33+6*u.k) u.k) = true :=
  curveClear_run neg_pairs neg_all hu

end AsIf.Sqrt1pm1
