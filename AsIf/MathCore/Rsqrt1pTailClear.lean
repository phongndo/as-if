import AsIf.MathCore.Rsqrt1pTailSweep1

/-! The sweeps of `1/sqrt(1+x)` for `2^57 ≤ x < 2^59`. This collects the runs. -/

namespace AsIf.Rsqrt1p
open Alg

set_option Elab.async false
set_option maxRecDepth 4000

def tailParts : List (Nat × Nat × Nat) := [
  (184, 12, 8388608), (184, 12, 12582912), (185, 12, 8388608), (185, 12, 12582912)]

theorem tail_parts : ∀ p ∈ tailParts, partClear curvePos p.1 p.2.1 p.2.2 runsTail = true := by
  unfold tailParts
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨tail184_12_0, tail184_12_4194304, tail185_12_0, tail185_12_4194304⟩

theorem tail_all : runsTail.all (fun u => tailParts.any fun p =>
    Nat.beq u.b p.1 && Nat.beq u.k p.2.1 && Nat.beq u.a p.2.2) = true := by decide +kernel

/-- Every run passes its sweep. -/
theorem tail_run {u : CurveRun} (hu : u ∈ runsTail) :
    u.clear (curvePos u.b) (Packed.moments (33+6*u.k) u.k) = true :=
  partClear_run tail_parts tail_all hu

end AsIf.Rsqrt1p
