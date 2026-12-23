import AsIf.MathCore.NormcdfRuns

namespace AsIf.Ncdf
open Alg Erf Mills Sweep
open Cell (powers_eq)
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

/-- `tailClear` for some patches of a group. Two halves of a large group need less memory than the whole group. -/
noncomputable def tailPart (k : Nat) (l : List Patch) : Bool :=
  forceNat (tailLanes k).1 fun w => forceNat (tailLanes k).2 fun d => lanes w d 15 fun ok =>
  l.all fun p => p.clear ok 1 rootInv tailBase (tailScaleOf k)

theorem tail_join {k n : Nat} (h1 : tailPart k ((tailPatches k).take n) = true) (h2 : tailPart k ((tailPatches k).drop n) = true) :
    tailClear k = true := by
  simp only [tailPart, tailClear, forceNat_eq, Erf.lanes, powers_eq] at *
  rw [← List.take_append_drop n (tailPatches k), List.all_append, h1, h2, Bool.and_self]

theorem tail_first : tailPart 25 ((tailPatches 25).take 14) = true := by decide +kernel
theorem tail_last : tailPart 25 ((tailPatches 25).drop 14) = true := by decide +kernel
theorem tail_clear25 : tailClear 25 = true := tail_join tail_first tail_last

end AsIf.Ncdf
