import AsIf.Math64.DefinedTrigSide
import AsIf.Math64.Defined.TanSide

/-!
C defines every operation of `kernels/math64/tan_side.h`, for all mantissas, shifts and signs.
-/

namespace AsIf.Math64.Defined

variable {n : Nat} {t : List W64}

theorem ratio_side_defined (flip : W) (ym : W64) (k : W) (ht : t.length = n) (h1 : 1 ≤ n)
    (hn : n < 2^57) : asif_m64_ratio_side_defined flip t ym k n = true := by
  unfold asif_m64_ratio_side_defined
  cases flip != 0#32 <;> defined

macro_rules
  | `(tactic| defined_call) => `(tactic| with_reducible refine ratio_side_defined _ _ _ ?_ ?_ ?_)

theorem tan_side_defined (m : W64) (up down : W) (ym : W64) (k : W) (h1 : 1 ≤ n) (hn : n < 2^56) :
    asif_m64_tan_side_defined m up down ym k n = true := by
  unfold asif_m64_tan_side_defined
  defined

theorem tanpi_side_defined (m : W64) (s : W) (ym : W64) (k : W) (h1 : 1 ≤ n) (hn : n < 2^57) :
    asif_m64_tanpi_side_defined m s ym k n = true := by
  unfold asif_m64_tanpi_side_defined
  defined

/-- **`asif_m64_tan_above` executes no undefined operation**, for all arguments. -/
theorem tan_above_defined (fuel : Nat) (m : W64) (up down : W) (ym : W64) (k : W) :
    asif_m64_tan_above_defined fuel m up down ym k = true :=
  doubling_defined fuel k fun _ h1 hn => tan_side_defined m up down ym k h1 hn

/-- **`asif_m64_tanpi_above` executes no undefined operation**, for all arguments. -/
theorem tanpi_above_defined (fuel : Nat) (m : W64) (s : W) (ym : W64) (k : W) :
    asif_m64_tanpi_above_defined fuel m s ym k = true :=
  doubling_defined fuel k fun _ h1 hn => tanpi_side_defined m s ym k h1 (by omega)

end AsIf.Math64.Defined
