import AsIf.Machine.Divisions
import AsIf.Machine.Math64.Trig
import AsIf.Math64.Source.Tan
import AsIf.Math64.Source.Tanpi

/-!
The contracts of the tangent, for any registers, and what their proofs on both machines share.
-/

namespace AsIf.Machine.Math64

open AsIf.Machine.Sym AsIf.Math64

/-- `asif_m64_tan_guess(x, y, j)` for a finite quotient: the cosine is not zero. -/
def tan_guess (c : Call) : Callee where
  call := c
  pre
    | [x, y, j] => Float64.finite (Places.tanQuotient x y (lo j)).hi ∧
        Float64.finite (Places.tanQuotient x y (lo j)).lo
    | _ => False
  f
    | 0, [x, y, j] => (asif_m64_tan_guess x y (lo j)).c
    | 1, [x, y, j] => up (asif_m64_tan_guess x y (lo j)).sure
    | _, _ => 0#64

/-- `asif_m64_tan_near(u, c)`. -/
noncomputable def tan_near (c : Call) : Callee where
  call := c
  pre
    | [u, g] => Ends fun n => asif_m64_tan_near n u g
    | _ => False
  f
    | 0, [u, g] => limit fun n => asif_m64_tan_near n u g
    | _, _ => 0#64

/-- `asif_m64_tanpi_near(g, c)`. -/
noncomputable def tanpi_near (c : Call) : Callee where
  call := c
  pre
    | [g, z] => Ends fun n => asif_m64_tanpi_near n g z
    | _ => False
  f
    | 0, [g, z] => limit fun n => asif_m64_tanpi_near n g z
    | _, _ => 0#64

/-- `asif_m64_tanpi_guess(g)` for `2^-60 <= g < 1/2`: the tangent of a quarter turn has no value,
and below `2^-60` the only caller takes `asif_m64_sinpi_tiny`. -/
def tanpi_guess (c : Call) : Callee where
  call := c
  pre
    | [g] => 0x3c30000000000000 ≤ g.toNat ∧ g.toNat < 0x3fe0000000000000
    | _ => False
  f
    | 0, [g] => (asif_m64_tanpi_guess g).c
    | 1, [g] => up (asif_m64_tanpi_guess g).sure
    | _, _ => 0#64

/-! More steps do not change a result. -/

theorem tan_near_mono (u c : W64) : Mono fun n => asif_m64_tan_near n u c := by
  unfold asif_m64_tan_near
  mono_after (tan_above_mono _ _ _ _ _)

theorem tanpi_near_mono (g c : W64) : Mono fun n => asif_m64_tanpi_near n g c := by
  unfold asif_m64_tanpi_near
  mono_after (tanpi_above_mono _ _ _ _)

theorem tan_mono (x : W64) : Mono (as_if_tan_cr · x) := by
  refine Trig.early_mono _ _ (Trig.early_mono _ _ (Trig.early_mono _ _ ?_))
  mono_after (tan_near_mono _ _)

theorem tanpi_mono (x : W64) : Mono (as_if_tanpi_cr · x) := by
  refine Trig.early_mono _ _ (Trig.early_mono _ _ (Trig.early_mono _ _ (Trig.early_mono _ _ ?_)))
  mono_after (tanpi_near_mono _ _)

end AsIf.Machine.Math64
