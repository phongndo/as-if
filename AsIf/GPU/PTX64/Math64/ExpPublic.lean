import AsIf.GPU.PTX64.Math64.Exp
import AsIf.GPU.PTX64.Math64.PowerRound
import AsIf.Machine.Math64.ExpWays

/-!
**The PTX text of `as_if_exp_cr`, `as_if_exp2_cr` and `as_if_exp10_cr` computes the Lean
definitions**, for every argument for which the search of the definition ends. The search
`asif_m64_ln_side` is a hypothesis.
-/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Machine.Range AsIf.Math64
open AsIf.Machine.Math64.PowerRound AsIf.Machine.Math64.ExpWays

ptx_lift as_if_exp_cr
ptx_lift as_if_exp2_cr
ptx_lift as_if_exp10_cr

theorem exp {W : World} (h : HasMath64 W)
    (s : Fulfils W Lib.asif_m64_ln_side Specs.asif_m64_ln_side) :
    Fulfils W Lib.as_if_exp_cr Specs.as_if_exp_cr := by
  ptx_start as_if_exp_cr [exp_core h, power_round h s] [x]
  refine ⟨fun c => ?_, fun c => outside_arm (exp_out c)⟩
  exact exp_slow (.inl trivial) hp c cvt32

theorem exp2 {W : World} (h : HasMath64 W)
    (s : Fulfils W Lib.asif_m64_ln_side Specs.asif_m64_ln_side) :
    Fulfils W Lib.as_if_exp2_cr Specs.as_if_exp2_cr := by
  ptx_start as_if_exp2_cr [exp_core h, power_round h s] [x]
  refine ⟨fun c => ?_, fun c => outside_arm (exp2_out c)⟩
  exact exp2_slow (by base_ok) hp c cvt32

theorem exp10 {W : World} (h : HasMath64 W)
    (s : Fulfils W Lib.asif_m64_ln_side Specs.asif_m64_ln_side) :
    Fulfils W Lib.as_if_exp10_cr Specs.as_if_exp10_cr := by
  ptx_start as_if_exp10_cr [exp_core h, power_round h s] [x]
  refine ⟨fun c => ⟨fun d => exp10_at c d, fun d => ?_⟩, fun c => outside_arm (exp10_out c)⟩
  exact exp10_slow (by base_ok) hp c d cvt32

end AsIf.GPU.PTX64.Machine64
