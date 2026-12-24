import AsIf.GPU.PTX64.Math64.Cbrt
import AsIf.GPU.PTX64.Math64.Log
import AsIf.Machine.Math64.LogWays

/-!
**The PTX text of `as_if_log_cr`, `as_if_log2_cr` and `as_if_log10_cr` computes the Lean
definitions**, for every argument for which the search of the definition ends. The search
`asif_m64_ln_side` is a hypothesis.
-/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64
open AsIf.Machine.Math64.PowerRound AsIf.Machine.Math64.LogWays

ptx_lift as_if_log_cr
ptx_lift as_if_log2_cr
ptx_lift as_if_log10_cr

theorem log {W : World} (h : HasMath64 W)
    (s : Fulfils W Lib.asif_m64_ln_side Specs.asif_m64_ln_side) :
    Fulfils W Lib.as_if_log_cr Specs.as_if_log_cr := by
  ptx_start as_if_log_cr [log_special, normalize, ln h, log_exact h s] [x]
  obtain ⟨out, rest⟩ := ways_of (log_eq · x)
  rw [inside_x86]
  refine ⟨fun g => ?_, fun g => ⟨trivial, out ((Bool.not_eq_false' _).mp g)⟩⟩
  have g := (Bool.not_eq_true' _).mp g
  obtain ⟨u, m⟩ := Machine.Math64.LogWays.inside g
  obtain ⟨one, t⟩ := rest g
  refine ⟨one, fun o => ⟨u, m, ?_⟩⟩
  exact tail_arm (t o) hp (ln_num m) m (by unfold Mantissa; decide)

theorem log2 {W : World} (h : HasMath64 W)
    (s : Fulfils W Lib.asif_m64_ln_side Specs.asif_m64_ln_side) :
    Fulfils W Lib.as_if_log2_cr Specs.as_if_log2_cr := by
  ptx_start as_if_log2_cr [log_special, normalize, ln h, log_exact h s] [x]
  obtain ⟨out, rest⟩ := ways_of (log2_eq · x)
  rw [inside_x86]
  refine ⟨fun g => ?_, fun g => ⟨trivial, out ((Bool.not_eq_false' _).mp g)⟩⟩
  have g := (Bool.not_eq_true' _).mp g
  obtain ⟨u, m⟩ := Machine.Math64.LogWays.inside g
  obtain ⟨one, t⟩ := rest g
  refine ⟨u, one, fun o => ⟨m, ?_⟩⟩
  exact tail_arm (t o) hp (log2_num m) m (by unfold Mantissa; decide)

theorem log10 {W : World} (h : HasMath64 W)
    (s : Fulfils W Lib.asif_m64_ln_side Specs.asif_m64_ln_side) :
    Fulfils W Lib.as_if_log10_cr Specs.as_if_log10_cr := by
  ptx_start as_if_log10_cr [log_special, normalize, ln h, log_exact h s] [x]
  obtain ⟨out, rest⟩ := ways_of (log10_eq · x)
  rw [inside_x86]
  refine ⟨fun g => ?_, fun g => ⟨trivial, out ((Bool.not_eq_false' _).mp g)⟩⟩
  have g := (Bool.not_eq_true' _).mp g
  obtain ⟨u, m⟩ := Machine.Math64.LogWays.inside g
  obtain ⟨one, t⟩ := rest g
  refine ⟨one, fun o => ⟨u, m, ?_⟩⟩
  exact tail_arm (t o) hp (log10_num m) m (by unfold Mantissa; decide)

end AsIf.GPU.PTX64.Machine64
