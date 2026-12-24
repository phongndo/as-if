import AsIf.GPU.PTX64.Math64.Cbrt
import AsIf.GPU.PTX64.Math64.Log
import AsIf.Machine.Math64.Log1p

/-! `asif_m64_log_dd` and the functions of `as_if_log1p_cr` in the PTX module. -/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64
open AsIf.Machine.Math64 AsIf.Machine.Math64.PowerRound

ptx_lift asif_m64_log_dd

theorem log_dd {W : World} (h : HasMath64 W) :
    Fulfils W Lib.asif_m64_log_dd Specs.asif_m64_log_dd := by
  ptx_start asif_m64_log_dd [ln h] [a, b]
  have form := log_dd_form a b
  dsimp only at form ⊢
  rw [form, dadd_comm (ddiv b a)]
  exact ⟨fraction_range a, rfl, rfl⟩

ptx_lift asif_m64_log1p_dd

theorem log1p_dd {W : World} (h : HasMath64 W) :
    Fulfils W Lib.asif_m64_log1p_dd Specs.asif_m64_log1p_dd := by
  ptx_start asif_m64_log1p_dd [normalize, ln h, log_dd h] [x]
  have large : AboveMinusOne x := hp
  refine ⟨fun s => ?_, fun s => ⟨fun l => ?_, fun l => ?_⟩⟩
  · extract_lets u t v
    have form := log1p_small s
    dsimp only at form
    have e : t = dfma x _ (dfma x u _) := (dfma_comm ..).trans (congrArg _ (dfma_comm ..))
    rw [form, show v = dadd (dmul x u) t from rfl, e]
    exact ⟨rfl, rfl⟩
  · rw [log1p_large s l]
    exact ⟨(large.large l).1, (large.large l).2, rfl, rfl⟩
  · rw [log1p_middle s l]
    exact ⟨large.sum, trivial, rfl, rfl⟩

end AsIf.GPU.PTX64.Machine64
