import AsIf.GPU.PTX64.Specs
import AsIf.GPU.PTX64.Math64.Cbrt
import AsIf.GPU.PTX64.Math64.Log1p
import AsIf.GPU.PTX64.Math64.PowerRound
import AsIf.Machine.Math64.Arc

/-!
The functions behind the inverse hyperbolic functions in the PTX module. The search
`asif_m64_hyper_above` is a hypothesis of `arc_near`.
-/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64
open AsIf.Machine.Math64 AsIf.Machine.Math64.PowerRound

ptx_lift asif_m64_acosh_core

theorem acosh_core {W : World} (h : HasMath64 W) :
    Fulfils W Lib.asif_m64_acosh_core Specs.asif_m64_acosh_core := by
  ptx_start asif_m64_acosh_core [log_dd h] [x]
  have := range_of_bits (Nat.succ_le_of_lt hp.1) (Nat.le_of_lt hp.2) (by decide)
  extract_lets
  refine ⟨by num64_range, ?_⟩
  simp +zetaDelta only [asif_m64_acosh_core, asif_m64_dd_mul_d, asif_m64_dd_add, asif_m64_dd_sqrt,
    asif_m64_two_sum, asif_m64_two_prod, one_sub]
  simp only [machine_float, and_self]

ptx_lift asif_m64_asinh_core

theorem asinh_core {W : World} (h : HasMath64 W) :
    Fulfils W Lib.asif_m64_asinh_core Specs.asif_m64_asinh_core := by
  ptx_start asif_m64_asinh_core [log_dd h] [x]
  have := range_of_bits hp.1 (Nat.le_of_lt hp.2) (by decide)
  extract_lets
  refine ⟨by num64_range, ?_⟩
  simp +zetaDelta only [asif_m64_asinh_core, asif_m64_dd_add, asif_m64_dd_sqrt,
    asif_m64_two_sum, asif_m64_two_prod, one_sub]
  simp only [machine_float, and_self]

ptx_lift asif_m64_atanh_core

theorem atanh_core {W : World} (h : HasMath64 W) :
    Fulfils W Lib.asif_m64_atanh_core Specs.asif_m64_atanh_core := by
  ptx_start asif_m64_atanh_core [log_dd h] [x]
  have := range_of_bits (Nat.zero_le _) (Nat.le_sub_one_of_lt hp) (by decide)
  extract_lets
  refine ⟨by num64_range, ?_⟩
  simp +zetaDelta only [asif_m64_atanh_core, asif_m64_dd_div, asif_m64_fast_two_sum]
  simp only [machine_float, and_self]

ptx_lift asif_m64_arc_near

theorem arc_near {W : World} (h : HasMath64 W)
    (s : Fulfils W Lib.asif_m64_hyper_above Specs.asif_m64_hyper_above) :
    Fulfils W Lib.asif_m64_arc_near Specs.asif_m64_arc_near := by
  ptx_start asif_m64_arc_near [normalize] [i, u, c]
  have mid := midM_ors c
  dsimp only at mid ⊢
  have n : BitVec.ult (clz64 (midM c)) 64#64 = true := by
    rw [clz64_up (midM_ne c), BitVec.ult, decide_eq_true_iff, AsIf.Machine.toNat_up]
    exact clzll_lt _
  rw [mid, mid_args_11, n, Bool.cond_true]
  exact ⟨hp.1, arc_near_way (mid_args c).1 rfl hp.2⟩

end AsIf.GPU.PTX64.Machine64
