import AsIf.GPU.PTX64.Math64.Hyper
import AsIf.Machine.Math64.HyperPublic

/-!
**The PTX text of `as_if_expm1_cr`, `as_if_cosh_cr`, `as_if_sinh_cr` and `as_if_tanh_cr` computes
the Lean definitions**, for every argument for which the search of the definition ends. The search
`asif_m64_hyper_above` is a hypothesis, and for `cosh`, `sinh` and `tanh` also `Places`, which
`real/AsIfReal/Machine/Places.lean` proves.
-/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Machine.Range AsIf.Math64
open AsIf.Machine.Math64.PowerRound AsIf.Machine.Math64.ExpWays AsIf.Machine.Math64.HyperWays

ptx_lift as_if_expm1_cr

theorem expm1 {W : World} (h : HasMath64 W)
    (above : Fulfils W Lib.asif_m64_hyper_above Specs.asif_m64_hyper_above) :
    Fulfils W Lib.as_if_expm1_cr Specs.as_if_expm1_cr := by
  ptx_start as_if_expm1_cr [expm1_guess h, hyper_near h above] [x]
  rw [lo_bit64]
  exact ⟨fun a => expm1_small a, fun a =>
    ⟨fun b => expm1_way hp a b, fun b => outside_arm (expm1_out a b)⟩⟩

ptx_lift as_if_cosh_cr

theorem cosh {W : World} (h : HasMath64 W) (pl : Places)
    (above : Fulfils W Lib.asif_m64_hyper_above Specs.asif_m64_hyper_above) :
    Fulfils W Lib.as_if_cosh_cr Specs.as_if_cosh_cr := by
  ptx_start as_if_cosh_cr [cosh_dd h, dd_near h, exp_far h, hyper_near h above] [x]
  rintro v (rfl | ⟨n, n'⟩)
  · refine ⟨fun a => cosh_small a, fun a => ⟨fun b => ⟨fun c => ?_, fun c => ?_⟩, fun b => ?_⟩⟩
    · obtain ⟨r, ⟨f0, f1⟩, g⟩ := cosh_near pl hp a b c
      exact ⟨r, ⟨f0, f1, by decide, by decide⟩, g⟩
    · obtain ⟨r, g⟩ := cosh_far hp a b c
      exact ⟨⟨r, by decide⟩, g⟩
    · exact cosh_large a b
  · have g := cosh_large (x := x) (nan_ult n' (by decide)) (nan_ult n' (by decide))
    unfold large at g
    rw [show BitVec.ult (mag x) 0x7ff0000000000001#64 = false from nan_ult n' (by decide)] at g
    rw [nan_ult n (by decide), nan_ult n (by decide), nan_ult n (by decide)]
    exact ⟨nofun, fun _ => ⟨nofun, fun _ => g⟩⟩

ptx_lift as_if_sinh_cr

theorem sinh {W : World} (h : HasMath64 W) (pl : Places)
    (above : Fulfils W Lib.asif_m64_hyper_above Specs.asif_m64_hyper_above) :
    Fulfils W Lib.as_if_sinh_cr Specs.as_if_sinh_cr := by
  ptx_start as_if_sinh_cr [sinh_dd h, dd_near h, exp_far h, hyper_near h above] [x]
  rintro v (rfl | ⟨n, n'⟩)
  · refine ⟨fun a => sinh_small a, fun a => ⟨fun b => ⟨fun c => ?_, fun c => ?_⟩, fun b => ?_⟩⟩
    · obtain ⟨r, ⟨f0, f1⟩, g⟩ := sinh_near pl hp rfl a b c
      exact ⟨r, ⟨f0, f1, by decide, by decide⟩, g⟩
    · obtain ⟨r, g⟩ := sinh_far hp rfl a b c
      exact ⟨⟨r, by decide⟩, g⟩
    · exact large_way (sinh_large a b) (sign_add x (by decide))
  · have g := large_way (sinh_large (x := x) (nan_ult n' (by decide)) (nan_ult n' (by decide))) rfl
    rw [nan_ult n (by decide), nan_ult n (by decide), nan_ult n (by decide)]
    exact ⟨nofun, fun _ => ⟨nofun, fun _ => ⟨nofun, fun _ => g.2 (nan_ult n' (by decide))⟩⟩⟩

/-- A NaN is not less than a number. -/
theorem nan_less {b c : W64} (h : isNaN64 b = true) : dlt b c = false :=
  Bool.eq_false_iff.mpr fun e => by rw [(dlt_key.mp e).1] at h; cases h

ptx_lift as_if_tanh_cr

theorem tanh {W : World} (h : HasMath64 W) (pl : Places)
    (above : Fulfils W Lib.asif_m64_hyper_above Specs.asif_m64_hyper_above) :
    Fulfils W Lib.as_if_tanh_cr Specs.as_if_tanh_cr := by
  ptx_start as_if_tanh_cr [tanh_dd h, dd_near h, hyper_near h above] [x]
  rintro v (rfl | ⟨n, n'⟩)
  · refine ⟨fun a => tanh_small a, fun a => ⟨fun b => ?_, fun b => ?_⟩⟩
    · obtain ⟨r, ⟨f0, f1⟩, g⟩ := tanh_near pl hp rfl a b
      exact ⟨r, ⟨f0, f1, by decide, by decide⟩, g⟩
    · exact large_way (tanh_large a b) (sign_add x (by decide))
  · have g := large_way (tanh_large (x := x) (nan_ult n' (by decide)) (nan_less n')) rfl
    rw [nan_ult n (by decide), nan_less n, nan_ult n (by decide)]
    exact ⟨nofun, fun _ => ⟨nofun, fun _ => ⟨nofun, fun _ => g.2 (nan_ult n' (by decide))⟩⟩⟩

end AsIf.GPU.PTX64.Machine64
