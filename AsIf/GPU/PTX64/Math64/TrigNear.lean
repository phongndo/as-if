import AsIf.GPU.PTX64.Specs
import AsIf.Machine.Math64.TrigNear

/-! The four functions that decide between two neighbours, in the PTX module, over their
searches. -/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

/-- `shl` by the number of zeros in front of a number that is not 0. -/
theorem Trig.shl_clz (c : W64) :
    (bif BitVec.ult (clz64 (Math64.Atan.atanMid c)) 64#64 then
      Math64.Atan.atanMid c <<< ((clz64 (Math64.Atan.atanMid c)).toNat % 64) else 0#64) =
      Math64.Atan.atanMid c <<< ((clz64 (Math64.Atan.atanMid c)).toNat % 64) := by
  have l : BitVec.ult (clz64 (Math64.Atan.atanMid c)) 64#64 = true := by
    rw [clz64_up (Math64.Atan.atanMid_ne c), BitVec.ult_iff_lt, BitVec.lt_def, toNat_up]
    exact clzll_lt _
  rw [l, Bool.cond_true]

/-- The test of the exponent on the whole word. -/
theorem Trig.below_one (u : W64) :
    BitVec.ult u 0x3ff0000000000000#64 = BitVec.ult (u >>> 52) 1023#64 := by
  unfold BitVec.ult
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    show (0x3ff0000000000000#64).toNat = 1023 * 2^52 from rfl,
    show (1023#64).toNat = 1023 from rfl]
  exact decide_eq_decide.mpr (by omega)

ptx_lift asif_m64_trig_near

theorem trig_near {W : World} (h : HasMath64 W)
    (above : Fulfils W Lib.asif_m64_trig_above Specs.asif_m64_trig_above) :
    Fulfils W Lib.asif_m64_trig_near Specs.asif_m64_trig_near := by
  ptx_start asif_m64_trig_near [above] [s, u, c]
  obtain ⟨e, l⟩ := Math64.Trig.trig_near_limit hp
  rw [l]
  simp only [Math64.Trig.mid_sig, Math64.Trig.mid_exp] at e ⊢
  simp only [Math64.Atan.atanMid_ptx, Trig.shl_clz, BitVec.add_comm (cond _ _ _),
    Math64.Atan.mid_10_x86, Math64.Trig.significand, Trig.below_one, Math64.Trig.expUp_eq,
    Math64.Trig.expDown_eq]
  exact ⟨e, trivial⟩

ptx_lift asif_m64_sinpi_near

theorem sinpi_near {W : World} (h : HasMath64 W)
    (above : Fulfils W Lib.asif_m64_sinpi_above Specs.asif_m64_sinpi_above) :
    Fulfils W Lib.asif_m64_sinpi_near Specs.asif_m64_sinpi_near := by
  ptx_start asif_m64_sinpi_near [above] [s, g, c]
  obtain ⟨e, l⟩ := Math64.Trig.sinpi_near_limit hp
  rw [l]
  simp only [Math64.Trig.mid_sig, Math64.Trig.mid_exp] at e ⊢
  simp only [Math64.Atan.atanMid_ptx, Trig.shl_clz, BitVec.add_comm (cond _ _ _),
    Math64.Atan.mid_10_x86, Math64.Trig.anyM_eq, Math64.Trig.anyE_eq]
  exact ⟨e, trivial⟩

ptx_lift asif_m64_tan_near

theorem tan_near {W : World} (h : HasMath64 W)
    (above : Fulfils W Lib.asif_m64_tan_above Specs.asif_m64_tan_above) :
    Fulfils W Lib.asif_m64_tan_near Specs.asif_m64_tan_near := by
  ptx_start asif_m64_tan_near [above] [u, c]
  obtain ⟨e, l⟩ := Math64.Trig.tan_near_limit hp
  rw [l]
  simp only [Math64.Trig.mid_sig, Math64.Trig.mid_exp] at e ⊢
  simp only [Math64.Atan.atanMid_ptx, Trig.shl_clz, Math64.Trig.mid_0,
    Math64.Trig.significand, Trig.below_one, Math64.Trig.expUp_eq, Math64.Trig.expDown_eq]
  exact ⟨e, trivial⟩

ptx_lift asif_m64_tanpi_near

theorem tanpi_near {W : World} (h : HasMath64 W)
    (above : Fulfils W Lib.asif_m64_tanpi_above Specs.asif_m64_tanpi_above) :
    Fulfils W Lib.asif_m64_tanpi_near Specs.asif_m64_tanpi_near := by
  ptx_start asif_m64_tanpi_near [above] [g, c]
  obtain ⟨e, l⟩ := Math64.Trig.tanpi_near_limit hp
  rw [l]
  simp only [Math64.Trig.mid_sig, Math64.Trig.mid_exp] at e ⊢
  simp only [Math64.Atan.atanMid_ptx, Trig.shl_clz, Math64.Trig.mid_0,
    Math64.Trig.anyM_eq, Math64.Trig.anyE_mask]
  exact ⟨e, trivial⟩

end AsIf.GPU.PTX64.Machine64
