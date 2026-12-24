import AsIf.GPU.PTX64.Specs
import AsIf.GPU.PTX64.Start
import AsIf.Machine.Math64.Pow

/-! The functions behind `pow` and `powf` in the PTX module. -/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

ptx_lift asif_m64_parity32

theorem parity32 {W : World} : Fulfils W Lib.asif_m64_parity32 Specs.asif_m64_parity32 := by
  ptx_start asif_m64_parity32 [] [u]
  refine ⟨fun h => ⟨?_, word_lt _⟩,
    fun h => ⟨fun g => ⟨?_, word_lt _⟩, fun g => ⟨?_, word_lt _⟩⟩⟩ <;>
    rw [Math64.ult_lit (by decide)] at h
  · exact (Math64.parity32_small (of_decide_eq_true h)).symm
  · rw [Math64.ult_lit (by decide)] at g
    obtain ⟨b, e⟩ := Math64.parity32_middle (u := lo u) (by have := of_decide_eq_false h; omega)
      (of_decide_eq_true g)
    rw [e, Math64.parity32_word]
    generalize 150#32 - lo u >>> 23 = s at b
    have n : BitVec.ult s 32#32 = true := by
      rw [Math64.ult_lit (by decide)]
      exact decide_eq_true (by omega)
    rw [n, Bool.cond_true, Bool.cond_true, Nat.mod_eq_of_lt (by omega : s.toNat < 64),
      Math64.mask_ones32 (by omega), up_and, up_beq_lit _ _ (by decide), lo_shr_up]
  · rw [Math64.ult_lit (by decide)] at g
    exact (Math64.parity32_large (by have := of_decide_eq_false g; omega)).symm

ptx_lift asif_m64_parity64

theorem parity64 {W : World} : Fulfils W Lib.asif_m64_parity64 Specs.asif_m64_parity64 := by
  ptx_start asif_m64_parity64 [] [u]
  refine ⟨fun h => ⟨?_, word_lt _⟩,
    fun h => ⟨fun g => ⟨?_, word_lt _⟩, fun g => ⟨?_, word_lt _⟩⟩⟩ <;>
    rw [Math64.ult_lit (by decide)] at h
  · exact (Math64.parity64_small (of_decide_eq_true h)).symm
  · rw [Math64.ult_lit (by decide)] at g
    obtain ⟨b, e⟩ := Math64.parity64_middle (u := u) (by have := of_decide_eq_false h; omega)
      (of_decide_eq_true g)
    rw [e, Math64.parity64_word]
    generalize 0x433#32 - lo (u >>> 52) = s at b
    have n : BitVec.ult s 64#32 = true := by
      rw [Math64.ult_lit (by decide)]
      exact decide_eq_true (by omega)
    rw [n, Bool.cond_true, Bool.cond_true, Nat.mod_eq_of_lt (by omega : s.toNat < 64),
      Math64.mask_ones64 (by omega)]
  · rw [Math64.ult_lit (by decide)] at g
    exact (Math64.parity64_large (by have := of_decide_eq_false g; omega)).symm

end AsIf.GPU.PTX64.Machine64
