import AsIf.MathCore.Log10p1Grid

/-! No input beyond 1/8 is close to a midpoint, except for the inputs in the lists: the negative results. -/

namespace AsIf.Log10p1
open Cross Log2p1
open Log1p (fineA shiftS)

set_option maxRecDepth 100000
set_option Elab.async false

theorem clear_downm5 : clearAt grain fineA shiftS downm5 = true := by decide +kernel
theorem clear_downm4 : clearAt grain fineA shiftS downm4 = true := by decide +kernel
theorem clear_downm3 : clearAt grain fineA shiftS downm3 = true := by decide +kernel
theorem clear_downm2 : clearAt grain fineA shiftS downm2 = true := by decide +kernel
theorem clear_downm1 : clearAt grain fineA shiftS downm1 = true := by decide +kernel
theorem clear_down0 : clearAt grain fineA shiftS down0 = true := by decide +kernel
theorem clear_down1 : clearAt grain fineA shiftS down1 = true := by decide +kernel
theorem clear_down2 : clearAt grain fineA shiftS down2 = true := by decide +kernel

theorem downs_clear : ∀ u ∈ downs, clearAt grain fineA shiftS u = true := by
  simp only [downs, List.forall_mem_cons]
  exact ⟨clear_downm5, clear_downm4, clear_downm3, clear_downm2, clear_downm1, clear_down0, clear_down1, clear_down2,
    fun _ h => nomatch h⟩

theorem downs_fit : ((List.range 8).all fun i => match downs[i]? with
    | some u => u.fits (Log10.downPowers.getD · ⟨0, 0⟩) (i+11) && (u.blocks == 256 || i == 7 && u.blocks == 207)
    | none => false) = true := by decide +kernel

end AsIf.Log10p1
