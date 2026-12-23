import AsIf.MathCore.Log1pGrid

/-! No input beyond 1/8 is close to a midpoint, except for the inputs in the lists: the negative results. -/

namespace AsIf.Log1p
open Cross Log2p1

set_option maxRecDepth 100000
set_option Elab.async false

theorem clear_downm3 : clearAt reachOf fineA shiftS downm3 = true := by decide +kernel
theorem clear_downm2 : clearAt reachOf fineA shiftS downm2 = true := by decide +kernel
theorem clear_downm1 : clearAt reachOf fineA shiftS downm1 = true := by decide +kernel
theorem clear_down0 : clearAt reachOf fineA shiftS down0 = true := by decide +kernel
theorem clear_down1 : clearAt reachOf fineA shiftS down1 = true := by decide +kernel
theorem clear_down2 : clearAt reachOf fineA shiftS down2 = true := by decide +kernel
theorem clear_down3 : clearAt reachOf fineA shiftS down3 = true := by decide +kernel
theorem clear_down4 : clearAt reachOf fineA shiftS down4 = true := by decide +kernel

theorem downs_clear : ∀ u ∈ downs, clearAt reachOf fineA shiftS u = true := by
  simp only [downs, List.forall_mem_cons]
  exact ⟨clear_downm3, clear_downm2, clear_downm1, clear_down0, clear_down1, clear_down2, clear_down3, clear_down4,
    fun _ h => nomatch h⟩

theorem downs_fit : ((List.range 8).all fun i => match downs[i]? with
    | some u => u.fits (Logf.downPowers.getD · ⟨0, 0⟩) (i+4) && (u.blocks == 256 || i == 7 && u.blocks == 11)
    | none => false) = true := by decide +kernel

end AsIf.Log1p
