import AsIf.MathCore.Log1pGrid

/-! No input beyond 1/8 is close to a midpoint, except for the inputs in the lists: the positive results. -/

namespace AsIf.Log1p
open Cross Log2p1

set_option maxRecDepth 100000
set_option Elab.async false

theorem clear_upm4 : clearAt reachOf fineA shiftS upm4 = true := by decide +kernel
theorem clear_upm3 : clearAt reachOf fineA shiftS upm3 = true := by decide +kernel
theorem clear_upm2 : clearAt reachOf fineA shiftS upm2 = true := by decide +kernel
theorem clear_upm1 : clearAt reachOf fineA shiftS upm1 = true := by decide +kernel
theorem clear_up0 : clearAt reachOf fineA shiftS up0 = true := by decide +kernel
theorem clear_up1 : clearAt reachOf fineA shiftS up1 = true := by decide +kernel
theorem clear_up2 : clearAt reachOf fineA shiftS up2 = true := by decide +kernel
theorem clear_up3 : clearAt reachOf fineA shiftS up3 = true := by decide +kernel
theorem clear_up4 : clearAt reachOf fineA shiftS up4 = true := by decide +kernel
theorem clear_up5 : clearAt reachOf fineA shiftS up5 = true := by decide +kernel
theorem clear_up6 : clearAt reachOf fineA shiftS up6 = true := by decide +kernel

theorem ups_clear : ∀ u ∈ ups, clearAt reachOf fineA shiftS u = true := by
  simp only [ups, List.forall_mem_cons]
  exact ⟨clear_upm4, clear_upm3, clear_upm2, clear_upm1, clear_up0, clear_up1, clear_up2, clear_up3, clear_up4, clear_up5, clear_up6,
    fun _ h => nomatch h⟩

theorem ups_fit : ((List.range 11).all fun i => match ups[i]? with
    | some u => u.fits (Logf.upPowers.getD · ⟨0, 0⟩) (i+3) && (u.blocks == 256 || i == 10 && u.blocks == 99)
    | none => false) = true := by decide +kernel

end AsIf.Log1p
