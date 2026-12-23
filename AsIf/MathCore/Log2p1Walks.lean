import AsIf.MathCore.Log2p1Grid

/-! No input of `log2p1f` is close to a midpoint, except the inputs in the lists. -/

namespace AsIf.Log2p1
open Cross

set_option maxRecDepth 100000
set_option Elab.async false

theorem clear_upm3 : clearAt grain fineA shiftS upm3 = true := by decide +kernel
theorem clear_upm2 : clearAt grain fineA shiftS upm2 = true := by decide +kernel
theorem clear_upm1 : clearAt grain fineA shiftS upm1 = true := by decide +kernel
theorem clear_up0 : clearAt grain fineA shiftS up0 = true := by decide +kernel
theorem clear_up1 : clearAt grain fineA shiftS up1 = true := by decide +kernel
theorem clear_up2 : clearAt grain fineA shiftS up2 = true := by decide +kernel
theorem clear_up3 : clearAt grain fineA shiftS up3 = true := by decide +kernel
theorem clear_up4 : clearAt grain fineA shiftS up4 = true := by decide +kernel
theorem clear_up5 : clearAt grain fineA shiftS up5 = true := by decide +kernel
theorem clear_up6 : clearAt grain fineA shiftS up6 = true := by decide +kernel
theorem clear_downm3 : clearAt grain fineA shiftS downm3 = true := by decide +kernel
theorem clear_downm2 : clearAt grain fineA shiftS downm2 = true := by decide +kernel
theorem clear_downm1 : clearAt grain fineA shiftS downm1 = true := by decide +kernel
theorem clear_down0 : clearAt grain fineA shiftS down0 = true := by decide +kernel
theorem clear_down1 : clearAt grain fineA shiftS down1 = true := by decide +kernel
theorem clear_down2 : clearAt grain fineA shiftS down2 = true := by decide +kernel
theorem clear_down3 : clearAt grain fineA shiftS down3 = true := by decide +kernel
theorem clear_down4 : clearAt grain fineA shiftS down4 = true := by decide +kernel

theorem ups_clear : ∀ u ∈ ups, clearAt grain fineA shiftS u = true := by
  simp only [ups, List.forall_mem_cons]
  exact ⟨clear_upm3, clear_upm2, clear_upm1, clear_up0, clear_up1, clear_up2, clear_up3, clear_up4, clear_up5, clear_up6,
    fun _ h => nomatch h⟩

theorem downs_clear : ∀ u ∈ downs, clearAt grain fineA shiftS u = true := by
  simp only [downs, List.forall_mem_cons]
  exact ⟨clear_downm3, clear_downm2, clear_downm1, clear_down0, clear_down1, clear_down2, clear_down3, clear_down4,
    fun _ h => nomatch h⟩

/-- Walk `i` is for the results from `2^(i-3)` to `2^(i-2)`, at `h = i+4`. -/
theorem ups_fit : ((List.range 10).all fun i => match ups[i]? with
    | some u => u.fits (upPowers.getD · ⟨0, 0⟩) (i+4) && u.blocks == 256
    | none => false) = true := by decide +kernel

theorem downs_fit : ((List.range 8).all fun i => match downs[i]? with
    | some u => u.fits (downPowers.getD · ⟨0, 0⟩) (i+4) && u.blocks == 256
    | none => false) = true := by decide +kernel

theorem powers_ok : (Cross.squares upPowers && Cross.squares downPowers && upPowers.length == 38 &&
    downPowers.length == 38) = true := by decide +kernel

end AsIf.Log2p1
