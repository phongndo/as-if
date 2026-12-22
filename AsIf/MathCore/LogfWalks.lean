import AsIf.MathCore.LogfGrid

/-! No input of `logf` is close to a midpoint, except for the inputs in the lists. -/

namespace AsIf.Logf

set_option maxRecDepth 100000
set_option Elab.async false

theorem clear_upm7 : upm7.clear grain = true := by decide +kernel
theorem clear_downm7 : downm7.clear grain = true := by decide +kernel
theorem clear_upm6 : upm6.clear grain = true := by decide +kernel
theorem clear_downm6 : downm6.clear grain = true := by decide +kernel
theorem clear_upm5 : upm5.clear grain = true := by decide +kernel
theorem clear_downm5 : downm5.clear grain = true := by decide +kernel
theorem clear_upm4 : upm4.clear grain = true := by decide +kernel
theorem clear_downm4 : downm4.clear grain = true := by decide +kernel
theorem clear_upm3 : upm3.clear grain = true := by decide +kernel
theorem clear_downm3 : downm3.clear grain = true := by decide +kernel
theorem clear_upm2 : upm2.clear grain = true := by decide +kernel
theorem clear_downm2 : downm2.clear grain = true := by decide +kernel
theorem clear_upm1 : upm1.clear grain = true := by decide +kernel
theorem clear_downm1 : downm1.clear grain = true := by decide +kernel
theorem clear_up0 : up0.clear grain = true := by decide +kernel
theorem clear_down0 : down0.clear grain = true := by decide +kernel
theorem clear_up1 : up1.clear grain = true := by decide +kernel
theorem clear_down1 : down1.clear grain = true := by decide +kernel
theorem clear_up2 : up2.clear grain = true := by decide +kernel
theorem clear_down2 : down2.clear grain = true := by decide +kernel
theorem clear_up3 : up3.clear grain = true := by decide +kernel
theorem clear_down3 : down3.clear grain = true := by decide +kernel
theorem clear_up4 : up4.clear grain = true := by decide +kernel
theorem clear_down4 : down4.clear grain = true := by decide +kernel
theorem clear_up5 : up5.clear grain = true := by decide +kernel
theorem clear_down5 : down5.clear grain = true := by decide +kernel
theorem clear_up6 : up6.clear grain = true := by decide +kernel
theorem clear_down6 : down6.clear grain = true := by decide +kernel

theorem ups_clear : ∀ u ∈ ups, u.clear grain = true := by
  simp only [ups, List.forall_mem_cons]
  exact ⟨clear_upm7, clear_upm6, clear_upm5, clear_upm4, clear_upm3, clear_upm2, clear_upm1, clear_up0, clear_up1, clear_up2, clear_up3, clear_up4, clear_up5, clear_up6,
    fun _ h => nomatch h⟩

theorem downs_clear : ∀ u ∈ downs, u.clear grain = true := by
  simp only [downs, List.forall_mem_cons]
  exact ⟨clear_downm7, clear_downm6, clear_downm5, clear_downm4, clear_downm3, clear_downm2,
    clear_downm1, clear_down0, clear_down1, clear_down2, clear_down3, clear_down4, clear_down5,
    clear_down6,
    fun _ h => nomatch h⟩

/-- Walk `i` starts at the exponent `2^(i-7)`, and only the last one is not a whole binade. -/
theorem walks_fit : ((List.range 14).all fun i =>
    match ups[i]?, downs[i]? with
    | some u, some v => u.fits (upPowers.getD · ⟨0, 0⟩) i && v.fits (downPowers.getD · ⟨0, 0⟩) i &&
        ((i == 13 && u.blocks == 99 && v.blocks == 158) || (u.blocks == 256 && v.blocks == 256))
    | _, _ => false) = true := by decide +kernel

theorem powers_ok : (Cross.squares upPowers && Cross.squares downPowers && upPowers.length == 38 &&
    downPowers.length == 38) = true := by decide +kernel

end AsIf.Logf
