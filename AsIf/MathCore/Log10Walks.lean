import AsIf.MathCore.Log10Grid

/-! No input of `log10f` is close to a midpoint, except for the inputs in the lists. -/

namespace AsIf.Log10

set_option maxRecDepth 100000
set_option Elab.async false

theorem clear_upm16 : upm16.clear grain = true := by decide +kernel
theorem clear_downm16 : downm16.clear grain = true := by decide +kernel
theorem clear_upm15 : upm15.clear grain = true := by decide +kernel
theorem clear_downm15 : downm15.clear grain = true := by decide +kernel
theorem clear_upm14 : upm14.clear grain = true := by decide +kernel
theorem clear_downm14 : downm14.clear grain = true := by decide +kernel
theorem clear_upm13 : upm13.clear grain = true := by decide +kernel
theorem clear_downm13 : downm13.clear grain = true := by decide +kernel
theorem clear_upm12 : upm12.clear grain = true := by decide +kernel
theorem clear_downm12 : downm12.clear grain = true := by decide +kernel
theorem clear_upm11 : upm11.clear grain = true := by decide +kernel
theorem clear_downm11 : downm11.clear grain = true := by decide +kernel
theorem clear_upm10 : upm10.clear grain = true := by decide +kernel
theorem clear_downm10 : downm10.clear grain = true := by decide +kernel
theorem clear_upm9 : upm9.clear grain = true := by decide +kernel
theorem clear_downm9 : downm9.clear grain = true := by decide +kernel
theorem clear_upm8 : upm8.clear grain = true := by decide +kernel
theorem clear_downm8 : downm8.clear grain = true := by decide +kernel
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

theorem ups_clear : ∀ u ∈ ups, u.clear grain = true := by
  simp only [ups, List.forall_mem_cons]
  exact ⟨clear_upm16, clear_upm15, clear_upm14, clear_upm13, clear_upm12, clear_upm11, clear_upm10,
    clear_upm9, clear_upm8, clear_upm7, clear_upm6, clear_upm5, clear_upm4, clear_upm3,
    clear_upm2, clear_upm1, clear_up0, clear_up1, clear_up2, clear_up3, clear_up4, clear_up5,
    fun _ h => nomatch h⟩

theorem downs_clear : ∀ u ∈ downs, u.clear grain = true := by
  simp only [downs, List.forall_mem_cons]
  exact ⟨clear_downm16, clear_downm15, clear_downm14, clear_downm13, clear_downm12, clear_downm11,
    clear_downm10, clear_downm9, clear_downm8, clear_downm7, clear_downm6, clear_downm5,
    clear_downm4, clear_downm3, clear_downm2, clear_downm1, clear_down0, clear_down1, clear_down2,
    clear_down3, clear_down4, clear_down5,
    fun _ h => nomatch h⟩

/-- Walk `i` starts at the exponent `2^(i-16)`, and only the last one is not a whole binade. -/
theorem walks_fit : ((List.range 22).all fun i =>
    match ups[i]?, downs[i]? with
    | some u, some v => u.fits (upPowers.getD · ⟨0, 0⟩) i && v.fits (downPowers.getD · ⟨0, 0⟩) i &&
        ((i == 21 && u.blocks == 53 && v.blocks == 103) || (u.blocks == 256 && v.blocks == 256))
    | _, _ => false) = true := by decide +kernel

theorem powers_ok : (Cross.squares upPowers && Cross.squares downPowers && upPowers.length == 47 &&
    downPowers.length == 47) = true := by decide +kernel

end AsIf.Log10
