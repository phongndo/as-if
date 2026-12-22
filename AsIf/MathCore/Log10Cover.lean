import AsIf.MathCore.Log10Walks
import AsIf.MathCore.Log10Hits1
import AsIf.MathCore.Log10Hits2
import AsIf.MathCore.Log10Hits3

/-! The arithmetic of `log10f` is right on all inputs that the walks list, except for the table of hard cases. -/

namespace AsIf.Log10

theorem ups_hits : ∀ u ∈ ups, u.hits.all hitOk = true := by
  simp only [ups, List.forall_mem_cons]
  exact ⟨hits_upm16, hits_upm15, hits_upm14, hits_upm13, hits_upm12, hits_upm11, hits_upm10, hits_upm9,
    hits_upm8, hits_upm7, hits_upm6, hits_upm5, hits_upm4, hits_upm3, hits_upm2, hits_upm1,
    hits_up0, hits_up1, hits_up2, hits_up3, hits_up4, hits_up5,
    fun _ h => nomatch h⟩

theorem downs_hits : ∀ u ∈ downs, u.hits.all hitOk = true := by
  simp only [downs, List.forall_mem_cons]
  exact ⟨hits_downm16, hits_downm15, hits_downm14, hits_downm13, hits_downm12, hits_downm11,
    hits_downm10, hits_downm9, hits_downm8, hits_downm7, hits_downm6, hits_downm5, hits_downm4,
    hits_downm3, hits_downm2, hits_downm1, hits_down0, hits_down1, hits_down2, hits_down3,
    hits_down4, hits_down5,
    fun _ h => nomatch h⟩

end AsIf.Log10
