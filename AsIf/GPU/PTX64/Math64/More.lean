import AsIf.GPU.PTX64.HSpecs
import AsIf.GPU.PTX64.Math64.Memory

/-!
**The PTX text of `asif_m64_more` keeps the contract `More`**: it doubles a size below `2^54`, or
ends the thread through `asif_ptx_abort`.
-/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

ptx_hlift asif_m64_more

/-- **The PTX text of `asif_m64_more` is right.** -/
theorem more {W : World} (h : HasMath64 W) :
    HFulfils W Lib.asif_m64_more HSpecs.asif_m64_more := by
  ptx_hstart asif_m64_more [ptxAbort]
  intro X K args regs ret al rm e hl hp
  match args, hl with
  | [n], _ =>
    unfold Progs.asif_m64_more.prog
    repeat wp_step
    wp_branch
    all_goals rename_i z
    · have lt : n.toNat < 2^54 := by
        wp_vals
        exact Limb.lt_iff.1 z
      clear z
      repeat wp_step
      unfold Prog.wpH
      refine MeetsH.back rfl ⟨[n + n], rfl, ⟨⟨?_, BitVec.isLt _⟩, trivial⟩, rfl, lt, rfl⟩
      wp_vals
      exact Limb.shl_one n
    · exact Prog.heap0 e rfl [] rfl trivial fun _ po => po.elim

end AsIf.GPU.PTX64.Machine64
