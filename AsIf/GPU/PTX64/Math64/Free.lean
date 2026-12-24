import AsIf.GPU.PTX64.HSpecs
import AsIf.GPU.PTX64.Math64.Memory

/-!
**The PTX text of `asif_m64_free` keeps the contract `Free`**: it gives an array back through
`asif_ptx_free`.
-/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

ptx_hlift asif_m64_free

/-- **The PTX text of `asif_m64_free` is right**, if `free` of the system keeps its contract. -/
theorem free {W : World} (h : HasMath64 W) (y : System W) :
    HFulfils W Lib.asif_m64_free HSpecs.asif_m64_free := by
  ptx_hstart asif_m64_free [ptxFree y]
  intro X K args regs ret al rm e hl hp
  match args, hl with
  | [p], _ =>
    obtain ⟨⟨ne, m, live, rd⟩, -⟩ := hp
    unfold Progs.asif_m64_free.prog
    refine Prog.heap0 e rfl [p] rfl (.inr ⟨m, live, rd⟩) fun K' post => ?_
    obtain ⟨-, post⟩ := post
    unfold Prog.wpH
    refine MeetsH.back rfl ⟨[], rfl, trivial, rfl, fun k e => ?_⟩
    change K.live p.toNat = some k at e
    change K' = cond (p == 0#64) K (K.free p.toNat ((K.live p.toNat).getD 0)) at post
    rw [post, beq_eq_false_iff_ne.2 ne, e]
    rfl

end AsIf.GPU.PTX64.Machine64
