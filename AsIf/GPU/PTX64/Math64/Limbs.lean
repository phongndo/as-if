import AsIf.GPU.PTX64.HSpecs
import AsIf.GPU.PTX64.Math64.Memory

/-!
**The PTX text of `asif_m64_limbs` keeps the contract `Limbs`**: it allocates an array of `n` zero
limbs at an address that is a multiple of 8, or ends the thread through `asif_ptx_abort`.
-/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

ptx_hlift asif_m64_limbs

/-- **The PTX text of `asif_m64_limbs` is right**, if `malloc` keeps its contract. -/
theorem limbs {W : World} (h : HasMath64 W) (y : System W) :
    HFulfils W Lib.asif_m64_limbs HSpecs.asif_m64_limbs := by
  ptx_hstart asif_m64_limbs [ptxCalloc y, ptxAbort]
  intro X K args regs ret al rm e hl hp
  match args, hl with
  | [n], _ =>
    unfold Progs.asif_m64_limbs.prog
    refine Prog.heap1 e rfl [n, 8#64] rfl trivial fun v K' post => ?_
    obtain ⟨post, p8, -⟩ := post
    rcases post with ⟨hv, rfl⟩ | ⟨p, ne, hv, room, fresh, rfl⟩
    all_goals
      cases hv
      repeat wp_step
      wp_branch
      all_goals rename_i z
    · wp_vals
      exact absurd z (by decide)
    · exact Prog.heap0 e rfl [] rfl trivial fun _ po => po.elim
    · unfold Prog.wpH
      refine MeetsH.back rfl ⟨[v], rfl, ⟨⟨rfl, BitVec.isLt _⟩, trivial⟩,
        ⟨v, ne, rfl, ?_⟩, p8, trivial⟩
      change v.toNat + n.toNat * 8 ≤ 2^64 at room
      change K.Fresh v.toNat (n.toNat * 8) at fresh
      rw [Nat.mul_comm] at room fresh
      exact ⟨room, fresh, congrArg (K.alloc v.toNat) (Nat.mul_comm ..)⟩
    · exact Prog.heap0 e rfl [] rfl trivial fun _ po => po.elim

end AsIf.GPU.PTX64.Machine64
