import AsIf.Machine.LibraryRules
import AsIf.Machine.Step
import AsIf.Machine.Math64.LimbCalls
import AsIf.Machine.Math64.Limb
import AsIf.AArch64.Calls64

/-!
The bytes of `asif_m64_limbs` in the AArch64 image allocate an array of `n` zero limbs, for every
`n`, or end in `abort`. This rests on the assumptions about `calloc` in `Library`.
-/

namespace AsIf.AArch64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

namespace Limbs

def call : Call := { Calls64.asif_m64_limbs with heap := true }

/-- `call` is about the code with this name. -/
theorem call_id : call.id = Image64.asif_m64_limbs.offset := rfl

def cfg : Cfg := { A64.cfg [] call with heap := true, imports := A64.lib.imports }

machine_literal prog := cfg.prog call.args 50

variable {E : Env} {Ab : State → Prop} {m f a : W64}

/-- **The machine code of `asif_m64_limbs` is right.** -/
theorem transforms
    (L : Library A64.abi [A64.text, A64.rodata, A64.lib.slots m f a] E Ab A64.lib m f a) :
    Transforms A64.abi [A64.text, A64.rodata, A64.lib.slots m f a] E Ab
      (E.base + BitVec.ofNat 64 call.id) call Machine.Limbs.pre Machine.Limbs.post := by
  refine Sym.transforms (C := cfg) (S := A64.lib.specs .none) prog.eq (by decide +kernel) (.head _)
    (.tail _ (.head _)) (fun _ _ h => nomatch h)
    (L.imported (C := cfg) A64.lib_named rfl (.tail _ (.tail _ (.head _)))) ?_
  intro X K args regs ret _ _ hs hl pre
  match args, hl with
  | [n], _ =>
    unfold prog
    refine Prog.calloc_at hs rfl n 8#64 rfl ?_ fun p ne room fresh => ?_
    all_goals
      repeat wp_step
      wp_branch
    · exact Prog.abort_at hs rfl
    · rename_i z
      wp_vals
      exact absurd (Limb.zero_not.1 z) (by decide)
    · exact Prog.abort_at hs rfl
    · unfold Prog.wpH
      refine ⟨[p], rfl, ⟨⟨rfl, BitVec.isLt _⟩, trivial⟩, p, ne, rfl, ?_⟩
      rw [show (8#64).toNat = 8 from rfl, Nat.mul_comm] at room fresh
      exact ⟨room, fresh, by rw [show (8#64).toNat = 8 from rfl, Nat.mul_comm]⟩

end Limbs

/-- `asif_m64_limbs` allocates an array of `n` zero limbs, or ends in `abort`. This assumes what
`Library` says about the C library. -/
theorem limbs {E : Env} {Ab : State → Prop} :
    A64.HFn E Ab (Machine.Limbs.callee Calls64.asif_m64_limbs) := fun _ _ _ L => Limbs.transforms L

end AsIf.AArch64.Machine64
