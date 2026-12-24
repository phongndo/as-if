import AsIf.Machine.LibraryRules
import AsIf.Machine.Step
import AsIf.Machine.Math64.LimbCalls
import AsIf.Machine.Math64.Limb
import AsIf.X86.Calls64

/-!
The bytes of `asif_m64_more` in the x86-64 image double a size below 2^54, or end in `abort`.
-/

namespace AsIf.X86.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

namespace More

def call : Call := { Calls64.asif_m64_more with heap := true }

/-- `call` is about the code with this name. -/
theorem call_id : call.id = Image64.asif_m64_more.offset := rfl

def cfg : Cfg := { X64.cfg [] call with heap := true, imports := X64.lib.imports }

machine_literal prog := cfg.prog call.args 50

variable {E : Env} {Ab : State → Prop} {m f a : W64}

/-- **The machine code of `asif_m64_more` is right.** -/
theorem transforms
    (L : Library X64.abi [X64.text, X64.rodata, X64.lib.slots m f a] E Ab X64.lib m f a) :
    Transforms X64.abi [X64.text, X64.rodata, X64.lib.slots m f a] E Ab
      (E.base + BitVec.ofNat 64 call.id) call Machine.More.pre Machine.More.post := by
  refine Sym.transforms (C := cfg) (S := X64.lib.specs .none) prog.eq (by decide +kernel) (.head _)
    (.tail _ (.head _)) (fun _ _ h => nomatch h)
    (L.imported (C := cfg) X64.lib_named rfl (.tail _ (.tail _ (.head _)))) ?_
  intro X K args regs ret _ _ hs hl pre
  match args, hl with
  | [n], _ =>
    unfold prog
    repeat wp_step
    wp_branch
    · exact Prog.abort_at hs rfl
    · rename_i z
      have lt : n.toNat < 2^54 := by
        wp_vals
        exact Limb.lt_of_shr (Limb.x86_last.1 z)
      clear z
      repeat wp_step
      unfold Prog.wpH
      refine ⟨[n + n], rfl, ⟨⟨?_, BitVec.isLt _⟩, trivial⟩, rfl, lt, rfl⟩
      wp_vals
      rfl

end More

/-- `asif_m64_more` returns `n + n` for every `n` below `2^54`, or ends in `abort`. This assumes
what `Library` says about the C library. -/
theorem more {E : Env} {Ab : State → Prop} :
    X64.HFn E Ab (Machine.More.callee Calls64.asif_m64_more) := fun _ _ _ L => More.transforms L

end AsIf.X86.Machine64
