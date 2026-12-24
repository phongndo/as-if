import AsIf.Machine.LibraryRules
import AsIf.Machine.Step
import AsIf.Machine.Math64.LimbCalls
import AsIf.Machine.Math64.Limb
import AsIf.AArch64.Calls64

/-!
The bytes of `asif_m64_free` in the AArch64 image give a block back. This rests on the assumptions
about `free` in `Library`.
-/

namespace AsIf.AArch64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

namespace Free

def call : Call := { Calls64.asif_m64_free with heap := true }

/-- `call` is about the code with this name. -/
theorem call_id : call.id = Image64.asif_m64_free.offset := rfl

def cfg : Cfg := { A64.cfg [] call with heap := true, imports := A64.lib.imports }

machine_literal prog := cfg.prog call.args 50

variable {E : Env} {Ab : State → Prop} {m f a : W64}

/-- **The machine code of `asif_m64_free` is right.** -/
theorem transforms
    (L : Library A64.abi [A64.text, A64.rodata, A64.lib.slots m f a] E Ab A64.lib m f a) :
    Transforms A64.abi [A64.text, A64.rodata, A64.lib.slots m f a] E Ab
      (E.base + BitVec.ofNat 64 call.id) call Machine.Free.pre Machine.Free.post := by
  refine Sym.transforms (C := cfg) (S := A64.lib.specs .none) prog.eq (by decide +kernel) (.head _)
    (.tail _ (.head _)) (fun _ _ h => nomatch h)
    (L.imported (C := cfg) A64.lib_named rfl (.tail _ (.tail _ (.head _)))) ?_
  intro X K args regs ret _ _ hs hl pre
  match args, hl with
  | [n], _ =>
    unfold prog
    obtain ⟨ne, m, live, rd⟩ := pre
    refine Prog.free_at hs rfl n m rfl ne live rd ?_
    unfold Prog.wpH
    exact ⟨[], rfl, trivial, rfl, fun k e => by cases live.symm.trans e; rfl⟩

end Free

/-- `asif_m64_free` gives a block back. This assumes what `Library` says about the C library. -/
theorem free {E : Env} {Ab : State → Prop} :
    A64.HFn E Ab (Machine.Free.callee Calls64.asif_m64_free) := fun _ _ _ L => Free.transforms L

end AsIf.AArch64.Machine64
