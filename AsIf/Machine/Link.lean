import AsIf.Machine.Config
import AsIf.Machine.Goal
import AsIf.Machine.Sound.Function

/-!
The end of a proof about a function of the binary64 library. `X64.Fn E Ab c` says that the function
at the offset `c.call.id` of the x86-64 image has the contract `c`, whatever else the program has in
memory, or ends in a state with `Ab`. `X64.fn_of` makes this from the two theorems of `lift_program`,
the contracts of the functions that it calls, and a proof of the statement that `machine_goal` opens.
`A64` is the same for AArch64.
-/

namespace AsIf.Machine

open Sym

namespace X64

/-- The calling convention of x86-64 Linux. -/
def abi : Abi := { dec := X86.Micro.decode, sp := 4, mod := 8, link := none }

def Fn (E : Env) (Ab : State → Prop) (c : Callee) : Prop :=
  Implements abi [text, rodata] E Ab c.call.id c.call c.pre c.f

theorem fn_of {E : Env} {Ab : State → Prop} {l : Callees} {c : Callee} {fuel : Nat} {p : Prog}
    (hp : (cfg l c.call).prog c.call.args fuel = p) (hc : (cfg l c.call).checks c.call p = true)
    (calls : ∀ d ∈ l, Fn E Ab d)
    (h : ∀ X args regs ret, X.rom = rodata → X.fn = l.fn → X.pre = l.need →
      args.length = c.call.args.length → c.pre args →
      p.wp X (Good X.base c.call c.f args) (Defs.start regs ret c.call.args args)) : Fn E Ab c :=
  implements hp hc List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    (Callees.calls calls) h

end X64

namespace A64

/-- The calling convention of AArch64 macOS. -/
def abi : Abi := { dec := AArch64.Micro.decode, sp := 31, mod := 0, link := some 30 }

def Fn (E : Env) (Ab : State → Prop) (c : Callee) : Prop :=
  Implements abi [text, rodata] E Ab c.call.id c.call c.pre c.f

theorem fn_of {E : Env} {Ab : State → Prop} {l : Callees} {c : Callee} {fuel : Nat} {p : Prog}
    (hp : (cfg l c.call).prog c.call.args fuel = p) (hc : (cfg l c.call).checks c.call p = true)
    (calls : ∀ d ∈ l, Fn E Ab d)
    (h : ∀ X args regs ret, X.rom = rodata → X.fn = l.fn → X.pre = l.need →
      args.length = c.call.args.length → c.pre args →
      p.wp X (Good X.base c.call c.f args) (Defs.start regs ret c.call.args args)) : Fn E Ab c :=
  implements hp hc List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    (Callees.calls calls) h

end A64

end AsIf.Machine
