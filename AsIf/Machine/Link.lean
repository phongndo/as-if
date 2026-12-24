import AsIf.Machine.Config
import AsIf.Machine.Goal
import AsIf.Machine.Lend
import AsIf.Machine.Library

/-!
The end of a proof about a function of the binary64 library. `A64` is the same as `X64`, for
AArch64.

`X64.Fn₀ E Ab c` says that the function at the offset `c.call.id` of the x86-64 image has the
contract `c`, or ends in a state with `Ab`. It needs the code and the constants of the image in
memory, and it assumes nothing about what else is there. It is for functions that never call the C
library.

`X64.Fn E Ab c` is for the other functions. The program (`X64.program`) has a third part, the slots
in which the loader writes the addresses `m`, `f` and `a` of `calloc`, `free` and `abort`. The
theorem holds for all addresses for which the functions there keep `Library`. This is an ASSUMPTION:
- `calloc` returns 0, or the address of a new block of zeros (`callocPost`),
- `free` takes away a block of `calloc` that the program gives it (`freePre`, `freePost`),
- both return, keep the registers that the calling convention keeps, and change nothing else in the
  memory of the program but 65536 bytes below the stack pointer (`External`, `importFrame`). The
  caller must have these bytes. The library may write memory of its own, such as `errno`: `rd` and
  `wr` are the rights of the program, and the library's bytes are in neither,
- each state at the address of `abort` satisfies `Ab`.
If `calloc` returns 0, the program calls `abort`. So the function returns the result of its
contract, or the program has called `abort`. `Fn₀` implies `Fn`: a proof of an `Fn` takes a callee
`h` with `Fn₀` as `h.fn`. In `Machine/Example.lean`, `X64.fn_runs` shows for each function that all
assumptions can be met.

`X64.fn_of` and `X64.fn₀_of` make the theorem from the two theorems of `lift_program`, the contracts
of the functions that it calls, and a proof of the statement that `machine_goal` opens.
-/

namespace AsIf.Machine

open Sym

theorem mem_three {a b x : Chunk} : ∀ d ∈ [a, b], d ∈ [a, b, x] := fun d m => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m ⊢
  exact m.elim .inl (.inr ∘ .inl)

namespace X64

/-- The calling convention of x86-64 Linux. The loader maps the program at a page of 4096 bytes. The
CPU faults when it goes to an address that is not canonical, and all below `2^47` are canonical.
This bound is a condition: for a program or a return address at or above it the theorems say
nothing. -/
def abi : Abi :=
  { dec := X86.Micro.decode, sp := 4, mod := 8, link := none, mode := X86.Micro.mode
    page := 4096, top := some (2^47) }

/-- The function has the contract `c`, without an assumption about the C library. -/
def Fn₀ (E : Env) (Ab : State → Prop) (c : Callee) : Prop :=
  Implements abi [text, rodata] E Ab c.call.id c.call c.pre c.f

/-- The code, the constants, and the slots with the addresses of `calloc`, `free` and `abort`. -/
def program (m f a : Math64.W64) : List Chunk := [text, rodata, lib.slots m f a]

/-- The function has the contract `c`, if the C library keeps `Library`. -/
def Fn (E : Env) (Ab : State → Prop) (c : Callee) : Prop :=
  ∀ m f a, Library abi (program m f a) E Ab lib m f a →
    Implements abi (program m f a) E Ab c.call.id c.call c.pre c.f

theorem Fn₀.fn {E : Env} {Ab : State → Prop} {c : Callee} (h : Fn₀ E Ab c) : Fn E Ab c :=
  fun _ _ _ _ => Implements.more h mem_three

theorem fn₀_of {E : Env} {Ab : State → Prop} {l : Callees} {c : Callee} {fuel : Nat} {p : Prog}
    (hp : (cfg l c.call).prog c.call.args fuel = p) (hc : (cfg l c.call).checks c.call p = true)
    (calls : ∀ d ∈ l, Fn₀ E Ab d)
    (h : ∀ X args regs ret, X.rom = rodata → X.fn = l.fn → X.pre = l.need →
      args.length = c.call.args.length → c.pre args →
      p.wp X (Good X.base c.call c.f args) (Defs.start regs ret c.call.args args)) :
    Fn₀ E Ab c :=
  implements hp hc List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    (Callees.calls calls) h

theorem fn_of {E : Env} {Ab : State → Prop} {l : Callees} {c : Callee} {fuel : Nat} {p : Prog}
    (hp : (cfg l c.call).prog c.call.args fuel = p) (hc : (cfg l c.call).checks c.call p = true)
    (calls : ∀ d ∈ l, Fn E Ab d)
    (h : ∀ X args regs ret, X.rom = rodata → X.fn = l.fn → X.pre = l.need →
      args.length = c.call.args.length → c.pre args →
      p.wp X (Good X.base c.call c.f args) (Defs.start regs ret c.call.args args)) : Fn E Ab c :=
  fun m f a L => implements hp hc List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    (Callees.calls fun d hd => calls d hd m f a L) h

end X64

namespace A64

/-- The calling convention of AArch64 macOS. The loader maps the program at a page of 16384 bytes,
and here a multiple of 4096 is enough. The CPU faults when it goes to an address that is not a
multiple of 4. The bound `2^47` is a condition: for a program or a return address at or above it the
theorems say nothing. -/
def abi : Abi :=
  { dec := AArch64.Micro.decode, sp := 31, mod := 0, link := some 30, mode := AArch64.Micro.mode
    page := 4096, step := 4, top := some (2^47) }

@[inherit_doc X64.Fn₀]
def Fn₀ (E : Env) (Ab : State → Prop) (c : Callee) : Prop :=
  Implements abi [text, rodata] E Ab c.call.id c.call c.pre c.f

/-- The code, the constants, and the slots with the addresses of `calloc`, `free` and `abort`. -/
def program (m f a : Math64.W64) : List Chunk := [text, rodata, lib.slots m f a]

@[inherit_doc X64.Fn]
def Fn (E : Env) (Ab : State → Prop) (c : Callee) : Prop :=
  ∀ m f a, Library abi (program m f a) E Ab lib m f a →
    Implements abi (program m f a) E Ab c.call.id c.call c.pre c.f

theorem Fn₀.fn {E : Env} {Ab : State → Prop} {c : Callee} (h : Fn₀ E Ab c) : Fn E Ab c :=
  fun _ _ _ _ => Implements.more h mem_three

theorem fn₀_of {E : Env} {Ab : State → Prop} {l : Callees} {c : Callee} {fuel : Nat} {p : Prog}
    (hp : (cfg l c.call).prog c.call.args fuel = p) (hc : (cfg l c.call).checks c.call p = true)
    (calls : ∀ d ∈ l, Fn₀ E Ab d)
    (h : ∀ X args regs ret, X.rom = rodata → X.fn = l.fn → X.pre = l.need →
      args.length = c.call.args.length → c.pre args →
      p.wp X (Good X.base c.call c.f args) (Defs.start regs ret c.call.args args)) :
    Fn₀ E Ab c :=
  implements hp hc List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    (Callees.calls calls) h

theorem fn_of {E : Env} {Ab : State → Prop} {l : Callees} {c : Callee} {fuel : Nat} {p : Prog}
    (hp : (cfg l c.call).prog c.call.args fuel = p) (hc : (cfg l c.call).checks c.call p = true)
    (calls : ∀ d ∈ l, Fn E Ab d)
    (h : ∀ X args regs ret, X.rom = rodata → X.fn = l.fn → X.pre = l.need →
      args.length = c.call.args.length → c.pre args →
      p.wp X (Good X.base c.call c.f args) (Defs.start regs ret c.call.args args)) : Fn E Ab c :=
  fun m f a L => implements hp hc List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    (Callees.calls fun d hd => calls d hd m f a L) h

end A64

end AsIf.Machine
