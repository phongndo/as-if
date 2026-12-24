import AsIf.GPU.PTX64.Library

/-!
The final form of a theorem about a function of the PTX library, as `X64.Fn₀` and `X64.Fn` in
AsIf/Machine/Link.lean.

`Fn₀ W f c` says that the function `f` keeps the contract `c` in each module `W` that has the
tracked text (`HasMath64 W`). It is for functions that never call the system. `Fn W f c` is for the
others, and ASSUMES `System W`: that `malloc` and `free` keep their contracts. `HFn₀` and `HFn` are
the same for a contract with a heap.

So every thread that starts `f` with arguments of the contract comes to a `ret` of `f` with the
results of the contract, or it stops, in one of two ways: at a call (`full`), for which the memory
of the thread may be too small, or by `trap`, if the contract has `quits`. The second is the `abort`
of the C code, for example after `malloc` has returned 0. No theorem says that there is enough
memory. A thread that never comes to an end, or that arrives at a step that PTX leaves undefined, is
excluded.

The public functions take and return words, never addresses. So no theorem about them has a
condition about alignment. Such conditions are only between the functions inside (`HSpec.on`).

`Example.fn_runs` shows that all assumptions can be met at once.
-/

namespace AsIf.GPU.PTX64

/-- The function has the contract `c`, without an assumption about the system. -/
def Fn₀ (W : World) (f : Func) (c : Spec) : Prop := HasMath64 W → Fulfils W f c

/-- The function has the contract `c`, if `malloc` and `free` keep theirs. -/
def Fn (W : World) (f : Func) (c : Spec) : Prop := HasMath64 W → System W → Fulfils W f c

/-- `Fn₀` for a contract with a heap. -/
def HFn₀ (W : World) (f : Func) (c : HSpec) : Prop := HasMath64 W → HFulfils W f c

/-- `Fn` for a contract with a heap. -/
def HFn (W : World) (f : Func) (c : HSpec) : Prop := HasMath64 W → System W → HFulfils W f c

theorem Fn₀.fn {W : World} {f : Func} {c : Spec} (h : Fn₀ W f c) : Fn W f c := fun a _ => h a

theorem HFn₀.fn {W : World} {f : Func} {c : HSpec} (h : HFn₀ W f c) : HFn W f c := fun a _ => h a

end AsIf.GPU.PTX64
