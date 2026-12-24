import AsIf.Machine.Link32
import AsIf.Machine.Loop

/-!
Functions of the binary32 library with a loop whose number of rounds depends on the arguments.
`X64.fn32_of_loops` and `A64.fn32_of_loops` are `fn_of_loops` for `Fn32`. As in `fn32_of`, the
arguments have a zero upper half where the relation of the contract ignores it.
-/

namespace AsIf.Machine

open Sym AsIf.Math64

theorem X64.fn32_of_loops {E : Env} {Ab : State → Prop} {l : Callees} {c : Callee} {fuel : Nat}
    {H : Heads} {p : Prog} {S : List Piece} (L : Lifted (cfg32 l c.call H.cut) fuel c.call H p S)
    (calls : ∀ d ∈ l, Fn32 E Ab d) (I : List W64 → Nat → List W64 → Prop)
    (μ : List W64 → Nat → List W64 → Nat)
    (start : ∀ X args regs ret, X.rom = rodata32 → X.fn = l.fn → X.pre = l.need →
      args.length = c.call.args.length → Halves c.call.args args ∧ c.pre args →
      p.wp X (Meets (cfg32 l c.call H.cut) H X.base c.call c.f args (I args))
        (Defs.start regs ret c.call.args args))
    (step : EachPiece (fun s => ∀ X args regs ret, X.rom = rodata32 → X.fn = l.fn →
      X.pre = l.need → args.length = c.call.args.length → Halves c.call.args args ∧ c.pre args →
      ∀ vs, vs.length = s.head.size → I args s.off vs →
      s.prog.wp X (Meets (cfg32 l c.call H.cut) H X.base c.call c.f args
        fun off us => I args off us ∧ μ args off us < μ args s.off vs)
        ((Defs.start regs ret c.call.args args).loop 128 vs)) S)
    (lp : ∀ l, c.pre l → c.pre (lows c.call.args l) := by low_args)
    (lf : ∀ j l, c.f j (lows c.call.args l) = c.f j l := by low_args) : Fn32 E Ab c :=
  Implements.of_halves lp lf <|
    implements_loops L I μ List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
      (Callees.calls calls) start step

theorem A64.fn32_of_loops {E : Env} {Ab : State → Prop} {l : Callees} {c : Callee} {fuel : Nat}
    {H : Heads} {p : Prog} {S : List Piece} (L : Lifted (cfg32 l c.call H.cut) fuel c.call H p S)
    (calls : ∀ d ∈ l, Fn32 E Ab d) (I : List W64 → Nat → List W64 → Prop)
    (μ : List W64 → Nat → List W64 → Nat)
    (start : ∀ X args regs ret, X.rom = rodata32 → X.fn = l.fn → X.pre = l.need →
      args.length = c.call.args.length → Halves c.call.args args ∧ c.pre args →
      p.wp X (Meets (cfg32 l c.call H.cut) H X.base c.call c.f args (I args))
        (Defs.start regs ret c.call.args args))
    (step : EachPiece (fun s => ∀ X args regs ret, X.rom = rodata32 → X.fn = l.fn →
      X.pre = l.need → args.length = c.call.args.length → Halves c.call.args args ∧ c.pre args →
      ∀ vs, vs.length = s.head.size → I args s.off vs →
      s.prog.wp X (Meets (cfg32 l c.call H.cut) H X.base c.call c.f args
        fun off us => I args off us ∧ μ args off us < μ args s.off vs)
        ((Defs.start regs ret c.call.args args).loop 128 vs)) S)
    (lp : ∀ l, c.pre l → c.pre (lows c.call.args l) := by low_args)
    (lf : ∀ j l, c.f j (lows c.call.args l) = c.f j l := by low_args) : Fn32 E Ab c :=
  Implements.of_halves lp lf <|
    implements_loops L I μ List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
      (Callees.calls calls) start step

end AsIf.Machine
