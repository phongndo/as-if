import AsIf.AArch64.Calls32
import AsIf.Machine.Math32.Sincos

/-!
**The bytes of `as_if_sincosf_cr` in the image for macOS on Apple silicon store the results of the
Lean definition**, if those of `as_if_sinf_cr` and `as_if_cosf_cr` have their contracts.
-/

namespace AsIf.AArch64.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64 AsIf.MathCore

namespace Sincosf

abbrev spec : HCallee := Sincos.callee Calls32.as_if_sincosf_cr

abbrev callees : Callees := [Math32.unary as_if_sinf_cr Calls32.as_if_sinf_cr,
  Math32.unary as_if_cosf_cr Calls32.as_if_cosf_cr]

/-- Before each of the two stores to the heap, the register with the number becomes any word that a
machine can have there. So a NaN can be stored. -/
abbrev cfg (c : Call) : Cfg := { A64.cfg32 [] c with
  calls := HeapCalls.calls callees []
  heap := true
  loose := fun o => cond (Nat.beq o (Image32.as_if_sincosf_cr.offset + 0x1c) ||
    Nat.beq o (Image32.as_if_sincosf_cr.offset + 0x28)) [32] [] }

machine_literal prog := (cfg spec.call).prog spec.call.args 100

end Sincosf

theorem sincosf {E : Env} {Ab : State → Prop} (h : ∀ d ∈ Sincosf.callees, A64.Fn32 E Ab d) :
    A64.HFn32 E Ab (Sincos.callee Calls32.as_if_sincosf_cr) := by
  refine HeapCalls.cut (C := Sincosf.cfg Sincosf.spec.call) (H := []) (q := fun _ => .quit)
    (l := Sincosf.callees) (hs := []) Nat.lt_wfRel.wf (fun _ _ _ _ _ => False)
    (fun _ _ _ _ _ => 0) Sincosf.prog.eq (by decide +kernel) (fun _ m => nomatch m)
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) rfl rfl rfl h
    (fun _ m => nomatch m) ?_ (fun _ _ _ _ _ _ _ _ _ _ _ _ m => nomatch m)
  intro X K args regs ret _ _ e hl hp
  match args, hl with
  | [x, s, c], _ =>
  have fn : X.fn = Sincosf.callees.fn := congrArg Specs.fn e
  have need : X.pre = Sincosf.callees.need := congrArg Specs.pre e
  unfold Sincosf.prog
  refine ⟨?_, ?_⟩
  · show X.pre _ _
    rw [need]; trivial
  refine Prog.bind_allH fun v0 h0 => ?_
  intro a ha
  refine Prog.put_at s.toNat a rfl rfl (Sincos.writable hp.1) ?_
  refine ⟨?_, ?_⟩
  · show X.pre _ _
    rw [need]; trivial
  refine Prog.bind_allH fun v1 h1 => ?_
  intro b hb
  refine Prog.put_at c.toNat b rfl rfl (Sincos.writable hp.2.store) ?_
  repeat wp_step
  refine MeetsH.back rfl ⟨[], rfl, trivial, Sincos.stored ?_ ?_⟩
  · rw [show v0 = up (as_if_sinf_cr (lo x)) from h0.trans (by
      show X.fn _ _ _ = _; rw [fn]; rfl)] at ha
    exact ha
  · rw [show v1 = up (as_if_cosf_cr (lo x)) from h1.trans (by
      show X.fn _ _ _ = _; rw [fn]; rfl)] at hb
    exact hb

end AsIf.AArch64.Machine32
