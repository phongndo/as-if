import AsIf.Machine.Math64.HeapCalls
import AsIf.X86.ImageQuant

/-!
The image of three small functions for quantized weights for x86-64 Linux, as a program for the
symbolic executor.

This image is built with `-mno-popcnt`, `-mno-bmi` and `-mno-bmi2`, unlike the images of the math
functions, because the executor does not decode `popcnt`. A theorem about these bytes is about this
build only.
-/

namespace AsIf.X86.Quant

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

/-- The code and the constants of the image. -/
def text : Chunk := ⟨ImageQuant.textOffset, ImageQuant.textSize, ImageQuant.text⟩
def rodata : Chunk := ⟨ImageQuant.rodataOffset, ImageQuant.rodataSize, ImageQuant.rodata⟩

abbrev cfg (c : Call) (H : Heads) : Cfg :=
  { X64.cfgOf text rodata [] c H.cut with calls := HeapCalls.calls [] [], heap := true }

/-- The code of the function in the image keeps its contract. -/
def Fn (E : Env) (d : HCallee) : Prop :=
  Transforms X64.abi [text, rodata] E (fun _ => False) (E.base + BitVec.ofNat 64 d.call.id) d.call
    d.pre d.post

theorem fn_cut {E : Env} {c : HCallee} {H : Heads} {fuel : Nat} {p : Prog} {q : Nat → Prog}
    (I : List W64 → Heap → Nat → List W64 → Heap → Prop)
    (μ : List W64 → Heap → Nat → List W64 → Heap → Nat)
    (hp : (cfg c.call H).prog c.call.args fuel = p)
    (hc : ((cfg c.call H).shape c.call && p.all (Exit.goes (cfg c.call H) H c.call)) = true)
    (hq : ∀ d ∈ H, run (cfg c.call H) fuel d.1 (d.2.state (cfg c.call H)) = q d.1 ∧
      (q d.1).all (Exit.goes (cfg c.call H) H c.call) = true)
    (start : ∀ X K args regs ret, X.rom = rodata → args.length = c.call.args.length →
      c.pre args K → p.wpH X (MeetsH (cfg c.call H) H X.base c.call (c.post args K) (I args K)) K
        (Defs.start regs ret c.call.args args))
    (step : ∀ X K₀ K args regs ret, args.length = c.call.args.length → c.pre args K₀ →
      ∀ d ∈ H, ∀ vs, vs.length = d.2.size → I args K₀ d.1 vs K →
      (q d.1).wpH X (MeetsH (cfg c.call H) H X.base c.call (c.post args K₀)
        fun off us K' => I args K₀ off us K' ∧ μ args K₀ off us K' < μ args K₀ d.1 vs K) K
        ((Defs.start regs ret c.call.args args).loop 128 vs)) : Fn E c :=
  HeapCalls.cut (C := cfg c.call H) (l := []) (hs := []) Nat.lt_wfRel.wf I μ hp hc hq
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) rfl rfl rfl
    (fun _ m => nomatch m) (fun _ m => nomatch m)
    (fun X K args regs ret _ r _ => start X K args regs ret r)
    fun X K₀ K args regs ret _ _ _ => step X K₀ K args regs ret

/-- A function without a loop. -/
theorem fn_line {E : Env} {c : HCallee} {fuel : Nat} {p : Prog}
    (hp : (cfg c.call []).prog c.call.args fuel = p)
    (hc : ((cfg c.call []).shape c.call && p.all (Exit.goes (cfg c.call []) [] c.call)) = true)
    (h : ∀ X K args regs ret, X.rom = rodata → args.length = c.call.args.length →
      c.pre args K → p.wpH X (MeetsH (cfg c.call []) [] X.base c.call (c.post args K)
        fun _ _ _ => False) K (Defs.start regs ret c.call.args args)) : Fn E c :=
  fn_cut (H := []) (q := fun _ => .quit) (fun _ _ _ _ _ => False) (fun _ _ _ _ _ => 0) hp hc
    (fun _ m => nomatch m) h fun _ _ _ _ _ _ _ _ _ m => nomatch m

end AsIf.X86.Quant
