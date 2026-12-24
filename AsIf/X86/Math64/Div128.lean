import AsIf.Machine.Link
import AsIf.X86.Calls64
import AsIf.Machine.Step
import AsIf.Machine.Math64.Div128

/-!
The bytes of `__udivti3` and `__umodti3` in the x86-64 image divide numbers of 128 bits, for every
dividend and for every divisor below `2^64` that is not zero, in every state that `Ready` describes.
The functions always return, and do not use the stack below the return address. The
code does not read the high word of the divisor, so a caller has to show that it is zero.
-/

namespace AsIf.X86.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym AsIf.Machine.Div128

set_option maxRecDepth 100000

/-- The registers of the two functions: the words of the operands, and those of the result. -/
def divCall (entry : Nat) : Call :=
  X64.call entry [(7, .word), (6, .word), (2, .word), (1, .word)] [(0, .word, 64), (2, .word, 64)]

namespace Udivti3

def call : Call := divCall 0x80f0

/-- `call` is about the code with this name. -/
theorem call_id : call.id = Image64.__udivti3.offset := rfl

machine_literal program := (X64.cfg [] call).prog call.args 50

/-- **The machine code of `__udivti3` is right.** -/
theorem implements (E : Env) (Ab : State → Prop) :
    Implements (X64.cfg [] call).abi [X64.text, X64.rodata] E Ab call.id call Small quotient := by
  refine Sym.implements (C := X64.cfg [] call) (cpre := fun _ _ => True) (fn := fun _ _ _ => 0#64)
    program.eq (by decide +kernel) (.head _) (.tail _ (.head _)) (fun _ _ h => nomatch h) ?_
  intro X args regs ret _ _ _ hl small
  match args, hl, small with
  | [a, b, d, _], _, ⟨rfl, h⟩ =>
    have ⟨e0, e1⟩ := x86_quotient (a := a) (b := b) h
    unfold program call divCall X64.call
    wp_step
    refine ⟨?_, ?_⟩
    · wp_defs
      subst_vars
      exact below_word (pos_word h)
    repeat wp_step
    refine ⟨?_, ?_⟩
    · wp_defs
      subst_vars
      exact below_word (rem_below h)
    repeat wp_step
    unfold Prog.wp
    refine ⟨⟨(?_ : _ = _), BitVec.isLt _⟩, ⟨(?_ : _ = _), BitVec.isLt _⟩, trivial⟩
    · wp_ends
      subst_vars
      exact e0.symm
    · wp_ends
      subst_vars
      exact e1.symm

end Udivti3

namespace Umodti3

def call : Call := divCall 0x8110

/-- `call` is about the code with this name. -/
theorem call_id : call.id = Image64.__umodti3.offset := rfl

machine_literal program := (X64.cfg [] call).prog call.args 50

/-- **The machine code of `__umodti3` is right.** -/
theorem implements (E : Env) (Ab : State → Prop) :
    Implements (X64.cfg [] call).abi [X64.text, X64.rodata] E Ab call.id call Small remainder := by
  refine Sym.implements (C := X64.cfg [] call) (cpre := fun _ _ => True) (fn := fun _ _ _ => 0#64)
    program.eq (by decide +kernel) (.head _) (.tail _ (.head _)) (fun _ _ h => nomatch h) ?_
  intro X args regs ret _ _ _ hl small
  match args, hl, small with
  | [a, b, d, _], _, ⟨rfl, h⟩ =>
    have ⟨e0, e1⟩ := x86_remainder (a := a) (b := b) h
    unfold program call divCall X64.call
    wp_step
    refine ⟨?_, ?_⟩
    · wp_defs
      subst_vars
      exact below_word (pos_word h)
    repeat wp_step
    refine ⟨?_, ?_⟩
    · wp_defs
      subst_vars
      exact below_word (rem_below h)
    repeat wp_step
    unfold Prog.wp
    refine ⟨⟨(?_ : _ = _), BitVec.isLt _⟩, ⟨(?_ : _ = _), BitVec.isLt _⟩, trivial⟩
    · wp_ends
      subst_vars
      exact e0.symm
    · wp_ends
      subst_vars
      exact e1.symm

end Umodti3

theorem udivti3 {E : Env} {Ab : State → Prop} : X64.Fn₀ E Ab (Math64.udivti3 Calls64.__udivti3) :=
  Udivti3.implements E Ab

theorem umodti3 {E : Env} {Ab : State → Prop} : X64.Fn₀ E Ab (Math64.umodti3 Calls64.__umodti3) :=
  Umodti3.implements E Ab

end AsIf.X86.Machine64
