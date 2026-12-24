import AsIf.Machine.Link
import AsIf.AArch64.Calls64
import AsIf.Machine.Step
import AsIf.Machine.Math64.Div128

/-!
The bytes of `__udivti3` and `__umodti3` in the AArch64 image divide numbers of 128 bits, for every
dividend and for every divisor below `2^64` that is not zero, in every state that `Ready` describes.
The functions always return, and do not use the stack. The code does not read the high
word of the divisor, so a caller has to show that it is zero.
-/

namespace AsIf.AArch64.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym AsIf.Machine.Div128

set_option maxRecDepth 100000

/-- The registers of the two functions: the words of the operands, and those of the result. -/
def divCall (entry : Nat) : Call :=
  A64.call entry [(0, .word), (1, .word), (2, .word), (3, .word)] [(0, .word, 64), (1, .word, 64)]

/-- The registers that do not change in the loops, with the divisor in `x2`. -/
def divKeep : List (Nat × Val) :=
  (2, .node 2) :: (31, .node 31) :: (30, .node 30) :: A64.keep.map fun r => (r, .node r)

namespace Udivti3

def call : Call := divCall 0x8ac4

/-- `call` is about the code with this name. -/
theorem call_id : call.id = Image64.__udivti3.offset := rfl

/-- The registers at the loop: the rest of the dividend above the quotient in `x0`, the high word of
the quotient in `x1`, the counter in `x8` and the remainder in `x9`. -/
def head : Head where
  vars := [(0, .word, 64), (1, .word, 64), (8, .word, 32), (9, .word, 64)]
  regs := divKeep

def heads : Heads := [(0x8ad4, head)]
def cfg : Cfg := A64.cfg [] call heads.cut

machine_literal first := cfg.prog call.args 50
machine_literal body := run cfg 50 0x8ad4 (head.state cfg)

def Inv (args : List W64) (_ : Nat) (vs : List W64) : Prop :=
  match args, vs with
  | [a, b, d, _], [x, p, n, r] => p.toNat = b.toNat / d.toNat ∧ Loop a b d x r n
  | _, _ => False

/-- The counter. -/
def left (_ : List W64) (_ : Nat) (vs : List W64) : Nat := (vs.getD 2 0).toNat

theorem first_wp (X : Ctx) (a b d r : W64) (h : d ≠ 0#64) (regs : Defs) :
    first.wp X (Meets cfg heads X.base call quotient [a, b, d, 0#64] (Inv [a, b, d, 0#64]))
      (Defs.start regs r call.args [a, b, d, 0#64]) := by
  unfold first call divCall A64.call
  repeat wp_step
  unfold Prog.wp
  refine Meets.head rfl rfl ?_
  unfold head
  wp_ends
  wp_prune
  wp_inline
  exact ⟨quot_high h, arm_first h⟩

theorem body_wp (X : Ctx) (a b d ret x p n r : W64) (h : d ≠ 0#64) (regs : Defs)
    (i : Inv [a, b, d, 0#64] 0x8ad4 [x, p, n, r]) :
    body.wp X (Meets cfg heads X.base call quotient [a, b, d, 0#64] fun off us =>
        Inv [a, b, d, 0#64] off us ∧ left [a, b, d, 0#64] off us <
          left [a, b, d, 0#64] 0x8ad4 [x, p, n, r])
      ((Defs.start regs ret call.args [a, b, d, 0#64]).loop 128 [x, p, n, r]) := by
  obtain ⟨hp, l⟩ := i
  have g := arm_step l rfl rfl
  unfold body call divCall A64.call
  repeat wp_step
  wp_branch
  all_goals unfold Prog.wp
  case refine_1 =>
    refine Meets.head rfl rfl ?_
    unfold head
    wp_ends
    wp_prune
    wp_inline
    rename_i z
    have ⟨m, lt⟩ := arm_next l ((count_one n).1 z) g
    exact ⟨⟨hp, m⟩, lt⟩
  case refine_2 =>
    refine Meets.back rfl ⟨⟨(?_ : _ = _), BitVec.isLt _⟩, ⟨(?_ : _ = _), BitVec.isLt _⟩, trivial⟩
    all_goals
      wp_ends
      wp_prune
      wp_inline
      rename_i z
      have e := (arm_last h ((count_one n).2 z) g).2.2 p hp
    · exact e.1.symm
    · exact e.2.symm

/-- **The machine code of `__udivti3` is right.** -/
theorem implements (E : Env) (Ab : State → Prop) :
    Implements cfg.abi [A64.text, A64.rodata] E Ab call.id call Small quotient := by
  refine implements_cut (C := cfg) (H := heads) (q := fun _ => body) (cpre := fun _ _ => True)
    (fn := fun _ _ _ => 0#64) Nat.lt_wfRel.wf Inv left first.eq (by decide +kernel)
    (by decide +kernel) ?_ (.head _) (.tail _ (.head _)) (fun _ _ h => nomatch h) ?_ ?_
  · intro d hd
    cases List.mem_singleton.1 hd
    exact ⟨body.eq, by decide +kernel⟩
  · intro X args regs ret _ _ _ hl small
    match args, hl, small with
    | [a, b, d, _], _, ⟨rfl, h⟩ => exact first_wp X a b d ret h regs
  · intro X args regs ret _ _ _ hl small d hd vs hv i
    cases List.mem_singleton.1 hd
    match args, hl, small, vs, hv with
    | [a, b, d, _], _, ⟨rfl, h⟩, [x, p, n, r], _ => exact body_wp X a b d ret x p n r h regs i

end Udivti3

namespace Umodti3

def call : Call := divCall 0x8b00

/-- `call` is about the code with this name. -/
theorem call_id : call.id = Image64.__umodti3.offset := rfl

/-- The registers at the loop: the rest of the dividend above the quotient in `x0`, the remainder in
`x8` and the counter in `x9`. -/
def head : Head where
  vars := [(0, .word, 64), (8, .word, 64), (9, .word, 32)]
  regs := divKeep

def heads : Heads := [(0x8b0c, head)]
def cfg : Cfg := A64.cfg [] call heads.cut

machine_literal first := cfg.prog call.args 50
machine_literal body := run cfg 50 0x8b0c (head.state cfg)

def Inv (args : List W64) (_ : Nat) (vs : List W64) : Prop :=
  match args, vs with
  | [a, b, d, _], [x, r, n] => Loop a b d x r n
  | _, _ => False

/-- The counter. -/
def left (_ : List W64) (_ : Nat) (vs : List W64) : Nat := (vs.getD 2 0).toNat

theorem first_wp (X : Ctx) (a b d r : W64) (h : d ≠ 0#64) (regs : Defs) :
    first.wp X (Meets cfg heads X.base call remainder [a, b, d, 0#64] (Inv [a, b, d, 0#64]))
      (Defs.start regs r call.args [a, b, d, 0#64]) := by
  unfold first call divCall A64.call
  repeat wp_step
  unfold Prog.wp
  refine Meets.head rfl rfl ?_
  unfold head
  wp_ends
  wp_prune
  wp_inline
  exact arm_first h

theorem body_wp (X : Ctx) (a b d ret x r n : W64) (h : d ≠ 0#64) (regs : Defs)
    (i : Inv [a, b, d, 0#64] 0x8b0c [x, r, n]) :
    body.wp X (Meets cfg heads X.base call remainder [a, b, d, 0#64] fun off us =>
        Inv [a, b, d, 0#64] off us ∧ left [a, b, d, 0#64] off us <
          left [a, b, d, 0#64] 0x8b0c [x, r, n])
      ((Defs.start regs ret call.args [a, b, d, 0#64]).loop 128 [x, r, n]) := by
  have l : Loop a b d x r n := i
  have g := arm_step l rfl rfl
  unfold body call divCall A64.call
  repeat wp_step
  wp_branch
  all_goals unfold Prog.wp
  case refine_1 =>
    refine Meets.head rfl rfl ?_
    unfold head
    wp_ends
    wp_prune
    wp_inline
    rename_i z
    have ⟨m, lt⟩ := arm_next l ((count_one n).1 z) g
    exact ⟨m, lt⟩
  case refine_2 =>
    refine Meets.back rfl ⟨⟨(?_ : _ = _), BitVec.isLt _⟩, ⟨(?_ : _ = _), BitVec.isLt _⟩, trivial⟩
    all_goals
      wp_ends
      wp_prune
      wp_inline
      rename_i z
      have e := arm_last h ((count_one n).2 z) g
    · exact e.1.symm
    · exact e.2.1.symm

/-- **The machine code of `__umodti3` is right.** -/
theorem implements (E : Env) (Ab : State → Prop) :
    Implements cfg.abi [A64.text, A64.rodata] E Ab call.id call Small remainder := by
  refine implements_cut (C := cfg) (H := heads) (q := fun _ => body) (cpre := fun _ _ => True)
    (fn := fun _ _ _ => 0#64) Nat.lt_wfRel.wf Inv left first.eq (by decide +kernel)
    (by decide +kernel) ?_ (.head _) (.tail _ (.head _)) (fun _ _ h => nomatch h) ?_ ?_
  · intro d hd
    cases List.mem_singleton.1 hd
    exact ⟨body.eq, by decide +kernel⟩
  · intro X args regs ret _ _ _ hl small
    match args, hl, small with
    | [a, b, d, _], _, ⟨rfl, h⟩ => exact first_wp X a b d ret h regs
  · intro X args regs ret _ _ _ hl small d hd vs hv i
    cases List.mem_singleton.1 hd
    match args, hl, small, vs, hv with
    | [a, b, d, _], _, ⟨rfl, h⟩, [x, r, n], _ => exact body_wp X a b d ret x r n h regs i

end Umodti3

theorem udivti3 {E : Env} {Ab : State → Prop} : A64.Fn₀ E Ab (Math64.udivti3 Calls64.__udivti3) :=
  Udivti3.implements E Ab

theorem umodti3 {E : Env} {Ab : State → Prop} : A64.Fn₀ E Ab (Math64.umodti3 Calls64.__umodti3) :=
  Umodti3.implements E Ab

end AsIf.AArch64.Machine64
