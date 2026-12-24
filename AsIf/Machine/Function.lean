import AsIf.Machine.Contract

/-!
From the program that the executor writes for a function to the contract of the function. The part
of the contract that every function has in common (the return address, the registers that it keeps,
its use of memory) is a check on the program that the kernel evaluates. What is left to prove is that
the conditions of the program hold and that the results are right: `Prog.wp X (Good ..)`.
-/

namespace AsIf.Machine.Sym

open AsIf.Math64

def Cfg.abi (C : Cfg) : Abi :=
  ⟨C.dec, C.sp, C.mod, C.link, C.mode, C.unit, C.page, C.step, C.top⟩

/-- For `Cfg.whole`. -/
def wholeOf (c : Call) : List Nat :=
  c.res.filterMap fun p => cond (decide (p.2.1 = .word)) (some p.1) none

def look : List (Nat × SV) → Nat → Option SV
  | [], _ => none
  | p::ps, r => cond (Nat.beq p.1 r) (some p.2) (look ps r)

/-- The value of a register at an end. -/
def Exit.at (e : Exit) (r : Nat) : Val :=
  match look e.regs r with
  | some v => v.val
  | none => .const 0

/-- A register with the relation `s` to a value also has the relation `t`. -/
def Tag.le : Tag → Tag → Bool
  | .word, _ | .d, .d | .half, .half | .half, .s | .s, .s => true
  | _, _ => false

/-- The end is the return of a function: the address is the one it was called with, the stack
pointer and the registers of the caller are back, all writes are in its part of the stack, and the
results are known. -/
def Exit.returns (C : Cfg) (c : Call) (e : Exit) : Bool :=
  decide (e.pc = .node C.ret) &&
  (match look e.regs C.sp with
    | some ⟨.word, _, v⟩ => decide (v = match C.link with
      | some _ => .node C.sp
      | none => .plus C.sp 8)
    | _ => false) &&
  (c.keep.all fun r => match look e.regs r with
    | some ⟨.word, _, .node i⟩ => Nat.beq i r
    | _ => false) &&
  (e.mem.all fun w => C.inFrame w.addr w.n ||
    decide (C.link = none ∧ w = ⟨.node C.sp, 8, some ⟨.word, 64, .node 127⟩⟩)) &&
  (c.res.all fun p => match look e.regs p.1 with
    | some v => v.tag.le p.2.1
    | none => false)

/-- `f` holds at each end. `.fail` counts as good: its `wp` is `False`, so a proof about the
program has to show that no input gets there. -/
def Prog.all (f : Exit → Bool) : Prog → Bool
  | .bind _ _ k | .need _ k | .any _ _ k | .peek _ _ _ k | .put _ _ _ k | .heap _ _ _ _ k => k.all f
  | .test _ y n => y.all f && n.all f
  | .stop e => f e
  | .quit | .fail _ => true

/-- The definitions at the start of a function: its arguments, and what the other registers hold. -/
def Defs.start (regs : Defs) (ret : W64) : List (Nat × Tag) → List W64 → Defs
  | (r, _)::rs, a::as => (Defs.start regs ret rs as).set r a
  | _, _ => regs.set 127 ret

/-- The results at an end are `f j args` for `j = 0, 1, ...`. -/
def GoodFrom (B : W64) (f : Nat → List W64 → W64) (args : List W64) (e : Exit) (ρ : Defs) :
    Nat → List (Nat × Tag × Nat) → Prop
  | _, [] => True
  | j, (r, k, b)::rs => (k.Same ((e.at r).eval B ρ) (f j args) ∧ (f j args).toNat < 2^b) ∧
      GoodFrom B f args e ρ (j+1) rs

def Good (B : W64) (c : Call) (f : Nat → List W64 → W64) (args : List W64) (e : Exit) (ρ : Defs) :
    Prop :=
  GoodFrom B f args e ρ 0 c.res

/-- What a function with a heap has to prove at its end: the registers hold results `vs`, and `post`
says that these and the heap there are right. -/
def Makes (B : W64) (c : Call) (post : List W64 → Heap → Prop) : Post := fun h e ρ =>
  ∃ vs, vs.length = c.res.length ∧ Good B c (fun j _ => vs.getD j 0#64) [] e ρ ∧ post vs h

/-- The conditions on a configuration and the contract of its function. -/
def Cfg.shape (C : Cfg) (c : Call) : Bool :=
  Nat.ble C.frame c.frame && Nat.blt C.sp 112 &&
  (c.keep.all fun r =>
    Nat.blt r 112 && !(Nat.beq r C.sp) && c.args.all fun a => !(Nat.beq a.1 r)) &&
  (c.args.all fun a => Nat.blt a.1 112 && !(Nat.beq a.1 C.sp) && decide (C.link ≠ some a.1)) &&
  (match C.link with
    | some l => Nat.beq C.ret l && Nat.blt l 112 && !(Nat.beq l C.sp)
    | none => Nat.beq C.ret 127) &&
  c.back

/-- The same for a function that calls no import itself. -/
def Cfg.fine (C : Cfg) (c : Call) : Bool := C.shape c && C.imports.isEmpty

/-- The conditions that the kernel checks once for each function. -/
def Cfg.checks (C : Cfg) (c : Call) (p : Prog) : Bool :=
  p.all (Exit.returns C c) && C.fine c

/-- The same for a function with a heap. -/
def Cfg.checksH (C : Cfg) (c : Call) (p : Prog) : Bool :=
  p.all (Exit.returns C c) && C.shape c

end AsIf.Machine.Sym
