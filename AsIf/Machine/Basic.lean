import AsIf.Machine.Word

/-!
A small machine that x86-64, AArch64 and PTX instructions are translated to.

A decoder turns bytes into an `Insn`: a list of micro-operations and where the program goes next.
That list is the semantics of the instruction, so the decoders and this file are trusted. The
state has one file of 64-bit registers, and the instruction set says which index is which
register, lane or flag. An address is `Exp.image off` when it is relative to the loaded program.

`Reach D E P s` says that every execution from `s` arrives at a state with `P`, after finitely many
steps, without a fault. An imported function such as `calloc` may have several outcomes, and all of
them must lead to `P`.

What the hardware or its manual leaves open is a parameter in `Env`, so that a theorem holds for
every choice: the bits of a NaN result, and the value of an undefined flag or register. A signaling
NaN counts as a NaN. Not modeled: the sticky exception flags, timing, interrupts, other threads that
write the same memory, and code that changes itself. A step needs its bytes in memory that is
readable and not writable.
-/

namespace AsIf.Machine

open AsIf.Math64

/-! Memory -/

/-- The number in the `n` bytes from `a` on, lowest byte first. -/
def Mem.read (m : Mem) (a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (m a).toNat + 256 * Mem.read m (a+1) n

/-- The memory with the `n` low bytes of `v` from `a` on. -/
def Mem.write (m : Mem) (a n v : Nat) : Mem :=
  fun x => if a ≤ x ∧ x < a + n then BitVec.ofNat 8 (v / 256^(x-a)) else m x

/-- Whether an access to `n` bytes from `a` on stays below `2^64` and in the allowed bytes. -/
def allowed (p : Nat → Bool) (a n : Nat) : Bool :=
  decide (a + n ≤ 2^64) && (List.range n).all fun i => p (a+i)

/-! Expressions -/

inductive Exp where
  | reg (r : Nat)
  | const (n : Nat)
  /-- The address of the byte `off` of the program. -/
  | image (off : Nat)
  | un (o : Un) (a : Exp)
  | bi (o : Bi) (a b : Exp)
  | tr (o : Tr) (a b c : Exp)
  deriving DecidableEq, Repr

inductive Micro where
  | set (d : Nat) (e : Exp)
  /-- Replace the low half of a register by that of `e`. -/
  | low (d : Nat) (e : Exp)
  /-- `n` bytes from the address `a`, zero-extended. -/
  | load (d n : Nat) (a : Exp)
  /-- The `n` low bytes of `v` to the address `a`. -/
  | store (n : Nat) (a v : Exp)
  /-- A value that the manual leaves undefined. -/
  | junk (d : Nat)
  /-- If `d` holds a NaN of the kind `k`, any NaN. The manual of PTX leaves it undefined after a
  change of the sign. No processor that runs code from memory does this. -/
  | blur (k : Kind) (d : Nat)
  /-- A fault if `e` is zero. -/
  | guard (e : Exp)
  deriving DecidableEq, Repr

/-- Where the program goes after the micro-operations. The targets are offsets in the program. -/
inductive Flow where
  | next
  | jump (t : Nat)
  /-- To `t` if `c` is not zero, else to the next instruction. -/
  | branch (c : Exp) (t : Nat)
  /-- To an address. -/
  | goto (e : Exp)
  deriving DecidableEq, Repr

structure Insn where
  size : Nat
  body : List Micro
  flow : Flow
  deriving DecidableEq, Repr

/-! States and what is left open -/

structure State where
  reg : Nat → W64
  mem : Mem
  /-- The bytes that the program may read and write now. -/
  rd : Nat → Bool
  wr : Nat → Bool
  pc : W64
  /-- MXCSR or FPCR. No instruction here writes it. -/
  ctl : W64
  /-- The number of instructions so far. -/
  tick : Nat
  /-- The size of each block of `calloc` that is not free yet, by its address. This is a record for
  the contracts of `calloc` and `free`: no instruction reads or changes it. -/
  live : Nat → Option Nat := fun _ => none

structure Env where
  /-- Where the program is loaded, and its size. -/
  base : W64
  size : Nat
  /-- Whether a control word selects rounding to nearest even and keeps subnormal numbers. -/
  mode : W64 → Bool
  /-- The bits of a NaN result, for the number of the step, an operation and its operands. A value
  that is no NaN is not used. The step is there because the choice can depend on more than these
  operands: x86 computes `-(a*b)+c` but returns a NaN `a` with its own sign. -/
  nan1 : Nat → Un → W64 → W64
  nan2 : Nat → Bi → W64 → W64 → W64
  nan3 : Nat → Tr → W64 → W64 → W64 → W64
  /-- An undefined value, for the number of the step and the register. -/
  junk : Nat → Nat → W64
  /-- The outcomes of the imported function at an address. -/
  ext : W64 → State → State → Prop

/-- The result `r`, or if it is a NaN, the NaN `n`. -/
def pick (k : Kind) (n r : W64) : W64 :=
  match k with
  | .word => r
  | .d => cond (isNaN64 r && isNaN64 n) n r
  | .s => cond (isNaN32 (lo r) && isNaN32 (lo n)) (up (lo n)) r

def Un.run (E : Env) (k : Nat) (o : Un) (a : W64) : W64 :=
  cond o.free (pick o.res (E.nan1 k o a) (o.eval a)) (o.eval a)
def Bi.run (E : Env) (k : Nat) (o : Bi) (a b : W64) : W64 :=
  pick o.res (E.nan2 k o a b) (o.eval a b)
def Tr.run (E : Env) (k : Nat) (o : Tr) (a b c : W64) : W64 :=
  pick o.res (E.nan3 k o a b c) (o.eval a b c)

def Exp.eval (E : Env) (s : State) : Exp → W64
  | .reg r => s.reg r
  | .const n => BitVec.ofNat 64 n
  | .image off => E.base + BitVec.ofNat 64 off
  | .un o a => o.run E s.tick (a.eval E s)
  | .bi o a b => o.run E s.tick (a.eval E s) (b.eval E s)
  | .tr o a b c => o.run E s.tick (a.eval E s) (b.eval E s) (c.eval E s)

def State.put (s : State) (d : Nat) (v : W64) : State :=
  { s with reg := fun r => cond (Nat.beq r d) v (s.reg r) }

/-- `a` with the low half of `b`. -/
def half (a b : W64) : W64 := (a &&& 0xffffffff00000000#64) ||| (b &&& 0xffffffff#64)

/-! Steps -/

/-- One micro-operation, `none` for a fault. -/
def Micro.exec (E : Env) (s : State) : Micro → Option State
  | .set d e => some (s.put d (e.eval E s))
  | .low d e => some (s.put d (half (s.reg d) (e.eval E s)))
  | .load d n a =>
    let p := (a.eval E s).toNat
    cond (allowed s.rd p n) (some (s.put d (BitVec.ofNat 64 (s.mem.read p n)))) none
  | .store n a v =>
    let p := (a.eval E s).toNat
    cond (allowed s.wr p n) (some { s with mem := s.mem.write p n (v.eval E s).toNat }) none
  | .junk d => some (s.put d (E.junk s.tick d))
  | .blur k d => some (s.put d (pick k (E.junk s.tick d) (s.reg d)))
  | .guard e => cond (e.eval E s == 0#64) none (some s)

def execAll (E : Env) : List Micro → State → Option State
  | [], s => some s
  | m::ms, s => match m.exec E s with
    | none => none
    | some t => execAll E ms t

def Flow.target (E : Env) (s : State) (size : Nat) : Flow → W64
  | .next => s.pc + BitVec.ofNat 64 size
  | .jump t => E.base + BitVec.ofNat 64 t
  | .branch c t => cond (c.eval E s == 0#64) (s.pc + BitVec.ofNat 64 size)
      (E.base + BitVec.ofNat 64 t)
  | .goto e => e.eval E s

def Insn.exec (E : Env) (i : Insn) (s : State) : Option State :=
  match execAll E i.body s with
  | none => none
  | some t => some { t with pc := i.flow.target E t i.size, tick := t.tick + 1 }

/-- A decoder gets the bytes from the program counter on and the offset of the instruction in the
program, which the targets of its jumps and its addresses need. -/
abbrev Decoder := (Nat → Nat) → Nat → Option Insn

/-- The first 16 bytes. No instruction is longer, and a decoder sees zeros after them. -/
def window (f : Nat → Nat) (i : Nat) : Nat := cond (Nat.blt i 16) (f i) 0

/-- The instruction at the program counter. -/
def fetch (D : Decoder) (E : Env) (s : State) : Option Insn :=
  let off := (s.pc - E.base).toNat
  match D (window fun i => (s.mem (s.pc.toNat + i)).toNat) off with
  | none => none
  | some i => cond (decide (off + i.size ≤ E.size) && allowed s.rd s.pc.toNat i.size &&
      (List.range i.size).all fun j => !s.wr (s.pc.toNat + j)) (some i) none

inductive Reach (D : Decoder) (E : Env) (P : State → Prop) : State → Prop where
  | done {s} : P s → Reach D E P s
  | step {s t i} : E.mode s.ctl = true → fetch D E s = some i → i.exec E s = some t →
      Reach D E P t → Reach D E P s
  | call {s} : E.size ≤ (s.pc - E.base).toNat → (∃ t, E.ext s.pc s t) →
      (∀ t, E.ext s.pc s t → Reach D E P t) → Reach D E P s

theorem Reach.trans {D E P Q s} (h : Reach D E P s) (g : ∀ t, P t → Reach D E Q t) :
    Reach D E Q s := by
  induction h with
  | done p => exact g _ p
  | step m f x _ ih => exact .step m f x ih
  | call o e _ ih => exact .call o e ih

theorem Reach.mono {D E P Q s} (h : Reach D E P s) (g : ∀ t, P t → Q t) : Reach D E Q s :=
  h.trans fun t p => .done (g t p)

/-- A loop: a measure decreases until the end. -/
theorem Reach.loop {D E Q} {I : Nat → State → Prop}
    (h : ∀ n s, I n s → Reach D E (fun t => Q t ∨ ∃ m, m < n ∧ I m t) s) (n : Nat) (s : State)
    (i : I n s) : Reach D E Q s := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    refine (h n s i).trans fun t p => ?_
    rcases p with p | ⟨m, lt, j⟩
    · exact .done p
    · exact ih m lt t j

end AsIf.Machine
