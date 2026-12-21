/-!
Long-mode, sequential, ordinary memory projection. Register numbers follow
ModR/M, bit 0 is the least significant bit. Code is supplied separately as
bytes (no self-modification). No instruction fetch faults, virtual memory,
interrupts, CET, segmentation, or speculation. The caller must supply
backed, nonwrapping, accessible regions, including the return slot.

Only CF and ZF are tracked among the arithmetic flags. Every instruction
accepted by the scalar decoder defines or preserves both. An instruction
which reads any other arithmetic flag would require extending this model.
-/

namespace AsIf.X86

abbrev Byte := BitVec 8
abbrev Word := BitVec 16
abbrev DWord := BitVec 32
abbrev QWord := BitVec 64
abbrev Code := List Byte
abbrev Reg := Fin 16
abbrev rax : Reg := 0
abbrev rcx : Reg := 1
abbrev rdx : Reg := 2
abbrev rbx : Reg := 3
abbrev rsp : Reg := 4
abbrev rbp : Reg := 5
abbrev rsi : Reg := 6
abbrev rdi : Reg := 7

abbrev Memory := Nat → Byte

/-- Little-endian read. The byte at the lowest address contributes bits 7:0. -/
def readLE (m : Memory) (a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (m a).toNat + 256 * readLE m (a+1) n

structure Core where
  reg : Reg → QWord
  cf : Bool
  zf : Bool
  mem : Memory
  rip : QWord
  mxcsr : DWord

def Core.write (s : Core) (d : Reg) (x : QWord) : Core :=
  { s with reg := fun r => if r = d then x else s.reg r }

def Core.low (s : Core) (r : Reg) : DWord := (s.reg r).setWidth 32

def Core.write32 (s : Core) (d : Reg) (x : DWord) : Core := s.write d (x.setWidth 64)

/-- Near RET, stack address and operand size 64, no immediate. -/
def Core.ret (s : Core) : Core :=
  let a := s.reg rsp
  { s.write rsp (a + 8) with rip := BitVec.ofNat 64 (readLE s.mem a.toNat 8) }

/-- System V integer register and return obligations. Memory effects are
separate. The MXCSR equality concerns the control bits 31:6. Hardware also sets
the sticky exception bits 5:0, which the models do not track, and a callee may
change them. The models assume that exceptions are masked. -/
def Returns (s t : Core) : Prop :=
  t.reg rsp = s.reg rsp + 8 ∧
  t.rip = BitVec.ofNat 64 (readLE s.mem (s.reg rsp).toNat 8) ∧
  t.mxcsr = s.mxcsr ∧ t.reg rbx = s.reg rbx ∧ t.reg rbp = s.reg rbp ∧
  t.reg 12 = s.reg 12 ∧ t.reg 13 = s.reg 13 ∧
  t.reg 14 = s.reg 14 ∧ t.reg 15 = s.reg 15

def imm32 (a b c d : Byte) : DWord :=
  BitVec.ofNat 32 (a.toNat + 256 * (b.toNat + 256 * (c.toNat + 256 * d.toNat)))

def regField (x : Byte) : Reg := ⟨x.toNat / 8 % 8, by omega⟩
def rmField (x : Byte) : Reg := ⟨x.toNat % 8, by omega⟩

end AsIf.X86
