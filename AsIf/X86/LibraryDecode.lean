import AsIf.X86.LibraryMachine

/-!
Partial x86-64 decoder for the compiled BF16 row path. Only accept the
long-mode prefix forms we need. All VEX instructions have L=0 except
VEX.256 VEXTRACTF128. EVEX loads and arithmetic here use 512 bits with
neither a mask nor embedded rounding. The two operands of CMP and the
following signed conditional jump are consumed together.
-/

namespace AsIf.X86.Library

private def high (r : Reg) : Reg := ⟨8 + r.val%8, by omega⟩

private def vex (p op m : Byte) (t : Code) : Option (Op × Code) := do
  guard (p.toNat / 128 = 1 ∧ p.toNat % 8 < 4)
  let d := (regField m).val
  let a := 15 - p.toNat / 8 % 16
  let b := (rmField m).val
  if p.toNat = 0xfa ∧ op.toNat = 0x11 then
    guard (m.toNat < 64 ∧ b ≠ 4 ∧ b ≠ 5)
    return (.store (rmField m) d, t)
  guard (192 ≤ m.toNat)
  match p.toNat % 4, op.toNat, t with
  | 0, 0x57, _ =>
    guard (a = b)
    return (.zero d, t)
  | 0, 0x58, _ => return (.plus d a b 4, t)
  | 1, 0xc6, x :: u => return (.shufD d a b x.toNat, u)
  | 2, 0x16, _ =>
    guard (a = 0)
    return (.odds d b, t)
  | 2, 0x58, _ => return (.addS d a b, t)
  | 2, 0x5a, _ => return (.widenS d a b, t)
  | 3, 0x58, _ => return (.addD d a b, t)
  | 3, 0x5a, _ => return (.narrowS d a b, t)
  | _, _, _ => none

/-- Full-vector tuple. The SIB index is RDX, scale two. Only B can
extend a register number in the EVEX forms below. -/
private def evex (p0 p1 p2 op m : Byte) (t : Code) : Option (Op × Code) := do
  guard (p2.toNat = 0x48)
  let d := (regField m).val
  let a := 15 - p1.toNat / 8 % 16
  let b := (rmField m).val
  if 192 ≤ m.toNat then
    if p0.toNat = 0xf3 ∧ p1.toNat = 0xfd ∧ op.toNat = 0x1b then
      let x :: u := t | none
      return (.extract b d 8 x.toNat, u)
    guard (p0.toNat = 0xf1 ∧ p1.toNat % 8 = 4 ∧ p1.toNat < 128 ∧ op.toNat = 0x58)
    return (.plus d a b 16, t)
  guard (b = 4)
  let sib :: u := t | none
  guard (sib.toNat / 8 = 10)
  let (off, rest) ← match m.toNat / 64, u with
    | 0, _ => do
      guard (rmField sib ≠ rbp)
      pure (0, u)
    | 1, x :: v => do
      guard (x.toNat < 128)
      pure (64*x.toNat, v)
    | _, _ => none
  if p0.toNat = 0xf1 ∧ p1.toNat = 0x7c ∧ op.toNat = 0x10 then
    return (.load d (rmField sib) off, rest)
  guard (p0.toNat = 0xd2 ∧ p1.toNat % 8 = 6 ∧ p1.toNat < 128 ∧ op.toNat = 0x52)
  return (.pair d a (high (rmField sib)) off, rest)

def nextOp : Code → Option (Op × Code)
  | [] => none
  | x :: xs => do
    match x.toNat, xs with
    | 0x55, _ => return (.pushBP, xs)
    | 0x5d, _ => return (.popBP, xs)
    | 0x90, _ => return (.nop, xs)
    | 0x48, op :: m :: t =>
      guard (192 ≤ m.toNat)
      if op.toNat = 0x89 then return (.copy (rmField m) (regField m), t)
      guard (op.toNat = 0x63)
      return (.signed (regField m) (rmField m), t)
    | 0x31, m :: t =>
      guard (192 ≤ m.toNat ∧ regField m = rmField m)
      return (.clear (rmField m), t)
    | 0x45, op :: m :: t =>
      guard (op.toNat = 0x31 ∧ 192 ≤ m.toNat ∧ regField m = rmField m)
      return (.clear (high (rmField m)), t)
    | 0x8d, m :: off :: t =>
      guard (m.toNat/64 = 1 ∧ rmField m ≠ rsp)
      return (.lea (regField m) (rmField m) (off.signExtend 64), t)
    | 0x83, m :: i :: t =>
      guard (192 ≤ m.toNat ∧ regField m = 5)
      return (.sub (rmField m) (i.signExtend 32), t)
    | 0xc5, p :: op :: t =>
      if p.toNat = 0xf8 ∧ op.toNat = 0x77 then return (.upper, t)
      let m :: u := t | none
      vex p op m u
    | 0xc4, p :: q :: op :: m :: i :: t =>
      guard (p.toNat = 0xe3 ∧ q.toNat = 0x7d ∧ op.toNat = 0x19 ∧ 192 ≤ m.toNat)
      return (.extract (rmField m).val (regField m).val 4 i.toNat, t)
    | 0x62, p :: q :: r :: op :: m :: t => evex p q r op m t
    | _, _ => none

private def jump (size : Nat) (a : Reg) (b : Operand) (bytes : Code) : Option Block := do
  let op :: t := bytes | none
  let (cc, off, rest) ← match op.toNat, t with
    | 0x7d, i :: u => some (CC.ge, i.toInt, u)
    | 0x7e, i :: u => some (CC.le, i.toInt, u)
    | 0x0f, q :: i :: j :: k :: l :: u => do
      guard (q.toNat = 0x8d)
      pure (CC.ge, (imm32 i j k l).toInt, u)
    | _, _ => none
  let next := size - rest.length
  let target := Int.ofNat next + off
  guard (0 ≤ target)
  return ([], .branch ⟨a, b, cc⟩ target.toNat next)

private def block (size : Nat) : Nat → Code → Option Block
  | 0, _ | _, [] => none
  | n+1, b :: t => do
    if b.toNat = 0xc3 then return ([], .ret)
    if b.toNat = 0x39 then
      let m :: u := t | none
      guard (192 ≤ m.toNat)
      jump size (rmField m) (.reg (regField m)) u
    else
      if let m :: i :: u := t then
        if b.toNat = 0x83 ∧ 192 ≤ m.toNat ∧ regField m = 7 then
          return ← jump size (rmField m) (.imm (i.signExtend 32)) u
      let (op, u) ← nextOp (b :: t)
      let (ops, e) ← block size n u
      return (op :: ops, e)

def decodeAt (bytes : Code) (pc : Nat) : Option Block :=
  block bytes.length bytes.length (bytes.drop pc)

inductive Run (f : Arithmetic) (p : Permissions) (bytes : Code) : Nat → State → State → Prop
  | branch {pc s ops test yes no t} :
    decodeAt bytes pc = some (ops, .branch test yes no) →
    Safe f p s ops →
    Run f p bytes (if taken (eval f s ops) test then yes else no)
      (compare32 (eval f s ops) test) t →
    Run f p bytes pc s t
  | done {pc s ops} :
    decodeAt bytes pc = some (ops, .ret) →
    Safe f p s ops → p.stack ((eval f s ops).reg rsp).toNat →
    Run f p bytes pc s { eval f s ops with toCore := (eval f s ops).ret }

theorem Run.unique {f p bytes pc s t u}
    (ht : Run f p bytes pc s t) (hu : Run f p bytes pc s u) : t = u := by
  induction ht with
  | branch dec _ _ ih =>
    cases hu with
    | branch dec' _ more => rw [dec] at dec'; cases dec'; exact ih more
    | done dec' _ _ => rw [dec] at dec'; cases dec'
  | done dec _ _ =>
    cases hu with
    | branch dec' _ _ => rw [dec] at dec'; cases dec'
    | done dec' _ _ => rw [dec] at dec'; cases dec'; rfl

end AsIf.X86.Library
