import AsIf.X86.Packed

/-!
Partial x86-64 decoder. Intel SDM vol. 2, 325383-093US: §2 and the
instruction entries. No legacy prefixes, R/X/B register extensions,
SIB, RIP-relative addresses or broadcast memory sources. Only nonnegative
disp8 with Full tuple (64-byte scale), or no displacement. Only unmasked
conversions, merging masked arithmetic, and unmasked or zero-masked loads.
-/

namespace AsIf.X86.Packed

private def vvvv (p : Byte) : Reg := ⟨15 - p.toNat / 8 % 16, by omega⟩

private def vex2 (p opcode m : Byte) : Option Op := do
  guard (m.toNat ≥ 192)
  let d := regField m
  let r := rmField m
  match opcode.toNat with
  | 0x92 =>
    guard (p.toNat = 0xfb)
    return .kmovD d r
  | 0x4b =>
    guard (p.toNat ≥ 0xc0 ∧ p.toNat % 8 = 4)
    return .kunpack d (vvvv p) r
  | _ => none

private def vex3 (map p opcode m : Byte) (t : Code) : Option (Op × Code) := do
  guard (m.toNat ≥ 192)
  let d := regField m
  let r := rmField m
  match map.toNat, opcode.toNat, t with
  | 0xe1, 0x98, _ =>
    guard (p.toNat = 0xf9)
    return (.kortestD d r, t)
  | 0xe2, 0xf5, _ =>
    guard (p.toNat < 0x80 ∧ p.toNat % 8 = 0)
    return (.bzhi d r (vvvv p), t)
  | 0xe3, 0x31, i :: u =>
    guard (p.toNat = 0x79)
    return (.kshrD d r i.toNat, u)
  | _, _, _ => none

private def disp (m : Byte) (t : Code) : Option (Nat × Code) := do
  guard (rmField m ≠ rsp)
  match m.toNat / 64, t with
  | 0, _ =>
    guard (rmField m ≠ rbp)
    return (0, t)
  | 1, i :: u =>
    guard (i.toNat < 128)
    return (64 * i.toNat, u)
  | _, _ => none

private def evex (map p q opcode m : Byte) (t : Code) : Option (Op × Code) := do
  let d := regField m
  let r := rmField m
  let a := vvvv p
  let k := rmField q
  -- p: W, inverted vvvv, fixed bit, pp. q: z, L'L, b, inverted V', aaa.
  guard (q.toNat % 128 / 8 = 9)
  if m.toNat ≥ 192 then
    guard (q.toNat < 128)
    match map.toNat, opcode.toNat, p.toNat / 128, p.toNat % 8 with
    | 0xf2, 0x7b, 0, 5 =>
      guard (a = 0 ∧ k = 0)
      return (.bcW d r, t)
    | 0xf2, 0x7c, 0, 5 =>
      guard (a = 0 ∧ k = 0)
      return (.bcD d r, t)
    | 0xf2, 0x26, 1, 6 =>
      guard (k = 0)
      return (.testNW d a r, t)
    | 0xf2, 0x27, 0, 6 =>
      guard (k = 0)
      return (.testND d a r, t)
    | 0xf2, 0x72, 0, 7 =>
      guard (k = 0)
      return (.cvt2 d a r, t)
    | 0xf1, 0xfe, 0, 5 => return (.addD d a r k, t)
    | 0xf1, 0xf9, 0, 5 => return (.subW d a r k, t)
    | _, _, _, _ => none
  else
    let (off, u) ← disp m t
    match map.toNat, opcode.toNat with
    | 0xf1, 0x6f =>
      guard (p.toNat = 0x7e ∧ (q.toNat ≥ 128 ↔ k ≠ 0))
      return (.load d r off k, u)
    | 0xf1, 0x7f =>
      guard (p.toNat = 0xff ∧ q.toNat < 128)
      return (.store d r off k, u)
    | 0xf2, 0x72 =>
      guard (p.toNat < 128 ∧ p.toNat % 8 = 7 ∧ q.toNat = 0x48)
      return (.cvtMem d a r off, u)
    | _, _ => none

private def group1 (m : Byte) (x : QWord) : Option Op :=
  match (regField m).val with
  | 0 => some (.add (rmField m) x)
  | 5 => some (.sub (rmField m) x)
  | 7 => some (.cmp (rmField m) x)
  | _ => none

def nextOp : Code → Option (Op × Code)
  | [] => none
  | b :: tail => do
    match b.toNat, tail with
    | 0x48, opcode :: m :: t =>
      guard (m.toNat ≥ 192)
      match opcode.toNat, t with
      | 0x85, _ => return (.test (rmField m) (regField m), t)
      | 0x83, i :: u => return (← group1 m (i.signExtend 64), u)
      | 0x81, i :: j :: k :: l :: u => return (← group1 m ((imm32 i j k l).signExtend 64), u)
      | _, _ => none
    | 0xb8, i :: j :: k :: l :: t => return (.mov rax (imm32 i j k l), t)
    | 0xc5, p :: opcode :: t =>
      if p.toNat = 0xf8 ∧ opcode.toNat = 0x77 then return (.vzero, t)
      let m :: u := t | none
      return (← vex2 p opcode m, u)
    | 0xc4, map :: p :: opcode :: m :: t => vex3 map p opcode m t
    | 0x62, map :: p :: q :: opcode :: m :: t => evex map p q opcode m t
    | _, _ => none

private def branch (cc : Cond) (next : Nat) (rel : Int) : Option Block := do
  let target := Int.ofNat next + rel
  guard (0 ≤ target)
  return ([], .branch cc target.toNat next)

/-- Decode up to and including the first branch or RET. Derive the next
instruction's offset from the unconsumed suffix. Branches outside the
code region cannot subsequently decode a block. -/
private def block (size : Nat) : Nat → Code → Option Block
  | 0, _ | _, [] => none
  | fuel+1, b :: t => do
    match b.toNat, t with
    | 0xc3, _ => return ([], .ret)
    | 0x72, i :: u => branch .below (size - u.length) i.toInt
    | 0x73, i :: u => branch .aboveEq (size - u.length) i.toInt
    | 0x74, i :: u => branch .zero (size - u.length) i.toInt
    | 0x75, i :: u => branch .nonzero (size - u.length) i.toInt
    | 0xe9, i :: j :: k :: l :: u =>
      branch .always (size - u.length) (imm32 i j k l).toInt
    | 0x0f, ext :: i :: j :: k :: l :: u =>
      let cc ← match ext.toNat with
        | 0x84 => some Cond.zero
        | 0x85 => some Cond.nonzero
        | _ => none
      branch cc (size - u.length) (imm32 i j k l).toInt
    | _, _ =>
      let (op, rest) ← nextOp (b :: t)
      let (ops, last) ← block size fuel rest
      return (op :: ops, last)

def decodeAt (bytes : Code) (pc : Nat) : Option Block :=
  block bytes.length bytes.length (bytes.drop pc)

/-- Finite execution up to a RET, with its stack read authorized. The
terminal state here is just before the pop, performed in `Run`. -/
inductive ReachesRet (p : Permissions) (bytes : Code) : Nat → State → State → Prop
  | jump {pc s ops cc yes no t} :
    decodeAt bytes pc = some (ops, .branch cc yes no) →
    Safe p s ops →
    ReachesRet p bytes (if taken (eval s ops) cc then yes else no) (eval s ops) t →
    ReachesRet p bytes pc s t
  | done {pc s ops} :
    decodeAt bytes pc = some (ops, .ret) →
    Safe p s ops → p.stack ((eval s ops).reg rsp).toNat →
    ReachesRet p bytes pc s (eval s ops)

def Run (p : Permissions) (bytes : Code) (s t : State) : Prop :=
  ∃ u, ReachesRet p bytes 0 s u ∧ t = { u with toCore := u.ret }

theorem ReachesRet.unique {p bytes pc s t u}
    (ht : ReachesRet p bytes pc s t) (hu : ReachesRet p bytes pc s u) : t = u := by
  induction ht with
  | jump dec _ _ ih =>
    cases hu with
    | jump dec' _ more =>
      rw [dec] at dec'
      cases dec'
      exact ih more
    | done dec' _ _ => rw [dec] at dec'; cases dec'
  | done dec _ _ =>
    cases hu with
    | jump dec' _ _ => rw [dec] at dec'; cases dec'
    | done dec' _ _ => rw [dec] at dec'; cases dec'; rfl

theorem Run.unique {p bytes s t u} (ht : Run p bytes s t) (hu : Run p bytes s u) : t = u := by
  obtain ⟨_, a, rfl⟩ := ht
  obtain ⟨_, b, rfl⟩ := hu
  rw [a.unique b]

end AsIf.X86.Packed
