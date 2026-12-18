import AsIf.X86.DotMachine

/-!
Long-mode decoder for the dot kernel. Intel SDM vol. 2 §2, 325383-093US.
Accept only register arithmetic, unmasked EVEX, ordinary 64-bit SIB
addresses and nonnegative disp8 (full vector tuple) or disp32. The vector FP
instructions either have fixed rounding or specify RN-SAE / SAE.
-/

namespace AsIf.X86.Dot

private def gpr (high low : Nat) : Reg := ⟨8 * (high%2) + low%8, by omega⟩

private def inv (a i : Nat) := 1 - a / 2^i % 2

private def evex (p0 p1 p2 op m : Byte) (tail : Code) : Option (Op × Code) := do
  let d := 16 * inv p0.toNat 4 + 8 * inv p0.toNat 7 + (regField m).val
  let a := 16 * inv p2.toNat 3 + (15 - p1.toNat / 8 % 16)
  let b := 16 * inv p0.toNat 6 + 8 * inv p0.toNat 5 + (rmField m).val
  let map := p0.toNat % 16
  let pp := p1.toNat % 8
  let w := p1.toNat / 128
  -- z=0, no mask, b=0 with L'L=10 or b=1 with L'L=00.
  guard (p2.toNat % 8 = 0)
  let form := p2.toNat / 16
  if m.toNat < 192 then
    guard (map = 1 ∧ op.toNat = 0x10 ∧ p1.toNat = 0x7c ∧ p2.toNat = 0x48)
    guard (rmField m = 4 ∧ inv p0.toNat 6 = 0)
    let sib :: rest := tail | none
    guard (sib.toNat < 8) -- scale 1, index rax
    let base := gpr (inv p0.toNat 5) sib.toNat
    match m.toNat / 64, rest with
    | 0, _ =>
      guard (sib.toNat ≠ 5)
      return (.load d base 0, rest)
    | 1, x :: more =>
      guard (x.toNat < 128)
      return (.load d base (64 * x.toNat), more)
    | 2, i :: j :: k :: l :: more =>
      -- A full displacement is in bytes. Only disp8 scales by 64.
      guard (l.toNat < 128)
      return (.load d base (imm32 i j k l).toNat, more)
    | _, _ => none
  else
    match map, pp, w, form, op.toNat, tail with
    | 1, 4, 0, 4, 0x57, _ =>
      guard (a = b)
      return (.zero d, tail)
    | 2, 6, 0, 4, 0x52, _ => return (.dot d a b, tail)
    | 3, 5, 0, 4, 0x23, x :: u => return (.shuf4 d a b x.toNat, u)
    | 1, 4, 0, 4, 0xc6, x :: u => return (.shuf d a b x.toNat, u)
    | 1, 4, 0, 1, 0x58, _ => return (.plus d a b, tail)
    | 1, 5, 1, 1, 0x58, _ => return (.plusD d a b, tail)
    | 3, 5, 0, 4, 0x1b, x :: u =>
      guard (a = 0)
      return (.extract b d x.toNat, u)
    | 1, 4, 0, 1, 0x5a, _ =>
      guard (a = 0)
      return (.widen d b, tail)
    | 1, 5, 1, 1, 0x5a, _ =>
      guard (a = 0)
      return (.narrow d b, tail)
    | _, _, _, _, _, _ => none

def nextOp : Code → Option (Op × Code)
  | [] => none
  | h :: tail => do
    match h.toNat, tail with
    | 0x62, p0 :: p1 :: p2 :: op :: m :: t => evex p0 p1 p2 op m t
    | 0x31, m :: t =>
      guard (m.toNat = 0xc0)
      return (.clear, t)
    | r, op :: m :: sib :: t =>
      if r = 0x48 ∧ op.toNat = 5 then
        let k :: l :: u := t | none
        return (.advance ((imm32 m sib k l).signExtend 64), u)
      if r = 0x48 ∧ op.toNat = 0x83 ∧ m.toNat = 0xea then return (.sub (sib.signExtend 64), t)
      guard ((r = 0x48 ∨ r = 0x49 ∨ r = 0x4c ∨ r = 0x4d) ∧ op.toNat = 0x8d)
      guard (m.toNat < 64 ∧ rmField m = rsp ∧ sib.toNat / 8 = 10 ∧ rmField sib ≠ rbp)
      return (.lea (gpr (r/4) (m.toNat/8)) (gpr r sib.toNat), t)
    | _, _ => none

inductive Exit where
  | jnz (target next : Nat)
  | ret
  deriving DecidableEq, Repr

abbrev Block := List Op × Exit

private def block (size : Nat) : Nat → Code → Option Block
  | 0, _ | _, [] => none
  | n+1, b :: t => do
    match b.toNat, t with
    | 0xc3, _ => return ([], .ret)
    | 0x0f, op :: i :: j :: k :: l :: u =>
      guard (op.toNat = 0x85)
      let next := size - u.length
      let target := Int.ofNat next + (imm32 i j k l).toInt
      guard (0 ≤ target)
      return ([], .jnz target.toNat next)
    | _, _ =>
      let (op, u) ← nextOp (b :: t)
      let (ops, e) ← block size n u
      return (op :: ops, e)

def decodeAt (bytes : Code) (pc : Nat) : Option Block :=
  block bytes.length bytes.length (bytes.drop pc)

/-- PCs are byte offsets until RET reads the return address. -/
inductive Run (f : Arithmetic) (p : Permissions) (bytes : Code) : Nat → State → State → Prop
  | branch {pc s ops yes no t} :
    decodeAt bytes pc = some (ops, .jnz yes no) →
    Safe f p s ops →
    Run f p bytes (if (eval f s ops).zf then no else yes) (eval f s ops) t →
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
    | branch dec' _ more =>
      rw [dec] at dec'
      cases dec'
      exact ih more
    | done dec' _ _ => rw [dec] at dec'; cases dec'
  | done dec _ _ =>
    cases hu with
    | branch dec' _ _ => rw [dec] at dec'; cases dec'
    | done dec' _ _ => rw [dec] at dec'; cases dec'; rfl

end AsIf.X86.Dot
