import AsIf.X86.Core

/-!
Register-only, 32-bit operands, no prefixes. Intel SDM vol. 2 (325383-093US):
MOV 89 /r, SHR C1 /5 ib, OR 83 /1 ib (sign-extended), BT 0F BA /4 ib,
ADC/AND/CMP 81 /2 /4 /7 id, CMOVBE 0F 46 /r, RET C3. The partial decoder
rejects every other form. A block has one exit at its final RET.
-/

namespace AsIf.X86.Scalar

inductive Op where
  | mov (d src : Reg)
  | shr (d : Reg) (count : Nat)
  | orImm (d : Reg) (k : DWord)
  | bt (src : Reg) (bit : Nat)
  | adc (d : Reg) (k : DWord)
  | andImm (d : Reg) (k : DWord)
  | cmp (src : Reg) (k : DWord)
  | cmovbe (d src : Reg)
  deriving DecidableEq

def result (s : Core) (d : Reg) (v : DWord) (carry : Bool) : Core :=
  { s.write32 d v with cf := carry, zf := v == 0 }

def step (s : Core) : Op → Core
  | .mov d src => s.write32 d (s.low src)
  | .shr d count =>
    let k := count % 32
    let x := s.low d
    if k = 0 then s.write32 d x
    else result s d (x >>> k) (x.toNat.testBit (k - 1))
  | .orImm d k => result s d (s.low d ||| k) false
  | .bt src bit => { s with cf := (s.low src).toNat.testBit (bit % 32) }
  | .adc d k =>
    let sum := (s.low d).toNat + k.toNat + s.cf.toNat
    result s d (BitVec.ofNat 32 sum) (decide (sum ≥ 2^32))
  | .andImm d k => result s d (s.low d &&& k) false
  | .cmp src k =>
    let x := s.low src
    { s with cf := decide (x.toNat < k.toNat), zf := x == k }
  | .cmovbe d src => s.write32 d (if s.cf || s.zf then s.low src else s.low d)

def decodeOp : Code → Option (Op × Code)
  | op :: m :: tail => do
    if m.toNat < 192 then none
    else
      let d := rmField m
      let r := regField m
      match op.toNat, tail with
      | 0x89, t => some (.mov d r, t)
      | 0xc1, i :: t => if r = 5 then some (.shr d i.toNat, t) else none
      | 0x83, i :: t => if r = 1 then some (.orImm d (i.signExtend 32), t) else none
      | 0x81, a :: b :: c :: e :: t =>
        let k := imm32 a b c e
        match r.val with
        | 2 => some (.adc d k, t)
        | 4 => some (.andImm d k, t)
        | 7 => some (.cmp d k, t)
        | _ => none
      | _, _ => none
  | _ => none

def decodeNext : Code → Option (Op × Code)
  | op :: ext :: m :: t =>
    if op.toNat ≠ 0x0f then decodeOp (op :: ext :: m :: t)
    else if m.toNat < 192 then none
    else
      match ext.toNat, t with
      | 0xba, i :: u =>
        if regField m = 4 then some (.bt (rmField m) i.toNat, u) else none
      | 0x46, u => some (.cmovbe (regField m) (rmField m), u)
      | _, _ => none
  | bytes => decodeOp bytes

def decodeBlock : Nat → Code → Option (List Op)
  | 0, _ => none
  | _+1, [op] => if op.toNat = 0xc3 then some [] else none
  | fuel+1, bytes => do
    let (op, tail) ← decodeNext bytes
    return op :: (← decodeBlock fuel tail)

def decode (bytes : Code) := decodeBlock bytes.length bytes

def run (bytes : Code) (s : Core) : Option Core := do
  let ops ← decode bytes
  return (ops.foldl step s).ret

end AsIf.X86.Scalar
