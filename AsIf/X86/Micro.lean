import AsIf.X86.MicroRegs

/-!
A decoder from x86-64 machine code to the micro-operations of `AsIf.Machine`, for the scalar code
that Clang writes with `-march=x86-64-v3`: integer instructions with REX, BMI and VEX.128. There are
also a few forms of SSE2 without VEX.

The micro-operations are the semantics, so this file is trusted. It follows the Intel 64 and IA-32
Architectures Software Developer's Manual, volume 2 (325383), chapters 2 (formats) and 3 to 5
(instructions), and appendix A (opcode maps). A comment gives the name of the instruction there.
[The tests](../../docs/x86-micro.md) compare it with llvm-objdump and with a Zen 5 CPU.

An encoding that is not listed gives `none`. That includes LOCK, segment and address-size prefixes,
16-bit operands, `ah ch dh bh`, a REX or VEX field that the instruction ignores and that is not
zero, `VEX.vvvv` that is not 1111 where there is no such operand, `VEX.L = 1`, absolute addresses,
and reserved or ignored bits of an immediate. REX.R is the exception: where the `reg` field is a
part of the opcode, and in the long NOP, it is ignored, as the CPU does.

Not modeled: AF, the sticky flags in MXCSR, `#AC`, and the order of the two halves of a 16-byte
access. A flag that the manual calls undefined becomes `junk`. A jump, call or return to an address
that is not canonical faults on the CPU, but here it ends with that address in `pc`.

Conventions. The bytes are `c 0, c 1, ...`, and numbers are `Nat` so that the kernel evaluates them
fast. `off` is the offset of the instruction in the program. An operand of `w` bits is read as a
64-bit word with a zero upper part.
-/

namespace AsIf.X86.Micro

open AsIf.Machine

/-! ## Expressions -/

instance : Add Exp := ⟨.bi .add⟩
instance : Sub Exp := ⟨.bi .sub⟩
instance : Mul Exp := ⟨.bi .mul⟩
instance : AndOp Exp := ⟨.bi .and⟩
instance : OrOp Exp := ⟨.bi .or⟩
instance : XorOp Exp := ⟨.bi .xor⟩
instance : HShiftLeft Exp Exp Exp := ⟨.bi .shl⟩
instance : HShiftRight Exp Exp Exp := ⟨.bi .shr⟩

abbrev R (r : Nat) : Exp := .reg r
abbrev K (n : Nat) : Exp := .const n

/-- The low `w` bits, and the same with the sign of bit `w-1`. -/
def zx (w : Nat) (e : Exp) : Exp := cond (Nat.beq w 64) e (.un (.zext w) e)
def sx (w : Nat) (e : Exp) : Exp := cond (Nat.beq w 64) e (.un (.sext w) e)

/-- `a` if `c` is not zero, else `b`. -/
def sel (c a b : Exp) : Exp := .tr .sel c a b
def eq (a b : Exp) : Exp := .bi .eq a b
def ult (a b : Exp) : Exp := .bi .ult a b

/-- Negation of 0 or 1. -/
def no (e : Exp) : Exp := e ^^^ K 1

/-- The two halves of a word, each in its place. -/
def loPart (e : Exp) : Exp := zx 32 e
def hiPart (e : Exp) : Exp := e &&& K 0xffffffff00000000

/-- An address where only the low 32 bits of the registers count. In 64-bit code the upper half of a
register with an `int` can be anything, so an instruction with a 32-bit result, or with a count,
reads its registers through `zx`. -/
def lowRegs : Exp → Exp
  | .reg r => zx 32 (.reg r)
  | .bi o a b => .bi o (lowRegs a) (lowRegs b)
  | e => e

/-! ## Numbers in the code -/

/-- The 4 bytes from `p` on, lowest byte first. -/
def le4 (c : Nat → Nat) (p : Nat) : Nat :=
  c p + 256 * (c (p+1) + 256 * (c (p+2) + 256 * c (p+3)))

/-- Sign extension of `k < 64` bits to 64 bits. -/
def signed (k n : Nat) : Nat := cond (Nat.testBit n (k-1)) (n + (2^64 - 2^k)) n

/-- A signed number of 1 or 4 bytes, extended to 64 bits. -/
def simm (c : Nat → Nat) (p n : Nat) : Nat :=
  cond (Nat.beq n 1) (signed 8 (c p)) (signed 32 (le4 c p))

/-- The offset of a target: relative to the end of the instruction, modulo `2^64`. -/
def target (off size rel : Nat) : Nat := (off + size + rel) % 2^64

/-! ## Operands -/

/-- What ModR/M selects: a register number or an address. -/
inductive Opd where
  | reg (r : Nat)
  | mem (a : Exp)

/-- base + index + displacement. An address without both is refused. -/
def address (base index : Option Exp) (d : Nat) : Option Exp :=
  let plus (e : Exp) := cond (Nat.beq d 0) e (e + K d)
  match base, index with
  | some b, some i => some (plus (b + i))
  | some b, none => some (plus b)
  | none, some i => some (plus i)
  | none, none => none

/-- The operand of the ModR/M byte at `p`, with SIB and displacement (tables 2-2 and 2-3), and the
position after it. `x` and `b` are the extension bits. `imm` is the number of bytes of the
immediate that follows, because `rip` is the end of the instruction. -/
def operand (c : Nat → Nat) (off p x b imm : Nat) : Option (Opd × Nat) :=
  let md := c p / 64
  let rm := c p % 8
  -- The displacement at `q` for `mod` = 0, 1, 2.
  let finish (base index : Option Exp) (q : Nat) : Option (Opd × Nat) :=
    match md with
    | 0 => (address base index 0).map fun a => (.mem a, q)
    | 1 => (address base index (simm c q 1)).map fun a => (.mem a, q+1)
    | _ => (address base index (simm c q 4)).map fun a => (.mem a, q+4)
  cond (Nat.beq md 3) (cond (Nat.beq x 0) (some (.reg (rm + 8*b), p+1)) none) <|
  cond (Nat.beq rm 4)
    (let s := c (p+1)
     let i := s / 8 % 8 + 8*x
     let scale := s / 64
     let index : Option Exp := cond (Nat.beq i 4) none
       (some (cond (Nat.beq scale 0) (R i) (R i <<< K scale)))
     cond (Nat.beq i 4 && !Nat.beq scale 0) none <|
     cond (Nat.beq md 0 && Nat.beq (s % 8) 5)
       -- No base, and always 4 bytes of displacement.
       (cond (Nat.beq b 0) ((address none index (simm c (p+2) 4)).map fun a => (.mem a, p+6)) none)
       (finish (some (R (s % 8 + 8*b))) index (p+2))) <|
  cond (Nat.beq x 0)
    (cond (Nat.beq md 0 && Nat.beq rm 5)
      (cond (Nat.beq b 0)
        (some (.mem (.image (target off (p+5+imm) (simm c (p+1) 4))), p+5)) none)
      (finish (some (R (rm + 8*b))) none (p+1)))
    none

/-- The value of a `w`-bit operand, and the load that puts it in `t1` if it is in memory. -/
def Opd.get (w : Nat) : Opd → List Micro × Exp
  | .reg r => ([], zx w (R r))
  | .mem a => ([.load t1 (w/8) a], R t1)

/-- Write a `w`-bit value with a zero upper part. A register keeps its upper bits for 8 bits, and
gets zeros there for 32 bits (volume 1, section 3.4.1.1). -/
def setReg (w r : Nat) (v : Exp) : Micro :=
  .set r (cond (Nat.beq w 8) ((R r &&& K 0xffffffffffffff00) ||| v) v)

def Opd.put (w : Nat) (v : Exp) : Opd → List Micro
  | .reg r => [setReg w r v]
  | .mem a => [.store (w/8) a v]

/-- For 8 bits: without REX the numbers 4 to 7 are `ah ch dh bh`, which are refused, and `REX.W`
must be zero. `rex` is 0 or the REX byte. -/
def byteReg (rex w r : Nat) : Bool :=
  !Nat.beq w 8 || cond (Nat.beq rex 0) (Nat.blt r 4) (Nat.blt rex 0x48)

def Opd.ok (rex w : Nat) : Opd → Bool
  | .reg r => byteReg rex w r
  | .mem _ => !Nat.beq w 8 || Nat.blt rex 0x48

/-! ## Flags. The result is in `t0`, and `a` and `b` are operands that do not read a flag. -/

/-- PF: whether the low 8 bits of `e` have an even number of ones. Bit `n` of `0x9669` says that
for the 4-bit number `n`. -/
def parity (e : Exp) : Exp := (K 0x9669 >>> ((e ^^^ (e >>> K 4)) &&& K 15)) &&& K 1

/-- SF and PF of the result, and ZF too. -/
def setSP (w : Nat) : List Micro := [.set sf (R t0 >>> K (w-1)), .set pf (parity (R t0))]
def setZSP (w : Nat) : List Micro := .set zf (eq (R t0) (K 0)) :: setSP w

/-- OF for a sum and for a difference. -/
def ovAdd (w : Nat) (a b : Exp) : Micro :=
  .set of (((a ^^^ R t0) &&& (b ^^^ R t0)) >>> K (w-1))
def ovSub (w : Nat) (a b : Exp) : Micro :=
  .set of (((a ^^^ b) &&& (a ^^^ R t0)) >>> K (w-1))

def addFlags (w : Nat) (s a b carry : Exp) : List Micro :=
  [.set t0 (zx w s), .set cf (cond (Nat.beq w 64) (.tr .carry a b carry) (s >>> K w)),
    ovAdd w a b] ++ setZSP w

/-- `s` is `a - b`, or `a - b - CF` with `zero` from the result. Without CF, ZF is `a = b`. -/
def subFlags (w : Nat) (s a b borrow zero : Exp) : List Micro :=
  [.set t0 (zx w s), .set cf borrow, .set zf zero, ovSub w a b] ++ setSP w

/-- AND, OR, XOR and TEST clear CF and OF. -/
def logicFlags (w : Nat) (r : Exp) : List Micro :=
  [.set t0 r, .set cf (K 0), .set of (K 0)] ++ setZSP w

/-- The eight operations of the opcodes 00 to 3F and of group 1, in their order there. -/
def arith (op w : Nat) (a b : Exp) : List Micro :=
  match op with
  | 0 => addFlags w (a + b) a b (K 0)                            -- ADD
  | 1 => logicFlags w (a ||| b)                                  -- OR
  | 2 => addFlags w (a + b + R cf) a b (R cf)                    -- ADC
  | 3 => subFlags w (a - b - R cf) a b (.tr .borrow a b (R cf)) (eq (R t0) (K 0))  -- SBB
  | 4 => logicFlags w (a &&& b)                                  -- AND
  | 6 => logicFlags w (a ^^^ b)                                  -- XOR
  | _ => subFlags w (a - b) a b (ult a b) (eq a b)               -- SUB, CMP

/-- Flags that the manual leaves undefined. -/
def undefined (l : List Nat) : List Micro := l.map .junk

/-- The condition of Jcc, SETcc and CMOVcc for the low 4 bits of the opcode (appendix B.1.4.7). -/
def condition (n : Nat) : Exp :=
  let e := match n / 2 with
    | 0 => R of
    | 1 => R cf
    | 2 => R zf
    | 3 => R cf ||| R zf
    | 4 => R sf
    | 5 => R pf
    | 6 => R sf ^^^ R of
    | _ => R zf ||| (R sf ^^^ R of)
  cond (Nat.beq (n % 2) 0) e (no e)

/-! ## Integer instructions -/

/-- Shift group 2 by a constant `1 ≤ n < w`: SHL (4), SHR (5), SAR (7). CF is the last bit that
goes out. OF is defined for `n = 1` only. -/
def shiftBy (op w n : Nat) (a : Exp) : Option (List Micro) :=
  let out (k : Nat) : Micro := .set cf ((a >>> K k) &&& K 1)
  let ov (e : Exp) : Micro := cond (Nat.beq n 1) (.set of e) (.junk of)
  cond (Nat.beq n 0 || Nat.ble w n) none <|
  match op with
  | 4 => some (.set t0 (zx w (a <<< K n)) :: out (w-n) ::
      ov ((R t0 >>> K (w-1)) ^^^ R cf) :: setZSP w)
  | 5 => some (.set t0 (a >>> K n) :: out (n-1) :: ov (a >>> K (w-1)) :: setZSP w)
  | 7 => some (.set t0 (zx w (.bi .sar (sx w a) (K n))) :: out (n-1) :: ov (K 0) :: setZSP w)
  | _ => none

/-- SHLD and SHRD of `a`, filled from `b`, by the count `n < w`. A count of 0 keeps all flags, and
`fixed` says that it is not 0. OF is defined for a count of 1 only. The two shifts of `b` together
are by `w - n`. -/
def doubleShift (left fixed : Bool) (w : Nat) (a b n : Exp) : List Micro :=
  let k := R t3
  let back := K (w-1) - k
  let r := cond left ((a <<< k) ||| ((b >>> K 1) >>> back)) ((a >>> k) ||| ((b <<< K 1) <<< back))
  let out := (a >>> cond left (K w - k) (k - K 1)) &&& K 1
  let keep (f : Nat) (e : Exp) : Micro := .set f (cond fixed e (sel k e (R f)))
  [.set t3 n, .set t0 (zx w r), .junk t4, keep cf out,
    keep of (sel (eq k (K 1)) ((R t0 ^^^ a) >>> K (w-1)) (R t4)),
    keep zf (eq (R t0) (K 0)), keep sf (R t0 >>> K (w-1)), keep pf (parity (R t0))]

/-- IMUL with a truncated result. CF and OF say whether the product does not fit. -/
def imul (w : Nat) (a b : Exp) : List Micro :=
  cond (Nat.beq w 64)
    [.set t0 (a * b), .set cf (no (eq (.bi .mulhs a b) (.bi .sar (R t0) (K 63))))]
    [.set t3 (sx w a * sx w b), .set t0 (zx w (R t3)), .set cf (no (eq (sx w (R t3)) (R t3)))]
  ++ [.set of (R cf)] ++ undefined [zf, sf, pf]

/-- DIV of `rdx:rax` or `edx:eax`. The fault covers a zero divisor too. -/
def divide (w : Nat) (v : Exp) : List Micro :=
  let h := zx w (R rdx)
  let l := zx w (R rax)
  let x := cond (Nat.beq w 64) h (K 0)
  let y := cond (Nat.beq w 64) l ((h <<< K 32) ||| l)
  [.guard (ult h v), .set t0 (.tr .quot x y v), .set t3 (.tr .rem x y v),
    .set rax (R t0), .set rdx (R t3)] ++ undefined [cf, zf, sf, of, pf]

def pushValue (v : Exp) : List Micro :=
  [.store 8 (R rsp - K 8) v, .set rsp (R rsp - K 8)]

/-- The opcodes of one byte (table A-2). `p` is the position of the opcode, `rex` is 0 or the
REX byte. -/
def oneByte (c : Nat → Nat) (off p rex : Nat) : Option Insn :=
  let op := c p
  let w := cond (Nat.testBit rex 3) 64 32
  let bits := cond (Nat.beq (op % 2) 0) 8 w
  let ext := c (p+1) / 8 % 8
  let r := ext + 8 * (rex / 4 % 2)
  let rb := op % 8 + 8 * (rex % 2)
  let rm (imm : Nat) (k : Opd → Nat → Option Insn) : Option Insn :=
    match operand c off (p+1) (rex / 2 % 2) (rex % 2) imm with
    | some (o, q) => k o q
    | none => none
  -- `k` gets an operand of `w` bits, the micro-operations that load it, and its value.
  let rmv (w imm : Nat) (k : Opd → List Micro → Exp → Nat → Option Insn) : Option Insn :=
    rm imm fun o q => cond (o.ok rex w) (k o (o.get w).1 (o.get w).2 q) none
  let next (n : Nat) (l : List Micro) : Option Insn := some ⟨n, l, .next⟩
  let jcc := cond (Nat.beq rex 0) (some ⟨p+2, [], .branch (condition (op % 16))
    (target off (p+2) (simm c (p+1) 1))⟩) none
  -- ADD to CMP: all opcodes below 40.
  cond (Nat.blt op 0x40)
    (let a := op / 8
     let save (l : List Micro) := cond (Nat.beq a 7) [] l
     match op % 8 with
     | 0 | 1 => rmv bits 0 fun o l v q => cond (byteReg rex bits r)
         (next q (l ++ arith a bits v (zx bits (R r)) ++ save (o.put bits (R t0)))) none
     | 2 | 3 => rmv bits 0 fun _ l v q => cond (byteReg rex bits r)
         (next q (l ++ arith a bits (zx bits (R r)) v ++ save [setReg bits r (R t0)])) none
     | 4 => cond (Nat.beq rex 0) (next (p+2) (arith a 8 (zx 8 (R rax)) (K (c (p+1))) ++
         save [setReg 8 rax (R t0)])) none
     | 5 => cond (Nat.beq (rex % 8) 0) (next (p+5) (arith a w (zx w (R rax))
         (K (simm c (p+1) 4 % 2^w)) ++ save [setReg w rax (R t0)])) none
     | _ => none) <|
  cond (Nat.beq (op / 16) 5)
    -- PUSH and POP of a register
    (cond (Nat.beq rex 0 || Nat.beq rex 0x41)
      (next (p+1) (cond (Nat.blt op 0x58) (pushValue (R rb))
        [.load t0 8 (R rsp), .set rsp (R rsp + K 8), .set rb (R t0)])) none) <|
  cond (Nat.beq (op / 16) 7) jcc <|
  cond (Nat.beq (op / 16) 0xb)
    -- MOV of an immediate to a register
    (cond (!Nat.beq (rex / 2 % 4) 0) none <|
     cond (Nat.blt op 0xb8)
      (cond (byteReg rex 8 rb) (next (p+2) [setReg 8 rb (K (c (p+1)))]) none) <|
     cond (Nat.beq w 64) (next (p+9) [.set rb (K (le4 c (p+1) + 2^32 * le4 c (p+5)))])
      (next (p+5) [.set rb (K (le4 c (p+1)))])) <|
  match op with
  | 0x63 => cond (Nat.beq w 64)                                           -- MOVSXD
      (rmv 32 0 fun _ l v q => next q (l ++ [.set r (sx 32 v)])) none
  | 0x68 => cond (Nat.beq rex 0) (next (p+5) (pushValue (K (simm c (p+1) 4)))) none
  | 0x6a => cond (Nat.beq rex 0) (next (p+2) (pushValue (K (simm c (p+1) 1)))) none
  | 0x69 => rmv w 4 fun _ l v q => next (q+4)
      (l ++ imul w v (K (simm c q 4 % 2^w)) ++ [setReg w r (R t0)])
  | 0x6b => rmv w 1 fun _ l v q => next (q+1)
      (l ++ imul w v (K (simm c q 1 % 2^w)) ++ [setReg w r (R t0)])
  -- Group 1
  | 0x80 | 0x81 | 0x83 =>
    let n := cond (Nat.beq op 0x81) 4 1
    rmv bits n fun o l v q => next (q+n) (l ++ arith ext bits v (K (simm c q n % 2^bits)) ++
      cond (Nat.beq ext 7) [] (o.put bits (R t0)))
  | 0x84 | 0x85 => rmv bits 0 fun _ l v q => cond (byteReg rex bits r)    -- TEST
      (next q (l ++ arith 4 bits v (zx bits (R r)))) none
  | 0x88 | 0x89 => rmv bits 0 fun o _ _ q => cond (byteReg rex bits r)    -- MOV
      (next q (o.put bits (zx bits (R r)))) none
  | 0x8a | 0x8b => rmv bits 0 fun _ l v q => cond (byteReg rex bits r)
      (next q (l ++ [setReg bits r v])) none
  | 0x8d => rm 0 fun o q => match o with                                  -- LEA
    | .mem a => next q [.set r (cond (Nat.beq w 64) a (zx 32 (lowRegs a)))]
    | .reg _ => none
  | 0x90 => cond (Nat.beq rex 0) (next (p+1) []) none                     -- NOP
  | 0x98 => cond (Nat.beq rex 0x48) (next (p+1) [.set rax (sx 32 (R rax))]) none  -- CDQE
  | 0xa8 => cond (Nat.beq rex 0) (next (p+2) (arith 4 8 (zx 8 (R rax)) (K (c (p+1))))) none
  | 0xa9 => cond (Nat.beq (rex % 8) 0) (next (p+5) (arith 4 w (zx w (R rax))
      (K (simm c (p+1) 4 % 2^w)))) none
  -- Group 2: shifts
  | 0xc1 => rmv w 1 fun o l v q => match shiftBy ext w (c q) v with
    | some s => next (q+1) (l ++ s ++ o.put w (R t0))
    | none => none
  | 0xd1 => rmv w 0 fun o l v q => match shiftBy ext w 1 v with
    | some s => next q (l ++ s ++ o.put w (R t0))
    | none => none
  | 0xc3 => cond (Nat.beq rex 0)                                          -- RET
      (some ⟨p+1, [.load t0 8 (R rsp), .set rsp (R rsp + K 8)], .goto (R t0)⟩) none
  | 0xc6 | 0xc7 =>                                                        -- MOV
    let n := cond (Nat.beq bits 8) 1 4
    cond (Nat.beq ext 0) (rmv bits n fun o _ _ q => next (q+n)
      (o.put bits (K (simm c q n % 2^bits)))) none
  | 0xe8 => cond (Nat.beq rex 0) (some ⟨p+5, pushValue (.image (target off (p+5) 0)),
      .jump (target off (p+5) (simm c (p+1) 4))⟩) none                    -- CALL
  | 0xe9 => cond (Nat.beq rex 0) (some ⟨p+5, [], .jump (target off (p+5) (simm c (p+1) 4))⟩) none
  | 0xeb => cond (Nat.beq rex 0) (some ⟨p+2, [], .jump (target off (p+2) (simm c (p+1) 1))⟩) none
  -- Group 3
  | 0xf6 | 0xf7 => match ext with
    | 0 =>                                                                -- TEST
      let n := cond (Nat.beq bits 8) 1 4
      rmv bits n fun _ l v q => next (q+n) (l ++ arith 4 bits v (K (simm c q n % 2^bits)))
    | 2 => rmv bits 0 fun o l v q => next q (l ++ o.put bits (v ^^^ K (2^bits - 1)))  -- NOT
    | 3 => rmv bits 0 fun o l v q => next q                               -- NEG
        (l ++ arith 5 bits (K 0) v ++ o.put bits (R t0))
    | 6 => cond (Nat.beq bits 8) none (rmv w 0 fun _ l v q => next q (l ++ divide w v))  -- DIV
    | _ => none
  -- Groups 4 and 5. INC and DEC keep CF.
  | 0xfe | 0xff => match ext with
    | 0 => rmv bits 0 fun o l v q => next q (l ++
        [.set t0 (zx bits (v + K 1)), ovAdd bits v (K 1)] ++ setZSP bits ++ o.put bits (R t0))
    | 1 => rmv bits 0 fun o l v q => next q (l ++
        [.set t0 (zx bits (v - K 1)), ovSub bits v (K 1)] ++ setZSP bits ++ o.put bits (R t0))
    | _ => cond (Nat.beq op 0xfe || Nat.beq w 64) none <| match ext with
      | 2 => rmv 64 0 fun _ l v q => some ⟨q, l ++ [.set t0 v] ++         -- CALL
          pushValue (.image (target off q 0)), .goto (R t0)⟩
      | 4 => rmv 64 0 fun _ l v q => some ⟨q, l, .goto v⟩                 -- JMP
      | 6 => rmv 64 0 fun _ l v q => next q (l ++ pushValue v)            -- PUSH
      | _ => none
  | _ => none

/-- The opcodes after 0F (table A-3). `p` is the position of the byte after 0F. -/
def twoByte (c : Nat → Nat) (off p rex : Nat) : Option Insn :=
  let op := c p
  let w := cond (Nat.testBit rex 3) 64 32
  let ext := c (p+1) / 8 % 8
  let r := ext + 8 * (rex / 4 % 2)
  let rmv (w imm : Nat) (k : Opd → List Micro → Exp → Nat → Option Insn) : Option Insn :=
    match operand c off (p+1) (rex / 2 % 2) (rex % 2) imm with
    | some (o, q) => cond (o.ok rex w) (k o (o.get w).1 (o.get w).2 q) none
    | none => none
  let next (n : Nat) (l : List Micro) : Option Insn := some ⟨n, l, .next⟩
  let byteExt (from8 : Bool) (e : Exp → Exp) : Option Insn :=
    match operand c off (p+1) (rex / 2 % 2) (rex % 2) 0 with
    | some (o, q) =>
      let s := cond from8 8 16
      -- `REX.W` is the size of the target here, so only the number of a byte register is checked.
      cond (match o with | .reg n => !from8 || !Nat.beq rex 0 || Nat.blt n 4 | .mem _ => true)
        (next q ((o.get s).1 ++ [.set r (e (o.get s).2)])) none
    | none => none
  match op / 16 with
  | 4 => rmv w 0 fun _ l v q => next q (l ++ [.set r (sel (condition (op % 16)) v (zx w (R r)))])
  | 8 => cond (Nat.beq rex 0) (some ⟨p+5, [], .branch (condition (op % 16))
      (target off (p+5) (simm c (p+1) 4))⟩) none
  | 9 => cond (Nat.beq r 0) (rmv 8 0 fun o _ _ q => next q (o.put 8 (condition (op % 16)))) none
  | _ => match op with
    | 0x1f => cond (Nat.beq ext 0) (rmv w 0 fun _ _ _ q => next q []) none                -- NOP
    | 0xa3 => rmv w 0 fun o _ v q => match o with                                         -- BT
      | .reg _ => next q (.set cf ((v >>> (zx 32 (R r) &&& K (w-1))) &&& K 1) ::
          undefined [of, sf, pf])
      | .mem _ => none
    | 0xa4 | 0xac => rmv w 1 fun o l v q => cond (Nat.beq (c q) 0 || Nat.ble w (c q)) none
        (next (q+1) (l ++ doubleShift (Nat.beq op 0xa4) true w v (zx w (R r)) (K (c q)) ++
          o.put w (R t0)))
    | 0xa5 | 0xad => rmv w 0 fun o l v q => next q
        (l ++ doubleShift (Nat.beq op 0xa5) false w v (zx w (R r)) (zx 32 (R rcx) &&& K (w-1)) ++
          o.put w (R t0))
    | 0xaf => rmv w 0 fun _ l v q => next q (l ++ imul w (zx w (R r)) v ++ [setReg w r (R t0)])
    | 0xb6 => byteExt true id                                                             -- MOVZX
    | 0xb7 => byteExt false id
    | 0xbe => byteExt true fun v => zx w (sx 8 v)                                         -- MOVSX
    | 0xbf => byteExt false fun v => zx w (sx 16 v)
    | _ => none

/-- The number of bits 1 of a word, in `t0`: first in each 2 bits, then in 4 and in 8 bits, and then
the sum of the bytes. `popcount_eval` in Popcount.lean proves that it is that number. -/
def popcount (e : Exp) : List Micro :=
  [.set t0 e,
    .set t0 (R t0 - ((R t0 >>> K 1) &&& K 0x5555555555555555)),
    .set t0 ((R t0 &&& K 0x3333333333333333) + ((R t0 >>> K 2) &&& K 0x3333333333333333)),
    .set t0 ((R t0 + (R t0 >>> K 4)) &&& K 0x0f0f0f0f0f0f0f0f),
    .set t0 ((R t0 * K 0x0101010101010101) >>> K 56)]

/-- TZCNT, LZCNT and POPCNT: F3, REX, 0F, and the byte at `p`. -/
def countZeros (c : Nat → Nat) (off p rex : Nat) : Option Insn :=
  let w := cond (Nat.testBit rex 3) 64 32
  let r := c (p+1) / 8 % 8 + 8 * (rex / 4 % 2)
  let run (f : Nat → Un) : Option Insn :=
    match operand c off (p+1) (rex / 2 % 2) (rex % 2) 0 with
    | some (o, q) => some ⟨q, (o.get w).1 ++ [.set t0 (.un (f w) (o.get w).2),
        .set cf (eq (o.get w).2 (K 0)), .set zf (eq (R t0) (K 0))] ++ undefined [sf, of, pf] ++
        [.set r (R t0)], .next⟩
    | none => none
  match c p with
  | 0xbc => run .ctz
  | 0xbd => run .clz
  | 0xb8 => match operand c off (p+1) (rex / 2 % 2) (rex % 2) 0 with                       -- POPCNT
    | some (o, q) => some ⟨q, (o.get w).1 ++ popcount (o.get w).2 ++
        [.set zf (eq (o.get w).2 (K 0)), .set cf (K 0), .set sf (K 0), .set of (K 0),
          .set pf (K 0), .set r (R t0)], .next⟩
    | none => none
  | _ => none

/-! ## Vector registers -/

/-- Write both low lanes and clear the upper two, as every VEX.128 instruction does. `hi` must not
read lane 0 of `d`, which has its new value then. -/
def setX (d : Nat) (lo hi : Exp) : List Micro :=
  [.set (lane d 0) lo, .set (lane d 1) hi, .set (lane d 2) (K 0), .set (lane d 3) (K 0)]

/-- The same for any `hi`. -/
def setX' (d : Nat) (lo hi : Exp) : List Micro :=
  [.set t0 lo, .set (lane d 1) hi, .set (lane d 0) (R t0), .set (lane d 2) (K 0),
    .set (lane d 3) (K 0)]

/-- The result `v` of a scalar instruction of `w` bits. The other bits below 128 are those of the
register `a`. -/
def setScalar (w d a : Nat) (v : Exp) : List Micro :=
  cond (Nat.beq w 64) (setX d v (R (lane a 1)))
    [.set t0 v, .set (lane d 0) (R (lane a 0)), .low (lane d 0) (R t0),
      .set (lane d 1) (R (lane a 1)), .set (lane d 2) (K 0), .set (lane d 3) (K 0)]

/-- An xmm register or `n` = 4, 8 or 16 bytes of memory: the loads, and the two lanes. -/
def Opd.getX (n : Nat) : Opd → List Micro × Exp × Exp
  | .reg r => ([], R (lane r 0), R (lane r 1))
  | .mem a => cond (Nat.beq n 16) ([.load t1 8 a, .load t2 8 (a + K 8)], R t1, R t2)
      ([.load t1 n a], R t1, K 0)

/-- `f` on both binary32 or 32-bit parts of a lane, and of two lanes. -/
def both (f : Exp → Exp) (a : Exp) : Exp := f a ||| (f (a >>> K 32) <<< K 32)
def both2 (f : Exp → Exp → Exp) (a b : Exp) : Exp :=
  f a b ||| (f (a >>> K 32) (b >>> K 32) <<< K 32)

/-- The 32-bit part `k` of the lanes `lo` and `hi`. -/
def dword (lo hi : Exp) (k : Nat) : Exp :=
  let l := cond (Nat.blt k 2) lo hi
  cond (Nat.beq (k % 2) 0) (loPart l) (l >>> K 32)

/-- A lane with the low part from `b` if bit 0 of `m` is set, and the high part if bit 1 is. -/
def blend (m : Nat) (a b : Exp) : Exp :=
  match m with
  | 0 => a
  | 1 => hiPart a ||| loPart b
  | 2 => hiPart b ||| loPart a
  | _ => b

/-- ADD, MUL, SUB, DIV for the opcodes 58, 59, 5C, 5E, on binary32 or binary64. -/
def floatOp (w op : Nat) : Option Bi :=
  let d := Nat.beq w 64
  match op with
  | 0x58 => some (cond d .dadd .sadd)
  | 0x59 => some (cond d .dmul .smul)
  | 0x5c => some (cond d .dsub .ssub)
  | 0x5e => some (cond d .ddiv .sdiv)
  | _ => none

/-- Comparisons, false for a NaN, and whether there is a NaN. -/
def less (w : Nat) (a b : Exp) : Exp := .bi (cond (Nat.beq w 64) .dlt .slts) a b
def lessEq (w : Nat) (a b : Exp) : Exp := .bi (cond (Nat.beq w 64) .dle .sles) a b
def unordered (w : Nat) (a b : Exp) : Exp := .bi (cond (Nat.beq w 64) .duno .suno) a b
def equal (w : Nat) (a b : Exp) : Exp := .bi (cond (Nat.beq w 64) .deq .seqs) a b

/-- CMPSD and CMPSS, predicates 0 to 7 (table 3-1): 0 or 1. -/
def predicate (w n : Nat) (a b : Exp) : Exp :=
  let e := match n % 4 with
    | 0 => equal w a b
    | 1 => less w a b
    | 2 => lessEq w a b
    | _ => unordered w a b
  cond (Nat.blt n 4) e (no e)

/-- ROUNDSD and ROUNDSS (table 4-20). Bit 2 selects the mode in MXCSR, which is nearest even here.
Bit 3 is about an exception flag. -/
def rounding (w n : Nat) : Un :=
  let d := Nat.beq w 64
  match n % 8 with
  | 1 => cond d .dfloor .sfloor
  | 2 => cond d .dceil .sceil
  | 3 => cond d .dtrunc .strunc
  | _ => cond d .drint .srint

/-- The fields of a VEX prefix, with the inverted ones restored. -/
structure Vex where
  r : Nat
  x : Nat
  b : Nat
  w : Nat
  v : Nat
  pp : Nat

/-- The map 0F with VEX. `p` is the position of the opcode. The prefix `pp` is 0 for none, 1 for
66, 2 for F3 and 3 for F2. -/
def vex0F (c : Nat → Nat) (off p : Nat) (f : Vex) : Option Insn :=
  let op := c p
  let d := c (p+1) / 8 % 8 + 8 * f.r
  let v := f.v
  let next (n : Nat) (l : List Micro) : Option Insn := some ⟨n, l, .next⟩
  let rm (imm : Nat) (k : Opd → Nat → Option Insn) : Option Insn :=
    match operand c off (p+1) f.x f.b imm with
    | some (o, q) => k o q
    | none => none
  -- `k` gets the loads and the two lanes of an operand of `n` bytes.
  let src (n imm : Nat) (k : List Micro → Exp → Exp → Nat → Option Insn) : Option Insn :=
    rm imm fun o q => k (o.getX n).1 (o.getX n).2.1 (o.getX n).2.2 q
  let v0 : Exp := R (lane v 0)
  let v1 : Exp := R (lane v 1)
  let d0 : Exp := R (lane d 0)
  let d1 : Exp := R (lane d 1)
  -- No register in VEX.vvvv.
  let two (e : Option Insn) : Option Insn := cond (Nat.beq v 0) e none
  -- `VEX.W` = 0 where the instruction ignores it.
  let w0 (e : Option Insn) : Option Insn := cond (Nat.beq f.w 0) e none
  -- The width of a scalar for F3 and F2, and of a packed number for none and 66.
  let s := cond (Nat.beq (f.pp % 2) 0) 32 64
  let scalar := Nat.ble 2 f.pp
  let aligned (a : Exp) : Micro := .guard (eq (a &&& K 15) (K 0))
  let load16 (al : Bool) : Option Insn := two <| rm 0 fun o q => match o with
    | .reg r => next q (setX d (R (lane r 0)) (R (lane r 1)))
    | .mem a => next q (cond al [aligned a] [] ++ (o.getX 16).1 ++ setX d (R t1) (R t2))
  let store16 (al : Bool) : Option Insn := two <| rm 0 fun o q => match o with
    | .reg r => next q (setX r d0 d1)
    | .mem a => next q (cond al [aligned a] [] ++ [.store 8 a d0, .store 8 (a + K 8) d1])
  let bitwise (g : Exp → Exp → Exp) : Option Insn :=
    src 16 0 fun l b0 b1 q => next q (l ++ setX d (g v0 b0) (g v1 b1))
  -- An instruction on a general register or memory of the size in `VEX.W`.
  let g := cond (Nat.beq f.w 0) 32 64
  let gpr (k : Opd → List Micro → Exp → Nat → Option Insn) : Option Insn :=
    rm 0 fun o q => k o (o.get g).1 (o.get g).2 q
  match op with
  | 0x2a => cond scalar (gpr fun _ l b q => next q (l ++ setScalar s d v                 -- CVTSI2SD
      (.un (cond (Nat.beq s 64) (.i2d g) (.i2s g)) b))) none
  | 0x2c => cond scalar (two <| src (s/8) 0 fun l b _ q => next q (l ++                 -- CVTTSD2SI
      [.set d (.un (cond (Nat.beq s 64) (.d2iX g) (.s2iX g)) b)])) none
  | 0x2d => cond scalar (two <| src (s/8) 0 fun l b _ q => next q (l ++ [.set d          -- CVTSD2SI
      (.un (cond (Nat.beq s 64) (.d2iX g) (.s2iX g)) (.un (rounding s 0) b))])) none
  | 0x6e => cond (Nat.beq f.pp 1) (two <| gpr fun _ l b q =>                              -- MOVD
      next q (l ++ setX d b (K 0))) none
  | 0x7e => match f.pp with
    | 1 => two <| gpr fun o _ _ q => next q (o.put g (zx g d0))                           -- MOVD
    | 2 => w0 <| two <| src 8 0 fun l b _ q => next q (l ++ setX d b (K 0))               -- MOVQ
    | _ => none
  | _ => w0 <| match op with
    | 0x10 => cond scalar (rm 0 fun o q => match o with                                   -- MOVSD
        | .reg r => next q (setScalar s d v (R (lane r 0)))
        | .mem a => two (next q (.load t1 (s/8) a :: setX d (R t1) (K 0))))
        (load16 false)                                                                    -- MOVUPS
    | 0x11 => cond scalar (rm 0 fun o q => match o with
        | .reg r => next q (setScalar s r v d0)
        | .mem a => two (next q [.store (s/8) a d0])) (store16 false)
    | 0x12 => cond (Nat.beq f.pp 3) (two <| src 8 0 fun l b _ q =>                        -- MOVDDUP
        next q (l ++ [.set t0 b] ++ setX d (R t0) (R t0))) none
    | 0x13 => cond scalar none <| two <| rm 0 fun o q => match o with                     -- MOVLPS
      | .mem a => next q [.store 8 a d0]
      | .reg _ => none
    | 0x14 => cond scalar none <| src 16 0 fun l b0 _ q => next q (l ++                  -- UNPCKLPS
        cond (Nat.beq s 64) (setX' d v0 b0)
          (setX' d (loPart v0 ||| (b0 <<< K 32)) ((v0 >>> K 32) ||| hiPart b0)))
    | 0x16 => cond (Nat.beq f.pp 2) (two <| src 16 0 fun l b0 b1 q =>                    -- MOVSHDUP
        let dup (e : Exp) := hiPart e ||| (e >>> K 32)
        next q (l ++ setX d (dup b0) (dup b1))) none
    | 0x28 => cond scalar none (load16 true)                                              -- MOVAPS
    | 0x29 => cond scalar none (store16 true)
    | 0x2e | 0x2f => cond scalar none <| two <| src (s/8) 0 fun l b _ q => next q         -- UCOMISD
        -- Unordered sets ZF, PF and CF. Equal sets ZF, and less sets CF.
        (l ++ [.set zf (no (less s d0 b ||| less s b d0)), .set pf (unordered s d0 b),
          .set cf (no (lessEq s b d0)), .set of (K 0), .set sf (K 0)])
    | 0x50 => cond scalar none <| two <| rm 0 fun o q => match o with                    -- MOVMSKPD
      | .reg r =>
        let a0 := R (lane r 0)
        let a1 := R (lane r 1)
        next q [.set d (cond (Nat.beq s 64) ((a0 >>> K 63) ||| ((a1 >>> K 63) <<< K 1))
          (((a0 >>> K 31) &&& K 1) ||| ((a0 >>> K 63) <<< K 1) |||
            (((a1 >>> K 31) &&& K 1) <<< K 2) ||| ((a1 >>> K 63) <<< K 3)))]
      | .mem _ => none
    | 0x51 => cond scalar (src (s/8) 0 fun l b _ q => next q (l ++ setScalar s d v        -- SQRTSD
        (.un (cond (Nat.beq s 64) .dsqrt .ssqrt) b))) none
    | 0x54 => cond scalar none (bitwise fun a b => a &&& b)                               -- ANDPD
    | 0x55 => cond scalar none (bitwise fun a b => (a ^^^ K (2^64-1)) &&& b)              -- ANDNPD
    | 0x56 => cond scalar none (bitwise fun a b => a ||| b)                               -- ORPD
    | 0x57 => cond scalar none (bitwise fun a b => a ^^^ b)                               -- XORPD
    | 0x58 | 0x59 | 0x5c | 0x5e => match floatOp s op with                              -- ADDSD ...
      | some o => cond scalar
          (src (s/8) 0 fun l b _ q => next q (l ++ setScalar s d v (.bi o v0 b)))
          (bitwise (cond (Nat.beq s 64) (.bi o) (both2 (.bi o))))
      | none => none
    | 0x5a => match f.pp with
      | 2 => src 4 0 fun l b _ q => next q (l ++ setScalar 64 d v (.un .s2d b))          -- CVTSS2SD
      | 3 => src 8 0 fun l b _ q => next q (l ++ setScalar 32 d v (.un .d2s b))          -- CVTSD2SS
      | _ => none
    | 0x5b => match f.pp with
      | 0 => two <| src 16 0 fun l b0 b1 q =>                                            -- CVTDQ2PS
          next q (l ++ setX d (both (.un (.i2s 32)) b0) (both (.un (.i2s 32)) b1))
      | 1 => two <| src 16 0 fun l b0 b1 q =>                                            -- CVTPS2DQ
          let h := both fun e => .un (.s2iX 32) (.un .srint e)
          next q (l ++ setX d (h b0) (h b1))
      | 2 => two <| src 16 0 fun l b0 b1 q =>                                           -- CVTTPS2DQ
          next q (l ++ setX d (both (.un (.s2iX 32)) b0) (both (.un (.s2iX 32)) b1))
      | _ => none
    -- MINSD and MAXSD give the second operand for a NaN and for two zeros.
    | 0x5d => cond scalar (src (s/8) 0 fun l b _ q =>
        next q (l ++ setScalar s d v (sel (less s v0 b) v0 b))) none
    | 0x5f => cond scalar (src (s/8) 0 fun l b _ q =>
        next q (l ++ setScalar s d v (sel (less s b v0) v0 b))) none
    | 0x62 => cond (Nat.beq f.pp 1) (src 16 0 fun l b0 _ q => next q (l ++              -- PUNPCKLDQ
        setX' d (loPart v0 ||| (b0 <<< K 32)) ((v0 >>> K 32) ||| hiPart b0))) none
    | 0x6f => match f.pp with
      | 1 => load16 true                                                                  -- MOVDQA
      | 2 => load16 false                                                                 -- MOVDQU
      | _ => none
    | 0x7f => match f.pp with
      | 1 => store16 true
      | 2 => store16 false
      | _ => none
    | 0xc2 => cond scalar (src (s/8) 1 fun l b _ q => cond (Nat.blt (c q) 8)              -- CMPSD
        (next (q+1) (l ++ setScalar s d v (K 0 - predicate s (c q) v0 b))) none) none
    | 0xc6 => cond (Nat.beq f.pp 1) (src 16 1 fun l b0 b1 q => cond (Nat.blt (c q) 4)     -- SHUFPD
        (next (q+1) (l ++ setX' d (cond (Nat.beq (c q % 2) 0) v0 v1)
          (cond (Nat.beq (c q / 2) 0) b0 b1))) none) none
    | 0xd6 => cond (Nat.beq f.pp 1) (two <| rm 0 fun o q => match o with                  -- MOVQ
      | .reg r => next q (setX r d0 (K 0))
      | .mem a => next q [.store 8 a d0]) none
    | 0xdb => cond (Nat.beq f.pp 1) (bitwise fun a b => a &&& b) none                     -- PAND
    | 0xdf => cond (Nat.beq f.pp 1) (bitwise fun a b => (a ^^^ K (2^64-1)) &&& b) none    -- PANDN
    | 0xeb => cond (Nat.beq f.pp 1) (bitwise fun a b => a ||| b) none                     -- POR
    | 0xef => cond (Nat.beq f.pp 1) (bitwise fun a b => a ^^^ b) none                     -- PXOR
    | _ => none

/-- The map 0F38 with VEX: BMI, broadcasts and scalar FMA. -/
def vex38 (c : Nat → Nat) (off p : Nat) (f : Vex) : Option Insn :=
  let op := c p
  let d := c (p+1) / 8 % 8 + 8 * f.r
  let next (n : Nat) (l : List Micro) : Option Insn := some ⟨n, l, .next⟩
  let rm (k : Opd → Nat → Option Insn) : Option Insn :=
    match operand c off (p+1) f.x f.b 0 with
    | some (o, q) => k o q
    | none => none
  let w := cond (Nat.beq f.w 0) 32 64
  let gpr (k : List Micro → Exp → Nat → Option Insn) : Option Insn :=
    rm fun o q => k (o.get w).1 (o.get w).2 q
  let v := zx w (R f.v)
  -- SHLX, SHRX, SARX: the count is VEX.vvvv modulo the width, and no flag changes.
  let shift (g : Exp → Exp → Exp) : Option Insn :=
    gpr fun l a q => next q (l ++ [.set d (g a (zx 32 (R f.v) &&& K (w-1)))])
  let broadcast : Option Insn := cond (Nat.beq f.pp 1 && Nat.beq f.w 0 && Nat.beq f.v 0)
    (rm fun o q => next q ((o.getX 4).1 ++ [.set t0 (loPart (o.getX 4).2.1),
      .set t0 (R t0 ||| (R t0 <<< K 32))] ++ setX d (R t0) (R t0))) none
  match op with
  | 0x18 | 0x58 => broadcast                                       -- BROADCASTSS, PBROADCASTD
  | 0xf2 => cond (Nat.beq f.pp 0) (gpr fun l b q => next q (l ++   -- ANDN
      logicFlags w ((v ^^^ K (2^w - 1)) &&& b) ++ [.junk pf, .set d (R t0)])) none
  | 0xf5 => cond (Nat.beq f.pp 0) (gpr fun l a q => next q (l ++   -- BZHI
      [.set t3 (zx 32 (R f.v) &&& K 255),
        .set t0 (sel (ult (R t3) (K w)) (a &&& ((K 1 <<< R t3) - K 1)) a),
        .set cf (no (ult (R t3) (K w))), .set of (K 0)] ++ setZSP w ++
      [.junk pf, .set d (R t0)])) none
  | 0xf6 => cond (Nat.beq f.pp 3) (gpr fun l b q => next q (l ++   -- MULX: the high part wins
      cond (Nat.beq w 64)
        [.set t0 (R rdx * b), .set t3 (.bi .mulhu (R rdx) b)]
        [.set t3 (zx 32 (R rdx) * b), .set t0 (zx 32 (R t3)), .set t3 (R t3 >>> K 32)] ++
      [.set f.v (R t0), .set d (R t3)])) none
  | 0xf7 => match f.pp with
    | 1 => shift fun a n => zx w (a <<< n)
    | 2 => shift fun a n => zx w (.bi .sar (sx w a) n)
    | 3 => shift fun a n => a >>> n
    | _ => none
  -- FMA: 9x is the form 132, Ax is 213, Bx is 231, and the digits name the operands of a*b+c.
  | _ => cond (Nat.beq f.pp 1 && Nat.ble 9 (op / 16) && Nat.ble (op / 16) 11 &&
        Nat.ble 9 (op % 16) && Nat.beq (op % 2) 1)
      (rm fun o q =>
        let x1 := R (lane d 0)
        let x2 := R (lane f.v 0)
        let x3 := (o.getX (w/8)).2.1
        let neg (n : Bool) (e : Exp) : Exp := cond n (.un (cond (Nat.beq w 64) .dneg .sneg) e) e
        let run (a b e : Exp) : Option Insn :=
          next q ((o.getX (w/8)).1 ++ setScalar w d d (.tr (cond (Nat.beq w 64) .dfma .sfma)
            (neg (Nat.testBit op 2) a) b (neg (Nat.testBit op 1) e)))
        match op / 16 with
        | 9 => run x1 x3 x2
        | 10 => run x2 x1 x3
        | _ => run x2 x3 x1)
      none

/-- The map 0F3A with VEX. All have the prefix 66 and a byte after the operand. -/
def vex3A (c : Nat → Nat) (off p : Nat) (f : Vex) : Option Insn :=
  let op := c p
  let d := c (p+1) / 8 % 8 + 8 * f.r
  let next (n : Nat) (l : List Micro) : Option Insn := some ⟨n, l, .next⟩
  let v0 : Exp := R (lane f.v 0)
  let v1 : Exp := R (lane f.v 1)
  match operand c off (p+1) f.x f.b 1 with
  | none => none
  | some (o, q) =>
    let i := c q
    let src (n : Nat) (k : List Micro → Exp → Exp → Option Insn) : Option Insn :=
      k (o.getX n).1 (o.getX n).2.1 (o.getX n).2.2
    let round (w : Nat) : Option Insn := cond (Nat.blt i 16) (src (w/8) fun l b _ =>
      next (q+1) (l ++ setScalar w d f.v (.un (rounding w i) b))) none
    let blendd : Option Insn := cond (Nat.blt i 16) (src 16 fun l b0 b1 =>
      next (q+1) (l ++ setX d (blend (i % 4) v0 b0) (blend (i / 4) v1 b1))) none
    cond (!(Nat.beq f.pp 1 && Nat.beq f.w 0)) none <| match op with
    | 0x02 | 0x0c => blendd                                        -- PBLENDD, BLENDPS
    | 0x0a => round 32                                             -- ROUNDSS
    | 0x0b => round 64                                             -- ROUNDSD
    | 0x17 => cond (Nat.beq f.v 0 && Nat.blt i 4)                  -- EXTRACTPS
        (next (q+1) (o.put 32 (dword (R (lane d 0)) (R (lane d 1)) i))) none
    | 0x21 =>                                                      -- INSERTPS
      -- Bits 7:6 select the source, 5:4 the target, and 3:0 the parts that become zero.
      let put (s : Exp) : List Micro :=
        let part (k : Nat) : Exp :=
          let a := cond (Nat.blt k 2) v0 v1
          cond (Nat.testBit i k) (K 0) <| cond (Nat.beq (i / 16 % 4) k)
            (cond (Nat.beq (k % 2) 0) s (s <<< K 32))
            (cond (Nat.beq (k % 2) 0) (loPart a) (hiPart a))
        let kept (k : Nat) := !Nat.testBit i k && !Nat.beq (i / 16 % 4) k
        let word (k : Nat) (a : Exp) : Exp := cond (kept k && kept (k+1)) a (part k ||| part (k+1))
        setX' d (word 0 v0) (word 2 v1)
      match o with
      | .reg r => next (q+1) (put (dword (R (lane r 0)) (R (lane r 1)) (i / 64)))
      | .mem a => cond (Nat.blt i 64) (next (q+1) (.load t1 4 a :: put (R t1))) none
    | 0x4a => cond (Nat.beq (i % 16) 0) (src 16 fun l b0 b1 =>     -- BLENDVPS
        let g (m a b : Exp) : Exp :=
          hiPart (sel (m >>> K 63) b a) ||| loPart (sel ((m >>> K 31) &&& K 1) b a)
        next (q+1) (l ++ setX d (g (R (lane (i / 16) 0)) v0 b0) (g (R (lane (i / 16) 1)) v1 b1)))
        none
    | 0x4b => cond (Nat.beq (i % 16) 0) (src 16 fun l b0 b1 =>     -- BLENDVPD
        let m (j : Nat) : Exp := R (lane (i / 16) j) >>> K 63
        next (q+1) (l ++ setX d (sel (m 0) b0 v0) (sel (m 1) b1 v1))) none
    | _ => none

/-! ## SSE2 without VEX

Few forms, for code that is compiled for every x86-64 CPU. Without VEX the lanes 2 and 3 of the
register keep their contents. An operand of 16 bytes in memory must be aligned, except for MOVUPD,
so the other instructions are here only between registers. -/

/-- The prefix 66, REX if `rex` is not 0, and 0F at `p`: two binary64 numbers. -/
def sse66 (c : Nat → Nat) (off p rex : Nat) : Option Insn :=
  let d := c (p+2) / 8 % 8 + 8 * (rex / 4 % 2)
  let d0 : Exp := R (lane d 0)
  let d1 : Exp := R (lane d 1)
  cond (Nat.testBit rex 3) none <|
  match operand c off (p+2) (rex / 2 % 2) (rex % 2) 0 with
  | none => none
  | some (.mem a, q) => match c (p+1) with
    | 0x10 => some ⟨q, [.load t1 8 a, .load t2 8 (a + K 8), .set (lane d 0) (R t1),      -- MOVUPD
        .set (lane d 1) (R t2)], .next⟩
    | 0x11 => some ⟨q, [.store 8 a d0, .store 8 (a + K 8) d1], .next⟩
    | _ => none
  | some (.reg r, q) =>
    -- Both lanes. Neither reads the other lane of `d`.
    let run (lo hi : Exp) : Option Insn :=
      some ⟨q, [.set (lane d 0) lo, .set (lane d 1) hi], .next⟩
    let each (o : Bi) : Option Insn := run (.bi o d0 (R (lane r 0))) (.bi o d1 (R (lane r 1)))
    match c (p+1) with
    | 0x14 => some ⟨q, [.set (lane d 1) (R (lane r 0))], .next⟩                          -- UNPCKLPD
    | 0x28 => run (R (lane r 0)) (R (lane r 1))                                          -- MOVAPD
    | 0x57 => each .xor                                                                  -- XORPD
    | 0x58 => each .dadd                                                                 -- ADDPD
    | 0x59 => each .dmul                                                                 -- MULPD
    | 0x5c => each .dsub                                                                 -- SUBPD
    | 0x5e => each .ddiv                                                                 -- DIVPD
    | _ => none

/-- The prefix F2, REX if there is one, and 0F at `p`: CVTSI2SD from a 64-bit register, which needs
REX.W and keeps lane 1, and MOVSD from memory, which clears lane 1. -/
def sseF2 (c : Nat → Nat) (off : Nat) : Option Insn :=
  let p := cond (Nat.beq (c 1 / 16) 4) 2 1
  let rex := cond (Nat.beq p 2) (c 1) 0
  let d := c (p+2) / 8 % 8 + 8 * (rex / 4 % 2)
  cond (Nat.beq (c p) 0x0f)
    (match operand c off (p+2) (rex / 2 % 2) (rex % 2) 0 with
      | none => none
      | some (o, q) => match c (p+1), Nat.testBit rex 3, o with
        | 0x2a, true, .reg r => some ⟨q, [.set (lane d 0) (.un (.i2d 64) (R r))], .next⟩  -- CVTSI2SD
        | 0x10, false, .mem a => some ⟨q, [.load (lane d 0) 8 a, .set (lane d 1) (K 0)], .next⟩
        | _, _, _ => none) none

/-! ## Prefixes -/

/-- The number of bytes 66 from `p` on, at most `n`. -/
def count66 (c : Nat → Nat) (p : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => cond (Nat.beq (c p) 0x66) (count66 c (p+1) n + 1) 0

/-- The long forms of NOP that assemblers use as padding: some bytes 66, perhaps the CS prefix 2E,
and `0F 1F /0`, or only 66 90. They do nothing. -/
def padding (c : Nat → Nat) (off : Nat) : Option Insn :=
  let n := count66 c 0 6
  cond (Nat.beq n 1 && Nat.beq (c 1) 0x90) (some ⟨2, [], .next⟩) <|
  let p := cond (Nat.beq (c n) 0x2e) (n+1) n
  cond (Nat.beq (c p) 0x0f && Nat.beq (c (p+1)) 0x1f) (twoByte c off (p+1) 0) none

/-- Legacy instructions, with REX just before the opcode (section 2.2.1), and VEX (section 2.3.5).
In 64-bit mode C4 and C5 are always VEX. -/
def decode : Decoder := fun c off =>
  let main (p rex : Nat) : Option Insn :=
    cond (Nat.beq (c p) 0x0f) (twoByte c off (p+1) rex) (oneByte c off p rex)
  let vex (map p : Nat) (f : Vex) (l : Nat) : Option Insn :=
    cond (Nat.beq l 0) (match map with
      | 1 => vex0F c off p f
      | 2 => vex38 c off p f
      | 3 => vex3A c off p f
      | _ => none) none
  let low (n : Nat) (r x b : Nat) (w : Nat) : Vex :=
    ⟨r, x, b, w, 15 - n / 8 % 16, n % 4⟩
  match c 0 with
  | 0xc5 => vex 1 2 (low (c 1) (1 - c 1 / 128) 0 0 0) (c 1 / 4 % 2)
  | 0xc4 => vex (c 1 % 32) 3
      (low (c 2) (1 - c 1 / 128) (1 - c 1 / 64 % 2) (1 - c 1 / 32 % 2) (c 2 / 128)) (c 2 / 4 % 2)
  | 0xf3 =>
    let p := cond (Nat.beq (c 1 / 16) 4) 2 1
    cond (Nat.beq (c p) 0x0f) (countZeros c off (p+1) (cond (Nat.beq p 2) (c 1) 0)) none
  | 0x66 => match padding c off with
    | some i => some i
    | none =>
      let p := cond (Nat.beq (c 1 / 16) 4) 2 1
      cond (Nat.beq (c p) 0x0f) (sse66 c off p (cond (Nat.beq p 2) (c 1) 0)) none
  | 0x2e => padding c off
  | 0xf2 => sseF2 c off
  | _ => cond (Nat.beq (c 0 / 16) 4) (main 1 (c 0)) (main 0 0)

end AsIf.X86.Micro
