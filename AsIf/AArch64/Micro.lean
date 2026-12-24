import AsIf.Machine.Basic

/-!
The A64 instructions that Clang emits for the scalar kernels on Apple silicon, as micro-operations.

`decode` is the semantics, so it is trusted. Each rule names the page of the Arm Architecture
Reference Manual (DDI 0487) that it follows: C6.2 has the base instructions, C7.2 the
floating-point and SIMD ones, and C4.1 the encodings. The numbers of the pages change between
issues, so the rules give their titles. A mask and a value in hexadecimal are the fixed bits of an
encoding diagram. Everything that no rule accepts is refused: reserved encodings, encodings with
unpredictable results, and pointer authentication.

Registers of the state
* 0 to 30 are X0 to X30, and 31 is SP. Register 31 as the zero register reads as the constant 0,
  and a write to it has no micro-operation.
* 32+2i and 33+2i are the low and the high 64 bits of V(i).
* 96, 97, 98 and 99 are the flags N, Z, C and V, each 0 or 1.
* 112 (a condition, a carry, a factor or an address) and 113 (a loaded value) are temporaries.
A write to a W register clears the high half, and a write to an S or D register clears the rest of
V.

What the hardware must do for this to hold
* FPCR has the bits that `mode` asks for. A NaN result has any bits (`Env.nan*`), so FPCR.DN is
  free.
* The program is loaded at a multiple of 4096 (macOS takes 16384). The first micro-operation of ADRP
  is a fault for any other address. The other instructions need a multiple of 4, or the program
  counter faults. Here `decode` only checks the offset in the program. The contracts of functions
  assume both, also for the return address (`page`, `step` and `goes` in `Machine/Contract.lean`).
* SP is a multiple of 16 when it is the base of an access, as SCTLR_EL1.SA0 demands on macOS.
  Other accesses need no alignment (SCTLR_EL1.A is 0, and the memory is normal memory).
* macOS can clear X18 at any time. The model has it as an ordinary register, so a theorem about a
  program that uses X18 means nothing. `tests/isa/arm_micro.py` checks that the image does not.

Not modeled: FPSR (sticky exceptions), and branch targets (BTI), which macOS does not check for
such a program.
-/

namespace AsIf.AArch64.Micro

open AsIf.Machine AsIf.Math64

/-- The bits of FPCR (C5.2, "FPCR, Floating-point Control Register") that must be 0.
* 0 FIZ and 24 FZ: they flush subnormal inputs, and FZ also subnormal results.
* 1 AH and 2 NEP: other results for special values, and high lanes that a scalar operation keeps.
* 8 IOE, 9 DZE, 10 OFE, 11 UFE, 12 IXE and 15 IDE: an exception would trap.
* 19 FZ16: it flushes half precision. No rule here has that format, so this one is only caution.
* 22 and 23 RMode: 0 is round to nearest, ties to even.
Free are 25 DN (it chooses the bits of a NaN result) and 26 AHP (half precision). -/
def mode (fpcr : W64) : Bool :=
  [0, 1, 2, 8, 9, 10, 11, 12, 15, 19, 22, 23, 24].all fun i => !fpcr.getLsbD i

/-! Fields. All numbers are natural numbers, and a negative one is its residue modulo `2^64`. -/

/-- `n` bits from bit `i` on. -/
def fld (w i n : Nat) : Nat := w / 2^i % 2^n

/-- Whether the bits of `mask` in `w` are those of `v`. -/
def has (w mask v : Nat) : Bool := Nat.beq (Nat.land w mask) v

/-- `SignExtend` from `n` to 64 bits. -/
def sx (n v : Nat) : Nat := cond (Nat.ble (2^(n-1)) v) (v + (2^64 - 2^n)) v

/-! Expressions -/

def bi (o : Bi) (a b : Exp) : Exp := .bi o a b
def add (a b : Exp) : Exp := .bi .add a b
def no (a : Exp) : Exp := .bi .eq a (.const 0)
/-- The other value of a comparison, which is 0 or 1. -/
def flip (a : Exp) : Exp := .bi .xor a (.const 1)
def zext (n : Nat) (a : Exp) : Exp := .un (.zext n) a
def sext (n : Nat) (a : Exp) : Exp := .un (.sext n) a
def shl (a : Exp) (k : Nat) : Exp := .bi .shl a (.const k)
def shr (a : Exp) (k : Nat) : Exp := .bi .shr a (.const k)
def sar (a : Exp) (k : Nat) : Exp := .bi .sar a (.const k)

/-- The width of a register, for the bit `sf`. -/
def width (x : Bool) : Nat := cond x 64 32
/-- A result of that width, zero-extended. -/
def fit (x : Bool) (a : Exp) : Exp := cond x a (zext 32 a)
/-- `NOT` at that width, for a zero-extended operand. -/
def inv (x : Bool) (a : Exp) : Exp := .bi .xor a (.const (2^(width x) - 1))
/-- An operand as a signed number of that width. -/
def signed (x : Bool) (a : Exp) : Exp := cond x a (sext 32 a)

/-- `X[n]` or `W[n]`, where 31 is the zero register. -/
def gpr (x : Bool) (n : Nat) : Exp := cond (Nat.beq n 31) (.const 0) (fit x (.reg n))
/-- The same where 31 is the stack pointer. -/
def gsp (x : Bool) (n : Nat) : Exp := fit x (.reg n)
/-- A write to a register, where 31 is the zero register. -/
def put (n : Nat) (a : Exp) : List Micro := cond (Nat.beq n 31) [] [.set n a]

/-- The low and the high half of `V[n]`. -/
def lane (n i : Nat) : Nat := 32 + 2*n + i
def vlo (n : Nat) : Exp := .reg (lane n 0)
def vhi (n : Nat) : Exp := .reg (lane n 1)
def vput (n : Nat) (l h : Exp) : List Micro := [.set (lane n 0) l, .set (lane n 1) h]
/-- A write to an S or D register. -/
def fput (n : Nat) (a : Exp) : List Micro := vput n a (.const 0)

/-! Flags and conditions -/

def nzcv (n z c v : Exp) : List Micro := [.set 96 n, .set 97 z, .set 98 c, .set 99 v]

/-- `ConditionHolds` (J1.3, shared/functions/system). The lowest bit negates, but not in 1111. -/
def holds (c : Nat) : Exp :=
  let e := match c / 2 with
    | 0 => .reg 97
    | 1 => .reg 98
    | 2 => .reg 96
    | 3 => .reg 99
    | 4 => bi .and (.reg 98) (no (.reg 97))
    | 5 => bi .eq (.reg 96) (.reg 99)
    | 6 => bi .and (no (.reg 97)) (bi .eq (.reg 96) (.reg 99))
    | _ => .const 1
  cond (Nat.beq (c % 2) 1 && !Nat.beq c 15) (no e) e

/-- The flags of `AddWithCarry(a, b, k)` (J1.3, shared/functions/integer), for a carry `k` of 0 or
1 and zero-extended operands. There is an overflow when `a` and `b` have the sign that the result
does not have. `add_flags_x` and `add_flags_w` below compare this with the manual. -/
def addFlags (x : Bool) (a b k : Exp) : List Micro :=
  let r := fit x (add (add a b) k)
  let top := width x - 1
  nzcv (shr r top) (no r)
    (cond x (.tr .carry a b k) (shr (add (add a b) k) 32))
    (shr (bi .and (bi .xor a r) (bi .xor b r)) top)

/-- The flags of `AddWithCarry(a, NOT(b), 1)`, for the difference `a - b`: Z is "equal" and C is
"not below". There is an overflow when `a` has another sign than `b` and than the result.
`sub_flags_x` and `sub_flags_w` prove that these are the flags of the manual. -/
def subFlags (x : Bool) (a b : Exp) : List Micro :=
  let r := fit x (bi .sub a b)
  let top := width x - 1
  nzcv (shr r top) (bi .eq a b) (flip (bi .ult a b))
    (shr (bi .and (bi .xor a b) (bi .xor a r)) top)

/-- The flags `f`, or the immediate `imm` if the condition in the temporary 112 does not hold. -/
def ifFlags (imm : Nat) (f : List Micro) : List Micro :=
  f.map fun
    | .set r e => .set r (.tr .sel (.reg 112) e (.const (fld imm (99 - r) 1)))
    | m => m

/-- C7.2, FCMP: 1000 for less, 0110 for equal, 0010 for greater, 0011 for a NaN. -/
def floatFlags (d : Bool) (a b : Exp) : List Micro :=
  cond d (nzcv (bi .dlt a b) (bi .deq a b) (flip (bi .dlt a b)) (bi .duno a b))
    (nzcv (bi .slts a b) (bi .seqs a b) (flip (bi .slts a b)) (bi .suno a b))

/-! Operands -/

/-- `ShiftReg` (J1.1, aarch64/instrs/integer/shiftreg) with an amount below the width. -/
def shifted (x : Bool) (a : Exp) (type k : Nat) : Exp :=
  cond (Nat.beq k 0) a (match type with
    | 0 => fit x (shl a k)
    | 1 => shr a k
    | 2 => fit x (sar (signed x a) k)
    | _ => fit x (bi .or (shr a k) (shl a (width x - k))))

/-- `ExtendReg` (J1.1, aarch64/instrs/extendreg) of `X[m]` or `W[m]`, to 64 bits. A 32-bit
instruction uses the low half. -/
def extended (x : Bool) (m option k : Nat) : Exp :=
  let a := gpr x m
  let e := match option with
    | 0 => zext 8 a
    | 1 => zext 16 a
    | 2 => zext 32 a
    | 4 => sext 8 a
    | 5 => sext 16 a
    | 6 => sext 32 a
    | _ => a
  cond (Nat.beq k 0) e (shl e k)

/-- `DecodeBitMasks` (J1.1, aarch64/instrs/integer/bitmasks) for a logical immediate: an element of
`2^len` bits with `s + 1` ones, rotated right by `r`, and copied to all 64 bits. -/
def bitmask (n immr imms : Nat) : Option Nat :=
  let len := Nat.log2 (64*n + (63 - imms))
  let e := 2^len
  let s := imms % e
  let r := immr % e
  let ones := 2^(s+1) - 1
  let elem := (ones / 2^r + ones % 2^r * 2^(e-r)) % 2^e
  cond (Nat.beq len 0 || Nat.beq s (e-1)) none (some (elem * ((2^64 - 1) / (2^e - 1))))

/-- `VFPExpandImm` (J1.1, shared/functions/float) for binary64 and binary32. -/
def floatImm (d : Bool) (i : Nat) : Nat :=
  cond d
    (i / 128 * 2^63 + cond (i.testBit 6) 0x3fc 0x400 * 2^52 + i % 64 * 2^48)
    (i / 128 * 2^31 + cond (i.testBit 6) 0x7c 0x80 * 2^23 + i % 64 * 2^19)

/-- `AdvSIMDExpandImm` (J1.1, shared/functions/vector) without the forms of ORR and BIC. `MVNI` is
`op = 1` with `cmode` below 1110. -/
def vectorImm (q : Bool) (op cmode i : Nat) : Option Nat :=
  let two (v : Nat) := v * (2^32 + 1)
  let neg (v : Nat) := cond (Nat.beq op 1) (2^64 - 1 - v) v
  match cmode with
  | 0 | 2 | 4 | 6 => some (neg (two (i * 2^(4*cmode))))
  | 8 | 10 => some (neg (two (i * 2^(4*(cmode-8)) * (2^16 + 1))))
  | 12 => some (neg (two (i * 2^8 + 0xff)))
  | 13 => some (neg (two (i * 2^16 + 0xffff)))
  | 14 => cond (Nat.beq op 0) (some (two (i * 0x01010101)))
      (some ((List.range 8).foldr (fun k v => v + fld i k 1 * 0xff * 2^(8*k)) 0))
  | 15 => cond (Nat.beq op 0) (some (two (floatImm false i)))
      (cond q (some (floatImm true i)) none)
  | _ => none

/-! Accesses -/

/-- `CheckSPAlignment` (J1.1, aarch64/functions/memory) for the base register `n`. -/
def checked (n : Nat) : List Micro :=
  cond (Nat.beq n 31) [.guard (no (bi .and (.reg 31) (.const 15)))] []

/-- The base register `n` plus an offset. -/
def plus (n off : Nat) : Exp := cond (Nat.beq off 0) (.reg n) (add (.reg n) (.const off))

/-- One register of `bytes` bytes and the memory from `a` on. A load to the zero register is still
an access. `v`: a SIMD register, else a general one. Registers of less than 64 bits are read
zero-extended. -/
def move (v load : Bool) (bytes t : Nat) (a : Exp) : List Micro :=
  cond v
    (cond (Nat.beq bytes 16)
      (let b := add a (.const 8)
       cond load [.load (lane t 0) 8 a, .load (lane t 1) 8 b]
         [.store 8 a (vlo t), .store 8 b (vhi t)])
      (cond load [.load (lane t 0) bytes a, .set (lane t 1) (.const 0)]
        [.store bytes a (fit (Nat.beq bytes 8) (vlo t))]))
    (cond load [.load (cond (Nat.beq t 31) 113 t) bytes a]
      [.store bytes a (gpr (Nat.beq bytes 8) t)])

/-! Results -/

def op (body : List Micro) : Option Insn := some ⟨4, body, .next⟩
def go (body : List Micro) (f : Flow) : Option Insn := some ⟨4, body, f⟩
def need (b : Bool) (i : Option Insn) : Option Insn := cond b i none

/-- The target of a branch with an offset of `n` bits, in words. -/
def target (off n v : Nat) : Nat := (off + sx (n+2) (4*v)) % 2^64

/-! The fields that most instructions have -/

def rd (w : Nat) : Nat := fld w 0 5
def rn (w : Nat) : Nat := fld w 5 5
def ra (w : Nat) : Nat := fld w 10 5
def rm (w : Nat) : Nat := fld w 16 5
/-- Bit 31, a 64-bit operation. -/
def sf (w : Nat) : Bool := w.testBit 31

/-! C4.1, Data Processing -- Immediate -/

/-- C6.2, SBFM, BFM and UBFM: a field of `s-r+1` bits from bit `r` to bit 0, or of `s+1` bits from
bit 0 to bit `width-r`. The shifts LSR, ASR and LSL (immediate) have the shorter form. -/
def bitfield (x : Bool) (opc r s d n : Nat) : Option Insn :=
  let a := gpr x n
  let old := gpr x d
  let w := width x
  let mask (len at_ : Nat) := (2^len - 1) * 2^at_
  match opc with
  | 0 => op (put d (cond (Nat.beq s (w-1)) (fit x (sar (signed x a) r))
      (cond (Nat.ble r s) (fit x (sext (s-r+1) (shr a r)))
        (fit x (shl (sext (s+1) a) (w-r))))))
  | 1 =>
    let len := cond (Nat.ble r s) (s-r+1) (s+1)
    let at_ := cond (Nat.ble r s) 0 (w-r)
    let new := cond (Nat.ble r s) (shr a r) (shl a (w-r))
    op (put d (bi .or (bi .and old (.const (2^w - 1 - mask len at_)))
      (bi .and new (.const (mask len at_)))))
  | 2 => op (put d (cond (Nat.beq s (w-1)) (shr a r)
      (cond (Nat.ble r s) (zext (s-r+1) (shr a r))
        (cond (Nat.beq (s+1) r) (fit x (shl a (w-r))) (shl (zext (s+1) a) (w-r))))))
  | _ => none

def immediate (w off : Nat) : Option Insn :=
  let x := sf w
  let d := rd w
  let n := rn w
  let opc := fld w 29 2
  -- C6.2, ADR and ADRP: an address, or that of a page of 4096 bytes.
  cond (has w 0x9f000000 0x10000000)
    (op (put d (.image ((off + sx 21 (4 * fld w 5 19 + fld w 29 2)) % 2^64)))) <|
  cond (has w 0x9f000000 0x90000000)
    (op (.guard (no (bi .and (.image 0) (.const 4095))) ::
      put d (.image ((off - off % 4096 + sx 33 (4096 * (4 * fld w 5 19 + fld w 29 2))) % 2^64)))) <|
  -- C6.2, ADD, ADDS, SUB and SUBS (immediate). Register 31 is SP, but not as the target of S.
  cond (has w 0x1f800000 0x11000000)
    (let a := gsp x n
     let b := .const (fld w 10 12 * cond (w.testBit 22) 4096 1)
     let r := fit x (bi (cond (w.testBit 30) .sub .add) a b)
     cond (w.testBit 29)
       (op (cond (w.testBit 30) (subFlags x a b) (addFlags x a b (.const 0)) ++ put d r))
       (op [.set d r])) <|
  -- C6.2, AND, ORR, EOR and ANDS (immediate). Register 31 is SP as the target without S.
  cond (has w 0x1f800000 0x12000000)
    (need (x || !w.testBit 22) <|
     match bitmask (fld w 22 1) (fld w 16 6) (fld w 10 6) with
     | none => none
     | some m =>
       let a := gpr x n
       let b := .const (m % 2^(width x))
       match opc with
       | 0 => op [.set d (bi .and a b)]
       | 1 => op [.set d (cond (Nat.beq n 31) b (bi .or a b))]
       | 2 => op [.set d (bi .xor a b)]
       | _ => let r := bi .and a b
         op (nzcv (shr r (width x - 1)) (no r) (.const 0) (.const 0) ++ put d r)) <|
  -- C6.2, MOVN, MOVZ and MOVK: 16 bits at a multiple of 16.
  cond (has w 0x1f800000 0x12800000)
    (let k := 16 * fld w 21 2
     let v := fld w 5 16 * 2^k
     let all := 2^(width x) - 1
     need (x || !w.testBit 22) <|
     match opc with
     | 0 => op (put d (.const (all - v)))
     | 2 => op (put d (.const v))
     | 3 => op (put d (bi .or (bi .and (gpr x d) (.const (all - 0xffff * 2^k))) (.const v)))
     | _ => none) <|
  -- C6.2, SBFM, BFM and UBFM. N is `sf`, and the numbers are below the width.
  cond (has w 0x1f800000 0x13000000)
    (need (cond x (w.testBit 22) (has w 0x00608000 0)) <|
     bitfield x opc (fld w 16 6) (fld w 10 6) d n) <|
  -- C6.2, EXTR: the bits from `k` on of two registers.
  cond (has w 0x7fa00000 0x13800000)
    (let k := fld w 10 6
     need (cond x (w.testBit 22) (has w 0x00408000 0)) <|
     op (put d (cond (Nat.beq k 0) (gpr x (rm w))
       (fit x (bi .or (shr (gpr x (rm w)) k) (shl (gpr x n) (width x - k)))))))
    none

/-! C4.1, Branches, Exception Generating and System instructions -/

def branches (w off : Nat) : Option Insn :=
  let next := .image ((off + 4) % 2^64)
  -- C6.2, B and BL
  cond (has w 0x7c000000 0x14000000)
    (go (cond (w.testBit 31) [.set 30 next] []) (.jump (target off 26 (fld w 0 26)))) <|
  -- C6.2, B.cond
  cond (has w 0xff000010 0x54000000)
    (go [] (.branch (holds (fld w 0 4)) (target off 19 (fld w 5 19)))) <|
  -- C6.2, CBZ and CBNZ
  cond (has w 0x7e000000 0x34000000)
    (let a := gpr (sf w) (rd w)
     go [] (.branch (cond (w.testBit 24) a (no a)) (target off 19 (fld w 5 19)))) <|
  -- C6.2, TBZ and TBNZ
  cond (has w 0x7e000000 0x36000000)
    (let a := bi .and (shr (gpr (sf w) (rd w)) (32 * fld w 31 1 + fld w 19 5)) (.const 1)
     go [] (.branch (cond (w.testBit 24) a (no a)) (target off 14 (fld w 5 14)))) <|
  -- C6.2, BR, BLR and RET. BLR reads its target before it writes X30.
  cond (has w 0xfffffc1f 0xd61f0000) (go [] (.goto (gpr true (rn w)))) <|
  cond (has w 0xfffffc1f 0xd63f0000)
    (go [.set 112 (gpr true (rn w)), .set 30 next] (.goto (.reg 112))) <|
  cond (has w 0xfffffc1f 0xd65f0000) (go [] (.goto (gpr true (rn w)))) <|
  -- C6.2, NOP. No other hint.
  cond (Nat.beq w 0xd503201f) (op []) none

/-! C4.1, Loads and Stores -/

/-- C6.2 and C7.2, LDP and STP with a signed offset. The base changes before (`pre`) or after
(`post`) the access, or not. The manual leaves open what a load of one register twice does, and a
change of a base that is also transferred. Both are refused. -/
def pair (v load pre post : Bool) (bytes imm t t2 n : Nat) : Option Insn :=
  let off := sx 64 (imm * bytes % 2^64)
  need (!(load && Nat.beq t t2)) <|
  need (!((pre || post) && !v && !Nat.beq n 31 && (Nat.beq t n || Nat.beq t2 n))) <|
  op (checked n ++ .set 112 (cond post (.reg n) (plus n off)) ::
    (move v load bytes t (.reg 112) ++ move v load bytes t2 (add (.reg 112) (.const bytes)) ++
     cond pre [.set n (.reg 112)] (cond post [.set n (plus n off)] [])))

/-- One register and the address `a`, for the fields `size` and `opc`, and then `wb`. C6.2, LDR,
LDRB, LDRH, LDRSB, LDRSH, LDRSW, STR, STRB and STRH, and C7.2, LDR and STR. PRFM is refused. -/
def single (v : Bool) (size opc t n : Nat) (a : Nat → Exp) (wb : Nat → List Micro) : Option Insn :=
  let signedLoad (long : Bool) :=
    op (checked n ++ .load 113 (2^size) (a size) ::
      (put t (fit long (sext (8 * 2^size) (.reg 113))) ++ wb size))
  match opc with
  | 0 => op (checked n ++ move v false (2^size) t (a size) ++ wb size)
  | 1 => op (checked n ++ move v true (2^size) t (a size) ++ wb size)
  | 2 => cond v (need (Nat.beq size 0) (op (checked n ++ move v false 16 t (a 4) ++ wb 4)))
      (need (!Nat.beq size 3) (signedLoad true))
  | _ => cond v (need (Nat.beq size 0) (op (checked n ++ move v true 16 t (a 4) ++ wb 4)))
      (need (Nat.ble size 1) (signedLoad false))

def memory (w off : Nat) : Option Insn :=
  let v := w.testBit 26
  let load := w.testBit 22
  let size := fld w 30 2
  let opc := fld w 22 2
  let t := rd w
  let n := rn w
  let simm := sx 9 (fld w 12 9)
  let change := need (v || Nat.beq n 31 || !Nat.beq t n)
  -- C6.2, LDR and LDRSW (literal), and C7.2, LDR (literal, SIMD&FP): an address in the program.
  -- PRFM is refused.
  cond (has w 0x3b000000 0x18000000)
    (let a := .image ((off + sx 21 (4 * fld w 5 19)) % 2^64)
     need (!Nat.beq size 3) <|
     cond v (op (move true true (4 * 2^size) t a)) <|
     cond (Nat.beq size 2) (op (.load 113 4 a :: put t (sext 32 (.reg 113)))) <|
     op (move false true (4 * 2^size) t a)) <|
  -- C6.2 and C7.2, LDP and STP. Bits 23 and 24: 01 after, 10 no change, 11 before.
  cond (has w 0x3a000000 0x28000000)
    (let kind := fld w 23 2
     let bytes := cond v (4 * 2^size) (cond (Nat.beq size 0) 4 8)
     need (cond v (!Nat.beq size 3) (Nat.beq size 0 || Nat.beq size 2)) <|
     need (!Nat.beq kind 0) <|
     pair v load (Nat.beq kind 3) (Nat.beq kind 1) bytes (sx 7 (fld w 15 7)) t (ra w) n) <|
  -- One register, with an unsigned offset in units of its size.
  cond (has w 0x3b000000 0x39000000)
    (single v size opc t n (fun s => plus n (fld w 10 12 * 2^s)) fun _ => []) <|
  -- LDUR and STUR
  cond (has w 0x3b200c00 0x38000000) (single v size opc t n (fun _ => plus n simm) fun _ => []) <|
  -- The base changes after the access, or before it.
  cond (has w 0x3b200c00 0x38000400)
    (change (single v size opc t n (fun _ => .reg n) fun _ => [.set n (plus n simm)])) <|
  cond (has w 0x3b200c00 0x38000c00)
    (change (single v size opc t n (fun _ => plus n simm) fun _ => [.set n (plus n simm)])) <|
  -- A register as the offset: UXTW, LSL, SXTW and SXTX, with the size as the shift if bit 12 is 1.
  cond (has w 0x3b204c00 0x38204800)
    (single v size opc t n
      (fun s => add (.reg n) (extended true (rm w) (fld w 13 3) (cond (w.testBit 12) s 0)))
      fun _ => []) <|
  -- C7.2, LD1R of a binary64 number to both halves. The base moves by 8 after the access.
  cond (has w 0xfffffc00 0x4ddfcc00)
    (op (checked n ++ [.load (lane t 0) 8 (.reg n), .set (lane t 1) (vlo t), .set n (plus n 8)]))
    none

/-! C4.1, Data Processing -- Register -/

def register (w : Nat) : Option Insn :=
  let x := sf w
  let d := rd w
  let n := rn w
  let m := rm w
  let k := fld w 10 6
  let opc := fld w 29 2
  let a := gpr x n
  let b := gpr x m
  let carry := .reg 112
  -- C6.2, AND, BIC, ORR, ORN, EOR, EON, ANDS and BICS (shifted register). MOV and MVN are ORR and
  -- ORN with the zero register.
  cond (has w 0x1f000000 0x0a000000)
    (need (x || Nat.ble k 31) <|
     let s := shifted x b (fld w 22 2) k
     let c := cond (w.testBit 21) (inv x s) s
     match opc with
     | 0 => op (put d (bi .and a c))
     | 1 => op (put d (cond (Nat.beq n 31) c (bi .or a c)))
     | 2 => op (put d (bi .xor a c))
     | _ => let r := bi .and a c
       op (nzcv (shr r (width x - 1)) (no r) (.const 0) (.const 0) ++ put d r)) <|
  -- C6.2, ADD, ADDS, SUB and SUBS (shifted register)
  cond (has w 0x1f200000 0x0b000000)
    (need ((x || Nat.ble k 31) && !Nat.beq (fld w 22 2) 3) <|
     let c := shifted x b (fld w 22 2) k
     let r := fit x (bi (cond (w.testBit 30) .sub .add) a c)
     let f := cond (w.testBit 30) (subFlags x a c) (addFlags x a c (.const 0))
     op (cond (w.testBit 29) f [] ++ put d r)) <|
  -- C6.2, the same (extended register). Register 31 is SP, but not as the target of S.
  cond (has w 0x1fe00000 0x0b200000)
    (need (Nat.ble (fld w 10 3) 4) <|
     let a := gsp x n
     let c := fit x (extended x m (fld w 13 3) (fld w 10 3))
     let r := fit x (bi (cond (w.testBit 30) .sub .add) a c)
     cond (w.testBit 29)
       (op (cond (w.testBit 30) (subFlags x a c) (addFlags x a c (.const 0)) ++ put d r))
       (op [.set d r])) <|
  -- C6.2, ADC, ADCS, SBC and SBCS: `AddWithCarry(a, b, C)` with `NOT(b)` for a subtraction.
  cond (has w 0x1fe0fc00 0x1a000000)
    (let c := cond (w.testBit 30) (inv x b) b
     op (.set 112 (.reg 98) :: (cond (w.testBit 29) (addFlags x a c carry) [] ++
       put d (fit x (add (add a c) carry))))) <|
  -- C6.2, CCMP and CCMN, with a register or an immediate
  cond (has w 0x3fe00410 0x3a400000)
    (let c := cond (w.testBit 11) (.const m) b
     op (.set 112 (holds (fld w 12 4)) ::
       ifFlags (fld w 0 4) (cond (w.testBit 30) (subFlags x a c) (addFlags x a c (.const 0))))) <|
  -- C6.2, CSEL, CSINC, CSINV and CSNEG
  cond (has w 0x3fe00800 0x1a800000)
    (let c := match 2 * fld w 30 1 + fld w 10 1 with
      | 0 => b
      | 1 => fit x (add b (.const 1))
      | 2 => inv x b
      | _ => fit x (bi .sub (.const 0) b)
     op (put d (.tr .sel (holds (fld w 12 4)) a c))) <|
  -- C6.2, RBIT and CLZ
  cond (has w 0x7ffffc00 0x5ac00000) (op (put d (.un (.rbit (width x)) a))) <|
  cond (has w 0x7ffffc00 0x5ac01000) (op (put d (.un (.clz (width x)) a))) <|
  -- C6.2, UDIV. A division by zero gives 0, as in `Nat`.
  cond (has w 0x7fe0fc00 0x1ac00800) (op (put d (.tr .quot (.const 0) a b))) <|
  -- C6.2, LSLV, LSRV, ASRV and RORV: the amount is modulo the width.
  cond (has w 0x7fe0f000 0x1ac02000)
    (let k := cond x b (bi .and b (.const 31))
     let e := match fld w 10 2 with
      | 0 => fit x (bi .shl a k)
      | 1 => bi .shr a k
      | 2 => fit x (bi .sar (signed x a) k)
      | _ => fit x (bi .or (bi .shr a k) (bi .shl a (bi .sub (.const (width x)) k)))
     op (put d e)) <|
  -- C6.2, MADD and MSUB
  cond (has w 0x7fe00000 0x1b000000)
    (op (put d (fit x
      (bi (cond (w.testBit 15) .sub .add) (gpr x (ra w)) (bi .mul a b))))) <|
  -- C6.2, SMADDL, SMSUBL, UMADDL and UMSUBL
  cond (has w 0xff600000 0x9b200000)
    (let e (r : Nat) := cond (w.testBit 23) (zext 32 (gpr true r)) (sext 32 (gpr true r))
     op (put d (bi (cond (w.testBit 15) .sub .add) (gpr true (ra w)) (bi .mul (e n) (e m))))) <|
  -- C6.2, SMULH and UMULH
  cond (has w 0xffe0fc00 0x9b407c00) (op (put d (bi .mulhs a b))) <|
  cond (has w 0xffe0fc00 0x9bc07c00) (op (put d (bi .mulhu a b)))
    none

/-! C4.1, Data Processing -- Scalar Floating-Point and Advanced SIMD -/

/-- C7.2, SCVTF and UCVTF: from an integer to the nearest number. -/
def fromInt (d x uns : Bool) (a : Exp) : Exp :=
  let w := width x
  .un (cond d (cond uns (.u2d w) (.i2d w)) (cond uns (.u2s w) (.i2s w))) a

/-- C7.2, the instructions of "Floating-point data-processing (1 source)". FRINTX and FRINTI round
as FPCR says, which is as FRINTN does. FRINTA, half precision, FRINT32 and FRINT64 are refused. -/
def float1 (d : Bool) (o : Nat) (a : Exp) : Option Exp :=
  match o with
  | 0 => some (fit d a)
  | 1 => some (.un (cond d .dabs .sabs) a)
  | 2 => some (.un (cond d .dneg .sneg) a)
  | 3 => some (.un (cond d .dsqrt .ssqrt) a)
  | 4 => cond d (some (.un .d2s a)) none
  | 5 => cond d none (some (.un .s2d a))
  | 8 | 14 | 15 => some (.un (cond d .drint .srint) a)
  | 9 => some (.un (cond d .dceil .sceil) a)
  | 10 => some (.un (cond d .dfloor .sfloor) a)
  | 11 => some (.un (cond d .dtrunc .strunc) a)
  | _ => none

/-- C7.2, FMUL, FDIV, FADD, FSUB and FNMUL (scalar). Minimum and maximum are refused. -/
def float2 (d : Bool) (o : Nat) (a b : Exp) : Option Exp :=
  match o with
  | 0 => some (bi (cond d .dmul .smul) a b)
  | 1 => some (bi (cond d .ddiv .sdiv) a b)
  | 2 => some (bi (cond d .dadd .sadd) a b)
  | 3 => some (bi (cond d .dsub .ssub) a b)
  | 8 => some (.un (cond d .dneg .sneg) (bi (cond d .dmul .smul) a b))
  | _ => none

/-- A 64-bit half of C7.2, AND, BIC, ORR, ORN, EOR, BSL, BIT and BIF (vector). -/
def logic (o : Nat) (d n m : Exp) : Exp :=
  let pick (c a b : Exp) := bi .or (bi .and a c) (bi .and b (inv true c))
  match o with
  | 0 => bi .and n m
  | 1 => bi .and n (inv true m)
  | 2 => bi .or n m
  | 3 => bi .or n (inv true m)
  | 4 => bi .xor n m
  | 5 => pick d n m
  | 6 => pick m n d
  | _ => pick m d n

def float (w : Nat) : Option Insn :=
  let d := rd w
  let n := rn w
  let m := rm w
  let x := sf w
  -- `ftype`: 00 is binary32, 01 is binary64, and the rules demand that bit 23 is 0.
  let dbl := w.testBit 22
  let result (e : Option Exp) := match e with
    | none => none
    | some e => op (fput d e)
  -- C7.2, FMADD, FMSUB, FNMADD and FNMSUB: `FPMulAdd(±a, ±n, m)`
  cond (has w 0xff800000 0x1f000000)
    (let neg (b : Bool) (e : Exp) := cond b (.un (cond dbl .dneg .sneg) e) e
     let o1 := w.testBit 21
     let o0 := w.testBit 15
     op (fput d (.tr (cond dbl .dfma .sfma) (neg (xor o1 o0) (vlo n)) (vlo m)
       (neg o1 (vlo (ra w)))))) <|
  -- C7.2, "Floating-point data-processing (2 source)" and "(1 source)"
  cond (has w 0xffa00c00 0x1e200800) (result (float2 dbl (fld w 12 4) (vlo n) (vlo m))) <|
  cond (has w 0xffa07c00 0x1e204000) (result (float1 dbl (fld w 15 6) (vlo n))) <|
  -- C7.2, FCMP and FCMPE, with a register or with zero
  cond (has w 0xffa0fc07 0x1e202000)
    (let zero := w.testBit 3
     need (!zero || Nat.beq m 0) <|
     op (floatFlags dbl (vlo n) (cond zero (.const 0) (vlo m)))) <|
  -- C7.2, FCCMP and FCCMPE
  cond (has w 0xffa00c00 0x1e200400)
    (op (.set 112 (holds (fld w 12 4)) :: ifFlags (fld w 0 4) (floatFlags dbl (vlo n) (vlo m)))) <|
  -- C7.2, FCSEL
  cond (has w 0xffa00c00 0x1e200c00)
    (op (fput d (.tr .sel (holds (fld w 12 4)) (fit dbl (vlo n)) (fit dbl (vlo m))))) <|
  -- C7.2, FMOV (scalar, immediate)
  cond (has w 0xffa01fe0 0x1e201000) (op (fput d (.const (floatImm dbl (fld w 13 8))))) <|
  -- C7.2, FMOV (general), between registers of one size
  cond (has w 0xfffffc00 0x1e260000 || has w 0xfffffc00 0x9e660000) (op (put d (fit x (vlo n)))) <|
  cond (has w 0xfffffc00 0x1e270000 || has w 0xfffffc00 0x9e670000) (op (fput d (gpr x n))) <|
  -- C7.2, SCVTF and UCVTF (scalar, integer)
  cond (has w 0x7fbefc00 0x1e220000) (op (fput d (fromInt dbl x (w.testBit 16) (gpr x n)))) <|
  -- C7.2, SCVTF and UCVTF (scalar, fixed-point): the integer divided by `2^k`, for `k` from 1 to
  -- the width. The product with `2^-k` is exact, as the converted integer is 0 or at least 1.
  cond (has w 0x7fbe0000 0x1e020000)
    (let k := 64 - fld w 10 6
     need (x || Nat.ble k 32) <|
     op (fput d (bi (cond dbl .dmul .smul) (fromInt dbl x (w.testBit 16) (gpr x n))
       (.const (cond dbl ((1023-k) * 2^52) ((127-k) * 2^23)))))) <|
  -- C7.2, FCVTNS, FCVTPS, FCVTMS and FCVTZS (scalar, integer): round, then the nearest number of
  -- the target. The unsigned forms are refused.
  cond (has w 0x7fa7fc00 0x1e200000)
    (match float1 dbl (8 + fld w 19 2) (vlo n) with
     | none => none
     | some e => op (put d (.un (cond dbl (.d2iA (width x)) (.s2iA (width x))) e))) <|
  -- C7.2, FABD (scalar)
  cond (has w 0xffa0fc00 0x7ea0d400)
    (op (fput d (.un (cond dbl .dabs .sabs) (bi (cond dbl .dsub .ssub) (vlo n) (vlo m))))) <|
  -- C7.2, AND, BIC, ORR, ORN, EOR, BSL, BIT and BIF (vector). MOV (vector) is ORR of a register
  -- and itself.
  cond (has w 0x9f20fc00 0x0e201c00)
    (let o := 4 * fld w 29 1 + fld w 22 2
     let q := w.testBit 30
     cond (Nat.beq o 2 && Nat.beq n m) (op (vput d (vlo n) (cond q (vhi n) (.const 0)))) <|
     op (vput d (logic o (vlo d) (vlo n) (vlo m))
       (cond q (logic o (vhi d) (vhi n) (vhi m)) (.const 0)))) <|
  -- C7.2, FNEG (vector), two binary64 numbers
  cond (has w 0xfffffc00 0x6ee0f800) (op (vput d (.un .dneg (vlo n)) (.un .dneg (vhi n)))) <|
  -- C7.2, MOVI, MVNI and FMOV (vector, immediate)
  cond (has w 0x9ff80c00 0x0f000400)
    (let q := w.testBit 30
     match vectorImm q (fld w 29 1) (fld w 12 4) (32 * fld w 16 3 + fld w 5 5) with
     | none => none
     | some i => op (vput d (.const i) (cond q (.const i) (.const 0)))) <|
  -- C7.2, FADD, FSUB and FDIV (vector), two binary64 numbers
  let each (o : Bi) : Option Insn :=
    op (vput d (bi o (vlo n) (vlo m)) (bi o (vhi n) (vhi m)))
  cond (has w 0xffe0fc00 0x4e60d400) (each .dadd) <|
  cond (has w 0xffe0fc00 0x4ee0d400) (each .dsub) <|
  cond (has w 0xffe0fc00 0x6e60fc00) (each .ddiv) <|
  -- C7.2, DUP (element), one half of V(n) twice. For n = d the half that is written first keeps its
  -- value or is not read again.
  cond (has w 0xffeffc00 0x4e080400)
    (let e := cond (w.testBit 20) (vhi n) (vlo n)
     op (vput d e e)) <|
  -- C7.2, FMLA (vector), two binary64 numbers: `FPMulAdd(d, n, m)` with one rounding.
  cond (has w 0xffe0fc00 0x4e60cc00)
    (op (vput d (.tr .dfma (vlo n) (vlo m) (vlo d)) (.tr .dfma (vhi n) (vhi m) (vhi d)))) <|
  -- C7.2, FMUL and FMLA (by element): one half of V(m) for both. It is read first, as m can be d.
  let half := cond (w.testBit 11) (vhi m) (vlo m)
  cond (has w 0xffe0f400 0x4fc09000)
    (op (.set 112 half :: vput d (bi .dmul (vlo n) (.reg 112)) (bi .dmul (vhi n) (.reg 112)))) <|
  cond (has w 0xffe0f400 0x4fc01000)
    (op (.set 112 half :: vput d (.tr .dfma (vlo n) (.reg 112) (vlo d))
      (.tr .dfma (vhi n) (.reg 112) (vhi d))))
    none

/-! The decoder -/

/-- C4.1, "A64 instruction set encoding", by the bits 25 to 28. -/
def decodeWord (w off : Nat) : Option Insn :=
  match fld w 25 4 with
  | 8 | 9 => immediate w off
  | 10 | 11 => branches w off
  | 4 | 6 | 12 | 14 => memory w off
  | 5 | 13 => register w
  | 7 | 15 => float w
  | _ => none

/-- An instruction is a little-endian word at a multiple of 4. -/
def decode : Decoder := fun b off =>
  need (Nat.beq (off % 4) 0) (decodeWord (b 0 + 256 * (b 1 + 256 * (b 2 + 256 * b 3))) off)

/-! The flags are those of the manual -/

/-- `AddWithCarry` (J1.3, shared/functions/integer): the result and the flags N, Z, C and V. -/
def addWithCarry {n : Nat} (x y : BitVec n) (c : Bool) : BitVec n × List Bool :=
  let u := x.toNat + y.toNat + c.toNat
  let s := x.toInt + y.toInt + c.toNat
  let r := BitVec.ofNat n u
  (r, [r.msb, r == 0#n, r.toNat != u, r.toInt != s])

/-- The values that micro-operations write. -/
def written (E : Env) (s : State) : List Micro → List (Nat × W64)
  | .set r e :: l => (r, e.eval E s) :: written E s l
  | _ => []

/-- The flags of a list as the registers 96 to 99. -/
def flagsOf (l : List Bool) : List (Nat × W64) := [96, 97, 98, 99].zip (l.map bit64)

theorem shr_top (w : W64) : w >>> 63 = bit64 w.msb := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.msb_eq_decide]
  have := w.isLt
  by_cases h : 2^(64-1) ≤ w.toNat <;> simp [h, bit64, Nat.shiftRight_eq_div_pow] <;> omega

theorem flip_bit (b : Bool) : bit64 b ^^^ 1#64 = bit64 (!b) := by cases b <;> rfl

/-- The sign rule for an overflow, for words of `2 * q` values as natural numbers. -/
theorem overflow_nat (q x y r c : Nat) (hx : x < 2*q) (hy : y < 2*q) (hc : c ≤ 1)
    (hr : r = (x + y + c) % (2*q)) :
    ((decide (q ≤ x) ^^ decide (q ≤ r)) && (decide (q ≤ y) ^^ decide (q ≤ r))) =
      ((if q ≤ r then (r : Int) - (2*q : Nat) else r) !=
        (if q ≤ x then (x : Int) - (2*q : Nat) else x) +
          (if q ≤ y then (y : Int) - (2*q : Nat) else y) + c) := by
  have m : (x + y + c < 2*q ∧ r = x + y + c) ∨ (2*q ≤ x + y + c ∧ r + 2*q = x + y + c) := by
    by_cases g : x + y + c < 2*q
    · exact .inl ⟨g, by rw [hr, Nat.mod_eq_of_lt g]⟩
    · refine .inr ⟨by omega, ?_⟩
      rw [hr, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  clear hr
  rw [Bool.eq_iff_iff]
  by_cases a : q ≤ x <;> by_cases b : q ≤ y <;> by_cases d : q ≤ r <;>
    simp [a, b, d, -Int.natCast_mul] <;> omega

/-- An overflow of the sum of two words and a carry, by the signs. -/
theorem overflow {n : Nat} (x y r : BitVec (n+1)) (c : Bool)
    (h : r = BitVec.ofNat (n+1) (x.toNat + y.toNat + c.toNat)) :
    ((x.msb ^^ r.msb) && (y.msb ^^ r.msb)) = (r.toInt != x.toInt + y.toInt + c.toNat) := by
  have p : 2^(n+1) = 2 * 2^n := by omega
  have := overflow_nat (2^n) x.toNat y.toNat r.toNat c.toNat (by have := x.isLt; omega)
    (by have := y.isLt; omega) (by cases c <;> decide) (by rw [h, BitVec.toNat_ofNat, p])
  simpa only [BitVec.toInt_eq_msb_cond, BitVec.msb_eq_decide, Nat.add_one_sub_one,
    decide_eq_true_eq, p] using this

theorem shr_top_w (w : W) : up w >>> 31 = bit64 w.msb := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.msb_eq_decide, up, BitVec.toNat_setWidth]
  have := w.isLt
  by_cases h : 2^(32-1) ≤ w.toNat <;> simp [h, bit64, Nat.shiftRight_eq_div_pow] <;> omega

theorem sub_sum {n : Nat} (x y : BitVec n) :
    BitVec.ofNat n (x.toNat + (~~~y).toNat + true.toNat) = x - y := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_not, BitVec.toNat_sub, Bool.toNat_true]
  have := x.isLt
  have := y.isLt
  congr 1
  omega

theorem sub_zero {n : Nat} (x y : BitVec n) : (x == y) = (x - y == 0#n) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact ⟨fun h => h ▸ BitVec.sub_self x, fun h => by
    rw [← BitVec.sub_add_cancel x y, h, BitVec.zero_add]⟩

theorem sub_carry {n : Nat} (x y : BitVec n) :
    (!x.ult y) = ((x - y).toNat != x.toNat + (~~~y).toNat + true.toNat) := by
  have := x.isLt
  have := y.isLt
  rw [Bool.eq_iff_iff, BitVec.toNat_not, BitVec.toNat_sub, Bool.toNat_true, BitVec.ult]
  by_cases h : x.toNat < y.toNat
  · rw [Nat.mod_eq_of_lt (by omega)]; simp [h]; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; simp [h]; omega

theorem sub_overflow {n : Nat} (x y : BitVec (n+1)) :
    ((x.msb ^^ y.msb) && (x.msb ^^ (x - y).msb)) =
      ((x - y).toInt != x.toInt + (~~~y).toInt + true.toNat) := by
  rw [← overflow x (~~~y) (x - y) true (sub_sum x y).symm, BitVec.msb_not]
  cases x.msb <;> cases y.msb <;> cases (x - y).msb <;> rfl

/-- The flags of SUBS, CMP and CCMP for 64 bits are those of `AddWithCarry(x, NOT(y), 1)`. -/
theorem sub_flags_x (E : Env) (s : State) (a b : Exp) :
    written E s (subFlags true a b) =
      flagsOf (addWithCarry (a.eval E s) (~~~(b.eval E s)) true).2 := by
  simp only [subFlags, nzcv, written, flagsOf, addWithCarry, fit, shr, flip, bi, width,
    Exp.eval, Bi.run, Bi.eval, pick, Bi.res, Bool.cond_true, List.map, List.zip, List.zipWith,
    BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Nat.reduceSub, sub_sum, shr_top,
    flip_bit, ← sub_zero, ← sub_carry, ← sub_overflow, BitVec.msb_and, BitVec.msb_xor]

/-- The same for 32 bits, with zero-extended operands. -/
theorem sub_flags_w (E : Env) (s : State) (a b : Exp) (x y : W) (ha : a.eval E s = up x)
    (hb : b.eval E s = up y) :
    written E s (subFlags false a b) = flagsOf (addWithCarry x (~~~y) true).2 := by
  have r : BitVec.setWidth 64 (BitVec.setWidth 32 (up x - up y)) = up (x - y) := by
    apply BitVec.eq_of_toNat_eq
    simp only [up, BitVec.toNat_setWidth, BitVec.toNat_sub]
    have := x.isLt; have := y.isLt
    omega
  have u : (up x).ult (up y) = x.ult y := by
    simp [up, BitVec.ult]
    have := x.isLt; have := y.isLt
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have e : (up x == up y) = (x == y) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
    have := congrArg (BitVec.setWidth 32) h
    simpa [up] using this
  have x3 (p q z : W) : (up p ^^^ up q) &&& (up p ^^^ up z) = up ((p ^^^ q) &&& (p ^^^ z)) := by
    simp [up]
  simp only [subFlags, nzcv, written, flagsOf, addWithCarry, fit, shr, flip, bi, width, zext,
    Exp.eval, Bi.run, Bi.eval, Un.run, Un.eval, Un.free, Un.res, pick, Bi.res, Bool.cond_false,
    List.map, List.zip, List.zipWith, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow,
    Nat.reduceSub, ha, hb, r, u, e, x3, sub_sum, shr_top_w, flip_bit, ← sub_zero, ← sub_carry,
    ← sub_overflow, BitVec.msb_and, BitVec.msb_xor, bne_self_eq_false]

theorem add_sum {n : Nat} (x y : BitVec n) (c : Bool) :
    x + y + BitVec.ofNat n c.toNat = BitVec.ofNat n (x.toNat + y.toNat + c.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, Nat.add_mod]

theorem add_carry (m x y c : Nat) (hx : x < m) (hy : y < m) (hc : c ≤ 1) :
    (x + y + c) / m = ((x + y + c) % m != x + y + c).toNat := by
  by_cases h : x + y + c < m
  · rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]; simp
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega)]
    have : (x + y + c - m != x + y + c) = true := by simp; omega
    rw [this]; rfl

theorem bit_toNat (b : Bool) : BitVec.ofNat 64 b.toNat = bit64 b := by cases b <;> rfl
theorem toNat_bit (b : Bool) : (bit64 b).toNat = b.toNat := by cases b <;> rfl

/-- The flags of ADDS, CMN, CCMN, ADCS and (with `NOT(b)` for `b`) SBCS for 64 bits. -/
theorem add_flags_x (E : Env) (s : State) (a b k : Exp) (c : Bool) (hk : k.eval E s = bit64 c) :
    written E s (addFlags true a b k) =
      flagsOf (addWithCarry (a.eval E s) (b.eval E s) c).2 := by
  have kn := toNat_bit c
  have ke : bit64 c = BitVec.ofNat 64 c.toNat := (bit_toNat c).symm
  have hc : c.toNat ≤ 1 := by cases c <;> decide
  have z (w : W64) : (w == BitVec.ofNat 64 0) = (w == 0#64) := rfl
  simp only [addFlags, nzcv, written, flagsOf, addWithCarry, fit, shr, no, add, bi, width,
    Exp.eval, Bi.run, Bi.eval, Tr.run, Tr.eval, pick, Bi.res, Tr.res, Tr.arg, Bool.cond_true,
    List.map, List.zip, List.zipWith, hk, kn]
  rw [ke, add_sum, add_carry (2^64) _ _ _ (a.eval E s).isLt (b.eval E s).isLt hc,
    bit_toNat, ← overflow _ _ _ c rfl]
  simp [shr_top, BitVec.toNat_ofNat]

/-- The same for 32 bits, with zero-extended operands. -/
theorem add_flags_w (E : Env) (s : State) (a b k : Exp) (x y : W) (c : Bool)
    (ha : a.eval E s = up x) (hb : b.eval E s = up y) (hk : k.eval E s = bit64 c) :
    written E s (addFlags false a b k) = flagsOf (addWithCarry x y c).2 := by
  have kn := toNat_bit c
  have hc : c.toNat ≤ 1 := by cases c <;> decide
  have hx := x.isLt
  have hy := y.isLt
  have t : (up x + up y + bit64 c).toNat = x.toNat + y.toNat + c.toNat := by
    simp only [up, BitVec.toNat_add, BitVec.toNat_setWidth, kn]
    omega
  have r : BitVec.setWidth 64 (BitVec.setWidth 32 (up x + up y + bit64 c)) =
      up (BitVec.ofNat 32 (x.toNat + y.toNat + c.toNat)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, t, up, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat]
  have q : (up x + up y + bit64 c) >>> 32 = bit64 ((BitVec.ofNat 32
      (x.toNat + y.toNat + c.toNat)).toNat != x.toNat + y.toNat + c.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, t, Nat.shiftRight_eq_div_pow,
      add_carry (2^32) _ _ _ hx hy hc, BitVec.toNat_ofNat, toNat_bit]
  have x3 (p q z : W) : (up p ^^^ up z) &&& (up q ^^^ up z) = up ((p ^^^ z) &&& (q ^^^ z)) := by
    simp [up]
  have e (w : W) : (up w == BitVec.ofNat 64 0) = (w == 0#32) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
    have := congrArg (BitVec.setWidth 32) h
    simpa [up] using this
  simp only [addFlags, nzcv, written, flagsOf, addWithCarry, fit, shr, no, add, bi, width, zext,
    Exp.eval, Bi.run, Bi.eval, Un.run, Un.eval, Un.free, Un.res, pick, Bi.res, Bool.cond_false,
    List.map, List.zip, List.zipWith, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow,
    Nat.reduceSub, ha, hb, hk, r, x3, shr_top_w, e, bne_self_eq_false]
  rw [← overflow _ _ _ c rfl]
  simp only [BitVec.msb_and, BitVec.msb_xor]
  simp only [BitVec.toNat_ofNat, Nat.reducePow] at q
  rw [q]

/-! The page of ADRP -/

/-- For a program at a multiple of 4096, the page of an address in the program is the image of the
page of its offset, which `immediate` takes for ADRP. -/
theorem page_image (E : Env) (h : E.base.toNat % 4096 = 0) (off : Nat) :
    BitVec.ofNat 64 ((E.base + BitVec.ofNat 64 off).toNat / 4096 * 4096) =
      E.base + BitVec.ofNat 64 (off - off % 4096) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_add]
  have := E.base.isLt
  omega

/-! Some encodings, and some that the decoder refuses -/

/-- The word `w` as bytes. -/
def bytes (w : Nat) : Nat → Nat := fun i => w / 256^i % 256

example : mode 0#64 = true := by decide +kernel
example : (List.range 32).filter (fun i => mode (1#64 <<< i)) =
    [3, 4, 5, 6, 7, 13, 14, 16, 17, 18, 20, 21, 25, 26, 27, 28, 29, 30, 31] := by decide +kernel

/-- `stp x29, x30, [sp, #-16]!` -/
example : decode (bytes 0xa9bf7bfd) 0 = some ⟨4,
    [.guard (.bi .eq (.bi .and (.reg 31) (.const 15)) (.const 0)),
     .set 112 (.bi .add (.reg 31) (.const (2^64 - 16))),
     .store 8 (.reg 112) (.reg 29),
     .store 8 (.bi .add (.reg 112) (.const 8)) (.reg 30),
     .set 31 (.reg 112)], .next⟩ := by decide +kernel
/-- `cmp x10, x11` -/
example : decode (bytes 0xeb0b015f) 0 = some ⟨4,
    [.set 96 (.bi .shr (.bi .sub (.reg 10) (.reg 11)) (.const 63)),
     .set 97 (.bi .eq (.reg 10) (.reg 11)),
     .set 98 (.bi .xor (.bi .ult (.reg 10) (.reg 11)) (.const 1)),
     .set 99 (.bi .shr (.bi .and (.bi .xor (.reg 10) (.reg 11))
       (.bi .xor (.reg 10) (.bi .sub (.reg 10) (.reg 11)))) (.const 63))], .next⟩ := by
  decide +kernel
/-- `fmsub d0, d3, d6, d0` -/
example : decode (bytes 0x1f468060) 0 = some ⟨4,
    [.set 32 (.tr .dfma (.un .dneg (.reg 38)) (.reg 44) (.reg 32)), .set 33 (.const 0)],
    .next⟩ := by decide +kernel
/-- `ldr x8, 0xc010` at 0x1d94 -/
example : decode (bytes 0x580513e8) 0x1d94 = some ⟨4, [.load 8 8 (.image 0xc010)], .next⟩ := by
  decide +kernel
/-- `b.lo` 64 bytes back -/
example : decode (bytes 0x54fffe03) 0x940 =
    some ⟨4, [], .branch (.bi .eq (.reg 98) (.const 0)) 0x900⟩ := by decide +kernel
/-- `blr x30` jumps to the old X30. -/
example : decode (bytes 0xd63f03c0) 8 =
    some ⟨4, [.set 112 (.reg 30), .set 30 (.image 12)], .goto (.reg 112)⟩ := by decide +kernel
/-- `ldr xzr, [x0]` still reads the memory, and `add xzr, x0, x1` does nothing. -/
example : decode (bytes 0xf940001f) 0 = some ⟨4, [.load 113 8 (.reg 0)], .next⟩ ∧
    decode (bytes 0x8b01001f) 0 = some ⟨4, [], .next⟩ := by decide +kernel

/-- PACIASP, AUTIASP, XPACLRI, BTI C, YIELD, RETAA, RETAB, BLRAAZ X8, BRK, SVC, `msr fpcr, x0`
and UDF. -/
example : ([0xd503233f, 0xd50323bf, 0xd50320ff, 0xd503245f, 0xd503203f, 0xd65f0bff, 0xd65f0fff,
    0xd63f091f, 0xd4200000, 0xd4000001, 0xd51b4400, 0].all fun w =>
    (decode (bytes w) 0).isNone) = true := by decide +kernel
/-- Reserved: a shift by 32 of W, shift type 3 of ADD, a mask of 64 ones, `fcmp` with 0.0 and a
register, half precision, and a UMULH with Ra other than 31. Unpredictable: `ldp x0, x0, [sp]`,
`ldr x0, [x0], #8` and `stp x0, x1, [x0, #-16]!`. -/
example : ([0x0b008000, 0x8bc00000, 0x9240fc00, 0x1e612008, 0x1ee04000, 0x9bc20020, 0xa94003e0,
    0xf8408400, 0xa9bf0400].all fun w => (decode (bytes w) 0).isNone) = true := by decide +kernel
/-- An instruction starts at a multiple of 4. -/
example : (decode (bytes 0xd503201f) 2).isNone = true := by decide +kernel

end AsIf.AArch64.Micro
