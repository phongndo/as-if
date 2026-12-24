import AsIf.Math64.C

/-!
The operations of the micro-operation language that all instruction sets here are written in.
Every register holds a 64-bit word. A 32-bit value or a binary32 number is in the low half.

The floating-point operations are those of `AsIf.Math64` and `AsIf.MathCore`: round to nearest
even, keep subnormal numbers, and give one fixed word for a NaN. `Basic.lean` lets the hardware
choose other bits for a NaN.
-/

namespace AsIf.Machine

open AsIf.Math64

abbrev Byte := BitVec 8
abbrev Mem := Nat → Byte

def isNaN64 (a : W64) : Bool := decide (0x7ff0000000000000 < a.toNat % 2^63)
def isNaN32 (a : W) : Bool := decide (0x7f800000 < a.toNat % 2^31)

/-- The low half, and a word with a zero upper half. -/
def lo (a : W64) : W := a.setWidth 32
def up (a : W) : W64 := a.setWidth 64

def bit64 (b : Bool) : W64 := cond b 1#64 0#64

/-- Whether an integer fits a signed number of `w` bits. -/
def fits (w : Nat) (n : Int) : Bool := decide (-2^(w-1) ≤ n) && decide (n < 2^(w-1))

/-- The truncated value of a finite number, as an integer. -/
def truncD (a : W64) : Int := (Float64.val a).tdiv (2^1074)
def truncS (a : W) : Int := (EFT.Lane.val a).tdiv (2^149)
def finiteD (a : W64) : Bool := decide (a.toNat % 2^63 < 0x7ff0000000000000)
def finiteS (a : W) : Bool := decide (a.toNat % 2^31 < 0x7f800000)

/-- Operations with one operand. The names of floating-point operations start with `d` for
binary64 and with `s` for binary32. -/
inductive Un where
  /-- Zero and sign extension of the low `w` bits. -/
  | zext (w : Nat) | sext (w : Nat)
  /-- Leading and trailing zeros of the low `w` bits, `w` for zero. -/
  | clz (w : Nat) | ctz (w : Nat)
  /-- Reversal of the low `w` bits. -/
  | rbit (w : Nat)
  | dneg | dabs | dsqrt | drint | dfloor | dceil | dtrunc
  | sneg | sabs | ssqrt | srint | sfloor | sceil | strunc
  /-- Conversions between the formats. -/
  | s2d | d2s
  /-- Conversions from a signed or an unsigned integer in the low `w` bits. -/
  | i2d (w : Nat) | u2d (w : Nat) | i2s (w : Nat) | u2s (w : Nat)
  /-- Truncation to a signed integer of `w` bits, zero-extended. `X`: outside of the range x86
  gives `2^(w-1)`. `A`: AArch64 gives the nearest end of the range, and 0 for a NaN. -/
  | d2iX (w : Nat) | s2iX (w : Nat) | d2iA (w : Nat) | s2iA (w : Nat)
  deriving DecidableEq, Repr

/-- Operations with two operands. Comparisons give 0 or 1. -/
inductive Bi where
  | add | sub | mul | mulhu | mulhs | and | or | xor
  /-- Shifts by the second operand modulo 64. `sar` keeps the sign of bit 63. -/
  | shl | shr | sar
  | eq | ult | slt
  | dadd | dsub | dmul | ddiv
  /-- Ordered comparisons, false for a NaN, and whether there is a NaN. -/
  | dlt | dle | deq | duno
  | sadd | ssub | smul | sdiv
  | slts | sles | seqs | suno
  deriving DecidableEq, Repr

/-- Operations with three operands. -/
inductive Tr where
  /-- `a` if `c` is not zero, else `b`, for operands `c a b`. -/
  | sel
  /-- The carry out of `a + b + c`, and the borrow of `a - b - c`, as 0 or 1. -/
  | carry | borrow
  /-- Quotient and remainder of `a * 2^64 + b` by `c`, their low 64 bits. -/
  | quot | rem
  /-- `a * b + c` with one rounding. -/
  | dfma | sfma
  deriving DecidableEq, Repr

/-- The number whose binary digits are those of `n < 2^w` in reverse order. -/
def reverse (n : Nat) : Nat → Nat
  | 0 => 0
  | w+1 => 2 * reverse n w + n / 2^w % 2

/-- Conversion of an integer to `w` bits with the value `bad` outside of the range. -/
def toX (w : Nat) (ok : Bool) (n : Int) : W64 :=
  cond (ok && fits w n) ((BitVec.ofInt w n).setWidth 64) (BitVec.ofNat 64 (2^(w-1)))

/-- The same with the nearest end of the range. `nan` gives zero. -/
def toA (w : Nat) (nan ok neg : Bool) (n : Int) : W64 :=
  cond nan 0#64 (cond (ok && fits w n) ((BitVec.ofInt w n).setWidth 64)
    (cond (cond ok (decide (n < 0)) neg)
      (BitVec.ofNat 64 (2^(w-1))) (BitVec.ofNat 64 (2^(w-1) - 1))))

def dceil (a : W64) : W64 := dintegral (fun n => -((-n) / 2^1074)) a
def sceil (a : W) : W := MathCore.integral (fun n => -((-n) / 2^149)) a
def struncf (a : W) : W := MathCore.integral (·.tdiv (2^149)) a

def Un.eval : Un → W64 → W64
  | .zext w, a => (a.setWidth w).setWidth 64
  | .sext w, a => (a.setWidth w).signExtend 64
  | .clz w, a => let n := a.toNat % 2^w
    cond (Nat.beq n 0) (BitVec.ofNat 64 w) (BitVec.ofNat 64 (w - 1 - n.log2))
  | .ctz w, a => let n := a.toNat % 2^w
    BitVec.ofNat 64 (((List.range w).find? n.testBit).getD w)
  | .rbit w, a => BitVec.ofNat 64 (reverse (a.toNat % 2^w) w)
  | .dneg, a => Math64.dneg a
  | .dabs, a => Math64.dabs a
  | .dsqrt, a => Math64.dsqrt a
  | .drint, a => Math64.drint a
  | .dfloor, a => Math64.dfloor a
  | .dceil, a => Machine.dceil a
  | .dtrunc, a => Math64.dtrunc a
  | .sneg, a => up (fneg (lo a))
  | .sabs, a => up (fabsf (lo a))
  | .ssqrt, a => up (sqrtf (lo a))
  | .srint, a => up (rintf (lo a))
  | .sfloor, a => up (floorf (lo a))
  | .sceil, a => up (Machine.sceil (lo a))
  | .strunc, a => up (struncf (lo a))
  | .s2d, a => f2d (lo a)
  | .d2s, a => up (d2f a)
  | .i2d w, a => dofInteger (a.setWidth w).toInt false
  | .u2d w, a => dofInteger (a.setWidth w).toNat false
  | .i2s w, a => up (MathCore.ofInteger (a.setWidth w).toInt false)
  | .u2s w, a => up (MathCore.ofInteger (a.setWidth w).toNat false)
  | .d2iX w, a => toX w (finiteD a) (truncD a)
  | .s2iX w, a => toX w (finiteS (lo a)) (truncS (lo a))
  | .d2iA w, a => toA w (isNaN64 a) (finiteD a) (a.getLsbD 63) (truncD a)
  | .s2iA w, a => toA w (isNaN32 (lo a)) (finiteS (lo a)) (a.getLsbD 31) (truncS (lo a))

def Bi.eval : Bi → W64 → W64 → W64
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .mulhu, a, b => BitVec.ofNat 64 (a.toNat * b.toNat / 2^64)
  | .mulhs, a, b => BitVec.ofInt 64 (a.toInt * b.toInt / 2^64)
  | .and, a, b => a &&& b
  | .or, a, b => a ||| b
  | .xor, a, b => a ^^^ b
  | .shl, a, b => a <<< (b.toNat % 64)
  | .shr, a, b => a >>> (b.toNat % 64)
  | .sar, a, b => a.sshiftRight (b.toNat % 64)
  | .eq, a, b => bit64 (a == b)
  | .ult, a, b => bit64 (BitVec.ult a b)
  | .slt, a, b => bit64 (BitVec.slt a b)
  | .dadd, a, b => Math64.dadd a b
  | .dsub, a, b => Math64.dsub a b
  | .dmul, a, b => Math64.dmul a b
  | .ddiv, a, b => Math64.ddiv a b
  | .dlt, a, b => bit64 (Math64.dlt a b)
  | .dle, a, b => bit64 (Math64.dle a b)
  | .deq, a, b => bit64 (Math64.deq a b)
  | .duno, a, b => bit64 (isNaN64 a || isNaN64 b)
  | .sadd, a, b => up (fadd (lo a) (lo b))
  | .ssub, a, b => up (fsub (lo a) (lo b))
  | .smul, a, b => up (fmul (lo a) (lo b))
  | .sdiv, a, b => up (fdiv (lo a) (lo b))
  | .slts, a, b => bit64 (flt (lo a) (lo b))
  | .sles, a, b => bit64 (fle (lo a) (lo b))
  | .seqs, a, b => bit64 (feq (lo a) (lo b))
  | .suno, a, b => bit64 (isNaN32 (lo a) || isNaN32 (lo b))

def Tr.eval : Tr → W64 → W64 → W64 → W64
  | .sel, c, a, b => cond (c == 0#64) b a
  | .carry, a, b, c => BitVec.ofNat 64 ((a.toNat + b.toNat + c.toNat) / 2^64)
  | .borrow, a, b, c => bit64 (decide (a.toNat < b.toNat + c.toNat))
  | .quot, a, b, c => BitVec.ofNat 64 ((a.toNat * 2^64 + b.toNat) / c.toNat)
  | .rem, a, b, c => BitVec.ofNat 64 ((a.toNat * 2^64 + b.toNat) % c.toNat)
  | .dfma, a, b, c => Math64.dfma a b c
  | .sfma, a, b, c => up (fmaf (lo a) (lo b) (lo c))

/-- Which operands of an operation may be a NaN with other bits, and what the result then is.
`word`: the bits count. `d`, `s`: a binary64 or binary32 number, whose NaN bits do not. -/
inductive Kind where
  | word | d | s
  deriving DecidableEq, Repr

/-- The kind of the operands. -/
def Un.arg : Un → Kind
  | .dneg | .dabs | .dsqrt | .drint | .dfloor | .dceil | .dtrunc | .d2s | .d2iX _ | .d2iA _ => .d
  | .sneg | .sabs | .ssqrt | .srint | .sfloor | .sceil | .strunc | .s2d | .s2iX _ | .s2iA _ => .s
  | _ => .word

/-- The kind of the result. -/
def Un.res : Un → Kind
  | .dneg | .dabs | .dsqrt | .drint | .dfloor | .dceil | .dtrunc | .s2d => .d
  | .sneg | .sabs | .ssqrt | .srint | .sfloor | .sceil | .strunc | .d2s => .s
  | _ => .word

/-- Whether the hardware rounds or converts, so that a NaN result can have any bits. A change of
the sign is an operation on the word. -/
def Un.free : Un → Bool
  | .dneg | .dabs | .sneg | .sabs => false
  | o => o.res != .word

def Bi.arg : Bi → Kind
  | .dadd | .dsub | .dmul | .ddiv | .dlt | .dle | .deq | .duno => .d
  | .sadd | .ssub | .smul | .sdiv | .slts | .sles | .seqs | .suno => .s
  | _ => .word

def Bi.res : Bi → Kind
  | .dadd | .dsub | .dmul | .ddiv => .d
  | .sadd | .ssub | .smul | .sdiv => .s
  | _ => .word

def Bi.free (o : Bi) : Bool := o.res != .word

def Tr.arg : Tr → Kind
  | .dfma => .d
  | .sfma => .s
  | _ => .word

def Tr.res : Tr → Kind := Tr.arg
def Tr.free (o : Tr) : Bool := o.res != .word

end AsIf.Machine
