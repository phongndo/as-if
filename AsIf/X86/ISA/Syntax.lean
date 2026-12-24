import AsIf.X86.ISA.State
import AsIf.Float.IEEE754

/-!
Abstract instruction syntax for the unified x86-64 numerical ISA model.
Covers general-purpose 64/32-bit integer instructions, memory addressing
(ModR/M + SIB + disp), opmask instructions (`k0..k7`), and AVX-512
512-bit FP32/FP64/INT32/INT64 arithmetic, FMA, comparisons, bitwise,
broadcasts, and masked loads/stores.
-/

namespace AsIf.X86.ISA

open AsIf.X86

/-- Effective address: `base + scale * index + disp` (all 64-bit modular,
with explicit nonwrapping checks in `Permissions`). -/
structure Addr where
  base : Option Reg
  index : Option (Reg × Nat) -- scale in {1, 2, 4, 8}
  disp : Int
  deriving DecidableEq, Repr

/-- Vector source operand: register, full 512-bit memory load, or scalar broadcast. -/
inductive VecSrc where
  | reg (z : ZReg)
  | mem (a : Addr)
  | bcst32 (a : Addr) -- {1to16}
  | bcst64 (a : Addr) -- {1to8}
  deriving DecidableEq, Repr

/-- Binary packed FP32/FP64 operations. -/
inductive FpBinOp where
  | add | sub | mul | div | min | max | band | bor | bxor
  deriving DecidableEq, Repr

/-- Ternary packed FMA operations (`d = ± a * b ± c` depending on 132/213/231 form). -/
inductive FmaKind where
  | fmadd132 | fmadd213 | fmadd231
  | fmsub132 | fmsub213 | fmsub231
  | fnmadd132 | fnmadd213 | fnmadd231
  | fnmsub132 | fnmsub213 | fnmsub231
  deriving DecidableEq, Repr

/-- Packed integer SIMD binary operations (32-bit or 64-bit lanes). -/
inductive IntVecOp where
  | add | sub | mul | band | bor | bxor | maxu | minu
  deriving DecidableEq, Repr

/-- Opmask binary operations (`k1 = k2 op k3`). -/
inductive MaskBinOp where
  | kand | kor | kxor | kandn
  deriving DecidableEq, Repr

/-- Branch condition codes. -/
inductive Cond where
  | z | nz | b | ae | be | a | l | ge | le | g
  deriving DecidableEq, Repr

/-- Straight-line (non-branching) instruction. -/
inductive Instr where
  -- AVX-512 512-bit FP32
  | vrangeAbs32 (high : Bool) (dst src1 src2 : ZReg)
  | vfp32 (op : FpBinOp) (dst : ZReg) (k : KReg) (z : Bool) (src1 : ZReg) (src2 : VecSrc)
  | vfma32 (kind : FmaKind) (dst : ZReg) (k : KReg) (z : Bool) (src2 : ZReg) (src3 : VecSrc)
  | vsqrt32 (dst : ZReg) (k : KReg) (z : Bool) (src : VecSrc)
  | vcmp32 (dst : KReg) (km : KReg) (src1 : ZReg) (src2 : VecSrc) (imm : Nat)
  | vmovLoad32 (dst : ZReg) (k : KReg) (z : Bool) (addr : Addr)
  | vmovStore32 (addr : Addr) (k : KReg) (src : ZReg)
  | vmovStore256 (addr : Addr) (src : ZReg)
  | vmovReg32 (dst : ZReg) (k : KReg) (z : Bool) (src : ZReg)
  | vmovReg64 (dst : ZReg) (k : KReg) (z : Bool) (src : ZReg)
  | vcvtps2pdReg (dst : ZReg) (k : KReg) (z : Bool) (src : ZReg)
  | vcvtps2pdMem (dst : ZReg) (k : KReg) (z : Bool) (addr : Addr)
  | vcvtpd2ps (dst : ZReg) (k : KReg) (z : Bool) (src : VecSrc)
  | vbcst32Reg (dst : ZReg) (k : KReg) (z : Bool) (src : ZReg)
  | vbcst32Mem (dst : ZReg) (k : KReg) (z : Bool) (addr : Addr)
  -- AVX-512 512-bit FP64
  | vfp64 (op : FpBinOp) (dst : ZReg) (k : KReg) (z : Bool) (src1 : ZReg) (src2 : VecSrc)
  | vfma64 (kind : FmaKind) (dst : ZReg) (k : KReg) (z : Bool) (src2 : ZReg) (src3 : VecSrc)
  | vsqrt64 (dst : ZReg) (k : KReg) (z : Bool) (src : VecSrc)
  | vcmp64 (dst : KReg) (km : KReg) (src1 : ZReg) (src2 : VecSrc) (imm : Nat)
  | vmovLoad64 (dst : ZReg) (k : KReg) (z : Bool) (addr : Addr)
  | vmovStore64 (addr : Addr) (k : KReg) (src : ZReg)
  | vbcst64Reg (dst : ZReg) (k : KReg) (z : Bool) (src : ZReg)
  | vbcst64Mem (dst : ZReg) (k : KReg) (z : Bool) (addr : Addr)
  -- AVX-512 Embedded Rounding ({rn-sae, rd-sae, ru-sae, rz-sae}) & IEEE-754 Extensions
  | vfp32R (op : FpBinOp) (rm : IEEE754.RMode) (dst : ZReg) (k : KReg) (z : Bool) (src1 src2 : ZReg)
  | vfma32R (kind : FmaKind) (rm : IEEE754.RMode) (dst : ZReg) (k : KReg) (z : Bool) (src2 src3 : ZReg)
  | vsqrt32R (rm : IEEE754.RMode) (dst : ZReg) (k : KReg) (z : Bool) (src : ZReg)
  | vfp64R (op : FpBinOp) (rm : IEEE754.RMode) (dst : ZReg) (k : KReg) (z : Bool) (src1 src2 : ZReg)
  | vfma64R (kind : FmaKind) (rm : IEEE754.RMode) (dst : ZReg) (k : KReg) (z : Bool) (src2 src3 : ZReg)
  | vsqrt64R (rm : IEEE754.RMode) (dst : ZReg) (k : KReg) (z : Bool) (src : ZReg)
  | vcvtpd2psR (rm : IEEE754.RMode) (dst : ZReg) (k : KReg) (z : Bool) (src : ZReg)
  | vrndscale32 (dst : ZReg) (k : KReg) (z : Bool) (src : VecSrc) (imm : Nat)
  | vrndscale64 (dst : ZReg) (k : KReg) (z : Bool) (src : VecSrc) (imm : Nat)
  | vcvtps2dq (rm : IEEE754.RMode) (dst : ZReg) (k : KReg) (z : Bool) (src : VecSrc)
  | vcvtpd2dq (rm : IEEE754.RMode) (dst : ZReg) (k : KReg) (z : Bool) (src : VecSrc)
  | vcvtdq2ps (rm : IEEE754.RMode) (dst : ZReg) (k : KReg) (z : Bool) (src : VecSrc)
  | vcvtdq2pdReg (dst : ZReg) (k : KReg) (z : Bool) (src : ZReg)
  | vgetexp32 (dst : ZReg) (k : KReg) (z : Bool) (src : VecSrc)
  | vgetexp64 (dst : ZReg) (k : KReg) (z : Bool) (src : VecSrc)
  | vscalef32 (rm : IEEE754.RMode) (dst : ZReg) (k : KReg) (z : Bool) (src1 : ZReg) (src2 : VecSrc)
  | vscalef64 (rm : IEEE754.RMode) (dst : ZReg) (k : KReg) (z : Bool) (src1 : ZReg) (src2 : VecSrc)
  | vperm32 (dst : ZReg) (k : KReg) (z : Bool) (src1 : ZReg) (src2 : VecSrc)
  | vperm64 (dst : ZReg) (k : KReg) (z : Bool) (src1 : ZReg) (src2 : VecSrc)
  -- AVX-512 512-bit Integer SIMD (32-bit and 64-bit lanes)
  | vint32 (op : IntVecOp) (dst : ZReg) (k : KReg) (z : Bool) (src1 : ZReg) (src2 : VecSrc)
  | vint64 (op : IntVecOp) (dst : ZReg) (k : KReg) (z : Bool) (src1 : ZReg) (src2 : VecSrc)
  | vpdpbusd (dst : ZReg) (k : KReg) (z : Bool) (src1 : ZReg) (src2 : VecSrc)
  | vpcmpu32 (dst : KReg) (km : KReg) (src1 : ZReg) (src2 : VecSrc) (imm : Nat)
  | vpcmpu64 (dst : KReg) (km : KReg) (src1 : ZReg) (src2 : VecSrc) (imm : Nat)
  | vpbcast32GPR (dst : ZReg) (k : KReg) (z : Bool) (src : Reg)
  | vpbcast64GPR (dst : ZReg) (k : KReg) (z : Bool) (src : Reg)
  -- Opmask instructions (16-bit W and 8-bit B)
  | kbinW (op : MaskBinOp) (dst src1 src2 : KReg)
  | kbinB (op : MaskBinOp) (dst src1 src2 : KReg)
  | kmovWToGPR (dst : Reg) (src : KReg)
  | kmovBToGPR (dst : Reg) (src : KReg)
  | kmovWFromGPR (dst : KReg) (src : Reg)
  | kmovWStore (addr : Addr) (src : KReg)
  | kmovBStore (addr : Addr) (src : KReg)
  | kortestW (a b : KReg)
  | kortestB (a b : KReg)
  -- General-purpose integer instructions
  | mov64 (dst src : Reg)
  | mov32 (dst src : Reg)
  | store64 (addr : Addr) (src : Reg)
  | movImm32 (dst : Reg) (imm : DWord)
  | movImm64 (dst : Reg) (imm : QWord)
  | addImm64 (dst : Reg) (imm : QWord)
  | subImm64 (dst : Reg) (imm : QWord)
  | shlImm64 (dst : Reg) (imm : Nat)
  | or64 (dst src : Reg)
  | inc64 (dst : Reg)
  | cmpImm64 (lhs : Reg) (imm : QWord)
  | cmp64 (lhs rhs : Reg)
  | test64 (lhs rhs : Reg)
  | test32 (lhs rhs : Reg)
  | xor32 (dst src : Reg)
  | lea (dst : Reg) (addr : Addr)
  | vzeroupper
  | nop
  -- What the tiles of `q4_columns.h` need besides
  | vxor128 (dst src1 src2 : ZReg)
  | vmovaLoad (dst : ZReg) (addr : Addr)
  | vpsrl32 (dst src : ZReg) (imm : Nat)
  /-- `off` counts from the first byte of the function. -/
  | vbcst128Rip (dst : ZReg) (off : Int)
  | load32 (dst : Reg) (addr : Addr)
  | shlImm32 (dst : Reg) (imm : Nat)
  | neg32 (dst : Reg)
  | dec64 (dst : Reg)
  | add64 (dst src : Reg)
  | push64 (src : Reg)
  | pop64 (dst : Reg)
  deriving DecidableEq, Repr

/-- Basic-block terminator. -/
inductive Term where
  | ret
  | jmp (target : Nat)
  | jcc (cc : Cond) (target next : Nat)
  deriving DecidableEq, Repr

abbrev Block := List Instr × Term

end AsIf.X86.ISA
