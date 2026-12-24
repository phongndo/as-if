import AsIf.X86.ISA.FloatOps
import AsIf.X86.ISA.Decode

/-!
Operational semantics, memory safety, and big-step execution for the
unified x86-64 numerical ISA model (`AsIf.X86.ISA`).

Provides:
- `step` / `eval`: deterministic instruction & block semantics.
- `Allowed` / `Safe`: explicit read/write memory permission checks.
- `Run`: finite decoded execution to `RET`, popping the return address.
- `Run.unique`: determinism of decoded execution.
- `Returns`: System V AMD64 ABI return & callee-saved register contract.
-/

namespace AsIf.X86.ISA

open AsIf.X86 FloatOps

/-- Compute 64-bit effective address modulo 2⁶⁴. -/
def evalAddr (s : Machine) (a : Addr) : QWord :=
  let b : QWord := match a.base with | some r => s.reg r | none => 0
  let ix : QWord := match a.index with
    | some (r, sc) => s.reg r * BitVec.ofNat 64 sc
    | none => 0
  let d : QWord := BitVec.ofInt 64 a.disp
  b + ix + d

/-- The address of the byte `off` of the function that runs. From its entry to its return `rip` of
the model is the address of its first byte: nothing but `ret` changes it. -/
def ripAddr (s : Machine) (off : Int) : QWord := s.rip + BitVec.ofInt 64 off

def evalVecSrc (s : Machine) : VecSrc → ZVal
  | .reg z => s.zmm z
  | .mem a => readZMM s.mem (evalAddr s a).toNat
  | .bcst32 a => ZVal.broadcast32 (readD s.mem (evalAddr s a).toNat)
  | .bcst64 a => ZVal.broadcast64 (readQ s.mem (evalAddr s a).toNat)

def fpBin32 : FpBinOp → DWord → DWord → DWord
  | .add => add32 | .sub => sub32 | .mul => mul32 | .div => div32
  | .min => min32 | .max => max32
  | .band => (· &&& ·) | .bor => (· ||| ·) | .bxor => (· ^^^ ·)

def fpBin64 : FpBinOp → QWord → QWord → QWord
  | .add => add64 | .sub => sub64 | .mul => mul64 | .div => div64
  | .min => min64 | .max => max64
  | .band => (· &&& ·) | .bor => (· ||| ·) | .bxor => (· ^^^ ·)

def fma32Lane (kind : FmaKind) (d s2 s3 : DWord) : DWord :=
  match kind with
  | .fmadd132  => fmadd32  d s3 s2
  | .fmadd213  => fmadd32  s2 d s3
  | .fmadd231  => fmadd32  s2 s3 d
  | .fmsub132  => fmsub32  d s3 s2
  | .fmsub213  => fmsub32  s2 d s3
  | .fmsub231  => fmsub32  s2 s3 d
  | .fnmadd132 => fnmadd32 d s3 s2
  | .fnmadd213 => fnmadd32 s2 d s3
  | .fnmadd231 => fnmadd32 s2 s3 d
  | .fnmsub132 => fnmsub32 d s3 s2
  | .fnmsub213 => fnmsub32 s2 d s3
  | .fnmsub231 => fnmsub32 s2 s3 d

def fma64Lane (kind : FmaKind) (d s2 s3 : QWord) : QWord :=
  match kind with
  | .fmadd132  => fmadd64  d s3 s2
  | .fmadd213  => fmadd64  s2 d s3
  | .fmadd231  => fmadd64  s2 s3 d
  | .fmsub132  => fmsub64  d s3 s2
  | .fmsub213  => fmsub64  s2 d s3
  | .fmsub231  => fmsub64  s2 s3 d
  | .fnmadd132 => fnmadd64 d s3 s2
  | .fnmadd213 => fnmadd64 s2 d s3
  | .fnmadd231 => fnmadd64 s2 s3 d
  | .fnmsub132 => fnmsub64 d s3 s2
  | .fnmsub213 => fnmsub64 s2 d s3
  | .fnmsub231 => fnmsub64 s2 s3 d

def fpBin32M (rm : IEEE754.RMode) : FpBinOp → DWord → DWord → DWord
  | .add => add32M rm | .sub => sub32M rm | .mul => mul32M rm | .div => div32M rm
  | .min => min32 | .max => max32
  | .band => (· &&& ·) | .bor => (· ||| ·) | .bxor => (· ^^^ ·)

def fpBin64M (rm : IEEE754.RMode) : FpBinOp → QWord → QWord → QWord
  | .add => add64M rm | .sub => sub64M rm | .mul => mul64M rm | .div => div64M rm
  | .min => min64 | .max => max64
  | .band => (· &&& ·) | .bor => (· ||| ·) | .bxor => (· ^^^ ·)

def fma32LaneM (rm : IEEE754.RMode) (kind : FmaKind) (d s2 s3 : DWord) : DWord :=
  match kind with
  | .fmadd132  => fma32M rm d s3 s2 false false
  | .fmadd213  => fma32M rm s2 d s3 false false
  | .fmadd231  => fma32M rm s2 s3 d false false
  | .fmsub132  => fma32M rm d s3 s2 false true
  | .fmsub213  => fma32M rm s2 d s3 false true
  | .fmsub231  => fma32M rm s2 s3 d false true
  | .fnmadd132 => fma32M rm d s3 s2 true false
  | .fnmadd213 => fma32M rm s2 d s3 true false
  | .fnmadd231 => fma32M rm s2 s3 d true false
  | .fnmsub132 => fma32M rm d s3 s2 true true
  | .fnmsub213 => fma32M rm s2 d s3 true true
  | .fnmsub231 => fma32M rm s2 s3 d true true

def fma64LaneM (rm : IEEE754.RMode) (kind : FmaKind) (d s2 s3 : QWord) : QWord :=
  match kind with
  | .fmadd132  => fma64M rm d s3 s2 false false
  | .fmadd213  => fma64M rm s2 d s3 false false
  | .fmadd231  => fma64M rm s2 s3 d false false
  | .fmsub132  => fma64M rm d s3 s2 false true
  | .fmsub213  => fma64M rm s2 d s3 false true
  | .fmsub231  => fma64M rm s2 s3 d false true
  | .fnmadd132 => fma64M rm d s3 s2 true false
  | .fnmadd213 => fma64M rm s2 d s3 true false
  | .fnmadd231 => fma64M rm s2 s3 d true false
  | .fnmsub132 => fma64M rm d s3 s2 true true
  | .fnmsub213 => fma64M rm s2 d s3 true true
  | .fnmsub231 => fma64M rm s2 s3 d true true

def intVec32 : IntVecOp → DWord → DWord → DWord
  | .add => (· + ·) | .sub => (· - ·) | .mul => (· * ·)
  | .band => (· &&& ·) | .bor => (· ||| ·) | .bxor => (· ^^^ ·)
  | .maxu => fun a b => if a.toNat ≥ b.toNat then a else b
  | .minu => fun a b => if a.toNat ≤ b.toNat then a else b

def intVec64 : IntVecOp → QWord → QWord → QWord
  | .add => (· + ·) | .sub => (· - ·) | .mul => (· * ·)
  | .band => (· &&& ·) | .bor => (· ||| ·) | .bxor => (· ^^^ ·)
  | .maxu => fun a b => if a.toNat ≥ b.toNat then a else b
  | .minu => fun a b => if a.toNat ≤ b.toNat then a else b

/-- Unsigned byte `j ∈ {0, 1, 2, 3}` of a 32-bit word as an integer in `[0, 255]`. -/
def uByte32 (w : DWord) (j : Nat) : Int :=
  ((w.toNat / (2 ^ (8 * j))) % 256 : Nat)

/-- Signed two's-complement byte `j ∈ {0, 1, 2, 3}` of a 32-bit word in `[-128, 127]`. -/
def sByte32 (w : DWord) (j : Nat) : Int :=
  let b := (w.toNat / (2 ^ (8 * j))) % 256
  if b < 128 then (b : Int) else (b : Int) - 256

/-- One 32-bit lane of AVX-512 VNNI `VPDPBUSD`:
`dst + ∑_{j=0}^{3} uint8(u_j) * int8(v_j) (mod 2^32)`. -/
def dpbusdLane (acc u v : DWord) : DWord :=
  let s : Int :=
    uByte32 u 0 * sByte32 v 0 +
    uByte32 u 1 * sByte32 v 1 +
    uByte32 u 2 * sByte32 v 2 +
    uByte32 u 3 * sByte32 v 3
  acc + BitVec.ofInt 32 s

/-- Unsigned integer comparison predicate for `VPCMPUD`/`VPCMPUQ` (`imm8[2:0]`).
Intel SDM Vol. 2C Table 5-20: 0=EQ, 1=LT, 2=LE, 3=FALSE, 4=NEQ, 5=NLT(GE), 6=NLE(GT), 7=TRUE. -/
def ucmp (imm : Nat) (a b : Nat) : Bool :=
  match imm % 8 with
  | 0 => a == b
  | 1 => decide (a < b)
  | 2 => decide (a ≤ b)
  | 3 => false
  | 4 => a != b
  | 5 => decide (b ≤ a)
  | 6 => decide (b < a)
  | 7 => true
  | _ => false

def buildMask16 (p : Fin 16 → Bool) : KVal :=
  (List.finRange 16).foldl (fun acc i =>
    if p i then acc ||| (BitVec.ofNat 64 1 <<< i.val) else acc) 0

def buildMask8 (p : Fin 8 → Bool) : KVal :=
  (List.finRange 8).foldl (fun acc i =>
    if p i then acc ||| (BitVec.ofNat 64 1 <<< i.val) else acc) 0

def maskBin (op : MaskBinOp) (width : Nat) (a b : KVal) : KVal :=
  let mask := BitVec.ofNat 64 (2 ^ width - 1)
  let raw := match op with
    | .kand => a &&& b
    | .kor  => a ||| b
    | .kxor => a ^^^ b
    | .kandn => (~~~a) &&& b
  raw &&& mask

/-- Execute one straight-line instruction. -/
def step (s : Machine) : Instr → Machine
  | .vrangeAbs32 high dst s1 s2 =>
    s.putZMM dst (fun i => FloatOps.rangeAbs32 high (s.zmm s1 i) (s.zmm s2 i))
  | .vfp32 op dst k z s1 s2 =>
    let v1 := s.zmm s1
    let v2 := evalVecSrc s s2
    let res : ZVal := fun i => fpBin32 op (v1 i) (v2 i)
    s.putZMM dst (applyMask32 s.k k z (s.zmm dst) res)
  | .vfma32 kind dst k z s2 s3 =>
    let vd := s.zmm dst
    let v2 := s.zmm s2
    let v3 := evalVecSrc s s3
    let res : ZVal := fun i => fma32Lane kind (vd i) (v2 i) (v3 i)
    s.putZMM dst (applyMask32 s.k k z vd res)
  | .vsqrt32 dst k z src =>
    let v := evalVecSrc s src
    let res : ZVal := fun i => sqrt32 (v i)
    s.putZMM dst (applyMask32 s.k k z (s.zmm dst) res)
  | .vcmp32 dst km s1 s2 imm =>
    let v1 := s.zmm s1
    let v2 := evalVecSrc s s2
    let kv := buildMask16 fun i => maskActive s.k km i.val && cmp32 imm (v1 i) (v2 i)
    s.putK dst kv
  | .vmovLoad32 dst k z addr =>
    let a := (evalAddr s addr).toNat
    let res : ZVal := fun i => readD s.mem (a + 4 * i.val)
    s.putZMM dst (applyMask32 s.k k z (s.zmm dst) res)
  | .vmovStore32 addr k src =>
    let a := (evalAddr s addr).toNat
    s.putMem (writeZMMMasked32 s.mem a s.k k (s.zmm src))
  | .vmovStore256 addr src =>
    let a := (evalAddr s addr).toNat
    s.putMem (writeYMM s.mem a (s.zmm src))
  | .vmovReg32 dst k z src =>
    s.putZMM dst (applyMask32 s.k k z (s.zmm dst) (s.zmm src))
  | .vmovReg64 dst k z src =>
    s.putZMM dst (applyMask64 s.k k z (s.zmm dst) (s.zmm src))
  | .vcvtps2pdReg dst k z src =>
    let v := s.zmm src
    let res := ZVal.ofQWord fun i => f32ToF64 (v ⟨i.val, by omega⟩)
    s.putZMM dst (applyMask64 s.k k z (s.zmm dst) res)
  | .vcvtps2pdMem dst k z addr =>
    let a := (evalAddr s addr).toNat
    let res := ZVal.ofQWord fun i => f32ToF64 (readD s.mem (a + 4 * i.val))
    s.putZMM dst (applyMask64 s.k k z (s.zmm dst) res)
  | .vcvtpd2ps dst k z src =>
    let v := evalVecSrc s src
    let old := s.zmm dst
    let res : ZVal := fun i =>
      if h : i.val < 8 then
        if maskActive s.k k i.val then f64ToF32 (v.toQWord ⟨i.val, h⟩)
        else if z then 0 else old i
      else 0
    s.putZMM dst res
  | .vbcst32Reg dst k z src =>
    let res := ZVal.broadcast32 (s.zmm src ⟨0, by decide⟩)
    s.putZMM dst (applyMask32 s.k k z (s.zmm dst) res)
  | .vbcst32Mem dst k z addr =>
    let res := ZVal.broadcast32 (readD s.mem (evalAddr s addr).toNat)
    s.putZMM dst (applyMask32 s.k k z (s.zmm dst) res)
  | .vfp64 op dst k z s1 s2 =>
    let v1 := s.zmm s1
    let v2 := evalVecSrc s s2
    let res := ZVal.ofQWord fun i => fpBin64 op (v1.toQWord i) (v2.toQWord i)
    s.putZMM dst (applyMask64 s.k k z (s.zmm dst) res)
  | .vfma64 kind dst k z s2 s3 =>
    let vd := s.zmm dst
    let v2 := s.zmm s2
    let v3 := evalVecSrc s s3
    let res := ZVal.ofQWord fun i => fma64Lane kind (vd.toQWord i) (v2.toQWord i) (v3.toQWord i)
    s.putZMM dst (applyMask64 s.k k z vd res)
  | .vsqrt64 dst k z src =>
    let v := evalVecSrc s src
    let res := ZVal.ofQWord fun i => sqrt64 (v.toQWord i)
    s.putZMM dst (applyMask64 s.k k z (s.zmm dst) res)
  | .vcmp64 dst km s1 s2 imm =>
    let v1 := s.zmm s1
    let v2 := evalVecSrc s s2
    let kv := buildMask8 fun i => maskActive s.k km i.val && cmp64 imm (v1.toQWord i) (v2.toQWord i)
    s.putK dst kv
  | .vmovLoad64 dst k z addr =>
    let a := (evalAddr s addr).toNat
    let res := ZVal.ofQWord fun i => readQ s.mem (a + 8 * i.val)
    s.putZMM dst (applyMask64 s.k k z (s.zmm dst) res)
  | .vmovStore64 addr k src =>
    let a := (evalAddr s addr).toNat
    s.putMem (writeZMMMasked64 s.mem a s.k k (s.zmm src))
  | .vbcst64Reg dst k z src =>
    let res := ZVal.broadcast64 ((s.zmm src).toQWord ⟨0, by decide⟩)
    s.putZMM dst (applyMask64 s.k k z (s.zmm dst) res)
  | .vbcst64Mem dst k z addr =>
    let res := ZVal.broadcast64 (readQ s.mem (evalAddr s addr).toNat)
    s.putZMM dst (applyMask64 s.k k z (s.zmm dst) res)
  | .vfp32R op rm dst k z s1 s2 =>
    let v1 := s.zmm s1; let v2 := s.zmm s2
    let res : ZVal := fun i => fpBin32M rm op (v1 i) (v2 i)
    s.putZMM dst (applyMask32 s.k k z (s.zmm dst) res)
  | .vfma32R kind rm dst k z s2 s3 =>
    let vd := s.zmm dst; let v2 := s.zmm s2; let v3 := s.zmm s3
    let res : ZVal := fun i => fma32LaneM rm kind (vd i) (v2 i) (v3 i)
    s.putZMM dst (applyMask32 s.k k z vd res)
  | .vsqrt32R rm dst k z src =>
    let v := s.zmm src
    let res : ZVal := fun i => sqrt32M rm (v i)
    s.putZMM dst (applyMask32 s.k k z (s.zmm dst) res)
  | .vfp64R op rm dst k z s1 s2 =>
    let v1 := s.zmm s1; let v2 := s.zmm s2
    let res := ZVal.ofQWord fun i => fpBin64M rm op (v1.toQWord i) (v2.toQWord i)
    s.putZMM dst (applyMask64 s.k k z (s.zmm dst) res)
  | .vfma64R kind rm dst k z s2 s3 =>
    let vd := s.zmm dst; let v2 := s.zmm s2; let v3 := s.zmm s3
    let res := ZVal.ofQWord fun i => fma64LaneM rm kind (vd.toQWord i) (v2.toQWord i) (v3.toQWord i)
    s.putZMM dst (applyMask64 s.k k z vd res)
  | .vsqrt64R rm dst k z src =>
    let v := s.zmm src
    let res := ZVal.ofQWord fun i => sqrt64M rm (v.toQWord i)
    s.putZMM dst (applyMask64 s.k k z (s.zmm dst) res)
  | .vcvtpd2psR rm dst k z src =>
    let v := s.zmm src; let old := s.zmm dst
    let res : ZVal := fun i =>
      if h : i.val < 8 then
        if maskActive s.k k i.val then f64ToF32M rm (v.toQWord ⟨i.val, h⟩)
        else if z then 0 else old i
      else 0
    s.putZMM dst res
  | .vrndscale32 dst k z src imm =>
    let v := evalVecSrc s src
    let res : ZVal := fun i => rndscale32 imm (v i)
    s.putZMM dst (applyMask32 s.k k z (s.zmm dst) res)
  | .vrndscale64 dst k z src imm =>
    let v := evalVecSrc s src
    let res := ZVal.ofQWord fun i => rndscale64 imm (v.toQWord i)
    s.putZMM dst (applyMask64 s.k k z (s.zmm dst) res)
  | .vcvtps2dq rm dst k z src =>
    let v := evalVecSrc s src
    let res : ZVal := fun i => cvtps2dq rm (v i)
    s.putZMM dst (applyMask32 s.k k z (s.zmm dst) res)
  | .vcvtpd2dq rm dst k z src =>
    let v := evalVecSrc s src; let old := s.zmm dst
    let res : ZVal := fun i =>
      if h : i.val < 8 then
        if maskActive s.k k i.val then cvtpd2dq rm (v.toQWord ⟨i.val, h⟩)
        else if z then 0 else old i
      else 0
    s.putZMM dst res
  | .vcvtdq2ps rm dst k z src =>
    let v := evalVecSrc s src
    let res : ZVal := fun i => cvtdq2ps rm (v i)
    s.putZMM dst (applyMask32 s.k k z (s.zmm dst) res)
  | .vcvtdq2pdReg dst k z src =>
    let v := s.zmm src
    let res := ZVal.ofQWord fun i => cvtdq2pd (v ⟨i.val, by omega⟩)
    s.putZMM dst (applyMask64 s.k k z (s.zmm dst) res)
  | .vgetexp32 dst k z src =>
    let v := evalVecSrc s src
    let res : ZVal := fun i => getexp32 (v i)
    s.putZMM dst (applyMask32 s.k k z (s.zmm dst) res)
  | .vgetexp64 dst k z src =>
    let v := evalVecSrc s src
    let res := ZVal.ofQWord fun i => getexp64 (v.toQWord i)
    s.putZMM dst (applyMask64 s.k k z (s.zmm dst) res)
  | .vscalef32 rm dst k z s1 s2 =>
    let v1 := s.zmm s1; let v2 := evalVecSrc s s2
    let res : ZVal := fun i => scalef32 rm (v1 i) (v2 i)
    s.putZMM dst (applyMask32 s.k k z (s.zmm dst) res)
  | .vscalef64 rm dst k z s1 s2 =>
    let v1 := s.zmm s1; let v2 := evalVecSrc s s2
    let res := ZVal.ofQWord fun i => scalef64 rm (v1.toQWord i) (v2.toQWord i)
    s.putZMM dst (applyMask64 s.k k z (s.zmm dst) res)
  | .vperm32 dst k z s1 s2 =>
    let idx := s.zmm s1; let v := evalVecSrc s s2
    let res : ZVal := fun i => v ⟨(idx i).toNat % 16, Nat.mod_lt _ (by decide)⟩
    s.putZMM dst (applyMask32 s.k k z (s.zmm dst) res)
  | .vperm64 dst k z s1 s2 =>
    let idx := s.zmm s1; let v := evalVecSrc s s2
    let res := ZVal.ofQWord fun i => v.toQWord ⟨(idx.toQWord i).toNat % 8, Nat.mod_lt _ (by decide)⟩
    s.putZMM dst (applyMask64 s.k k z (s.zmm dst) res)
  | .vint32 op dst k z s1 s2 =>
    let v1 := s.zmm s1
    let v2 := evalVecSrc s s2
    let res : ZVal := fun i => intVec32 op (v1 i) (v2 i)
    s.putZMM dst (applyMask32 s.k k z (s.zmm dst) res)
  | .vint64 op dst k z s1 s2 =>
    let v1 := s.zmm s1
    let v2 := evalVecSrc s s2
    let res := ZVal.ofQWord fun i => intVec64 op (v1.toQWord i) (v2.toQWord i)
    s.putZMM dst (applyMask64 s.k k z (s.zmm dst) res)
  | .vpdpbusd dst k z s1 s2 =>
    let vd := s.zmm dst
    let v1 := s.zmm s1
    let v2 := evalVecSrc s s2
    let res : ZVal := fun i => dpbusdLane (vd i) (v1 i) (v2 i)
    s.putZMM dst (applyMask32 s.k k z vd res)
  | .vpcmpu32 dst km s1 s2 imm =>
    let v1 := s.zmm s1
    let v2 := evalVecSrc s s2
    let kv := buildMask16 fun i => maskActive s.k km i.val && ucmp imm (v1 i).toNat (v2 i).toNat
    s.putK dst kv
  | .vpcmpu64 dst km s1 s2 imm =>
    let v1 := s.zmm s1
    let v2 := evalVecSrc s s2
    let kv := buildMask8 fun i => maskActive s.k km i.val && ucmp imm (v1.toQWord i).toNat (v2.toQWord i).toNat
    s.putK dst kv
  | .vpbcast32GPR dst k z src =>
    let res := ZVal.broadcast32 ((s.reg src).setWidth 32)
    s.putZMM dst (applyMask32 s.k k z (s.zmm dst) res)
  | .vpbcast64GPR dst k z src =>
    let res := ZVal.broadcast64 (s.reg src)
    s.putZMM dst (applyMask64 s.k k z (s.zmm dst) res)
  | .kbinW op dst s1 s2 => s.putK dst (maskBin op 16 (s.k s1) (s.k s2))
  | .kbinB op dst s1 s2 => s.putK dst (maskBin op 8 (s.k s1) (s.k s2))
  | .kmovWToGPR dst src => s.putGPR dst (s.k src &&& BitVec.ofNat 64 0xffff)
  | .kmovBToGPR dst src => s.putGPR dst (s.k src &&& BitVec.ofNat 64 0xff)
  | .kmovWFromGPR dst src => s.putK dst (s.reg src &&& BitVec.ofNat 64 0xffff)
  | .kmovWStore addr src =>
    let a := (evalAddr s addr).toNat
    s.putMem (writeU16 s.mem a ((s.k src).setWidth 16))
  | .kmovBStore addr src =>
    let a := (evalAddr s addr).toNat
    s.putMem (writeByte s.mem a ((s.k src).setWidth 8))
  | .kortestW a b =>
    let v := (s.k a ||| s.k b).toNat % 65536
    s.putFlags (v == 65535) (v == 0) false false false
  | .kortestB a b =>
    let v := (s.k a ||| s.k b).toNat % 256
    s.putFlags (v == 255) (v == 0) false false false
  | .mov64 dst src => s.putGPR dst (s.reg src)
  | .mov32 dst src => s.putGPR32 dst ((s.reg src).setWidth 32)
  | .store64 addr src =>
    let a := (evalAddr s addr).toNat
    s.putMem (writeQ s.mem a (s.reg src))
  | .movImm32 dst imm => s.putGPR32 dst imm
  | .movImm64 dst imm => s.putGPR dst imm
  | .addImm64 dst imm =>
    let a := s.reg dst
    let y := a + imm
    let cf := decide (a.toNat + imm.toNat ≥ 2 ^ 64)
    let sf := y.msb
    let of := (a.msb == imm.msb) && (y.msb != a.msb)
    (s.putGPR dst y).putFlags cf (y == 0) sf of (parity8 y.toNat)
  | .subImm64 dst imm =>
    let a := s.reg dst
    let y := a - imm
    let cf := decide (a.toNat < imm.toNat)
    let sf := y.msb
    let of := (a.msb != imm.msb) && (y.msb != a.msb)
    (s.putGPR dst y).putFlags cf (y == 0) sf of (parity8 y.toNat)
  | .shlImm64 dst imm =>
    let a := s.reg dst
    let c := imm % 64
    let y := a <<< c
    if c = 0 then s
    else
      let cf := a.getLsbD (64 - c)
      let of := if c = 1 then y.msb != cf else s.of
      (s.putGPR dst y).putFlags cf (y == 0) y.msb of (parity8 y.toNat)
  | .or64 dst src =>
    let y := s.reg dst ||| s.reg src
    (s.putGPR dst y).putFlags false (y == 0) y.msb false (parity8 y.toNat)
  | .inc64 dst =>
    let a := s.reg dst
    let y := a + 1
    let of := !a.msb && y.msb
    -- INC preserves CF
    (s.putGPR dst y).putFlags s.cf (y == 0) y.msb of (parity8 y.toNat)
  | .cmpImm64 lhs imm =>
    let a := s.reg lhs
    let y := a - imm
    let cf := decide (a.toNat < imm.toNat)
    let sf := y.msb
    let of := (a.msb != imm.msb) && (y.msb != a.msb)
    s.putFlags cf (y == 0) sf of (parity8 y.toNat)
  | .cmp64 lhs rhs =>
    let a := s.reg lhs
    let b := s.reg rhs
    let y := a - b
    let cf := decide (a.toNat < b.toNat)
    let sf := y.msb
    let of := (a.msb != b.msb) && (y.msb != a.msb)
    s.putFlags cf (y == 0) sf of (parity8 y.toNat)
  | .test64 lhs rhs =>
    let y := s.reg lhs &&& s.reg rhs
    s.putFlags false (y == 0) y.msb false (parity8 y.toNat)
  | .test32 lhs rhs =>
    let y := (s.reg lhs).setWidth 32 &&& (s.reg rhs).setWidth 32
    s.putFlags false (y == 0) y.msb false (parity8 y.toNat)
  | .xor32 dst src =>
    let y := (s.reg dst).setWidth 32 ^^^ (s.reg src).setWidth 32
    (s.putGPR32 dst y).putFlags false (y == 0) y.msb false (parity8 y.toNat)
  | .lea dst addr => s.putGPR dst (evalAddr s addr)
  | .vzeroupper => s.vzeroupper
  | .nop => s
  | .vxor128 dst s1 s2 =>
    s.putZMM dst fun i => if i.val < 4 then s.zmm s1 i ^^^ s.zmm s2 i else 0
  | .vmovaLoad dst addr => s.putZMM dst (readZMM s.mem (evalAddr s addr).toNat)
  | .vpsrl32 dst src imm => s.putZMM dst fun i => s.zmm src i >>> imm
  | .vbcst128Rip dst off =>
    let a := (ripAddr s off).toNat
    s.putZMM dst fun i => readD s.mem (a + 4 * (i.val % 4))
  | .load32 dst addr => s.putGPR32 dst (readD s.mem (evalAddr s addr).toNat)
  | .shlImm32 dst imm =>
    let a := (s.reg dst).setWidth 32
    let y := a <<< imm
    let cf := a.getLsbD (32 - imm)
    -- OF is undefined unless the count is 1, and stays here, as in `shlImm64`
    let of := if imm = 1 then y.msb != cf else s.of
    (s.putGPR32 dst y).putFlags cf (y == 0) y.msb of (parity8 y.toNat)
  | .neg32 dst =>
    let a := (s.reg dst).setWidth 32
    let y := -a
    (s.putGPR32 dst y).putFlags (a != 0) (y == 0) y.msb (a.msb && y.msb) (parity8 y.toNat)
  | .dec64 dst =>
    let a := s.reg dst
    let y := a - 1
    -- DEC preserves CF
    (s.putGPR dst y).putFlags s.cf (y == 0) y.msb (a.msb && !y.msb) (parity8 y.toNat)
  | .add64 dst src =>
    let a := s.reg dst
    let b := s.reg src
    let y := a + b
    let cf := decide (a.toNat + b.toNat ≥ 2 ^ 64)
    let of := (a.msb == b.msb) && (y.msb != a.msb)
    (s.putGPR dst y).putFlags cf (y == 0) y.msb of (parity8 y.toNat)
  | .push64 src =>
    let a := s.reg rsp - 8
    (s.putGPR rsp a).putMem (writeQ s.mem a.toNat (s.reg src))
  | .pop64 dst =>
    let a := s.reg rsp
    (s.putGPR rsp (a + 8)).putGPR dst (readQ s.mem a.toNat)

def eval (s : Machine) (ops : List Instr) : Machine := ops.foldl step s

theorem eval_append (s : Machine) (xs ys : List Instr) :
    eval s (xs ++ ys) = eval (eval s xs) ys := List.foldl_append

/-- Memory permission check for a `VecSrc` operand. -/
def AllowedSrc (p : Permissions) (s : Machine) : VecSrc → Prop
  | .reg _ => True
  | .mem a => p.read (evalAddr s a).toNat 64
  | .bcst32 a => p.read (evalAddr s a).toNat 4
  | .bcst64 a => p.read (evalAddr s a).toNat 8

/-- Per-instruction memory permission obligation. -/
def Allowed (p : Permissions) (s : Machine) : Instr → Prop
  | .vfp32 _ _ _ _ _ src2 => AllowedSrc p s src2
  | .vfma32 _ _ _ _ _ src3 => AllowedSrc p s src3
  | .vsqrt32 _ _ _ src => AllowedSrc p s src
  | .vcmp32 _ _ _ src2 _ => AllowedSrc p s src2
  | .vmovLoad32 _ k _ addr =>
    ∀ i : Fin 16, maskActive s.k k i.val = true → p.read ((evalAddr s addr).toNat + 4 * i.val) 4
  | .vmovStore32 addr k _ =>
    ∀ i : Fin 16, maskActive s.k k i.val = true → p.write ((evalAddr s addr).toNat + 4 * i.val) 4
  | .vmovStore256 addr _ =>
    ∀ i : Fin 8, p.write ((evalAddr s addr).toNat + 4 * i.val) 4
  | .vcvtps2pdMem _ k _ addr =>
    ∀ i : Fin 8, maskActive s.k k i.val = true → p.read ((evalAddr s addr).toNat + 4 * i.val) 4
  | .vcvtpd2ps _ _ _ src => AllowedSrc p s src
  | .store64 addr _ => p.write (evalAddr s addr).toNat 8
  | .vbcst32Mem _ _ _ addr => p.read (evalAddr s addr).toNat 4
  | .vfp64 _ _ _ _ _ src2 => AllowedSrc p s src2
  | .vfma64 _ _ _ _ _ src3 => AllowedSrc p s src3
  | .vsqrt64 _ _ _ src => AllowedSrc p s src
  | .vcmp64 _ _ _ src2 _ => AllowedSrc p s src2
  | .vmovLoad64 _ k _ addr =>
    ∀ i : Fin 8, maskActive s.k k i.val = true → p.read ((evalAddr s addr).toNat + 8 * i.val) 8
  | .vmovStore64 addr k _ =>
    ∀ i : Fin 8, maskActive s.k k i.val = true → p.write ((evalAddr s addr).toNat + 8 * i.val) 8
  | .vbcst64Mem _ _ _ addr => p.read (evalAddr s addr).toNat 8
  | .vrndscale32 _ _ _ src _ => AllowedSrc p s src
  | .vrndscale64 _ _ _ src _ => AllowedSrc p s src
  | .vcvtps2dq _ _ _ _ src => AllowedSrc p s src
  | .vcvtpd2dq _ _ _ _ src => AllowedSrc p s src
  | .vcvtdq2ps _ _ _ _ src => AllowedSrc p s src
  | .vgetexp32 _ _ _ src => AllowedSrc p s src
  | .vgetexp64 _ _ _ src => AllowedSrc p s src
  | .vscalef32 _ _ _ _ _ src2 => AllowedSrc p s src2
  | .vscalef64 _ _ _ _ _ src2 => AllowedSrc p s src2
  | .vperm32 _ _ _ _ src2 => AllowedSrc p s src2
  | .vperm64 _ _ _ _ src2 => AllowedSrc p s src2
  | .vint32 _ _ _ _ _ src2 => AllowedSrc p s src2
  | .vint64 _ _ _ _ _ src2 => AllowedSrc p s src2
  | .vpdpbusd _ _ _ _ src2 => AllowedSrc p s src2
  | .vpcmpu32 _ _ _ src2 _ => AllowedSrc p s src2
  | .vpcmpu64 _ _ _ src2 _ => AllowedSrc p s src2
  | .kmovWStore addr _ => p.write (evalAddr s addr).toNat 2
  | .kmovBStore addr _ => p.write (evalAddr s addr).toNat 1
  | .vmovaLoad _ addr => p.read (evalAddr s addr).toNat 64 ∧ (evalAddr s addr).toNat % 64 = 0
  | .vbcst128Rip _ off => p.read (ripAddr s off).toNat 16
  | .load32 _ addr => p.read (evalAddr s addr).toNat 4
  | .push64 _ => p.write (s.reg rsp - 8).toNat 8
  | .pop64 _ => p.read (s.reg rsp).toNat 8
  | _ => True

def Safe (p : Permissions) (s : Machine) : List Instr → Prop
  | [] => True
  | op :: ops => Allowed p s op ∧ Safe p (step s op) ops

theorem safe_append (p : Permissions) (s : Machine) (xs ys : List Instr) :
    Safe p s (xs ++ ys) ↔ Safe p s xs ∧ Safe p (eval s xs) ys := by
  induction xs generalizing s with
  | nil => simp [Safe, eval]
  | cons x xs ih => simp only [List.cons_append, Safe, ih, and_assoc, eval, List.foldl_cons]

def taken (s : Machine) : Cond → Bool
  | .z  => s.zf
  | .nz => !s.zf
  | .b  => s.cf
  | .ae => !s.cf
  | .be => s.cf || s.zf
  | .a  => !s.cf && !s.zf
  | .l  => s.sf != s.of
  | .ge => s.sf == s.of
  | .le => s.zf || (s.sf != s.of)
  | .g  => !s.zf && (s.sf == s.of)

/-- Decoded execution of `bytes` from offset `pc` to `RET` (popping return RIP). -/
inductive Run (p : Permissions) (bytes : Code) : Nat → Machine → Machine → Prop
  | jmp {pc s ops target t} :
    decodeAt bytes pc = some (ops, .jmp target) →
    Safe p s ops →
    Run p bytes target (eval s ops) t →
    Run p bytes pc s t
  | jcc {pc s ops cc yes no t} :
    decodeAt bytes pc = some (ops, .jcc cc yes no) →
    Safe p s ops →
    Run p bytes (if taken (eval s ops) cc then yes else no) (eval s ops) t →
    Run p bytes pc s t
  | ret {pc s ops} :
    decodeAt bytes pc = some (ops, .ret) →
    Safe p s ops →
    p.stack ((eval s ops).reg rsp).toNat →
    Run p bytes pc s (eval s ops).ret

/-- A block that keeps MXCSR, its return address and every integer
register except possibly RAX meets the return contract. -/
theorem returns_of_eval {s e : Machine} (reg : ∀ r, r ≠ rax → e.reg r = s.reg r)
    (mxcsr : e.mxcsr = s.mxcsr)
    (rip : readLE e.mem (s.reg rsp).toNat 8 = readLE s.mem (s.reg rsp).toNat 8) :
    Returns s.toCore e.ret.toCore := by
  have sp : e.reg rsp = s.reg rsp := reg rsp (by decide)
  refine ⟨?_, ?_, mxcsr, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Machine.ret, Core.ret, Core.write, sp]
  · simp [Machine.ret, Core.ret, Core.write, sp, rip]
  all_goals
    simp only [Machine.ret, Core.ret, Core.write]
    rw [ite_eq_right (by decide)]
    exact reg _ (by decide)

/-- Determinism of decoded execution. -/
theorem Run.unique {p bytes pc s t u}
    (ht : Run p bytes pc s t) (hu : Run p bytes pc s u) : t = u := by
  induction ht with
  | jmp dec _ _ ih =>
    cases hu with
    | jmp dec' _ more => rw [dec] at dec'; cases dec'; exact ih more
    | jcc dec' _ _ => rw [dec] at dec'; cases dec'
    | ret dec' _ _ => rw [dec] at dec'; cases dec'
  | jcc dec _ _ ih =>
    cases hu with
    | jmp dec' _ _ => rw [dec] at dec'; cases dec'
    | jcc dec' _ more => rw [dec] at dec'; cases dec'; exact ih more
    | ret dec' _ _ => rw [dec] at dec'; cases dec'
  | ret dec _ _ =>
    cases hu with
    | jmp dec' _ _ => rw [dec] at dec'; cases dec'
    | jcc dec' _ _ => rw [dec] at dec'; cases dec'
    | ret dec' _ _ => rw [dec] at dec'; cases dec'; rfl

private theorem buildMask_foldl {n : Nat} (hn : n ≤ 64) (p : Fin n → Bool)
    (l : List (Fin n)) (acc : KVal) (j : Fin n) :
    (l.foldl (fun a x => if p x then a ||| (BitVec.ofNat 64 1 <<< x.val) else a) acc).getLsbD j.val =
      (acc.getLsbD j.val || (decide (j ∈ l) && p j)) := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih]
    by_cases hpx : p x = true
    · simp only [hpx, ↓reduceIte, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
      by_cases hxj : j = x
      · subst hxj
        simp [show j.val < 64 by omega, hpx]
      · have hne : j.val ≠ x.val := fun h => hxj (Fin.ext h)
        by_cases hlt : j.val < x.val
        · simp [hlt, hxj]
        · simp [hlt, show j.val - x.val ≠ 0 by omega, hxj]
    · have hpxf : p x = false := Bool.eq_false_iff.mpr hpx
      simp only [hpxf, Bool.false_eq_true, ↓reduceIte]
      by_cases hxj : j = x
      · subst hxj; simp [hpxf]
      · simp [hxj]

/-- Helper: `buildMask16` bit `i` equals `p i`. -/
theorem buildMask16_bit (p : Fin 16 → Bool) (i : Fin 16) :
    (buildMask16 p).getLsbD i.val = p i := by
  unfold buildMask16
  rw [buildMask_foldl (by decide)]
  simp

/-- Helper: `buildMask8` bit `i` equals `p i`. -/
theorem buildMask8_bit (p : Fin 8 → Bool) (i : Fin 8) :
    (buildMask8 p).getLsbD i.val = p i := by
  unfold buildMask8
  rw [buildMask_foldl (by decide)]
  simp

end AsIf.X86.ISA
