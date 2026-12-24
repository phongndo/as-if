import AsIf.X86.ISA.Syntax

/-!
Unified x86-64 binary decoder for long-mode numerical programs:
Legacy, REX, 2-byte VEX (`0xC5`), 3-byte VEX (`0xC4`), and 4-byte EVEX (`0x62`).

Reference: Intel 64 and IA-32 Architectures Software Developer's Manual,
Vol. 2 (325383-093US), §2.1–2.7 (ModR/M, SIB, VEX, EVEX, compressed disp8*N).
-/

namespace AsIf.X86.ISA

open AsIf.X86

private def bit (x i : Nat) : Nat := (x / 2 ^ i) % 2
private def invBit (x i : Nat) : Nat := 1 - bit x i

private def mkGPR (hi lo : Nat) : Reg := ⟨8 * (hi % 2) + lo % 8, by omega⟩
private def mkZMM (hi4 hi3 lo : Nat) : ZReg := ⟨16 * (hi4 % 2) + 8 * (hi3 % 2) + lo % 8, by omega⟩
private def mkK (lo : Nat) : KReg := ⟨lo % 8, by omega⟩

private def readS32 (a b c d : Byte) : Int := (imm32 a b c d).toInt

/-- Decode ModR/M + optional SIB + displacement for memory operands (`mod < 3`).
`dispScale` is the EVEX compressed disp8*N multiplier (1 for legacy/VEX, 64 for
512-bit Full tuple, 4 or 8 for broadcast/Tuple1_Scalar). -/
private def decodeMem (rexB rexX : Nat) (dispScale : Nat) (modrm : Byte) (tail : Code) :
    Option (Addr × Code) := do
  let md := modrm.toNat / 64
  guard (md < 3)
  let rm := modrm.toNat % 8
  if rm = 4 then
    -- SIB byte present
    let sib :: rest := tail | none
    let sc := 2 ^ (sib.toNat / 64)
    let idxNum := 8 * (rexX % 2) + (sib.toNat / 8 % 8)
    let baseLow := sib.toNat % 8
    let index : Option (Reg × Nat) :=
      if idxNum = 4 then none else some (⟨idxNum, by omega⟩, sc)
    match md, rest with
    | 0, _ =>
      if baseLow = 5 then
        let a :: b :: c :: d :: u := rest | none
        return (⟨none, index, readS32 a b c d⟩, u)
      else
        return (⟨some (mkGPR rexB baseLow), index, 0⟩, rest)
    | 1, d8 :: u =>
      return (⟨some (mkGPR rexB baseLow), index, d8.toInt * Int.ofNat dispScale⟩, u)
    | 2, a :: b :: c :: d :: u =>
      return (⟨some (mkGPR rexB baseLow), index, readS32 a b c d⟩, u)
    | _, _ => none
  else
    match md, tail with
    | 0, _ =>
      -- RIP-relative (mod=0, rm=5) is excluded here unless explicitly handled
      guard (rm ≠ 5)
      return (⟨some (mkGPR rexB rm), none, 0⟩, tail)
    | 1, d8 :: u =>
      return (⟨some (mkGPR rexB rm), none, d8.toInt * Int.ofNat dispScale⟩, u)
    | 2, a :: b :: c :: d :: u =>
      return (⟨some (mkGPR rexB rm), none, readS32 a b c d⟩, u)
    | _, _ => none

/-- Decode 2-byte VEX (`0xC5 p op ...`): `VZEROUPPER` and opmask `K*W`/`K*B`. -/
private def decodeVex2 (p op : Byte) (tail : Code) : Option (Instr × Code) := do
  if p.toNat = 0xf8 ∧ op.toNat = 0x77 then
    return (.vzeroupper, tail)
  let modrm :: rest := tail | none
  let pp := p.toNat % 4
  let l := bit p.toNat 2
  let vvvv := 15 - (p.toNat / 8 % 16)
  let r := invBit p.toNat 7
  let reg := (modrm.toNat / 8) % 8
  let rm := modrm.toNat % 8
  if modrm.toNat ≥ 192 then
    -- VEX.128 VXORPS (57 pp=0) and VPXOR (EF pp=1)
    if (op.toNat = 0x57 ∧ pp = 0 ∨ op.toNat = 0xef ∧ pp = 1) ∧ l = 0 then
      return (.vxor128 (mkZMM 0 r reg) ⟨vvvv, by omega⟩ (mkZMM 0 0 rm), rest)
    -- Register-register opmask instructions (L=1 for KAND/KOR/KXOR/KANDN, L=0 for KMOV/KORTEST)
    match op.toNat, pp, l with
    | 0x41, 0, 1 => return (.kbinW .kand (mkK reg) (mkK vvvv) (mkK rm), rest)
    | 0x41, 1, 1 => return (.kbinB .kand (mkK reg) (mkK vvvv) (mkK rm), rest)
    | 0x45, 0, 1 => return (.kbinW .kor (mkK reg) (mkK vvvv) (mkK rm), rest)
    | 0x45, 1, 1 => return (.kbinB .kor (mkK reg) (mkK vvvv) (mkK rm), rest)
    | 0x47, 0, 1 => return (.kbinW .kxor (mkK reg) (mkK vvvv) (mkK rm), rest)
    | 0x47, 1, 1 => return (.kbinB .kxor (mkK reg) (mkK vvvv) (mkK rm), rest)
    | 0x42, 0, 1 => return (.kbinW .kandn (mkK reg) (mkK vvvv) (mkK rm), rest)
    | 0x42, 1, 1 => return (.kbinB .kandn (mkK reg) (mkK vvvv) (mkK rm), rest)
    | 0x98, 0, 0 => return (.kortestW (mkK reg) (mkK rm), rest)
    | 0x98, 1, 0 => return (.kortestB (mkK reg) (mkK rm), rest)
    | 0x92, 0, 0 => return (.kmovWFromGPR (mkK reg) (mkGPR 0 rm), rest)
    | 0x93, 0, 0 => return (.kmovWToGPR (mkGPR r reg) (mkK rm), rest)
    | 0x93, 1, 0 => return (.kmovBToGPR (mkGPR r reg) (mkK rm), rest)
    | _, _, _ => none
  else
    -- Memory store of opmask: KMOVW m16, k (0x91 pp=0 L=0) / KMOVB m8, k (0x91 pp=1 L=0)
    -- Or 256-bit VEX VMOVUPS m256, ymm (0x11 pp=0 L=1 vvvv=0)
    if op.toNat = 0x11 ∧ pp = 0 ∧ l = 1 ∧ vvvv = 0 then
      let (addr, u) ← decodeMem 0 0 1 modrm rest
      return (.vmovStore256 addr (mkZMM 0 r reg), u)
    else do
      guard (op.toNat = 0x91 ∧ l = 0 ∧ vvvv = 0)
      let (addr, u) ← decodeMem 0 0 1 modrm rest
      match pp with
      | 0 => return (.kmovWStore addr (mkK reg), u)
      | 1 => return (.kmovBStore addr (mkK reg), u)
      | _ => none

/-- Decode 3-byte VEX (`0xC4 p1 p2 op ...`): extended opmask forms (`REX.B`/`X`/`W`). -/
private def decodeVex3 (p1 p2 op : Byte) (tail : Code) : Option (Instr × Code) := do
  let mmmmm := p1.toNat % 32
  guard (mmmmm = 1) -- 0F map
  let r := invBit p1.toNat 7
  let x := invBit p1.toNat 6
  let b := invBit p1.toNat 5
  let w := bit p2.toNat 7
  let vvvv := 15 - (p2.toNat / 8 % 16)
  let l := bit p2.toNat 2
  let pp := p2.toNat % 4
  let modrm :: rest := tail | none
  let reg := (modrm.toNat / 8) % 8
  let rm := modrm.toNat % 8
  if modrm.toNat ≥ 192 then
    -- VEX.128 VXORPS and VPXOR, which ignore W
    if (op.toNat = 0x57 ∧ pp = 0 ∨ op.toNat = 0xef ∧ pp = 1) ∧ l = 0 then
      return (.vxor128 (mkZMM 0 r reg) ⟨vvvv, by omega⟩ (mkZMM 0 b rm), rest)
    match op.toNat, pp, l, w with
    | 0x41, 0, 1, 0 => return (.kbinW .kand (mkK reg) (mkK vvvv) (mkK rm), rest)
    | 0x41, 1, 1, 0 => return (.kbinB .kand (mkK reg) (mkK vvvv) (mkK rm), rest)
    | 0x45, 0, 1, 0 => return (.kbinW .kor (mkK reg) (mkK vvvv) (mkK rm), rest)
    | 0x45, 1, 1, 0 => return (.kbinB .kor (mkK reg) (mkK vvvv) (mkK rm), rest)
    | 0x47, 0, 1, 0 => return (.kbinW .kxor (mkK reg) (mkK vvvv) (mkK rm), rest)
    | 0x47, 1, 1, 0 => return (.kbinB .kxor (mkK reg) (mkK vvvv) (mkK rm), rest)
    | 0x42, 0, 1, 0 => return (.kbinW .kandn (mkK reg) (mkK vvvv) (mkK rm), rest)
    | 0x42, 1, 1, 0 => return (.kbinB .kandn (mkK reg) (mkK vvvv) (mkK rm), rest)
    | 0x98, 0, 0, 0 => return (.kortestW (mkK reg) (mkK rm), rest)
    | 0x98, 1, 0, 0 => return (.kortestB (mkK reg) (mkK rm), rest)
    | 0x92, 0, 0, 0 => return (.kmovWFromGPR (mkK reg) (mkGPR b rm), rest)
    | 0x93, 0, 0, 0 => return (.kmovWToGPR (mkGPR r reg) (mkK rm), rest)
    | 0x93, 1, 0, 0 => return (.kmovBToGPR (mkGPR r reg) (mkK rm), rest)
    | _, _, _, _ => none
  else
    if op.toNat = 0x11 ∧ pp = 0 ∧ l = 1 ∧ vvvv = 0 ∧ w = 0 then
      let (addr, u) ← decodeMem b x 1 modrm rest
      return (.vmovStore256 addr (mkZMM 0 r reg), u)
    else do
      guard (op.toNat = 0x91 ∧ l = 0 ∧ vvvv = 0 ∧ w = 0)
      let (addr, u) ← decodeMem b x 1 modrm rest
      match pp with
      | 0 => return (.kmovWStore addr (mkK reg), u)
      | 1 => return (.kmovBStore addr (mkK reg), u)
      | _ => none

private def fmaKindOf (op : Nat) : Option FmaKind :=
  match op with
  | 0x98 => some .fmadd132 | 0xa8 => some .fmadd213 | 0xb8 => some .fmadd231
  | 0x9a => some .fmsub132 | 0xaa => some .fmsub213 | 0xba => some .fmsub231
  | 0x9c => some .fnmadd132 | 0xac => some .fnmadd213 | 0xbc => some .fnmadd231
  | 0x9e => some .fnmsub132 | 0xae => some .fnmsub213 | 0xbe => some .fnmsub231
  | _ => none

private def fpBinOpOf (op : Nat) : Option FpBinOp :=
  match op with
  | 0x58 => some .add
  | 0x5c => some .sub
  | 0x59 => some .mul
  | 0x5e => some .div
  | 0x5d => some .min
  | 0x5f => some .max
  | 0x54 => some .band
  | 0x56 => some .bor
  | 0x57 => some .bxor
  | _ => none

/-- Decode 4-byte EVEX (`0x62 p0 p1 p2 op modrm ...`) for 512-bit AVX-512
FP32, FP64, and INT32/INT64 instructions (including masks, zeroing, broadcasts,
and compressed disp8*N). -/
private def decodeEvex (p0 p1 p2 op modrm : Byte) (tail : Code) : Option (Instr × Code) := do
  -- P0: R X B R' 0 0 mm
  guard (bit p0.toNat 2 = 0 ∧ bit p0.toNat 3 = 0)
  let r  := invBit p0.toNat 7
  let x  := invBit p0.toNat 6
  let b  := invBit p0.toNat 5
  let r' := invBit p0.toNat 4
  let mm := p0.toNat % 4
  -- P1: W vvvv 1 pp
  guard (bit p1.toNat 2 = 1)
  let w    := bit p1.toNat 7
  let vvvv := 15 - (p1.toNat / 8 % 16)
  let pp   := p1.toNat % 4
  -- P2: z L'L b V' aaa
  let z   := bit p2.toNat 7 == 1
  let ll  := (p2.toNat / 32) % 4
  let bc  := bit p2.toNat 4 == 1
  let v'  := invBit p2.toNat 3
  let aaa := mkK (p2.toNat % 8)
  let regLow := (modrm.toNat / 8) % 8
  let rmLow  := modrm.toNat % 8
  let zDst : ZReg := mkZMM r' r regLow
  let zSrc1 : ZReg := ⟨16 * (v' % 2) + vvvv, by omega⟩
  let zSrc2 : ZReg := mkZMM x b rmLow
  let isReg := modrm.toNat ≥ 192
  -- EVEX embedded rounding ({er}): with a register operand and bc, L'L is the rounding mode
  -- Otherwise require 512-bit vector length (L'L = 2).
  let isER := isReg && bc
  let erMode : IEEE754.RMode :=
    match ll with
    | 0 => .rn | 1 => .rd | 2 => .ru | _ => .rz
  -- EVEX.128 VXORPS (57 pp=0 w=0) and VPXORD (EF pp=1 w=0) of registers, without a mask
  if ll = 0 ∧ mm = 1 ∧ (op.toNat = 0x57 ∧ pp = 0 ∨ op.toNat = 0xef ∧ pp = 1) ∧ w = 0 ∧ isReg ∧
      !bc ∧ !z ∧ aaa.val = 0 then
    return (.vxor128 zDst zSrc1 zSrc2, tail)
  guard (isER || ll = 2)
  -- Helper for source operand (register, 512-bit mem, or broadcast32/64)
  let getSrc (is64 : Bool) : Option (VecSrc × Code) := do
    if isReg then
      guard (!bc)
      return (.reg zSrc2, tail)
    else
      let scale := if bc then (if is64 then 8 else 4) else 64
      let (addr, u) ← decodeMem b x scale modrm tail
      return (if bc then (if is64 then .bcst64 addr else .bcst32 addr) else .mem addr, u)

  match mm with
  | 1 =>
    -- Map 0F: FP arithmetic, sqrt, cmp, moves, packed integer ALU
    -- 1. VMOVUPS/PD / VMOVDQU32/64 load (0x10 / 0x6F) and store (0x11 / 0x7F)
    if (op.toNat = 0x28 ∧ pp = 0 ∧ w = 0 ∨ op.toNat = 0x6f ∧ pp = 1) ∧ !isReg ∧ !bc then
      -- VMOVAPS (28 pp=0 w=0) and VMOVDQA32/64 (6F pp=1) load, without a mask
      guard (zSrc1.val = 0 ∧ !z ∧ aaa.val = 0)
      let (addr, u) ← decodeMem b x 64 modrm tail
      return (.vmovaLoad zDst addr, u)
    else if (op.toNat = 0x10 ∨ op.toNat = 0x6f) ∧ !isReg ∧ !bc then
      guard (zSrc1.val = 0)
      let (addr, u) ← decodeMem b x 64 modrm tail
      if op.toNat = 0x10 ∧ pp = 0 ∧ w = 0 then return (.vmovLoad32 zDst aaa z addr, u)
      if op.toNat = 0x10 ∧ pp = 1 ∧ w = 1 then return (.vmovLoad64 zDst aaa z addr, u)
      if op.toNat = 0x6f ∧ pp = 2 ∧ w = 0 then return (.vmovLoad32 zDst aaa z addr, u)
      if op.toNat = 0x6f ∧ pp = 2 ∧ w = 1 then return (.vmovLoad64 zDst aaa z addr, u)
      none
    else if (op.toNat = 0x11 ∨ op.toNat = 0x7f) ∧ !isReg ∧ !bc ∧ !z then
      guard (zSrc1.val = 0)
      let (addr, u) ← decodeMem b x 64 modrm tail
      if op.toNat = 0x11 ∧ pp = 0 ∧ w = 0 then return (.vmovStore32 addr aaa zDst, u)
      if op.toNat = 0x11 ∧ pp = 1 ∧ w = 1 then return (.vmovStore64 addr aaa zDst, u)
      if op.toNat = 0x7f ∧ pp = 2 ∧ w = 0 then return (.vmovStore32 addr aaa zDst, u)
      if op.toNat = 0x7f ∧ pp = 2 ∧ w = 1 then return (.vmovStore64 addr aaa zDst, u)
      none
    else if op.toNat = 0x72 ∧ pp = 1 ∧ w = 0 ∧ isReg ∧ !bc then
      -- VPSRLD zmm, zmm, imm8 (72 /2) without a mask. `vvvv` is the destination.
      guard (regLow = 2 ∧ !z ∧ aaa.val = 0)
      let imm :: u := tail | none
      return (.vpsrl32 zSrc1 zSrc2 imm.toNat, u)
    else if (op.toNat = 0x28 ∨ op.toNat = 0x10) ∧ isReg ∧ !bc then
      -- Register-to-register VMOVAPS/PD / VMOVUPS/PD
      guard (zSrc1.val = 0)
      if pp = 0 ∧ w = 0 then return (.vmovReg32 zDst aaa z zSrc2, tail)
      else if pp = 1 ∧ w = 1 then return (.vmovReg64 zDst aaa z zSrc2, tail)
      else none
    else if op.toNat = 0x5a then
      -- VCVTPS2PD (pp=0, w=0, Half tuple dispScale=32) / VCVTPD2PS (pp=1, w=1, supports {er})
      guard (zSrc1.val = 0)
      if pp = 0 ∧ w = 0 ∧ !bc then
        if isReg then return (.vcvtps2pdReg zDst aaa z zSrc2, tail)
        else
          let (addr, u) ← decodeMem b x 32 modrm tail
          return (.vcvtps2pdMem zDst aaa z addr, u)
      else if pp = 1 ∧ w = 1 then
        if isER then return (.vcvtpd2psR erMode zDst aaa z zSrc2, tail)
        else
          let (src, u) ← getSrc true
          return (.vcvtpd2ps zDst aaa z src, u)
      else none
    else if op.toNat = 0x5b ∧ w = 0 then
      -- VCVTDQ2PS (pp=0, supports {er}), VCVTPS2DQ (pp=1, supports {er}), VCVTTPS2DQ (pp=2, always .rz)
      guard (zSrc1.val = 0)
      if pp = 0 then
        if isER then return (.vcvtdq2ps erMode zDst aaa z (.reg zSrc2), tail)
        else
          let (src, u) ← getSrc false
          return (.vcvtdq2ps .rn zDst aaa z src, u)
      else if pp = 1 then
        if isER then return (.vcvtps2dq erMode zDst aaa z (.reg zSrc2), tail)
        else
          let (src, u) ← getSrc false
          return (.vcvtps2dq .rn zDst aaa z src, u)
      else if pp = 2 then
        if isER then return (.vcvtps2dq .rz zDst aaa z (.reg zSrc2), tail)
        else
          let (src, u) ← getSrc false
          return (.vcvtps2dq .rz zDst aaa z src, u)
      else none
    else if op.toNat = 0xe6 then
      -- VCVTTPD2DQ (pp=1, w=1, .rz), VCVTPD2DQ (pp=3, w=1, {er}), VCVTDQ2PD (pp=2, w=0, reg)
      guard (zSrc1.val = 0)
      if pp = 1 ∧ w = 1 then
        if isER then return (.vcvtpd2dq .rz zDst aaa z (.reg zSrc2), tail)
        else
          let (src, u) ← getSrc true
          return (.vcvtpd2dq .rz zDst aaa z src, u)
      else if pp = 3 ∧ w = 1 then
        if isER then return (.vcvtpd2dq erMode zDst aaa z (.reg zSrc2), tail)
        else
          let (src, u) ← getSrc true
          return (.vcvtpd2dq .rn zDst aaa z src, u)
      else if pp = 2 ∧ w = 0 ∧ isReg ∧ !bc then
        return (.vcvtdq2pdReg zDst aaa z zSrc2, tail)
      else none
    else if op.toNat = 0x51 then
      -- VSQRTPS (pp=0, w=0) / VSQRTPD (pp=1, w=1), supports {er}
      guard (zSrc1.val = 0)
      if pp = 0 ∧ w = 0 then
        if isER then return (.vsqrt32R erMode zDst aaa z zSrc2, tail)
        else
          let (src, u) ← getSrc false
          return (.vsqrt32 zDst aaa z src, u)
      else if pp = 1 ∧ w = 1 then
        if isER then return (.vsqrt64R erMode zDst aaa z zSrc2, tail)
        else
          let (src, u) ← getSrc true
          return (.vsqrt64 zDst aaa z src, u)
      else none
    else if op.toNat = 0xc2 then
      -- VCMPPS (pp=0, w=0) / VCMPPD (pp=1, w=1) -> opmask k_dst
      guard (!z ∧ r = 0 ∧ r' = 0)
      let kDst := mkK regLow
      if pp = 0 ∧ w = 0 then
        let (src, u) ← getSrc false
        let imm :: u2 := u | none
        return (.vcmp32 kDst aaa zSrc1 src imm.toNat, u2)
      else if pp = 1 ∧ w = 1 then
        let (src, u) ← getSrc true
        let imm :: u2 := u | none
        return (.vcmp64 kDst aaa zSrc1 src imm.toNat, u2)
      else none
    else if let some fop := fpBinOpOf op.toNat then
      if pp = 0 ∧ w = 0 then
        if isER then return (.vfp32R fop erMode zDst aaa z zSrc1 zSrc2, tail)
        else
          let (src, u) ← getSrc false
          return (.vfp32 fop zDst aaa z zSrc1 src, u)
      else if pp = 1 ∧ w = 1 then
        if isER then return (.vfp64R fop erMode zDst aaa z zSrc1 zSrc2, tail)
        else
          let (src, u) ← getSrc true
          return (.vfp64 fop zDst aaa z zSrc1 src, u)
      else none
    else if pp = 1 then
      -- Packed integer SIMD in 0F map with pp=66:
      -- VPADDD (FE w=0), VPADDQ (D4 w=1), VPSUBD (FA w=0), VPSUBQ (FB w=1),
      -- VPANDD (DB w=0), VPANDQ (DB w=1), VPORD (EB w=0), VPORQ (EB w=1),
      -- VPXORD (EF w=0), VPXORQ (EF w=1)
      let iop32 : Option IntVecOp :=
        match op.toNat, w with
        | 0xfe, 0 => some .add | 0xfa, 0 => some .sub
        | 0xdb, 0 => some .band | 0xeb, 0 => some .bor | 0xef, 0 => some .bxor
        | _, _ => none
      let iop64 : Option IntVecOp :=
        match op.toNat, w with
        | 0xd4, 1 => some .add | 0xfb, 1 => some .sub
        | 0xdb, 1 => some .band | 0xeb, 1 => some .bor | 0xef, 1 => some .bxor
        | _, _ => none
      if let some iop := iop32 then
        let (src, u) ← getSrc false
        return (.vint32 iop zDst aaa z zSrc1 src, u)
      else if let some iop := iop64 then
        let (src, u) ← getSrc true
        return (.vint64 iop zDst aaa z zSrc1 src, u)
      else none
    else none
  | 2 =>
    -- Map 0F38: FMA (supports {er}), broadcasts, VPERMPS/PD, VSCALEF, VGETEXP, VPMULLD, VPMAXU, VPMINU
    guard (pp = 1)
    if let some fk := fmaKindOf op.toNat then
      if w = 0 then
        if isER then return (.vfma32R fk erMode zDst aaa z zSrc1 zSrc2, tail)
        else
          let (src, u) ← getSrc false
          return (.vfma32 fk zDst aaa z zSrc1 src, u)
      else
        if isER then return (.vfma64R fk erMode zDst aaa z zSrc1 zSrc2, tail)
        else
          let (src, u) ← getSrc true
          return (.vfma64 fk zDst aaa z zSrc1 src, u)
    else if op.toNat = 0x16 then
      -- VPERMPS (w=0) / VPERMPD (w=1)
      if w = 0 then
        let (src, u) ← getSrc false
        return (.vperm32 zDst aaa z zSrc1 src, u)
      else
        let (src, u) ← getSrc true
        return (.vperm64 zDst aaa z zSrc1 src, u)
    else if op.toNat = 0x2c then
      -- VSCALEFPS (w=0) / VSCALEFPD (w=1), supports {er}
      if w = 0 then
        if isER then return (.vscalef32 erMode zDst aaa z zSrc1 (.reg zSrc2), tail)
        else
          let (src, u) ← getSrc false
          return (.vscalef32 .rn zDst aaa z zSrc1 src, u)
      else
        if isER then return (.vscalef64 erMode zDst aaa z zSrc1 (.reg zSrc2), tail)
        else
          let (src, u) ← getSrc true
          return (.vscalef64 .rn zDst aaa z zSrc1 src, u)
    else if op.toNat = 0x42 then
      -- VGETEXPPS (w=0) / VGETEXPPD (w=1)
      guard (zSrc1.val = 0)
      if w = 0 then
        if isER then return (.vgetexp32 zDst aaa z (.reg zSrc2), tail)
        else
          let (src, u) ← getSrc false
          return (.vgetexp32 zDst aaa z src, u)
      else
        if isER then return (.vgetexp64 zDst aaa z (.reg zSrc2), tail)
        else
          let (src, u) ← getSrc true
          return (.vgetexp64 zDst aaa z src, u)
    else if op.toNat = 0x40 ∧ w = 0 then
      -- VPMULLD
      let (src, u) ← getSrc false
      return (.vint32 .mul zDst aaa z zSrc1 src, u)
    else if op.toNat = 0x50 ∧ w = 0 then
      -- VPDPBUSD (AVX-512 VNNI: EVEX.512.66.0F38.W0 50 /r)
      let (src, u) ← getSrc false
      return (.vpdpbusd zDst aaa z zSrc1 src, u)
    else if op.toNat = 0x18 ∧ w = 0 then
      -- VBROADCASTSS zmm, xmm/m32
      guard (zSrc1.val = 0 ∧ !bc)
      if isReg then return (.vbcst32Reg zDst aaa z zSrc2, tail)
      else
        let (addr, u) ← decodeMem b x 4 modrm tail
        return (.vbcst32Mem zDst aaa z addr, u)
    else if op.toNat = 0x19 ∧ w = 1 then
      -- VBROADCASTSD zmm, xmm/m64
      guard (zSrc1.val = 0 ∧ !bc)
      if isReg then return (.vbcst64Reg zDst aaa z zSrc2, tail)
      else
        let (addr, u) ← decodeMem b x 8 modrm tail
        return (.vbcst64Mem zDst aaa z addr, u)
    else if op.toNat = 0x7c ∧ isReg ∧ !bc then
      -- VPBROADCASTD zmm, r32 (w=0) / VPBROADCASTQ zmm, r64 (w=1)
      guard (zSrc1.val = 0)
      if w = 0 then return (.vpbcast32GPR zDst aaa z (mkGPR b rmLow), tail)
      else return (.vpbcast64GPR zDst aaa z (mkGPR b rmLow), tail)
    else if op.toNat = 0x3f then
      -- VPMAXUD (w=0) / VPMAXUQ (w=1)
      if w = 0 then
        let (src, u) ← getSrc false
        return (.vint32 .maxu zDst aaa z zSrc1 src, u)
      else
        let (src, u) ← getSrc true
        return (.vint64 .maxu zDst aaa z zSrc1 src, u)
    else if op.toNat = 0x3b then
      -- VPMINUD (w=0) / VPMINUQ (w=1)
      if w = 0 then
        let (src, u) ← getSrc false
        return (.vint32 .minu zDst aaa z zSrc1 src, u)
      else
        let (src, u) ← getSrc true
        return (.vint64 .minu zDst aaa z zSrc1 src, u)
    else none
  | 3 =>
    -- Map 0F3A: VPCMPUD/UQ (0x1E), VRNDSCALEPS (0x08 w=0), VRNDSCALEPD (0x09 w=1)
    guard (pp = 1)
    -- AVX-512DQ VRANGEPS. Only unmasked ZMM register forms with
    -- sign taken from the selected argument, no SAE or broadcast.
    if op.toNat = 0x50 then
      guard (w = 0 ∧ isReg ∧ !bc ∧ !z ∧ aaa.val = 0)
      let imm :: rest := tail | none
      guard (imm.toNat = 6 ∨ imm.toNat = 7)
      return (.vrangeAbs32 (imm.toNat == 7) zDst zSrc1 zSrc2, rest)
    if op.toNat = 0x1e then
      guard (!z ∧ r = 0 ∧ r' = 0)
      let kDst := mkK regLow
      if w = 0 then
        let (src, u) ← getSrc false
        let imm :: u2 := u | none
        return (.vpcmpu32 kDst aaa zSrc1 src imm.toNat, u2)
      else
        let (src, u) ← getSrc true
        let imm :: u2 := u | none
        return (.vpcmpu64 kDst aaa zSrc1 src imm.toNat, u2)
    else if op.toNat = 0x08 ∧ w = 0 then
      guard (zSrc1.val = 0)
      if isER then
        let imm :: u2 := tail | none
        return (.vrndscale32 zDst aaa z (.reg zSrc2) imm.toNat, u2)
      else
        let (src, u) ← getSrc false
        let imm :: u2 := u | none
        return (.vrndscale32 zDst aaa z src imm.toNat, u2)
    else if op.toNat = 0x09 ∧ w = 1 then
      guard (zSrc1.val = 0)
      if isER then
        let imm :: u2 := tail | none
        return (.vrndscale64 zDst aaa z (.reg zSrc2) imm.toNat, u2)
      else
        let (src, u) ← getSrc true
        let imm :: u2 := u | none
        return (.vrndscale64 zDst aaa z src imm.toNat, u2)
    else none
  | _ => none

/-- Decode a load whose address counts from RIP: `VBROADCASTI32X4 zmm, [rip + disp32]`
(EVEX.512.66.0F38.W0 5A) without a mask. `decodeInstr` refuses these, as only the decoder of a block
knows the offset of the next instruction. -/
private def decodeRip (size : Nat) : Code → Option (Instr × Code)
  | b :: p0 :: p1 :: p2 :: op :: modrm :: d0 :: d1 :: d2 :: d3 :: u => do
    guard (b.toNat = 0x62 ∧ p0.toNat % 16 = 2 ∧ p0.toNat / 32 % 4 = 3 ∧ p1.toNat = 0x7d ∧
      p2.toNat = 0x48 ∧ op.toNat = 0x5a ∧ modrm.toNat / 64 = 0 ∧ modrm.toNat % 8 = 5)
    let dst := mkZMM (invBit p0.toNat 4) (invBit p0.toNat 7) (modrm.toNat / 8 % 8)
    return (.vbcst128Rip dst (Int.ofNat (size - u.length) + readS32 d0 d1 d2 d3), u)
  | _ => none

/-- Decode a single straight-line instruction (non-branch, non-ret). -/
def decodeInstr : Code → Option (Instr × Code)
  | [] => none
  | b :: tail => do
    -- 4-byte EVEX
    if b.toNat = 0x62 then
      let p0 :: p1 :: p2 :: op :: modrm :: rest := tail | none
      decodeEvex p0 p1 p2 op modrm rest
    -- 2-byte VEX
    else if b.toNat = 0xc5 then
      let p :: op :: rest := tail | none
      decodeVex2 p op rest
    -- 3-byte VEX
    else if b.toNat = 0xc4 then
      let p1 :: p2 :: op :: rest := tail | none
      decodeVex3 p1 p2 op rest
    -- NOP (0x90) and multi-byte NOPs (0F 1F /0, 66 [2E] 0F 1F /0)
    else if b.toNat = 0x90 then
      return (.nop, tail)
    else if b.toNat = 0x0f then
      let op2 :: m :: rest := tail | none
      guard (op2.toNat = 0x1f ∧ (m.toNat / 8) % 8 = 0)
      if m.toNat ≥ 192 then return (.nop, rest)
      else
        let (_, u) ← decodeMem 0 0 1 m rest
        return (.nop, u)
    else if b.toNat = 0x66 then
      let rest0 := match tail with | p :: r => if p.toNat = 0x2e then r else tail | [] => []
      let op1 :: op2 :: m :: rest := rest0 | none
      guard (op1.toNat = 0x0f ∧ op2.toNat = 0x1f ∧ (m.toNat / 8) % 8 = 0)
      if m.toNat ≥ 192 then return (.nop, rest)
      else
        let (_, u) ← decodeMem 0 0 1 m rest
        return (.nop, u)
    -- 32-bit TEST r32, r32 (0x85 /r)
    else if b.toNat = 0x85 then
      let m :: rest := tail | none
      guard (m.toNat ≥ 192)
      return (.test32 (mkGPR 0 (m.toNat % 8)) (mkGPR 0 (m.toNat / 8 % 8)), rest)
    -- 32-bit MOV r32, imm32 (0xB8..0xBF)
    else if 0xb8 ≤ b.toNat ∧ b.toNat ≤ 0xbf then
      let i0 :: i1 :: i2 :: i3 :: rest := tail | none
      return (.movImm32 (mkGPR 0 (b.toNat - 0xb8)) (imm32 i0 i1 i2 i3), rest)
    -- 32-bit XOR r32, r32 (0x31 /r)
    else if b.toNat = 0x31 then
      let m :: rest := tail | none
      guard (m.toNat ≥ 192)
      return (.xor32 (mkGPR 0 (m.toNat % 8)) (mkGPR 0 (m.toNat / 8 % 8)), rest)
    -- 32-bit MOV r32, r32 (0x89 /r)
    else if b.toNat = 0x89 then
      let m :: rest := tail | none
      guard (m.toNat ≥ 192)
      return (.mov32 (mkGPR 0 (m.toNat % 8)) (mkGPR 0 (m.toNat / 8 % 8)), rest)
    -- 32-bit MOV r32, m32 (0x8B /r)
    else if b.toNat = 0x8b then
      let m :: rest := tail | none
      let (addr, u) ← decodeMem 0 0 1 m rest
      return (.load32 (mkGPR 0 (m.toNat / 8 % 8)) addr, u)
    -- 32-bit SHL r32, imm8 (0xC1 /4), where the count is not zero
    else if b.toNat = 0xc1 then
      let m :: i :: rest := tail | none
      guard (m.toNat ≥ 192 ∧ m.toNat / 8 % 8 = 4 ∧ i.toNat % 32 ≠ 0)
      return (.shlImm32 (mkGPR 0 (m.toNat % 8)) (i.toNat % 32), rest)
    -- 32-bit NEG r32 (0xF7 /3)
    else if b.toNat = 0xf7 then
      let m :: rest := tail | none
      guard (m.toNat ≥ 192 ∧ m.toNat / 8 % 8 = 3)
      return (.neg32 (mkGPR 0 (m.toNat % 8)), rest)
    -- PUSH r64 (0x50..0x57) and POP r64 (0x58..0x5F), but not of RSP
    else if 0x50 ≤ b.toNat ∧ b.toNat ≤ 0x57 then
      guard (b.toNat ≠ 0x54)
      return (.push64 (mkGPR 0 (b.toNat - 0x50)), tail)
    else if 0x58 ≤ b.toNat ∧ b.toNat ≤ 0x5f then
      guard (b.toNat ≠ 0x5c)
      return (.pop64 (mkGPR 0 (b.toNat - 0x58)), tail)
    -- REX prefix (0x40..0x4F)
    else if 0x40 ≤ b.toNat ∧ b.toNat ≤ 0x4f then
      let w := bit b.toNat 3
      let r := bit b.toNat 2
      let x := bit b.toNat 1
      let bBit := bit b.toNat 0
      let op :: rest := tail | none
      match w, op.toNat, rest with
      | 1, 0x89, m :: u =>
        if m.toNat ≥ 192 then
          return (.mov64 (mkGPR bBit (m.toNat % 8)) (mkGPR r (m.toNat / 8 % 8)), u)
        else
          let (addr, u2) ← decodeMem bBit x 1 m u
          return (.store64 addr (mkGPR r (m.toNat / 8 % 8)), u2)
      | 0, 0x89, m :: u =>
        guard (m.toNat ≥ 192)
        return (.mov32 (mkGPR bBit (m.toNat % 8)) (mkGPR r (m.toNat / 8 % 8)), u)
      | 0, 0x31, m :: u =>
        guard (m.toNat ≥ 192)
        return (.xor32 (mkGPR bBit (m.toNat % 8)) (mkGPR r (m.toNat / 8 % 8)), u)
      | 1, 0x85, m :: u =>
        guard (m.toNat ≥ 192)
        return (.test64 (mkGPR bBit (m.toNat % 8)) (mkGPR r (m.toNat / 8 % 8)), u)
      | 0, 0x85, m :: u =>
        guard (m.toNat ≥ 192)
        return (.test32 (mkGPR bBit (m.toNat % 8)) (mkGPR r (m.toNat / 8 % 8)), u)
      | 1, 0x09, m :: u =>
        guard (m.toNat ≥ 192)
        return (.or64 (mkGPR bBit (m.toNat % 8)) (mkGPR r (m.toNat / 8 % 8)), u)
      | 1, 0xc1, m :: i :: u =>
        guard (m.toNat ≥ 192 ∧ (m.toNat / 8) % 8 = 4)
        return (.shlImm64 (mkGPR bBit (m.toNat % 8)) (i.toNat % 64), u)
      | 1, 0xff, m :: u =>
        guard (m.toNat ≥ 192 ∧ (m.toNat / 8) % 8 ≤ 1)
        if (m.toNat / 8) % 8 = 1 then return (.dec64 (mkGPR bBit (m.toNat % 8)), u)
        return (.inc64 (mkGPR bBit (m.toNat % 8)), u)
      | 1, 0x01, m :: u =>
        guard (m.toNat ≥ 192)
        return (.add64 (mkGPR bBit (m.toNat % 8)) (mkGPR r (m.toNat / 8 % 8)), u)
      | 0, 0x8b, m :: u =>
        let (addr, u2) ← decodeMem bBit x 1 m u
        return (.load32 (mkGPR r (m.toNat / 8 % 8)) addr, u2)
      | 0, 0xc1, m :: i :: u =>
        guard (m.toNat ≥ 192 ∧ m.toNat / 8 % 8 = 4 ∧ i.toNat % 32 ≠ 0)
        return (.shlImm32 (mkGPR bBit (m.toNat % 8)) (i.toNat % 32), u)
      | 0, 0xf7, m :: u =>
        guard (m.toNat ≥ 192 ∧ m.toNat / 8 % 8 = 3)
        return (.neg32 (mkGPR bBit (m.toNat % 8)), u)
      | 1, 0x39, m :: u =>
        guard (m.toNat ≥ 192)
        return (.cmp64 (mkGPR bBit (m.toNat % 8)) (mkGPR r (m.toNat / 8 % 8)), u)
      | 1, 0x83, m :: i :: u =>
        guard (m.toNat ≥ 192)
        let dst := mkGPR bBit (m.toNat % 8)
        let imm := i.signExtend 64
        match (m.toNat / 8) % 8 with
        | 0 => return (.addImm64 dst imm, u)
        | 5 => return (.subImm64 dst imm, u)
        | 7 => return (.cmpImm64 dst imm, u)
        | _ => none
      | 1, 0x81, m :: i0 :: i1 :: i2 :: i3 :: u =>
        guard (m.toNat ≥ 192)
        let dst := mkGPR bBit (m.toNat % 8)
        let imm := (imm32 i0 i1 i2 i3).signExtend 64
        match (m.toNat / 8) % 8 with
        | 0 => return (.addImm64 dst imm, u)
        | 5 => return (.subImm64 dst imm, u)
        | 7 => return (.cmpImm64 dst imm, u)
        | _ => none
      | 1, 0x8d, m :: u =>
        -- LEA r64, mem
        let (addr, u2) ← decodeMem bBit x 1 m u
        return (.lea (mkGPR r (m.toNat / 8 % 8)) addr, u2)
      | 1, opNat, i0 :: i1 :: i2 :: i3 :: i4 :: i5 :: i6 :: i7 :: u =>
        guard (0xb8 ≤ opNat ∧ opNat ≤ 0xbf)
        let lo := (imm32 i0 i1 i2 i3).toNat
        let hi := (imm32 i4 i5 i6 i7).toNat
        return (.movImm64 (mkGPR bBit (opNat - 0xb8)) (BitVec.ofNat 64 (lo + 2 ^ 32 * hi)), u)
      | 0, opNat, u =>
        guard (0x50 ≤ opNat ∧ opNat ≤ 0x5f ∧ r = 0 ∧ x = 0)
        let reg := mkGPR bBit (opNat % 8)
        guard (reg ≠ rsp)
        return (if opNat < 0x58 then .push64 reg else .pop64 reg, u)
      | _, _, _ => none
    else none

private def condOf (nibble : Nat) : Option Cond :=
  match nibble with
  | 0x2 => some .b
  | 0x3 => some .ae
  | 0x4 => some .z
  | 0x5 => some .nz
  | 0x6 => some .be
  | 0x7 => some .a
  | 0xc => some .l
  | 0xd => some .ge
  | 0xe => some .le
  | 0xf => some .g
  | _ => none

private def mkBranch (cc : Cond) (next : Nat) (rel : Int) : Option Block := do
  let target := Int.ofNat next + rel
  guard (0 ≤ target)
  return ([], .jcc cc target.toNat next)

private def decodeBlockFuel (size : Nat) : Nat → Code → Option Block
  | 0, _ | _, [] => none
  | fuel + 1, b :: tail => do
    match b.toNat, tail with
    | 0xc3, _ => return ([], .ret)
    | 0xeb, i :: u =>
      let next := size - u.length
      let target := Int.ofNat next + i.toInt
      guard (0 ≤ target)
      return ([], .jmp target.toNat)
    | 0xe9, a :: b' :: c :: d :: u =>
      let next := size - u.length
      let target := Int.ofNat next + readS32 a b' c d
      guard (0 ≤ target)
      return ([], .jmp target.toNat)
    | 0x0f, ext :: a :: b' :: c :: d :: u =>
      if 0x80 ≤ ext.toNat ∧ ext.toNat ≤ 0x8f then
        let cc ← condOf (ext.toNat - 0x80)
        mkBranch cc (size - u.length) (readS32 a b' c d)
      else
        let (ins, rest) ← decodeInstr (b :: tail) <|> decodeRip size (b :: tail)
        let (more, term) ← decodeBlockFuel size fuel rest
        return (ins :: more, term)
    | op, i :: u =>
      if 0x70 ≤ op ∧ op ≤ 0x7f then
        let cc ← condOf (op - 0x70)
        mkBranch cc (size - u.length) i.toInt
      else
        let (ins, rest) ← decodeInstr (b :: tail) <|> decodeRip size (b :: tail)
        let (more, term) ← decodeBlockFuel size fuel rest
        return (ins :: more, term)
    | _, _ =>
      let (ins, rest) ← decodeInstr (b :: tail) <|> decodeRip size (b :: tail)
      let (more, term) ← decodeBlockFuel size fuel rest
      return (ins :: more, term)

/-- Decode the basic block starting at byte offset `pc` in `bytes`. -/
def decodeAt (bytes : Code) (pc : Nat) : Option Block :=
  decodeBlockFuel bytes.length bytes.length (bytes.drop pc)

end AsIf.X86.ISA
