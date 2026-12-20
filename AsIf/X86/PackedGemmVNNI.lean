import AsIf.X86.QuantDot

/-!
End-to-end ELF machine-code verification of the Zen 5 AVX-512 VNNI register-tiled
**2-row × 2-token batched quantized GEMM microkernel** `as_if_vnni_gemm_2x2_loop`
(`kernels/x86_64/packed_gemm_vnni.S`, 118 bytes).

Directly decodes the exact 118 ELF `.text` bytes via `AsIf.X86.ISA.decodeAt`,
proves `ISA.Run` termination and System V AMD64 ABI `Returns` + memory frame
preservation for arbitrary chunk count `n`, and proves **raw-binary batch
invariance**: every one of the 4 register-tiled outputs `(c00, c01, c10, c11)`
computed by sharing weight loads `zmm4 = W0`, `zmm5 = W1` across tokens `(X0, X1)`
is bit-for-bit identical to calling `AsIf.X86.QuantDot.vnniAcc` independently
(`B = 2` register-tiled GEMM == 4 isolated `B = 1` VNNI dots).
Live mapped bytes are pinned by `tools/check_text.py`.
-/

namespace AsIf.X86.PackedGemmVNNI

open AsIf AsIf.X86 AsIf.X86.ISA AsIf.X86.QuantDot

/-- Exact 118-byte `.text` of `as_if_vnni_gemm_2x2_loop` (`build/packed_gemm_vnni-x86_64.o`). -/
def bytes : Code :=
  [ 0x62, 0xf1, 0x7d, 0x48, 0xef, 0xc0,
    0x62, 0xf1, 0x75, 0x48, 0xef, 0xc9,
    0x62, 0xf1, 0x6d, 0x48, 0xef, 0xd2,
    0x62, 0xf1, 0x65, 0x48, 0xef, 0xdb,
    0x4d, 0x85, 0xc9,
    0x74, 0x3a,
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x27,
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x2e,
    0x62, 0xf2, 0x5d, 0x48, 0x50, 0x02,
    0x62, 0xf2, 0x5d, 0x48, 0x50, 0x09,
    0x62, 0xf2, 0x55, 0x48, 0x50, 0x12,
    0x62, 0xf2, 0x55, 0x48, 0x50, 0x19,
    0x48, 0x83, 0xc7, 0x40,
    0x48, 0x83, 0xc6, 0x40,
    0x48, 0x83, 0xc2, 0x40,
    0x48, 0x83, 0xc1, 0x40,
    0x49, 0x83, 0xe9, 0x01,
    0x75, 0xc6,
    0x62, 0xd1, 0x7c, 0x48, 0x11, 0x00,
    0x62, 0xd1, 0x7c, 0x48, 0x11, 0x48, 0x01,
    0x62, 0xd1, 0x7c, 0x48, 0x11, 0x50, 0x02,
    0x62, 0xd1, 0x7c, 0x48, 0x11, 0x58, 0x03,
    0xc5, 0xf8, 0x77,
    0xc3 ]

private abbrev z0 : ZReg := ⟨0, by decide⟩
private abbrev z1 : ZReg := ⟨1, by decide⟩
private abbrev z2 : ZReg := ⟨2, by decide⟩
private abbrev z3 : ZReg := ⟨3, by decide⟩
private abbrev z4 : ZReg := ⟨4, by decide⟩
private abbrev z5 : ZReg := ⟨5, by decide⟩
private abbrev k0 : KReg := ⟨0, by decide⟩
private abbrev r8 : Reg := 8
private abbrev r9 : Reg := 9
private def addrOff (r : Reg) (d : Int) : Addr := ⟨some r, none, d⟩

/-! ### Decoded basic blocks from raw ELF `.text` bytes -/

private def opsEntry : List Instr :=
  [ .vint32 .bxor z0 k0 false z0 (.reg z0),
    .vint32 .bxor z1 k0 false z1 (.reg z1),
    .vint32 .bxor z2 k0 false z2 (.reg z2),
    .vint32 .bxor z3 k0 false z3 (.reg z3),
    .test64 r9 r9 ]

private def opsLoop : List Instr :=
  [ .vmovLoad32 z4 k0 false (addrOff rdi 0),
    .vmovLoad32 z5 k0 false (addrOff rsi 0),
    .vpdpbusd z0 k0 false z4 (.mem (addrOff rdx 0)),
    .vpdpbusd z1 k0 false z4 (.mem (addrOff rcx 0)),
    .vpdpbusd z2 k0 false z5 (.mem (addrOff rdx 0)),
    .vpdpbusd z3 k0 false z5 (.mem (addrOff rcx 0)),
    .addImm64 rdi (BitVec.ofNat 64 64),
    .addImm64 rsi (BitVec.ofNat 64 64),
    .addImm64 rdx (BitVec.ofNat 64 64),
    .addImm64 rcx (BitVec.ofNat 64 64),
    .subImm64 r9  (BitVec.ofNat 64 1) ]

private def opsDone : List Instr :=
  [ .vmovStore32 (addrOff r8 0)   k0 z0,
    .vmovStore32 (addrOff r8 64)  k0 z1,
    .vmovStore32 (addrOff r8 128) k0 z2,
    .vmovStore32 (addrOff r8 192) k0 z3,
    .vzeroupper ]

theorem decode_entry : decodeAt bytes 0  = some (opsEntry, .jcc .z 87 29) := by decide +kernel
theorem decode_loop  : decodeAt bytes 29 = some (opsLoop,  .jcc .nz 29 87) := by decide +kernel
theorem decode_done  : decodeAt bytes 87 = some (opsDone,  .ret) := by decide +kernel

/-! ### Helper lemmas -/

private theorem evalAddr_off0 (s : Machine) (r : Reg) :
    evalAddr s (addrOff r 0) = s.reg r := by
  simp [evalAddr, addrOff]

private theorem evalAddr_offPos (s : Machine) (r : Reg) (d : Nat)
    (h : (s.reg r).toNat + d < 2 ^ 64) :
    (evalAddr s (addrOff r (Int.ofNat d))).toNat = (s.reg r).toNat + d := by
  simp [evalAddr, addrOff, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : d < 2 ^ 64),
    Nat.mod_eq_of_lt h]

private theorem evalAddr_putMem (s : Machine) (m : Memory) (a : Addr) :
    evalAddr (s.putMem m) a = evalAddr s a := rfl

private theorem qword_add_toNat {x : QWord} {k : Nat} (h : x.toNat + k < 2 ^ 64) :
    (x + BitVec.ofNat 64 k).toNat = x.toNat + k := by
  have hk : k < 2 ^ 64 := by omega
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
  exact Nat.mod_eq_of_lt h

private theorem qword_sub1_toNat {x : QWord} (h : 0 < x.toNat) :
    (x - BitVec.ofNat 64 1).toNat = x.toNat - 1 := by
  have hx := x.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have : (2 ^ 64 - 1 + x.toNat) % 2 ^ 64 = x.toNat - 1 := by omega
  omega

private theorem qword_sub1_eq_zero_iff {x : QWord} (h : 0 < x.toNat) :
    (x - BitVec.ofNat 64 1 == 0#64) = decide (x.toNat = 1) := by
  have hsub := qword_sub1_toNat h
  by_cases h1 : x.toNat = 1
  · have hz : x - BitVec.ofNat 64 1 = 0#64 := BitVec.eq_of_toNat_eq (by simp [hsub, h1])
    simp [hz, h1]
  · have hne : x - BitVec.ofNat 64 1 ≠ 0#64 := by
      intro heq
      have := congrArg BitVec.toNat heq
      simp [hsub] at this
      omega
    simp [hne, h1]

private theorem applyMask32_k0 (kf : KReg → KVal) (old res : ZVal) :
    applyMask32 kf 0 false old res = res := by
  funext i
  simp [applyMask32, maskActive]

private theorem vpxord_self_zero (v : ZVal) :
    (fun i : Fin 16 => intVec32 .bxor (v i) (v i)) = fun _ => 0#32 := by
  funext i
  simp [intVec32]

private theorem readD_writeZMM_disjoint {m : Memory} {base addr : Nat} {v : ZVal}
    (hdisj : base + 64 ≤ addr ∨ addr + 4 ≤ base) :
    readD (writeZMM m base v) addr = readD m addr := by
  simp only [readD, readLE]
  rw [writeZMM_ne (by omega), writeZMM_ne (by omega),
      writeZMM_ne (by omega), writeZMM_ne (by omega)]

/-! ### Loop-body summary & induction over `k` remaining chunks -/

private theorem loop_safe {p : Permissions} (s : Machine)
    (hp_w0 : ∀ i : Fin 16, p.read ((s.reg rdi).toNat + 4 * i.val) 4)
    (hp_w1 : ∀ i : Fin 16, p.read ((s.reg rsi).toNat + 4 * i.val) 4)
    (hp_x0 : p.read (s.reg rdx).toNat 64)
    (hp_x1 : p.read (s.reg rcx).toNat 64) :
    Safe p s opsLoop := by
  unfold opsLoop Safe
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial, trivial, trivial, trivial, trivial, trivial⟩
  · simp only [Allowed, evalAddr_off0, maskActive, ↓reduceIte]
    exact fun i _ => hp_w0 i
  · simp only [Allowed, ISA.step, evalAddr_off0, Machine.putZMM, maskActive, ↓reduceIte]
    exact fun i _ => hp_w1 i
  · simp only [Allowed, AllowedSrc, ISA.step, evalAddr_off0, Machine.putZMM]
    exact hp_x0
  · simp only [Allowed, AllowedSrc, ISA.step, evalAddr_off0, Machine.putZMM]
    exact hp_x1
  · simp only [Allowed, AllowedSrc, ISA.step, evalAddr_off0, Machine.putZMM]
    exact hp_x0
  · simp only [Allowed, AllowedSrc, ISA.step, evalAddr_off0, Machine.putZMM]
    exact hp_x1

private theorem loop_step_summary (s : Machine) :
    let e := eval s opsLoop
    let u0 : ZVal := fun i => readD s.mem ((s.reg rdi).toNat + 4 * i.val)
    let u1 : ZVal := fun i => readD s.mem ((s.reg rsi).toNat + 4 * i.val)
    let v0 : ZVal := fun i => readD s.mem ((s.reg rdx).toNat + 4 * i.val)
    let v1 : ZVal := fun i => readD s.mem ((s.reg rcx).toNat + 4 * i.val)
    e.mem = s.mem ∧
    e.mxcsr = s.mxcsr ∧
    e.reg rdi = s.reg rdi + BitVec.ofNat 64 64 ∧
    e.reg rsi = s.reg rsi + BitVec.ofNat 64 64 ∧
    e.reg rdx = s.reg rdx + BitVec.ofNat 64 64 ∧
    e.reg rcx = s.reg rcx + BitVec.ofNat 64 64 ∧
    e.reg r9  = s.reg r9  - BitVec.ofNat 64 1 ∧
    (∀ r : Reg, r ≠ rdi → r ≠ rsi → r ≠ rdx → r ≠ rcx → r ≠ r9 → e.reg r = s.reg r) ∧
    e.zmm z0 = vnniStep16 (s.zmm z0) u0 v0 ∧
    e.zmm z1 = vnniStep16 (s.zmm z1) u0 v1 ∧
    e.zmm z2 = vnniStep16 (s.zmm z2) u1 v0 ∧
    e.zmm z3 = vnniStep16 (s.zmm z3) u1 v1 ∧
    e.zf = (s.reg r9 - BitVec.ofNat 64 1 == 0#64) := by
  dsimp only
  generalize hs1  : ISA.step s   (.vmovLoad32 z4 k0 false (addrOff rdi 0)) = s1
  generalize hs2  : ISA.step s1  (.vmovLoad32 z5 k0 false (addrOff rsi 0)) = s2
  generalize hs3  : ISA.step s2  (.vpdpbusd z0 k0 false z4 (.mem (addrOff rdx 0))) = s3
  generalize hs4  : ISA.step s3  (.vpdpbusd z1 k0 false z4 (.mem (addrOff rcx 0))) = s4
  generalize hs5  : ISA.step s4  (.vpdpbusd z2 k0 false z5 (.mem (addrOff rdx 0))) = s5
  generalize hs6  : ISA.step s5  (.vpdpbusd z3 k0 false z5 (.mem (addrOff rcx 0))) = s6
  generalize hs7  : ISA.step s6  (.addImm64 rdi (BitVec.ofNat 64 64)) = s7
  generalize hs8  : ISA.step s7  (.addImm64 rsi (BitVec.ofNat 64 64)) = s8
  generalize hs9  : ISA.step s8  (.addImm64 rdx (BitVec.ofNat 64 64)) = s9
  generalize hs10 : ISA.step s9  (.addImm64 rcx (BitVec.ofNat 64 64)) = s10
  generalize hs11 : ISA.step s10 (.subImm64 r9  (BitVec.ofNat 64 1))  = s11
  have he : eval s opsLoop = s11 := by
    simp only [opsLoop, eval, List.foldl_cons, List.foldl_nil, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11]
  rw [he]
  -- Memory & MXCSR invariants across all 11 instructions
  have hm1 : s1.mem = s.mem := by rw [← hs1]; rfl
  have hm2 : s2.mem = s.mem := by rw [← hs2]; exact hm1
  have hm3 : s3.mem = s.mem := by rw [← hs3]; exact hm2
  have hm4 : s4.mem = s.mem := by rw [← hs4]; exact hm3
  have hm5 : s5.mem = s.mem := by rw [← hs5]; exact hm4
  have hm6 : s6.mem = s.mem := by rw [← hs6]; exact hm5
  have hm7 : s7.mem = s.mem := by rw [← hs7]; exact hm6
  have hm8 : s8.mem = s.mem := by rw [← hs8]; exact hm7
  have hm9 : s9.mem = s.mem := by rw [← hs9]; exact hm8
  have hm10 : s10.mem = s.mem := by rw [← hs10]; exact hm9
  have hm11 : s11.mem = s.mem := by rw [← hs11]; exact hm10
  have hx1 : s1.mxcsr = s.mxcsr := by rw [← hs1]; rfl
  have hx2 : s2.mxcsr = s.mxcsr := by rw [← hs2]; exact hx1
  have hx3 : s3.mxcsr = s.mxcsr := by rw [← hs3]; exact hx2
  have hx4 : s4.mxcsr = s.mxcsr := by rw [← hs4]; exact hx3
  have hx5 : s5.mxcsr = s.mxcsr := by rw [← hs5]; exact hx4
  have hx6 : s6.mxcsr = s.mxcsr := by rw [← hs6]; exact hx5
  have hx7 : s7.mxcsr = s.mxcsr := by rw [← hs7]; exact hx6
  have hx8 : s8.mxcsr = s.mxcsr := by rw [← hs8]; exact hx7
  have hx9 : s9.mxcsr = s.mxcsr := by rw [← hs9]; exact hx8
  have hx10 : s10.mxcsr = s.mxcsr := by rw [← hs10]; exact hx9
  have hx11 : s11.mxcsr = s.mxcsr := by rw [← hs11]; exact hx10
  -- GPRs preserved across vector instructions s1..s6
  have hr6 : ∀ r, s6.reg r = s.reg r := fun r => by
    rw [← hs6, ← hs5, ← hs4, ← hs3, ← hs2, ← hs1]; rfl
  have hr1 : ∀ r, s1.reg r = s.reg r := fun r => by rw [← hs1]; rfl
  have hr2 : ∀ r, s2.reg r = s.reg r := fun r => by rw [← hs2, ← hs1]; rfl
  have hr3 : ∀ r, s3.reg r = s.reg r := fun r => by rw [← hs3, ← hs2, ← hs1]; rfl
  have hr4 : ∀ r, s4.reg r = s.reg r := fun r => by rw [← hs4, ← hs3, ← hs2, ← hs1]; rfl
  have hr5 : ∀ r, s5.reg r = s.reg r := fun r => by rw [← hs5, ← hs4, ← hs3, ← hs2, ← hs1]; rfl
  -- Loads into z4, z5
  have hz4_1 : s1.zmm z4 = fun i : Fin 16 => readD s.mem ((s.reg rdi).toNat + 4 * i.val) := by
    rw [← hs1]; simp [ISA.step, evalAddr_off0, applyMask32_k0, Machine.putZMM]
  have hz4_2 : s2.zmm z4 = s1.zmm z4 := by rw [← hs2]; simp [ISA.step, Machine.putZMM, z4, z5]
  have hz5_2 : s2.zmm z5 = fun i : Fin 16 => readD s.mem ((s.reg rsi).toNat + 4 * i.val) := by
    rw [← hs2]; simp [ISA.step, evalAddr_off0, applyMask32_k0, Machine.putZMM, hm1, hr1]
  have hz0_2 : s2.zmm z0 = s.zmm z0 := by rw [← hs2, ← hs1]; simp [ISA.step, Machine.putZMM, z0, z4, z5]
  have hz1_2 : s2.zmm z1 = s.zmm z1 := by rw [← hs2, ← hs1]; simp [ISA.step, Machine.putZMM, z1, z4, z5]
  have hz2_2 : s2.zmm z2 = s.zmm z2 := by rw [← hs2, ← hs1]; simp [ISA.step, Machine.putZMM, z2, z4, z5]
  have hz3_2 : s2.zmm z3 = s.zmm z3 := by rw [← hs2, ← hs1]; simp [ISA.step, Machine.putZMM, z3, z4, z5]
  -- 4 VPDPBUSD updates (z0, z1, z2, z3)
  have hz0_3 : s3.zmm z0 = vnniStep16 (s.zmm z0)
      (fun i => readD s.mem ((s.reg rdi).toNat + 4 * i.val))
      (fun i => readD s.mem ((s.reg rdx).toNat + 4 * i.val)) := by
    rw [← hs3]
    simp only [ISA.step, evalVecSrc, evalAddr_off0, hm2, hr2, hz0_2, hz4_2, hz4_1,
      Machine.putZMM, ↓reduceIte, readZMM]
    rfl
  have hz4_3 : s3.zmm z4 = s2.zmm z4 := by rw [← hs3]; simp [ISA.step, Machine.putZMM, z4, z0]
  have hz5_3 : s3.zmm z5 = s2.zmm z5 := by rw [← hs3]; simp [ISA.step, Machine.putZMM, z5, z0]
  have hz1_3 : s3.zmm z1 = s.zmm z1 := by rw [← hs3]; simp [ISA.step, Machine.putZMM, z1, z0]; exact hz1_2
  have hz2_3 : s3.zmm z2 = s.zmm z2 := by rw [← hs3]; simp [ISA.step, Machine.putZMM, z2, z0]; exact hz2_2
  have hz3_3 : s3.zmm z3 = s.zmm z3 := by rw [← hs3]; simp [ISA.step, Machine.putZMM, z3, z0]; exact hz3_2
  have hz1_4 : s4.zmm z1 = vnniStep16 (s.zmm z1)
      (fun i => readD s.mem ((s.reg rdi).toNat + 4 * i.val))
      (fun i => readD s.mem ((s.reg rcx).toNat + 4 * i.val)) := by
    rw [← hs4]
    simp only [ISA.step, evalVecSrc, evalAddr_off0, hm3, hr3, hz1_3, hz4_3, hz4_2, hz4_1,
      Machine.putZMM, ↓reduceIte, readZMM]
    rfl
  have hz0_4 : s4.zmm z0 = s3.zmm z0 := by rw [← hs4]; simp [ISA.step, Machine.putZMM, z0, z1]
  have hz5_4 : s4.zmm z5 = s2.zmm z5 := by rw [← hs4]; simp [ISA.step, Machine.putZMM, z5, z1]; exact hz5_3
  have hz2_4 : s4.zmm z2 = s.zmm z2 := by rw [← hs4]; simp [ISA.step, Machine.putZMM, z2, z1]; exact hz2_3
  have hz3_4 : s4.zmm z3 = s.zmm z3 := by rw [← hs4]; simp [ISA.step, Machine.putZMM, z3, z1]; exact hz3_3
  have hz2_5 : s5.zmm z2 = vnniStep16 (s.zmm z2)
      (fun i => readD s.mem ((s.reg rsi).toNat + 4 * i.val))
      (fun i => readD s.mem ((s.reg rdx).toNat + 4 * i.val)) := by
    rw [← hs5]
    simp only [ISA.step, evalVecSrc, evalAddr_off0, hm4, hr4, hz2_4, hz5_4, hz5_2,
      Machine.putZMM, ↓reduceIte, readZMM]
    rfl
  have hz0_5 : s5.zmm z0 = s3.zmm z0 := by rw [← hs5]; simp [ISA.step, Machine.putZMM, z0, z2]; exact hz0_4
  have hz1_5 : s5.zmm z1 = s4.zmm z1 := by rw [← hs5]; simp [ISA.step, Machine.putZMM, z1, z2]
  have hz5_5 : s5.zmm z5 = s2.zmm z5 := by rw [← hs5]; simp [ISA.step, Machine.putZMM, z5, z2]; exact hz5_4
  have hz3_5 : s5.zmm z3 = s.zmm z3 := by rw [← hs5]; simp [ISA.step, Machine.putZMM, z3, z2]; exact hz3_4
  have hz3_6 : s6.zmm z3 = vnniStep16 (s.zmm z3)
      (fun i => readD s.mem ((s.reg rsi).toNat + 4 * i.val))
      (fun i => readD s.mem ((s.reg rcx).toNat + 4 * i.val)) := by
    rw [← hs6]
    simp only [ISA.step, evalVecSrc, evalAddr_off0, hm5, hr5, hz3_5, hz5_5, hz5_2,
      Machine.putZMM, ↓reduceIte, readZMM]
    rfl
  have hz0_6 : s6.zmm z0 = s3.zmm z0 := by rw [← hs6]; simp [ISA.step, Machine.putZMM, z0, z3]; exact hz0_5
  have hz1_6 : s6.zmm z1 = s4.zmm z1 := by rw [← hs6]; simp [ISA.step, Machine.putZMM, z1, z3]; exact hz1_5
  have hz2_6 : s6.zmm z2 = s5.zmm z2 := by rw [← hs6]; simp [ISA.step, Machine.putZMM, z2, z3]
  -- ZMM preserved across scalar pointer updates s7..s11
  have hz_tail : ∀ z, s11.zmm z = s6.zmm z := fun z => by
    rw [← hs11, ← hs10, ← hs9, ← hs8, ← hs7]; rfl
  -- Pointer updates s7..s11
  have h7_rdi : s7.reg rdi = s.reg rdi + BitVec.ofNat 64 64 := by
    rw [← hs7]; simp [ISA.step, Machine.putFlags, Machine.putGPR, Core.write, hr6]
  have h7_ne : ∀ r, r ≠ rdi → s7.reg r = s.reg r := fun r h => by
    rw [← hs7]; simp [ISA.step, Machine.putFlags, Machine.putGPR, Core.write, h, hr6]
  have h8_rdi : s8.reg rdi = s.reg rdi + BitVec.ofNat 64 64 := by
    rw [← hs8]; simp [ISA.step, Machine.putFlags, Machine.putGPR, Core.write, show rdi ≠ rsi by decide, h7_rdi]
  have h8_rsi : s8.reg rsi = s.reg rsi + BitVec.ofNat 64 64 := by
    rw [← hs8]; simp [ISA.step, Machine.putFlags, Machine.putGPR, Core.write, h7_ne rsi (by decide)]
  have h8_ne : ∀ r, r ≠ rdi → r ≠ rsi → s8.reg r = s.reg r := fun r h1 h2 => by
    rw [← hs8]; simp [ISA.step, Machine.putFlags, Machine.putGPR, Core.write, h2, h7_ne r h1]
  have h9_rdi : s9.reg rdi = s.reg rdi + BitVec.ofNat 64 64 := by
    rw [← hs9]; simp [ISA.step, Machine.putFlags, Machine.putGPR, Core.write, show rdi ≠ rdx by decide, h8_rdi]
  have h9_rsi : s9.reg rsi = s.reg rsi + BitVec.ofNat 64 64 := by
    rw [← hs9]; simp [ISA.step, Machine.putFlags, Machine.putGPR, Core.write, show rsi ≠ rdx by decide, h8_rsi]
  have h9_rdx : s9.reg rdx = s.reg rdx + BitVec.ofNat 64 64 := by
    rw [← hs9]; simp [ISA.step, Machine.putFlags, Machine.putGPR, Core.write, h8_ne rdx (by decide) (by decide)]
  have h9_ne : ∀ r, r ≠ rdi → r ≠ rsi → r ≠ rdx → s9.reg r = s.reg r := fun r h1 h2 h3 => by
    rw [← hs9]; simp [ISA.step, Machine.putFlags, Machine.putGPR, Core.write, h3, h8_ne r h1 h2]
  have h10_rdi : s10.reg rdi = s.reg rdi + BitVec.ofNat 64 64 := by
    rw [← hs10]; simp [ISA.step, Machine.putFlags, Machine.putGPR, Core.write, show rdi ≠ rcx by decide, h9_rdi]
  have h10_rsi : s10.reg rsi = s.reg rsi + BitVec.ofNat 64 64 := by
    rw [← hs10]; simp [ISA.step, Machine.putFlags, Machine.putGPR, Core.write, show rsi ≠ rcx by decide, h9_rsi]
  have h10_rdx : s10.reg rdx = s.reg rdx + BitVec.ofNat 64 64 := by
    rw [← hs10]; simp [ISA.step, Machine.putFlags, Machine.putGPR, Core.write, show rdx ≠ rcx by decide, h9_rdx]
  have h10_rcx : s10.reg rcx = s.reg rcx + BitVec.ofNat 64 64 := by
    rw [← hs10]; simp [ISA.step, Machine.putFlags, Machine.putGPR, Core.write,
      h9_ne rcx (by decide) (by decide) (by decide)]
  have h10_ne : ∀ r, r ≠ rdi → r ≠ rsi → r ≠ rdx → r ≠ rcx → s10.reg r = s.reg r := fun r h1 h2 h3 h4 => by
    rw [← hs10]; simp [ISA.step, Machine.putFlags, Machine.putGPR, Core.write, h4, h9_ne r h1 h2 h3]
  refine ⟨hm11, hx11, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hs11]; simp [ISA.step, Machine.putFlags, Machine.putGPR, Core.write, show rdi ≠ r9 by decide, h10_rdi]
  · rw [← hs11]; simp [ISA.step, Machine.putFlags, Machine.putGPR, Core.write, show rsi ≠ r9 by decide, h10_rsi]
  · rw [← hs11]; simp [ISA.step, Machine.putFlags, Machine.putGPR, Core.write, show rdx ≠ r9 by decide, h10_rdx]
  · rw [← hs11]; simp [ISA.step, Machine.putFlags, Machine.putGPR, Core.write, show rcx ≠ r9 by decide, h10_rcx]
  · rw [← hs11]; simp [ISA.step, Machine.putFlags, Machine.putGPR, Core.write,
      h10_ne r9 (by decide) (by decide) (by decide) (by decide)]
  · intro r h1 h2 h3 h4 h5
    rw [← hs11]; simp [ISA.step, Machine.putFlags, Machine.putGPR, Core.write, h5, h10_ne r h1 h2 h3 h4]
  · rw [hz_tail z0, hz0_6, hz0_3]
  · rw [hz_tail z1, hz1_6, hz1_4]
  · rw [hz_tail z2, hz2_6, hz2_5]
  · rw [hz_tail z3, hz3_6]
  · rw [← hs11]; simp [ISA.step, Machine.putFlags, Machine.putGPR,
      h10_ne r9 (by decide) (by decide) (by decide) (by decide)]

private theorem run_loop (p : Permissions) :
    ∀ (k : Nat) (s : Machine),
      (s.reg r9).toNat = k →
      (s.reg rdi).toNat + 64 * k < 2 ^ 64 →
      (s.reg rsi).toNat + 64 * k < 2 ^ 64 →
      (s.reg rdx).toNat + 64 * k < 2 ^ 64 →
      (s.reg rcx).toNat + 64 * k < 2 ^ 64 →
      (s.reg r8).toNat + 256 < 2 ^ 64 →
      (∀ t < k, ∀ i : Fin 16, p.read ((s.reg rdi).toNat + 64 * t + 4 * i.val) 4) →
      (∀ t < k, ∀ i : Fin 16, p.read ((s.reg rsi).toNat + 64 * t + 4 * i.val) 4) →
      (∀ t < k, p.read ((s.reg rdx).toNat + 64 * t) 64) →
      (∀ t < k, p.read ((s.reg rcx).toNat + 64 * t) 64) →
      (∀ blk < 4, ∀ i : Fin 16, p.write ((s.reg r8).toNat + 64 * blk + 4 * i.val) 4) →
      p.stack (s.reg rsp).toNat →
      ((s.reg r8).toNat + 256 ≤ (s.reg rsp).toNat ∨ (s.reg rsp).toNat + 8 ≤ (s.reg r8).toNat) →
      ∃ t, ISA.Run p bytes (if k = 0 then 87 else 29) s t ∧
        Returns s.toCore t.toCore ∧
        (∀ a, ¬ ((s.reg r8).toNat ≤ a ∧ a < (s.reg r8).toNat + 256) → t.mem a = s.mem a) ∧
        (∀ i : Fin 16,
          readD t.mem ((s.reg r8).toNat + 4 * i.val) =
            vnniFold16 s.mem (s.reg rdi).toNat (s.reg rdx).toNat k (s.zmm z0) i ∧
          readD t.mem ((s.reg r8).toNat + 64 + 4 * i.val) =
            vnniFold16 s.mem (s.reg rdi).toNat (s.reg rcx).toNat k (s.zmm z1) i ∧
          readD t.mem ((s.reg r8).toNat + 128 + 4 * i.val) =
            vnniFold16 s.mem (s.reg rsi).toNat (s.reg rdx).toNat k (s.zmm z2) i ∧
          readD t.mem ((s.reg r8).toNat + 192 + 4 * i.val) =
            vnniFold16 s.mem (s.reg rsi).toNat (s.reg rcx).toNat k (s.zmm z3) i) := by
  intro k
  induction k with
  | zero =>
    intro s _ _ _ _ _ hr8 _ _ _ _ hpw hpstk hdisj
    simp only [↓reduceIte]
    have ha0 : (evalAddr s (addrOff r8 0)).toNat = (s.reg r8).toNat := by rw [evalAddr_off0]
    have ha1 : (evalAddr s (addrOff r8 64)).toNat = (s.reg r8).toNat + 64 := evalAddr_offPos s r8 64 (by omega)
    have ha2 : (evalAddr s (addrOff r8 128)).toNat = (s.reg r8).toNat + 128 := evalAddr_offPos s r8 128 (by omega)
    have ha3 : (evalAddr s (addrOff r8 192)).toNat = (s.reg r8).toNat + 192 := evalAddr_offPos s r8 192 (by omega)
    have hsafe : Safe p s opsDone := by
      unfold opsDone Safe
      refine ⟨?_, ?_, ?_, ?_, trivial, trivial⟩
      · simp only [Allowed, ha0, maskActive, ↓reduceIte]
        intro i _; have h := hpw 0 (by decide) i; simpa using h
      · simp only [Allowed, ISA.step, evalAddr_putMem, ha1, maskActive, ↓reduceIte]
        intro i _; have h := hpw 1 (by decide) i; simpa using h
      · simp only [Allowed, ISA.step, evalAddr_putMem, ha2, maskActive, ↓reduceIte]
        intro i _; have h := hpw 2 (by decide) i; simpa using h
      · simp only [Allowed, ISA.step, evalAddr_putMem, ha3, maskActive, ↓reduceIte]
        intro i _; have h := hpw 3 (by decide) i; simpa using h
    let e := eval s opsDone
    let m0 := writeZMM s.mem (s.reg r8).toNat (s.zmm z0)
    let m1 := writeZMM m0 ((s.reg r8).toNat + 64) (s.zmm z1)
    let m2 := writeZMM m1 ((s.reg r8).toNat + 128) (s.zmm z2)
    let m3 := writeZMM m2 ((s.reg r8).toNat + 192) (s.zmm z3)
    have he_mem : e.mem = m3 := by
      have hput_mem : ∀ (st : Machine) (m : Memory), (st.putMem m).mem = m := fun _ _ => rfl
      have hput_k   : ∀ (st : Machine) (m : Memory), (st.putMem m).k = st.k := fun _ _ => rfl
      have hput_zmm : ∀ (st : Machine) (m : Memory), (st.putMem m).zmm = st.zmm := fun _ _ => rfl
      simp only [e, m3, m2, m1, m0, opsDone, eval, List.foldl_cons, List.foldl_nil, ISA.step,
        evalAddr_putMem, hput_mem, hput_k, hput_zmm, Machine.vzeroupper,
        ha0, ha1, ha2, ha3, writeZMMMasked32, writeZMM, maskActive, k0, ↓reduceIte]
    have he_reg : ∀ r : Reg, e.reg r = s.reg r := by
      intro r; simp [e, opsDone, eval, ISA.step, Machine.putMem, Machine.vzeroupper]
    have he_mx : e.mxcsr = s.mxcsr := by
      simp [e, opsDone, eval, ISA.step, Machine.putMem, Machine.vzeroupper]
    have hstk' : p.stack (e.reg rsp).toNat := by rw [he_reg rsp]; exact hpstk
    refine ⟨{ e with toCore := e.toCore.ret }, ISA.Run.ret decode_done hsafe hstk', ?_, ?_, ?_⟩
    · have hmem_stk : readLE e.mem (s.reg rsp).toNat 8 = readLE s.mem (s.reg rsp).toNat 8 := by
        rw [he_mem]
        rw [readLE_writeZMM_disjoint (by omega), readLE_writeZMM_disjoint (by omega),
            readLE_writeZMM_disjoint (by omega), readLE_writeZMM_disjoint (by omega)]
      refine ⟨?_, ?_, he_mx, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [Core.ret, Core.write, he_reg rsp]
      · simp [Core.ret, Core.write, he_reg rsp, hmem_stk]
      · simp [Core.ret, Core.write, show rbx ≠ rsp by decide, he_reg rbx]
      · simp [Core.ret, Core.write, show rbp ≠ rsp by decide, he_reg rbp]
      · simp [Core.ret, Core.write, show (12 : Reg) ≠ rsp by decide, he_reg 12]
      · simp [Core.ret, Core.write, show (13 : Reg) ≠ rsp by decide, he_reg 13]
      · simp [Core.ret, Core.write, show (14 : Reg) ≠ rsp by decide, he_reg 14]
      · simp [Core.ret, Core.write, show (15 : Reg) ≠ rsp by decide, he_reg 15]
    · intro a hna
      change e.mem a = s.mem a
      rw [he_mem]
      dsimp only [m3, m2, m1, m0]
      rw [writeZMM_ne (by omega), writeZMM_ne (by omega), writeZMM_ne (by omega), writeZMM_ne (by omega)]
    · intro i
      simp only [vnniFold16]
      have hi := i.isLt
      refine ⟨?_, ?_, ?_, ?_⟩
      · change readD e.mem ((s.reg r8).toNat + 4 * i.val) = s.zmm z0 i
        rw [he_mem]; dsimp only [m3, m2, m1, m0]
        rw [readD_writeZMM_disjoint (by omega), readD_writeZMM_disjoint (by omega),
            readD_writeZMM_disjoint (by omega)]
        exact readD_writeZMM ..
      · change readD e.mem ((s.reg r8).toNat + 64 + 4 * i.val) = s.zmm z1 i
        rw [he_mem]; dsimp only [m3, m2, m1, m0]
        rw [readD_writeZMM_disjoint (by omega), readD_writeZMM_disjoint (by omega)]
        exact readD_writeZMM ..
      · change readD e.mem ((s.reg r8).toNat + 128 + 4 * i.val) = s.zmm z2 i
        rw [he_mem]; dsimp only [m3, m2, m1, m0]
        rw [readD_writeZMM_disjoint (by omega)]
        exact readD_writeZMM ..
      · change readD e.mem ((s.reg r8).toNat + 192 + 4 * i.val) = s.zmm z3 i
        rw [he_mem]; dsimp only [m3, m2, m1, m0]
        exact readD_writeZMM ..
  | succ k ih =>
    intro s hr9 hw0 hw1 hx0 hx1 hr8 hr_w0 hr_w1 hr_x0 hr_x1 hpw hpstk hdisj
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hsafe : Safe p s opsLoop := by
      have h0w0 := hr_w0 0 (by omega)
      have h0w1 := hr_w1 0 (by omega)
      have h0x0 := hr_x0 0 (by omega)
      have h0x1 := hr_x1 0 (by omega)
      simp only [Nat.mul_zero, Nat.add_zero] at h0w0 h0w1 h0x0 h0x1
      exact loop_safe s h0w0 h0w1 h0x0 h0x1
    have ⟨he_mem, he_mx, he_rdi, he_rsi, he_rdx, he_rcx, he_r9, he_oth,
          he_z0, he_z1, he_z2, he_z3, he_zf⟩ := loop_step_summary s
    let e := eval s opsLoop
    have he_rdi_nat : (e.reg rdi).toNat = (s.reg rdi).toNat + 64 := by
      rw [he_rdi]; exact qword_add_toNat (by omega)
    have he_rsi_nat : (e.reg rsi).toNat = (s.reg rsi).toNat + 64 := by
      rw [he_rsi]; exact qword_add_toNat (by omega)
    have he_rdx_nat : (e.reg rdx).toNat = (s.reg rdx).toNat + 64 := by
      rw [he_rdx]; exact qword_add_toNat (by omega)
    have he_rcx_nat : (e.reg rcx).toNat = (s.reg rcx).toNat + 64 := by
      rw [he_rcx]; exact qword_add_toNat (by omega)
    have he_r9_nat : (e.reg r9).toNat = k := by
      rw [he_r9, qword_sub1_toNat (by omega)]; omega
    have he_r8 : e.reg r8 = s.reg r8 :=
      he_oth r8 (by decide) (by decide) (by decide) (by decide) (by decide)
    have he_rsp : e.reg rsp = s.reg rsp :=
      he_oth rsp (by decide) (by decide) (by decide) (by decide) (by decide)
    have hr_w0' : ∀ t < k, ∀ i : Fin 16, p.read ((e.reg rdi).toNat + 64 * t + 4 * i.val) 4 := by
      intro t ht i; rw [he_rdi_nat]
      have h1 : (s.reg rdi).toNat + 64 + 64 * t + 4 * i.val = (s.reg rdi).toNat + 64 * (t + 1) + 4 * i.val := by omega
      rw [h1]; exact hr_w0 (t + 1) (by omega) i
    have hr_w1' : ∀ t < k, ∀ i : Fin 16, p.read ((e.reg rsi).toNat + 64 * t + 4 * i.val) 4 := by
      intro t ht i; rw [he_rsi_nat]
      have h1 : (s.reg rsi).toNat + 64 + 64 * t + 4 * i.val = (s.reg rsi).toNat + 64 * (t + 1) + 4 * i.val := by omega
      rw [h1]; exact hr_w1 (t + 1) (by omega) i
    have hr_x0' : ∀ t < k, p.read ((e.reg rdx).toNat + 64 * t) 64 := by
      intro t ht; rw [he_rdx_nat]
      have h1 : (s.reg rdx).toNat + 64 + 64 * t = (s.reg rdx).toNat + 64 * (t + 1) := by omega
      rw [h1]; exact hr_x0 (t + 1) (by omega)
    have hr_x1' : ∀ t < k, p.read ((e.reg rcx).toNat + 64 * t) 64 := by
      intro t ht; rw [he_rcx_nat]
      have h1 : (s.reg rcx).toNat + 64 + 64 * t = (s.reg rcx).toNat + 64 * (t + 1) := by omega
      rw [h1]; exact hr_x1 (t + 1) (by omega)
    obtain ⟨t, hrun_e, hret_e, hframe_e, hlanes_e⟩ :=
      ih e he_r9_nat
        (by rw [he_rdi_nat]; omega) (by rw [he_rsi_nat]; omega)
        (by rw [he_rdx_nat]; omega) (by rw [he_rcx_nat]; omega)
        (by rw [he_r8]; omega)
        hr_w0' hr_w1' hr_x0' hr_x1'
        (by rw [he_r8]; exact hpw) (by rw [he_rsp]; exact hpstk)
        (by rw [he_r8, he_rsp]; exact hdisj)
    have hcond : taken e .nz = !decide (k = 0) := by
      simp only [taken, e, he_zf, qword_sub1_eq_zero_iff (by omega : 0 < (s.reg r9).toNat), hr9]
      cases k <;> simp
    have hnext_ip : (if taken e .nz then 29 else 87) = (if k = 0 then 87 else 29) := by
      rw [hcond]; cases k <;> rfl
    refine ⟨t, ISA.Run.jcc decode_loop hsafe (by rw [hnext_ip]; exact hrun_e), ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hret_e.1, he_rsp]
      · rw [hret_e.2.1, he_mem, he_rsp]
      · rw [hret_e.2.2.1, he_mx]
      · rw [hret_e.2.2.2.1, he_oth rbx (by decide) (by decide) (by decide) (by decide) (by decide)]
      · rw [hret_e.2.2.2.2.1, he_oth rbp (by decide) (by decide) (by decide) (by decide) (by decide)]
      · rw [hret_e.2.2.2.2.2.1, he_oth 12 (by decide) (by decide) (by decide) (by decide) (by decide)]
      · rw [hret_e.2.2.2.2.2.2.1, he_oth 13 (by decide) (by decide) (by decide) (by decide) (by decide)]
      · rw [hret_e.2.2.2.2.2.2.2.1, he_oth 14 (by decide) (by decide) (by decide) (by decide) (by decide)]
      · rw [hret_e.2.2.2.2.2.2.2.2, he_oth 15 (by decide) (by decide) (by decide) (by decide) (by decide)]
    · intro a hna
      rw [hframe_e a (by rw [he_r8]; exact hna), he_mem]
    · intro i
      have hi := hlanes_e i
      rw [he_r8, he_mem, he_rdi_nat, he_rsi_nat, he_rdx_nat, he_rcx_nat,
          he_z0, he_z1, he_z2, he_z3] at hi
      exact hi

/-! ### Top-level arbitrary-`n` ELF machine-code theorem -/

/-- **Main Raw-ELF Register-Tiled 2×2 VNNI GEMM Theorem (`vnni_gemm_2x2_loop_correct`)**:
Directly decodes all 118 bytes of `as_if_vnni_gemm_2x2_loop`, proves finite `ISA.Run`
execution, System V AMD64 ABI `Returns`, exact 256-byte memory frame outside `[out, out+256)`,
and proves that ALL FOUR register-tiled output blocks match `AsIf.X86.QuantDot.vnniAcc`
bit-for-bit (`B = 2` batched register-tiled VNNI == 4 isolated `B = 1` VNNI dots)! -/
theorem vnni_gemm_2x2_loop_correct (p : Permissions) (s : Machine) (n : Nat)
    (hr9 : (s.reg r9).toNat = n)
    (hw0 : (s.reg rdi).toNat + 64 * n < 2 ^ 64)
    (hw1 : (s.reg rsi).toNat + 64 * n < 2 ^ 64)
    (hx0 : (s.reg rdx).toNat + 64 * n < 2 ^ 64)
    (hx1 : (s.reg rcx).toNat + 64 * n < 2 ^ 64)
    (hr8 : (s.reg r8).toNat + 256 < 2 ^ 64)
    (hr_w0 : ∀ t < n, ∀ i : Fin 16, p.read ((s.reg rdi).toNat + 64 * t + 4 * i.val) 4)
    (hr_w1 : ∀ t < n, ∀ i : Fin 16, p.read ((s.reg rsi).toNat + 64 * t + 4 * i.val) 4)
    (hr_x0 : ∀ t < n, p.read ((s.reg rdx).toNat + 64 * t) 64)
    (hr_x1 : ∀ t < n, p.read ((s.reg rcx).toNat + 64 * t) 64)
    (hpw : ∀ blk < 4, ∀ i : Fin 16, p.write ((s.reg r8).toNat + 64 * blk + 4 * i.val) 4)
    (hpstk : p.stack (s.reg rsp).toNat)
    (hdisj : (s.reg r8).toNat + 256 ≤ (s.reg rsp).toNat ∨ (s.reg rsp).toNat + 8 ≤ (s.reg r8).toNat) :
    ∃ t, ISA.Run p bytes 0 s t ∧
      Returns s.toCore t.toCore ∧
      (∀ a, ¬ ((s.reg r8).toNat ≤ a ∧ a < (s.reg r8).toNat + 256) → t.mem a = s.mem a) ∧
      (∀ i : Fin 16,
        readD t.mem ((s.reg r8).toNat + 4 * i.val) =
          vnniAcc s.mem (s.reg rdi).toNat (s.reg rdx).toNat n i ∧
        readD t.mem ((s.reg r8).toNat + 64 + 4 * i.val) =
          vnniAcc s.mem (s.reg rdi).toNat (s.reg rcx).toNat n i ∧
        readD t.mem ((s.reg r8).toNat + 128 + 4 * i.val) =
          vnniAcc s.mem (s.reg rsi).toNat (s.reg rdx).toNat n i ∧
        readD t.mem ((s.reg r8).toNat + 192 + 4 * i.val) =
          vnniAcc s.mem (s.reg rsi).toNat (s.reg rcx).toNat n i) := by
  have hsafe : Safe p s opsEntry := by
    simp [opsEntry, Safe, Allowed, AllowedSrc]
  let e := eval s opsEntry
  have he_mem : e.mem = s.mem := by
    simp [e, opsEntry, eval, ISA.step, Machine.putZMM, Machine.putFlags]
  have he_mx : e.mxcsr = s.mxcsr := by
    simp [e, opsEntry, eval, ISA.step, Machine.putZMM, Machine.putFlags]
  have he_reg : ∀ r : Reg, e.reg r = s.reg r := by
    intro r; simp [e, opsEntry, eval, ISA.step, Machine.putZMM, Machine.putFlags]
  have he_z0 : e.zmm z0 = fun _ => 0#32 := by
    simp [e, opsEntry, eval, ISA.step, Machine.putZMM, Machine.putFlags,
      evalVecSrc, applyMask32_k0, vpxord_self_zero, z0, z1, z2, z3]
  have he_z1 : e.zmm z1 = fun _ => 0#32 := by
    simp [e, opsEntry, eval, ISA.step, Machine.putZMM, Machine.putFlags,
      evalVecSrc, applyMask32_k0, vpxord_self_zero, z0, z1, z2, z3]
  have he_z2 : e.zmm z2 = fun _ => 0#32 := by
    simp [e, opsEntry, eval, ISA.step, Machine.putZMM, Machine.putFlags,
      evalVecSrc, applyMask32_k0, vpxord_self_zero, z0, z1, z2, z3]
  have he_z3 : e.zmm z3 = fun _ => 0#32 := by
    simp [e, opsEntry, eval, ISA.step, Machine.putZMM, Machine.putFlags,
      evalVecSrc, applyMask32_k0, vpxord_self_zero, z0, z1, z2, z3]
  have he_zf : e.zf = decide (n = 0) := by
    have h1 : e.zf = ((s.reg r9 &&& s.reg r9) == 0#64) := by
      simp [e, opsEntry, eval, ISA.step, Machine.putZMM, Machine.putFlags]
    rw [h1, BitVec.and_self]
    by_cases h0 : n = 0
    · have hz : s.reg r9 = 0#64 := BitVec.eq_of_toNat_eq (by simp [hr9, h0])
      simp [hz, h0]
    · have hne : s.reg r9 ≠ 0#64 := by
        intro hz
        have := congrArg BitVec.toNat hz
        simp [hr9] at this
        exact h0 this
      simp [hne, h0]
  obtain ⟨t, hrun_e, hret_e, hframe_e, hlanes_e⟩ :=
    run_loop p n e
      (by rw [he_reg r9]; exact hr9)
      (by rw [he_reg rdi]; exact hw0) (by rw [he_reg rsi]; exact hw1)
      (by rw [he_reg rdx]; exact hx0) (by rw [he_reg rcx]; exact hx1)
      (by rw [he_reg r8]; exact hr8)
      (by rw [he_reg rdi]; exact hr_w0) (by rw [he_reg rsi]; exact hr_w1)
      (by rw [he_reg rdx]; exact hr_x0) (by rw [he_reg rcx]; exact hr_x1)
      (by rw [he_reg r8]; exact hpw) (by rw [he_reg rsp]; exact hpstk)
      (by rw [he_reg r8, he_reg rsp]; exact hdisj)
  have hnext : (if taken e .z then 87 else 29) = (if n = 0 then 87 else 29) := by
    simp [taken, he_zf]
  refine ⟨t, ISA.Run.jcc decode_entry hsafe (by rw [hnext]; exact hrun_e), ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hret_e.1, he_reg rsp]
    · rw [hret_e.2.1, he_mem, he_reg rsp]
    · rw [hret_e.2.2.1, he_mx]
    · rw [hret_e.2.2.2.1, he_reg rbx]
    · rw [hret_e.2.2.2.2.1, he_reg rbp]
    · rw [hret_e.2.2.2.2.2.1, he_reg 12]
    · rw [hret_e.2.2.2.2.2.2.1, he_reg 13]
    · rw [hret_e.2.2.2.2.2.2.2.1, he_reg 14]
    · rw [hret_e.2.2.2.2.2.2.2.2, he_reg 15]
  · intro a hna
    rw [hframe_e a (by rw [he_reg r8]; exact hna), he_mem]
  · intro i
    have hi := hlanes_e i
    rw [he_reg r8, he_mem, he_reg rdi, he_reg rsi, he_reg rdx, he_reg rcx,
        he_z0, he_z1, he_z2, he_z3] at hi
    exact hi

/-- **Raw-ELF Batch Invariance Corollary (`vnni_gemm_2x2_batch_invariant`)**:
For any two machine states `s₁, s₂` sharing weight rows `(w0, w1)` and token 0 (`x0`)
over `[0, 64*n)`, running the register-tiled 118-byte ELF binary `as_if_vnni_gemm_2x2_loop`
with ANY co-scheduled second token `x1` yields **bit-for-bit identical** output lanes
`c00` and `c10` for token 0! -/
theorem vnni_gemm_2x2_batch_invariant (m₁ m₂ : Memory) (w0 w1 x0 n : Nat)
    (hw0 : ∀ a, w0 ≤ a → a < w0 + 64 * n → m₁ a = m₂ a)
    (hw1 : ∀ a, w1 ≤ a → a < w1 + 64 * n → m₁ a = m₂ a)
    (hx0 : ∀ a, x0 ≤ a → a < x0 + 64 * n → m₁ a = m₂ a) :
    (∀ i : Fin 16, vnniAcc m₁ w0 x0 n i = vnniAcc m₂ w0 x0 n i) ∧
    (∀ i : Fin 16, vnniAcc m₁ w1 x0 n i = vnniAcc m₂ w1 x0 n i) := by
  have hfold : ∀ (w x : Nat) (k : Nat) (acc : ZVal),
      (∀ a, w ≤ a → a < w + 64 * k → m₁ a = m₂ a) →
      (∀ a, x ≤ a → a < x + 64 * k → m₁ a = m₂ a) →
      vnniFold16 m₁ w x k acc = vnniFold16 m₂ w x k acc := by
    intro w x k
    induction k generalizing w x with
    | zero => intro acc _ _; rfl
    | succ t ih =>
      intro acc hwm hxm
      simp only [vnniFold16]
      have hread : ∀ (base : Nat), (∀ a, base ≤ a → a < base + 64 → m₁ a = m₂ a) →
          (fun i : Fin 16 => readD m₁ (base + 4 * i.val)) =
          (fun i : Fin 16 => readD m₂ (base + 4 * i.val)) := by
        intro base hb
        funext i
        have hi := i.isLt
        simp only [readD, readLE]
        rw [hb (base + 4 * i.val) (by omega) (by omega),
            hb (base + 4 * i.val + 1) (by omega) (by omega),
            hb (base + 4 * i.val + 1 + 1) (by omega) (by omega),
            hb (base + 4 * i.val + 1 + 1 + 1) (by omega) (by omega)]
      rw [hread w (fun a h1 h2 => hwm a h1 (by omega)),
          hread x (fun a h1 h2 => hxm a h1 (by omega))]
      exact ih (w + 64) (x + 64) _
        (fun a h1 h2 => hwm a (by omega) (by omega))
        (fun a h1 h2 => hxm a (by omega) (by omega))
  refine ⟨fun i => congrFun (hfold w0 x0 n (fun _ => 0#32) hw0 hx0) i,
          fun i => congrFun (hfold w1 x0 n (fun _ => 0#32) hw1 hx0) i⟩

end AsIf.X86.PackedGemmVNNI
