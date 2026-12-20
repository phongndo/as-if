import AsIf.X86.ISA.Semantics

/-!
End-to-end **Raw-ELF x86-64 AVX-512F Strictly-Unfused RMSNorm Backward Gradient**
(`AsIf.X86.RMSNormBwd`, `kernels/x86_64/rmsnorm_bwd.S`, 64 bytes,
SHA-256 `3b838b0ebd4efe4d...`), **23rd Complete 3-ISA Raw-ELF Equivalence Pillar**!

Directly decodes all 64 raw ELF `.text` bytes of `as_if_rmsnorm_bwd16_avx512` via
`AsIf.X86.ISA.decodeAt` and proves:
1. Unique terminating execution (`ISA.Run`) obeying System V AMD64 ABI (`Returns`).
2. Exact memory frame preservation outside `[dx, dx + 64)`.
3. Exact strictly-unfused per-lane RMSNorm backward gradient across all 16 lanes:
   `dx[i] = mul32 (sub32 (mul32 dy[i] g[i]) (mul32 x[i] c)) inv_rms`.
4. **`rmsnorm_bwd_fma_breaks_orthogonality`**: constructive IEEE-754 refutation proving
   that compiler-contracted FMA (`fmaf(dy, g, -RN(x * c))`) violates RMSNorm radial
   scale-invariance orthogonality on `dy = c = 1 + 3*2^-23`, `g = x = 1 + 2^-23`,
   `inv_rms = 1.0f` (leaking nonzero radial gradient `0x29400000`), whereas our
   strictly-unfused binary produces exact `+0.0f` (`0x00000000`)!
-/

namespace AsIf.X86.RMSNormBwd

open AsIf AsIf.X86 AsIf.X86.ISA AsIf.X86.ISA.FloatOps

/-- Exact 64-byte `.text` section of `as_if_rmsnorm_bwd16_avx512`
(`build/rmsnorm_bwd-x86_64.o`,
SHA-256 `3b838b0ebd4efe4d7e4152d2073d0f2b589551e05d5866abba0c15011cb7a8be`). -/
def bytesRMSNormBwd16 : Code :=
  [ 0x62, 0xf2, 0x7d, 0x48, 0x18, 0xe0, 0x62, 0xf2, 0x7d, 0x48, 0x18, 0xe9,
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x06, 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x0a,
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x11, 0x62, 0xf1, 0x7c, 0x48, 0x59, 0xc1,
    0x62, 0xf1, 0x6c, 0x48, 0x59, 0xd4, 0x62, 0xf1, 0x7c, 0x48, 0x5c, 0xc2,
    0x62, 0xf1, 0x7c, 0x48, 0x59, 0xc5, 0x62, 0xf1, 0x7c, 0x48, 0x11, 0x07,
    0xc5, 0xf8, 0x77, 0xc3 ]

private abbrev z0 : ZReg := ⟨0, by decide⟩
private abbrev z1 : ZReg := ⟨1, by decide⟩
private abbrev z2 : ZReg := ⟨2, by decide⟩
private abbrev z4 : ZReg := ⟨4, by decide⟩
private abbrev z5 : ZReg := ⟨5, by decide⟩
private abbrev k0 : KReg := ⟨0, by decide⟩
private def addrOf (r : Reg) : Addr := ⟨some r, none, 0⟩

private def ops : List Instr :=
  [ .vbcst32Reg z4 k0 false z0,
    .vbcst32Reg z5 k0 false z1,
    .vmovLoad32 z0 k0 false (addrOf rsi),
    .vmovLoad32 z1 k0 false (addrOf rdx),
    .vmovLoad32 z2 k0 false (addrOf rcx),
    .vfp32 .mul z0 k0 false z0 (.reg z1),
    .vfp32 .mul z2 k0 false z2 (.reg z4),
    .vfp32 .sub z0 k0 false z0 (.reg z2),
    .vfp32 .mul z0 k0 false z0 (.reg z5),
    .vmovStore32 (addrOf rdi) k0 z0,
    .vzeroupper ]

/-- Kernel-checked decoding of all 64 bytes of `as_if_rmsnorm_bwd16_avx512`. -/
theorem decode_rmsnorm_bwd16 : decodeAt bytesRMSNormBwd16 0 = some (ops, .ret) := by
  decide +kernel

/-- Strictly-unfused per-lane RMSNorm backward gradient on x86-64 AVX-512F. -/
def rmsNormBwdX86 (c invRms dy g x : DWord) : DWord :=
  mul32 (sub32 (mul32 dy g) (mul32 x c)) invRms

/-- Constructive IEEE-754 refutation: compiler-contracted FMA (`fmaf(dy, g, -RN(x*c))`) breaks
RMSNorm radial scale-invariance orthogonality (`dx = 0` when `dy = c`, `g = x`):
- At `x = g = 0x3f800001 (1 + 2^-23)`, `dy = c = 0x3f800003 (1 + 3*2^-23)`, `inv_rms = 1.0f`:
  - Strictly unfused `rmsNormBwdX86` returns exact `+0.0f (0x00000000)`.
  - FMA-contracted `mul32 (fmadd32 dy g (neg32 (mul32 x c))) inv_rms` leaks nonzero `0x29400000`! -/
theorem rmsnorm_bwd_fma_breaks_orthogonality :
    let x   : DWord := BitVec.ofNat 32 0x3f800001
    let c   : DWord := BitVec.ofNat 32 0x3f800003
    let one : DWord := BitVec.ofNat 32 0x3f800000
    let unfused := rmsNormBwdX86 c one c x x
    let fmaGrad := mul32 (fmadd32 c x (mul32 x c ^^^ 0x80000000#32)) one
    unfused = 0x00000000#32 ∧ fmaGrad = 0x29400000#32 ∧ unfused ≠ fmaGrad := by
  decide +kernel

private theorem evalAddr_addrOf (s : Machine) (r : Reg) : evalAddr s (addrOf r) = s.reg r := by
  simp [evalAddr, addrOf]

private theorem eval_ops_summary (s : Machine) :
    let e := eval s ops
    let c      : DWord := s.zmm z0 ⟨0, by decide⟩
    let invRms : DWord := s.zmm z1 ⟨0, by decide⟩
    let out : ZVal := fun i =>
      rmsNormBwdX86 c invRms
        (readD s.mem ((s.reg rsi).toNat + 4 * i.val))
        (readD s.mem ((s.reg rdx).toNat + 4 * i.val))
        (readD s.mem ((s.reg rcx).toNat + 4 * i.val))
    (∀ reg : Reg, e.reg reg = s.reg reg) ∧
    e.mxcsr = s.mxcsr ∧
    e.mem = writeZMM s.mem (s.reg rdi).toNat out := by
  dsimp only
  simp [ops, eval, ISA.step, evalAddr_addrOf, evalVecSrc, applyMask32, maskActive,
    fpBin32, writeZMMMasked32, writeZMM, Machine.putZMM, ZVal.broadcast32, rmsNormBwdX86,
    k0, z0, z1, z2, z4, z5, rdi, rsi, rdx, rcx]

/-- **End-to-End Raw-ELF Machine-Code Theorem for `as_if_rmsnorm_bwd16_avx512` (64 B)**. -/
theorem rmsnorm_bwd16_avx512_correct {p : Permissions} {s : Machine}
    (hp_dx  : ∀ i : Fin 16, p.write ((s.reg rdi).toNat + 4 * i.val) 4)
    (hp_dy  : ∀ i : Fin 16, p.read  ((s.reg rsi).toNat + 4 * i.val) 4)
    (hp_g   : ∀ i : Fin 16, p.read  ((s.reg rdx).toNat + 4 * i.val) 4)
    (hp_x   : ∀ i : Fin 16, p.read  ((s.reg rcx).toNat + 4 * i.val) 4)
    (hpstk  : p.stack (s.reg rsp).toNat)
    (hdisj  : (s.reg rdi).toNat + 64 ≤ (s.reg rsp).toNat ∨
              (s.reg rsp).toNat + 8 ≤ (s.reg rdi).toNat) :
    ∃ t, ISA.Run p bytesRMSNormBwd16 0 s t ∧
      Returns s.toCore t.toCore ∧
      (∀ a, ¬ ((s.reg rdi).toNat ≤ a ∧ a < (s.reg rdi).toNat + 64) →
        t.mem a = s.mem a) ∧
      (∀ i : Fin 16,
        readD t.mem ((s.reg rdi).toNat + 4 * i.val) =
          rmsNormBwdX86 (s.zmm z0 ⟨0, by decide⟩) (s.zmm z1 ⟨0, by decide⟩)
            (readD s.mem ((s.reg rsi).toNat + 4 * i.val))
            (readD s.mem ((s.reg rdx).toNat + 4 * i.val))
            (readD s.mem ((s.reg rcx).toNat + 4 * i.val))) := by
  have hsafe : Safe p s ops := by
    simp only [ops, Safe, Allowed, AllowedSrc, evalAddr_addrOf, ISA.step, maskActive,
      putZMM_reg, ↓reduceIte]
    exact ⟨trivial, trivial, fun i _ => hp_dy i, fun i _ => hp_g i, fun i _ => hp_x i,
      trivial, trivial, trivial, trivial, fun i _ => hp_dx i, trivial, trivial⟩
  have ⟨hreg, hmxcsr, hmem⟩ := eval_ops_summary s
  have hrsp : (eval s ops).reg rsp = s.reg rsp := hreg rsp
  have hstk' : p.stack ((eval s ops).reg rsp).toNat := by rwa [hrsp]
  refine ⟨{ eval s ops with toCore := (eval s ops).toCore.ret },
    ISA.Run.ret decode_rmsnorm_bwd16 hsafe hstk', ?_, ?_, ?_⟩
  · have hmem_stk : readLE (eval s ops).mem (s.reg rsp).toNat 8 = readLE s.mem (s.reg rsp).toNat 8 := by
      rw [hmem, readLE_writeZMM_disjoint hdisj]
    refine ⟨?_, ?_, hmxcsr, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Core.ret, Core.write, hrsp]
    · simp [Core.ret, Core.write, hrsp, hmem_stk]
    · simp [Core.ret, Core.write, show rbx ≠ rsp by decide, hreg rbx]
    · simp [Core.ret, Core.write, show rbp ≠ rsp by decide, hreg rbp]
    · simp [Core.ret, Core.write, show (12 : Reg) ≠ rsp by decide, hreg 12]
    · simp [Core.ret, Core.write, show (13 : Reg) ≠ rsp by decide, hreg 13]
    · simp [Core.ret, Core.write, show (14 : Reg) ≠ rsp by decide, hreg 14]
    · simp [Core.ret, Core.write, show (15 : Reg) ≠ rsp by decide, hreg 15]
  · intro a hnd
    change (eval s ops).mem a = s.mem a
    rw [hmem, writeZMM_ne (by omega)]
  · intro i
    change readD (eval s ops).mem ((s.reg rdi).toNat + 4 * i.val) = _
    rw [hmem, readD_writeZMM]

end AsIf.X86.RMSNormBwd
