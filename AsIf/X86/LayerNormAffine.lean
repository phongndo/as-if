import AsIf.X86.ISA.Semantics
import AsIf.Optimizations.LayerNorm

/-!
End-to-end **Raw-ELF x86-64 AVX-512F Non-Contracted LayerNorm Pass-3 Affine Verification**
(`AsIf.X86.LayerNormAffine`, `kernels/x86_64/layernorm_affine.S`, 64 bytes,
SHA-256 `d91eafd4df30e764...`), completing ALL 3 passes of LayerNorm in decoded raw ELF!

Directly decodes all 64 raw ELF `.text` bytes of `as_if_ln_affine16_avx512` via
`AsIf.X86.ISA.decodeAt` and proves:
1. Unique terminating execution (`ISA.Run`) obeying the System V AMD64 ABI
   callee-saved register and stack-return contract (`Returns`).
2. Exact memory frame preservation outside `[out, out + 64)`.
3. Exact strictly-unfused per-lane affine normalization across all 16 lanes `i : Fin 16`:
   `out[i] = add32 (mul32 (mul32 (sub32 x[i] mu) inv_std) gamma[i]) beta[i]`
   with NO FMA contraction on `* gamma + beta`.
4. **`ln_affine_fma_contraction_counterexample`**: constructive proof that stock
   compiler FMA contraction (`fma(prod, gamma, beta)`) yields `0x35000001` vs exact
   non-contracted `0x35000000` at `x = gamma = 1 + 2^-22`, `mu = 0`, `inv_std = 1`, `beta = -1`.
-/

namespace AsIf.X86.LayerNormAffine

open AsIf AsIf.X86 AsIf.X86.ISA AsIf.X86.ISA.FloatOps
open AsIf.Format AsIf.IEEE754

/-- Exact 64-byte `.text` section of `as_if_ln_affine16_avx512`
(`build/layernorm_affine-x86_64.o`,
SHA-256 `d91eafd4df30e764926c30d78c102ee6b1a33e088b5248c4844f347b4bedb3b5`). -/
def bytesAffine16 : Code :=
  [ 0x62, 0xf2, 0x7d, 0x48, 0x18, 0xe0, 0x62, 0xf2, 0x7d, 0x48, 0x18, 0xe9,
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x06, 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x0a,
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x11, 0x62, 0xf1, 0x7c, 0x48, 0x5c, 0xc4,
    0x62, 0xf1, 0x7c, 0x48, 0x59, 0xc5, 0x62, 0xf1, 0x7c, 0x48, 0x59, 0xc1,
    0x62, 0xf1, 0x7c, 0x48, 0x58, 0xc2, 0x62, 0xf1, 0x7c, 0x48, 0x11, 0x07,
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
    .vfp32 .sub z0 k0 false z0 (.reg z4),
    .vfp32 .mul z0 k0 false z0 (.reg z5),
    .vfp32 .mul z0 k0 false z0 (.reg z1),
    .vfp32 .add z0 k0 false z0 (.reg z2),
    .vmovStore32 (addrOf rdi) k0 z0,
    .vzeroupper ]

/-- Kernel-checked decoding of all 64 bytes of `as_if_ln_affine16_avx512`. -/
theorem decode_affine16 : decodeAt bytesAffine16 0 = some (ops, .ret) := by decide +kernel

/-- Strictly unfused per-lane x86-64 AVX-512F LayerNorm Pass-3 affine transform. -/
def lnAffineLaneX86 (mu invStd x g b : DWord) : DWord :=
  add32 (mul32 (mul32 (sub32 x mu) invStd) g) b

/-- Constructive FMA-contraction counterexample: at `x = g = 1 + 2^-22 (0x3f800002)`,
`mu = 0`, `invStd = 1`, `b = -1 (0xbf800000)`, unfused 3-ISA LayerNorm Pass-3 returns
`0x35000000`, whereas FMA-contracted `fma(prod, g, b)` returns `0x35000001`! -/
theorem ln_affine_fma_contraction_counterexample :
    let x : DWord := BitVec.ofNat 32 0x3f800002
    let mu : DWord := BitVec.ofNat 32 0x00000000
    let inv : DWord := BitVec.ofNat 32 0x3f800000
    let g : DWord := BitVec.ofNat 32 0x3f800002
    let b : DWord := BitVec.ofNat 32 0xbf800000
    let prod := mul32 (sub32 x mu) inv
    lnAffineLaneX86 mu inv x g b = BitVec.ofNat 32 0x35000000 ∧
    fmadd32 prod g b = BitVec.ofNat 32 0x35000001 ∧
    lnAffineLaneX86 mu inv x g b ≠ fmadd32 prod g b := by
  decide +kernel

private theorem evalAddr_addrOf (s : Machine) (r : Reg) : evalAddr s (addrOf r) = s.reg r := by
  simp [evalAddr, addrOf]

private theorem eval_ops_summary (s : Machine) :
    let e := eval s ops
    let mu     : DWord := s.zmm z0 ⟨0, by decide⟩
    let invStd : DWord := s.zmm z1 ⟨0, by decide⟩
    let vx : Fin 16 → DWord := fun i => readD s.mem ((s.reg rsi).toNat + 4 * i.val)
    let vg : Fin 16 → DWord := fun i => readD s.mem ((s.reg rdx).toNat + 4 * i.val)
    let vb : Fin 16 → DWord := fun i => readD s.mem ((s.reg rcx).toNat + 4 * i.val)
    let out : ZVal := fun i => lnAffineLaneX86 mu invStd (vx i) (vg i) (vb i)
    (∀ reg : Reg, e.reg reg = s.reg reg) ∧
    e.mxcsr = s.mxcsr ∧
    e.mem = writeZMM s.mem (s.reg rdi).toNat out := by
  dsimp only
  simp [ops, eval, ISA.step, evalAddr_addrOf, evalVecSrc, applyMask32, maskActive,
    fpBin32, writeZMMMasked32, writeZMM, Machine.putZMM, ZVal.broadcast32, lnAffineLaneX86,
    k0, z0, z1, z2, z4, z5, rdi, rsi, rdx, rcx]

/-- **End-to-End Raw-ELF Machine-Code Theorem for `as_if_ln_affine16_avx512` (64 B ELF `.text`)**:
Executing all 64 decoded Zen 5 AVX-512F ELF bytes on `(out, x, gamma, beta)` with
scalar broadcasts `(mu = xmm0[0], inv_std = xmm1[0])`:
1. Terminates cleanly obeying the System V AMD64 ABI (`Returns`).
2. Writes ONLY `[out, out + 64)` (all other memory preserved).
3. Writes the exact strictly-unfused `lnAffineLaneX86` to every lane `i : Fin 16`. -/
theorem ln_affine16_avx512_correct {p : Permissions} {s : Machine}
    (hpout  : ∀ i : Fin 16, p.write ((s.reg rdi).toNat + 4 * i.val) 4)
    (hpx    : ∀ i : Fin 16, p.read  ((s.reg rsi).toNat + 4 * i.val) 4)
    (hpg    : ∀ i : Fin 16, p.read  ((s.reg rdx).toNat + 4 * i.val) 4)
    (hpb    : ∀ i : Fin 16, p.read  ((s.reg rcx).toNat + 4 * i.val) 4)
    (hpstk  : p.stack (s.reg rsp).toNat)
    (hdisjs : (s.reg rdi).toNat + 64 ≤ (s.reg rsp).toNat ∨
              (s.reg rsp).toNat + 8 ≤ (s.reg rdi).toNat) :
    ∃ t, ISA.Run p bytesAffine16 0 s t ∧
      Returns s.toCore t.toCore ∧
      (∀ a, ¬ ((s.reg rdi).toNat ≤ a ∧ a < (s.reg rdi).toNat + 64) →
        t.mem a = s.mem a) ∧
      (∀ i : Fin 16,
        readD t.mem ((s.reg rdi).toNat + 4 * i.val) =
          lnAffineLaneX86
            (s.zmm z0 ⟨0, by decide⟩)
            (s.zmm z1 ⟨0, by decide⟩)
            (readD s.mem ((s.reg rsi).toNat + 4 * i.val))
            (readD s.mem ((s.reg rdx).toNat + 4 * i.val))
            (readD s.mem ((s.reg rcx).toNat + 4 * i.val))) := by
  have hsafe : Safe p s ops := by
    simp only [ops, Safe, Allowed, AllowedSrc, evalAddr_addrOf, ISA.step, maskActive,
      putZMM_reg, ↓reduceIte]
    exact ⟨trivial, trivial, fun i _ => hpx i, fun i _ => hpg i, fun i _ => hpb i,
      trivial, trivial, trivial, trivial, fun i _ => hpout i, trivial, trivial⟩
  have ⟨hreg, hmxcsr, hmem⟩ := eval_ops_summary s
  have hrsp : (eval s ops).reg rsp = s.reg rsp := hreg rsp
  have hstk' : p.stack ((eval s ops).reg rsp).toNat := by rwa [hrsp]
  refine ⟨{ eval s ops with toCore := (eval s ops).toCore.ret },
    ISA.Run.ret decode_affine16 hsafe hstk', ?_, ?_, ?_⟩
  · have hmem_stk : readLE (eval s ops).mem (s.reg rsp).toNat 8 = readLE s.mem (s.reg rsp).toNat 8 := by
      rw [hmem, readLE_writeZMM_disjoint hdisjs]
    refine ⟨?_, ?_, hmxcsr, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Core.ret, Core.write, hrsp]
    · simp [Core.ret, Core.write, hrsp, hmem_stk]
    · simp [Core.ret, Core.write, show rbx ≠ rsp by decide, hreg rbx]
    · simp [Core.ret, Core.write, show rbp ≠ rsp by decide, hreg rbp]
    · simp [Core.ret, Core.write, show (12 : Reg) ≠ rsp by decide, hreg 12]
    · simp [Core.ret, Core.write, show (13 : Reg) ≠ rsp by decide, hreg 13]
    · simp [Core.ret, Core.write, show (14 : Reg) ≠ rsp by decide, hreg 14]
    · simp [Core.ret, Core.write, show (15 : Reg) ≠ rsp by decide, hreg 15]
  · intro a hna
    change (eval s ops).mem a = s.mem a
    rw [hmem, writeZMM_ne (by omega)]
  · intro i
    change readD (eval s ops).mem ((s.reg rdi).toNat + 4 * i.val) = _
    rw [hmem, readD_writeZMM]

end AsIf.X86.LayerNormAffine
