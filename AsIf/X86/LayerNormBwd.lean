import AsIf.X86.ISA.Semantics

/-!
End-to-end **Raw-ELF x86-64 AVX-512F Strictly-Unfused LayerNorm Backward Gradient**
(`AsIf.X86.LayerNormBwd`, `kernels/x86_64/layernorm_bwd.S`, 64 bytes,
SHA-256 `4f49cbf8d81e4899...`), **25th Complete 3-ISA Raw-ELF Equivalence Pillar**
(**QUARTER-CENTURY MILESTONE!**).

Directly decodes all 64 raw ELF `.text` bytes of `as_if_layernorm_bwd16_avx512` via
`AsIf.X86.ISA.decodeAt` and proves:
1. Unique terminating execution (`ISA.Run`) obeying System V AMD64 ABI (`Returns`).
2. Exact memory frame preservation outside `[dx, dx + 64)`.
3. Exact strictly-unfused per-lane LayerNorm backward gradient across all 16 lanes:
   `dx[i] = mul32 (sub32 (sub32 g[i] c1) (mul32 xhat[i] c2)) inv_std`.
4. **`layernorm_bwd_fma_breaks_zero_grad`**: constructive IEEE-754 refutation proving
   that compiler-contracted FMA (`fmaf(-xhat, c2, g - c1)`) breaks LayerNorm radial
   zero-gradient invariance at `c1 = 0.0f`, `xhat = c2 = 0x3f800001 (1 + 2^-23)`,
   `g = 0x3f800002 (RN(xhat * c2))`, `inv_std = 1.0f`:
   - Strictly unfused `layerNormBwdX86` yields exact `+0.0f` (`0x00000000`).
   - FMA-contracted `fmaf(-xhat, c2, g - c1)` leaks nonzero gradient `-2^-46 = 0xa8800000`!
-/

namespace AsIf.X86.LayerNormBwd

open AsIf AsIf.X86 AsIf.X86.ISA AsIf.X86.ISA.FloatOps

/-- Exact 64-byte `.text` section of `as_if_layernorm_bwd16_avx512`
(`build/layernorm_bwd-x86_64.o`,
SHA-256 `4f49cbf8d81e48991a0ccff7cc3366a084d6c25f6ebd86ed9a479da82afa2f9e`). -/
def bytesLayerNormBwd16 : Code :=
  [ 0x62, 0xf2, 0x7d, 0x48, 0x18, 0xd8, 0x62, 0xf2, 0x7d, 0x48, 0x18, 0xe1,
    0x62, 0xf2, 0x7d, 0x48, 0x18, 0xea, 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x06,
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x0a, 0x62, 0xf1, 0x7c, 0x48, 0x5c, 0xc3,
    0x62, 0xf1, 0x74, 0x48, 0x59, 0xcc, 0x62, 0xf1, 0x7c, 0x48, 0x5c, 0xc1,
    0x62, 0xf1, 0x7c, 0x48, 0x59, 0xc5, 0x62, 0xf1, 0x7c, 0x48, 0x11, 0x07,
    0xc5, 0xf8, 0x77, 0xc3 ]

private abbrev z0 : ZReg := ⟨0, by decide⟩
private abbrev z1 : ZReg := ⟨1, by decide⟩
private abbrev z2 : ZReg := ⟨2, by decide⟩
private abbrev z3 : ZReg := ⟨3, by decide⟩
private abbrev z4 : ZReg := ⟨4, by decide⟩
private abbrev z5 : ZReg := ⟨5, by decide⟩
private abbrev k0 : KReg := ⟨0, by decide⟩
private def addrOf (r : Reg) : Addr := ⟨some r, none, 0⟩

private def ops : List Instr :=
  [ .vbcst32Reg z3 k0 false z0,
    .vbcst32Reg z4 k0 false z1,
    .vbcst32Reg z5 k0 false z2,
    .vmovLoad32 z0 k0 false (addrOf rsi),
    .vmovLoad32 z1 k0 false (addrOf rdx),
    .vfp32 .sub z0 k0 false z0 (.reg z3),
    .vfp32 .mul z1 k0 false z1 (.reg z4),
    .vfp32 .sub z0 k0 false z0 (.reg z1),
    .vfp32 .mul z0 k0 false z0 (.reg z5),
    .vmovStore32 (addrOf rdi) k0 z0,
    .vzeroupper ]

/-- Kernel-checked decoding of all 64 bytes of `as_if_layernorm_bwd16_avx512`. -/
theorem decode_layernorm_bwd16 : decodeAt bytesLayerNormBwd16 0 = some (ops, .ret) := by
  decide +kernel

/-- Strictly-unfused per-lane LayerNorm backward gradient on x86-64 AVX-512F. -/
def layerNormBwdX86 (c1 c2 invStd g xhat : DWord) : DWord :=
  mul32 (sub32 (sub32 g c1) (mul32 xhat c2)) invStd

/-- Constructive IEEE-754 refutation: compiler-contracted FMA (`fmaf(-xhat, c2, g - c1)`) breaks
LayerNorm zero-gradient invariance when `g - c1 = RN(xhat * c2)`:
- At `c1 = +0.0f`, `xhat = c2 = 0x3f800001 (1 + 2^-23)`, `g = 0x3f800002`, `inv_std = 1.0f`:
  - Strictly unfused `layerNormBwdX86` yields exact `+0.0f (0x00000000)`.
  - FMA-contracted `mul32 (fmadd32 (xhat ^^^ 0x80000000) c2 (sub32 g c1)) inv_std`
    leaks nonzero gradient `-2^-46 = 0xa8800000`! -/
theorem layernorm_bwd_fma_breaks_zero_grad :
    let c1   : DWord := BitVec.ofNat 32 0x00000000
    let xhat : DWord := BitVec.ofNat 32 0x3f800001
    let c2   : DWord := BitVec.ofNat 32 0x3f800001
    let g    : DWord := BitVec.ofNat 32 0x3f800002
    let one  : DWord := BitVec.ofNat 32 0x3f800000
    let unfused := layerNormBwdX86 c1 c2 one g xhat
    let fmaGrad := mul32 (fmadd32 (xhat ^^^ 0x80000000#32) c2 (sub32 g c1)) one
    unfused = 0x00000000#32 ∧ fmaGrad = 0xa8800000#32 ∧ unfused ≠ fmaGrad := by
  decide +kernel

private theorem evalAddr_addrOf (s : Machine) (r : Reg) : evalAddr s (addrOf r) = s.reg r := by
  simp [evalAddr, addrOf]

private theorem eval_ops_summary (s : Machine) :
    let e := eval s ops
    let c1     : DWord := s.zmm z0 ⟨0, by decide⟩
    let c2     : DWord := s.zmm z1 ⟨0, by decide⟩
    let invStd : DWord := s.zmm z2 ⟨0, by decide⟩
    let out : ZVal := fun i =>
      layerNormBwdX86 c1 c2 invStd
        (readD s.mem ((s.reg rsi).toNat + 4 * i.val))
        (readD s.mem ((s.reg rdx).toNat + 4 * i.val))
    (∀ reg : Reg, e.reg reg = s.reg reg) ∧
    e.mxcsr = s.mxcsr ∧
    e.mem = writeZMM s.mem (s.reg rdi).toNat out := by
  dsimp only
  simp [ops, eval, ISA.step, evalAddr_addrOf, evalVecSrc, applyMask32, maskActive,
    fpBin32, writeZMMMasked32, writeZMM, Machine.putZMM, ZVal.broadcast32, layerNormBwdX86,
    k0, z0, z1, z2, z3, z4, z5, rdi, rsi, rdx]

/-- **End-to-End Raw-ELF Machine-Code Theorem for `as_if_layernorm_bwd16_avx512` (64 B)**. -/
theorem layernorm_bwd16_avx512_correct {p : Permissions} {s : Machine}
    (hp_dx   : ∀ i : Fin 16, p.write ((s.reg rdi).toNat + 4 * i.val) 4)
    (hp_g    : ∀ i : Fin 16, p.read  ((s.reg rsi).toNat + 4 * i.val) 4)
    (hp_xhat : ∀ i : Fin 16, p.read  ((s.reg rdx).toNat + 4 * i.val) 4)
    (hpstk   : p.stack (s.reg rsp).toNat)
    (hdisj   : (s.reg rdi).toNat + 64 ≤ (s.reg rsp).toNat ∨
               (s.reg rsp).toNat + 8 ≤ (s.reg rdi).toNat) :
    ∃ t, ISA.Run p bytesLayerNormBwd16 0 s t ∧
      Returns s.toCore t.toCore ∧
      (∀ a, ¬ ((s.reg rdi).toNat ≤ a ∧ a < (s.reg rdi).toNat + 64) →
        t.mem a = s.mem a) ∧
      (∀ i : Fin 16,
        readD t.mem ((s.reg rdi).toNat + 4 * i.val) =
          layerNormBwdX86 (s.zmm z0 ⟨0, by decide⟩) (s.zmm z1 ⟨0, by decide⟩)
            (s.zmm z2 ⟨0, by decide⟩)
            (readD s.mem ((s.reg rsi).toNat + 4 * i.val))
            (readD s.mem ((s.reg rdx).toNat + 4 * i.val))) := by
  have hsafe : Safe p s ops := by
    simp only [ops, Safe, Allowed, AllowedSrc, evalAddr_addrOf, ISA.step, maskActive,
      putZMM_reg, ↓reduceIte]
    exact ⟨trivial, trivial, trivial, fun i _ => hp_g i, fun i _ => hp_xhat i,
      trivial, trivial, trivial, trivial, fun i _ => hp_dx i, trivial, trivial⟩
  have ⟨hreg, hmxcsr, hmem⟩ := eval_ops_summary s
  have hrsp : (eval s ops).reg rsp = s.reg rsp := hreg rsp
  have hstk' : p.stack ((eval s ops).reg rsp).toNat := by rwa [hrsp]
  refine ⟨{ eval s ops with toCore := (eval s ops).toCore.ret },
    ISA.Run.ret decode_layernorm_bwd16 hsafe hstk', ?_, ?_, ?_⟩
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

end AsIf.X86.LayerNormBwd
