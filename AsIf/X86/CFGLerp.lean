import AsIf.X86.ISA.Semantics

/-!
End-to-end **Raw-ELF x86-64 AVX-512F Strictly-Unfused Deterministic Diffusion CFG / Exact Lerp**
(`AsIf.X86.CFGLerp`, `kernels/x86_64/cfg_lerp.S`, 46 bytes, SHA-256 `5c6774242cd3da9f...`),
**20th Complete 3-ISA Raw-ELF Equivalence Pillar**!

Directly decodes all 46 raw ELF `.text` bytes of `as_if_cfg_lerp16_avx512` via
`AsIf.X86.ISA.decodeAt` and proves:
1. Unique terminating execution (`ISA.Run`) obeying System V AMD64 ABI (`Returns`).
2. Exact memory frame preservation outside `[dst, dst + 64)`.
3. Exact strictly-unfused per-lane Classifier-Free Guidance / `lerp` across all 16 lanes:
   `dst[i] = add32 u[i] (mul32 w (sub32 c[i] u[i]))`.
4. **`cfg_lerp_fma_counterexample`**: constructive proof that FMA contraction
   (`fma(w, c - u, u)`) yields `0x35000001` vs exact unfused `0x35000000` at
   `u = -1.0f (0xbf800000)`, `c = 2^-22 (0x34800000)`, `w = 1 + 2^-22 (0x3f800002)`.
5. **`cfg_lerp_naive_weighted_sum_refutation`**: constructive proof that naive weighted sum
   `(1 - w)*a + w*a` violates endpoint exactness (`0x3f800000 ≠ 0x3f800001` at `w = 1/3`,
   `a = 1 + 2^-23`), whereas `cfgLerpLaneX86 w a a = a` exactly!
-/

namespace AsIf.X86.CFGLerp

open AsIf AsIf.X86 AsIf.X86.ISA AsIf.X86.ISA.FloatOps

/-- Exact 46-byte `.text` section of `as_if_cfg_lerp16_avx512`
(`build/cfg_lerp-x86_64.o`,
SHA-256 `5c6774242cd3da9fc0f69639cd34aab076d194cf3fc50191e9885ef72ae8f191`). -/
def bytesCFGLerp16 : Code :=
  [ 0x62, 0xf2, 0x7d, 0x48, 0x18, 0xd0, 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x06,
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x0a, 0x62, 0xf1, 0x74, 0x48, 0x5c, 0xc8,
    0x62, 0xf1, 0x6c, 0x48, 0x59, 0xc9, 0x62, 0xf1, 0x7c, 0x48, 0x58, 0xc1,
    0x62, 0xf1, 0x7c, 0x48, 0x11, 0x07, 0xc5, 0xf8, 0x77, 0xc3 ]

private abbrev z0 : ZReg := ⟨0, by decide⟩
private abbrev z1 : ZReg := ⟨1, by decide⟩
private abbrev z2 : ZReg := ⟨2, by decide⟩
private abbrev k0 : KReg := ⟨0, by decide⟩
private def addrOf (r : Reg) : Addr := ⟨some r, none, 0⟩

private def ops : List Instr :=
  [ .vbcst32Reg z2 k0 false z0,
    .vmovLoad32 z0 k0 false (addrOf rsi),
    .vmovLoad32 z1 k0 false (addrOf rdx),
    .vfp32 .sub z1 k0 false z1 (.reg z0),
    .vfp32 .mul z1 k0 false z2 (.reg z1),
    .vfp32 .add z0 k0 false z0 (.reg z1),
    .vmovStore32 (addrOf rdi) k0 z0,
    .vzeroupper ]

/-- Kernel-checked decoding of all 46 bytes of `as_if_cfg_lerp16_avx512`. -/
theorem decode_cfg_lerp16 : decodeAt bytesCFGLerp16 0 = some (ops, .ret) := by
  decide +kernel

/-- Strictly-unfused per-lane Diffusion CFG / exact `lerp` on x86-64 AVX-512F. -/
def cfgLerpLaneX86 (w u c : DWord) : DWord :=
  add32 u (mul32 w (sub32 c u))

/-- Constructive FMA-contraction counterexample for CFG / `lerp`:
at `u = -1.0f (0xbf800000)`, `c = 2^-22 (0x34800000)`, `w = 1 + 2^-22 (0x3f800002)`,
`diff = c - u = 0x3f800002`, strictly-unfused `u + w * diff = 0x35000000`, whereas
FMA contraction `fma(w, diff, u) = 0x35000001`! -/
theorem cfg_lerp_fma_counterexample :
    let u : DWord := BitVec.ofNat 32 0xbf800000
    let c : DWord := BitVec.ofNat 32 0x34800000
    let w : DWord := BitVec.ofNat 32 0x3f800002
    let diff : DWord := sub32 c u
    diff = BitVec.ofNat 32 0x3f800002 ∧
    cfgLerpLaneX86 w u c = BitVec.ofNat 32 0x35000000 ∧
    fmadd32 w diff u = BitVec.ofNat 32 0x35000001 ∧
    cfgLerpLaneX86 w u c ≠ fmadd32 w diff u := by
  decide +kernel

/-- Constructive refutation of naive weighted-sum `(1 - w)*a + w*a`:
at `w = 0x3eaaaaab (≈ 1/3)` and `a = 0x3f800001 (1 + 2^-23)`, naive `(1 - w)*a + w*a`
loses 1 ULP (`0x3f800000 ≠ a`), whereas `cfgLerpLaneX86 w a a = a` exactly! -/
theorem cfg_lerp_naive_weighted_sum_refutation :
    let one : DWord := BitVec.ofNat 32 0x3f800000
    let w   : DWord := BitVec.ofNat 32 0x3eaaaaab
    let a   : DWord := BitVec.ofNat 32 0x3f800001
    let naive : DWord := add32 (mul32 (sub32 one w) a) (mul32 w a)
    cfgLerpLaneX86 w a a = a ∧ naive = BitVec.ofNat 32 0x3f800000 ∧ naive ≠ a := by
  decide +kernel

private theorem evalAddr_addrOf (s : Machine) (r : Reg) : evalAddr s (addrOf r) = s.reg r := by
  simp [evalAddr, addrOf]

private theorem eval_ops_summary (s : Machine) :
    let e := eval s ops
    let w : DWord := s.zmm z0 ⟨0, by decide⟩
    let out : ZVal := fun i =>
      cfgLerpLaneX86 w
        (readD s.mem ((s.reg rsi).toNat + 4 * i.val))
        (readD s.mem ((s.reg rdx).toNat + 4 * i.val))
    (∀ reg : Reg, e.reg reg = s.reg reg) ∧
    e.mxcsr = s.mxcsr ∧
    e.mem = writeZMM s.mem (s.reg rdi).toNat out := by
  dsimp only
  simp [ops, eval, ISA.step, evalAddr_addrOf, evalVecSrc, applyMask32, maskActive,
    fpBin32, writeZMMMasked32, writeZMM, Machine.putZMM, ZVal.broadcast32, cfgLerpLaneX86,
    k0, z0, z1, z2, rdi, rsi, rdx]

/-- **End-to-End Raw-ELF Machine-Code Theorem for `as_if_cfg_lerp16_avx512` (46 B)**. -/
theorem cfg_lerp16_avx512_correct {p : Permissions} {s : Machine}
    (hp_u   : ∀ i : Fin 16, p.read  ((s.reg rsi).toNat + 4 * i.val) 4)
    (hp_c   : ∀ i : Fin 16, p.read  ((s.reg rdx).toNat + 4 * i.val) 4)
    (hp_dst : ∀ i : Fin 16, p.write ((s.reg rdi).toNat + 4 * i.val) 4)
    (hpstk  : p.stack (s.reg rsp).toNat)
    (hdisj  : (s.reg rdi).toNat + 64 ≤ (s.reg rsp).toNat ∨
              (s.reg rsp).toNat + 8 ≤ (s.reg rdi).toNat) :
    ∃ t, ISA.Run p bytesCFGLerp16 0 s t ∧
      Returns s.toCore t.toCore ∧
      (∀ a, ¬ ((s.reg rdi).toNat ≤ a ∧ a < (s.reg rdi).toNat + 64) →
        t.mem a = s.mem a) ∧
      (∀ i : Fin 16,
        readD t.mem ((s.reg rdi).toNat + 4 * i.val) =
          cfgLerpLaneX86 (s.zmm z0 ⟨0, by decide⟩)
            (readD s.mem ((s.reg rsi).toNat + 4 * i.val))
            (readD s.mem ((s.reg rdx).toNat + 4 * i.val))) := by
  have hsafe : Safe p s ops := by
    simp only [ops, Safe, Allowed, AllowedSrc, evalAddr_addrOf, ISA.step, maskActive,
      putZMM_reg, ↓reduceIte]
    exact ⟨trivial, fun i _ => hp_u i, fun i _ => hp_c i,
      trivial, trivial, trivial, fun i _ => hp_dst i, trivial, trivial⟩
  have ⟨hreg, hmxcsr, hmem⟩ := eval_ops_summary s
  have hrsp : (eval s ops).reg rsp = s.reg rsp := hreg rsp
  have hstk' : p.stack ((eval s ops).reg rsp).toNat := by rwa [hrsp]
  refine ⟨{ eval s ops with toCore := (eval s ops).toCore.ret },
    ISA.Run.ret decode_cfg_lerp16 hsafe hstk', ?_, ?_, ?_⟩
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

end AsIf.X86.CFGLerp
