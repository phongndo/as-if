import AsIf.X86.ISA.Semantics

/-!
End-to-end **Raw-ELF x86-64 AVX-512F Strictly-Unfused Deterministic LoRA Low-Rank Adapter
Residual Merge** (`AsIf.X86.LoRAMerge`, `kernels/x86_64/lora_merge.S`, 40 bytes,
SHA-256 `373d1fcbe846fe4b...`), 18th Complete 3-ISA Raw-ELF Equivalence Pillar!

Directly decodes all 40 raw ELF `.text` bytes of `as_if_lora_merge16_avx512` via
`AsIf.X86.ISA.decodeAt` and proves:
1. Unique terminating execution (`ISA.Run`) obeying System V AMD64 ABI (`Returns`).
2. Exact memory frame preservation outside `[dst, dst + 64)`.
3. Exact strictly-unfused per-lane LoRA residual merge across all 16 lanes:
   `dst[i] = add32 base[i] (mul32 alpha delta[i])`.
4. **`lora_merge_fma_counterexample`**: constructive proof that FMA contraction
   (`fma(alpha, delta, base)`) yields `0x35000001` vs exact unfused `0x35000000` at
   `alpha = delta = 1 + 2^-22 (0x3f800002)`, `base = -1.0f (0xbf800000)`!
-/

namespace AsIf.X86.LoRAMerge

open AsIf AsIf.X86 AsIf.X86.ISA AsIf.X86.ISA.FloatOps

/-- Exact 40-byte `.text` section of `as_if_lora_merge16_avx512`
(`build/lora_merge-x86_64.o`,
SHA-256 `373d1fcbe846fe4be04cb775dffc683bf5d06ca60af6f37c73a143de8771ece3`). -/
def bytesLoRAMerge16 : Code :=
  [ 0x62, 0xf2, 0x7d, 0x48, 0x18, 0xd0, 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x06,
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x0a, 0x62, 0xf1, 0x6c, 0x48, 0x59, 0xc9,
    0x62, 0xf1, 0x7c, 0x48, 0x58, 0xc1, 0x62, 0xf1, 0x7c, 0x48, 0x11, 0x07,
    0xc5, 0xf8, 0x77, 0xc3 ]

private abbrev z0 : ZReg := ⟨0, by decide⟩
private abbrev z1 : ZReg := ⟨1, by decide⟩
private abbrev z2 : ZReg := ⟨2, by decide⟩
private abbrev k0 : KReg := ⟨0, by decide⟩
private def addrOf (r : Reg) : Addr := ⟨some r, none, 0⟩

private def ops : List Instr :=
  [ .vbcst32Reg z2 k0 false z0,
    .vmovLoad32 z0 k0 false (addrOf rsi),
    .vmovLoad32 z1 k0 false (addrOf rdx),
    .vfp32 .mul z1 k0 false z2 (.reg z1),
    .vfp32 .add z0 k0 false z0 (.reg z1),
    .vmovStore32 (addrOf rdi) k0 z0,
    .vzeroupper ]

/-- Kernel-checked decoding of all 40 bytes of `as_if_lora_merge16_avx512`. -/
theorem decode_lora_merge16 : decodeAt bytesLoRAMerge16 0 = some (ops, .ret) := by
  decide +kernel

/-- Strictly-unfused per-lane LoRA adapter residual merge on x86-64 AVX-512F. -/
def loraMergeLaneX86 (alpha base delta : DWord) : DWord :=
  add32 base (mul32 alpha delta)

/-- Constructive FMA-contraction counterexample for LoRA residual merge:
at `alpha = delta = 1 + 2^-22 (0x3f800002)`, `base = -1.0f (0xbf800000)`,
strictly-unfused `base + (alpha * delta)` yields `0x35000000`, whereas
FMA contraction `fma(alpha, delta, base)` yields `0x35000001`! -/
theorem lora_merge_fma_counterexample :
    let alpha : DWord := BitVec.ofNat 32 0x3f800002
    let delta : DWord := BitVec.ofNat 32 0x3f800002
    let base  : DWord := BitVec.ofNat 32 0xbf800000
    loraMergeLaneX86 alpha base delta = BitVec.ofNat 32 0x35000000 ∧
    fmadd32 alpha delta base = BitVec.ofNat 32 0x35000001 ∧
    loraMergeLaneX86 alpha base delta ≠ fmadd32 alpha delta base := by
  decide +kernel

private theorem evalAddr_addrOf (s : Machine) (r : Reg) : evalAddr s (addrOf r) = s.reg r := by
  simp [evalAddr, addrOf]

private theorem eval_ops_summary (s : Machine) :
    let e := eval s ops
    let alpha : DWord := s.zmm z0 ⟨0, by decide⟩
    let out : ZVal := fun i =>
      loraMergeLaneX86 alpha
        (readD s.mem ((s.reg rsi).toNat + 4 * i.val))
        (readD s.mem ((s.reg rdx).toNat + 4 * i.val))
    (∀ reg : Reg, e.reg reg = s.reg reg) ∧
    e.mxcsr = s.mxcsr ∧
    e.mem = writeZMM s.mem (s.reg rdi).toNat out := by
  dsimp only
  simp [ops, eval, ISA.step, evalAddr_addrOf, evalVecSrc, applyMask32, maskActive,
    fpBin32, writeZMMMasked32, writeZMM, Machine.putZMM, ZVal.broadcast32, loraMergeLaneX86,
    k0, z0, z1, z2, rdi, rsi, rdx]

/-- **End-to-End Raw-ELF Machine-Code Theorem for `as_if_lora_merge16_avx512` (40 B)**. -/
theorem lora_merge16_avx512_correct {p : Permissions} {s : Machine}
    (hp_base  : ∀ i : Fin 16, p.read  ((s.reg rsi).toNat + 4 * i.val) 4)
    (hp_delta : ∀ i : Fin 16, p.read  ((s.reg rdx).toNat + 4 * i.val) 4)
    (hp_dst   : ∀ i : Fin 16, p.write ((s.reg rdi).toNat + 4 * i.val) 4)
    (hpstk    : p.stack (s.reg rsp).toNat)
    (hdisj    : (s.reg rdi).toNat + 64 ≤ (s.reg rsp).toNat ∨
                (s.reg rsp).toNat + 8 ≤ (s.reg rdi).toNat) :
    ∃ t, ISA.Run p bytesLoRAMerge16 0 s t ∧
      Returns s.toCore t.toCore ∧
      (∀ a, ¬ ((s.reg rdi).toNat ≤ a ∧ a < (s.reg rdi).toNat + 64) →
        t.mem a = s.mem a) ∧
      (∀ i : Fin 16,
        readD t.mem ((s.reg rdi).toNat + 4 * i.val) =
          loraMergeLaneX86 (s.zmm z0 ⟨0, by decide⟩)
            (readD s.mem ((s.reg rsi).toNat + 4 * i.val))
            (readD s.mem ((s.reg rdx).toNat + 4 * i.val))) := by
  have hsafe : Safe p s ops := by
    simp only [ops, Safe, Allowed, AllowedSrc, evalAddr_addrOf, ISA.step, maskActive,
      putZMM_reg, ↓reduceIte]
    exact ⟨trivial, fun i _ => hp_base i, fun i _ => hp_delta i,
      trivial, trivial, fun i _ => hp_dst i, trivial, trivial⟩
  have ⟨hreg, hmxcsr, hmem⟩ := eval_ops_summary s
  have hrsp : (eval s ops).reg rsp = s.reg rsp := hreg rsp
  have hstk' : p.stack ((eval s ops).reg rsp).toNat := by rwa [hrsp]
  refine ⟨{ eval s ops with toCore := (eval s ops).toCore.ret },
    ISA.Run.ret decode_lora_merge16 hsafe hstk', ?_, ?_, ?_⟩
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

end AsIf.X86.LoRAMerge
