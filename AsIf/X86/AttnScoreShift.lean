import AsIf.X86.ISA.Semantics

/-!
End-to-end **Raw-ELF x86-64 AVX-512F Strictly-Unfused FlashAttention / Softmax Score-Scale +
Shift-Max Kernel** (`AsIf.X86.AttnScoreShift`, `kernels/x86_64/attn_score_shift.S`, 40 bytes,
SHA-256 `6e4e585e8c5e90e8...`), 14th Complete 3-ISA Raw-ELF Equivalence Pillar!

Directly decodes all 40 raw ELF `.text` bytes of `as_if_attn_score_shift16_avx512` via
`AsIf.X86.ISA.decodeAt` and proves:
1. Unique terminating execution (`ISA.Run`) obeying System V AMD64 ABI (`Returns`).
2. Exact memory frame preservation outside `[dst, dst + 64)`.
3. Exact strictly-unfused per-lane score scaling and row-max shifting across all 16 lanes:
   `dst[i] = sub32 (mul32 inv_sqrt_d qk[i]) row_max`.
4. **`attn_score_fma_positive_overflow`**: constructive proof that compiler FMA contraction
   **violates the FlashAttention/Softmax numerical stability invariant `s'[k] <= 0.0f`**!
   At `inv_sqrt_d = qk = 1 + 2^-22 (0x3f800002)`, `row_max = mul32 inv_sqrt_d qk = 1 + 2^-21 (0x3f800004)`:
   - Strictly unfused: `sub32 (mul32 inv_sqrt_d qk) row_max = +0.0f (0x00000000)` (`exp(0) = 1.0f`)
   - FMA-contracted: `fma(inv_sqrt_d, qk, -row_max) = +2^-44 (0x29800000) > 0.0f`!
-/

namespace AsIf.X86.AttnScoreShift

open AsIf AsIf.X86 AsIf.X86.ISA AsIf.X86.ISA.FloatOps

/-- Exact 40-byte `.text` section of `as_if_attn_score_shift16_avx512`
(`build/attn_score_shift-x86_64.o`,
SHA-256 `6e4e585e8c5e90e84a1bb15c4c4efd2c7409880fc07f9bbf388d938e869557b8`). -/
def bytesAttnScore16 : Code :=
  [ 0x62, 0xf2, 0x7d, 0x48, 0x18, 0xd0, 0x62, 0xf2, 0x7d, 0x48, 0x18, 0xd9,
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x06, 0x62, 0xf1, 0x6c, 0x48, 0x59, 0xc0,
    0x62, 0xf1, 0x7c, 0x48, 0x5c, 0xc3, 0x62, 0xf1, 0x7c, 0x48, 0x11, 0x07,
    0xc5, 0xf8, 0x77, 0xc3 ]

private abbrev z0 : ZReg := ⟨0, by decide⟩
private abbrev z1 : ZReg := ⟨1, by decide⟩
private abbrev z2 : ZReg := ⟨2, by decide⟩
private abbrev z3 : ZReg := ⟨3, by decide⟩
private abbrev k0 : KReg := ⟨0, by decide⟩
private def addrOf (r : Reg) : Addr := ⟨some r, none, 0⟩

private def ops : List Instr :=
  [ .vbcst32Reg z2 k0 false z0,
    .vbcst32Reg z3 k0 false z1,
    .vmovLoad32 z0 k0 false (addrOf rsi),
    .vfp32 .mul z0 k0 false z2 (.reg z0),
    .vfp32 .sub z0 k0 false z0 (.reg z3),
    .vmovStore32 (addrOf rdi) k0 z0,
    .vzeroupper ]

/-- Kernel-checked decoding of all 40 bytes of `as_if_attn_score_shift16_avx512`. -/
theorem decode_attn_score16 : decodeAt bytesAttnScore16 0 = some (ops, .ret) := by decide +kernel

/-- Strictly-unfused per-lane FlashAttention score scale + shift-max on x86-64 AVX-512F. -/
def attnScoreLaneX86 (invSqrtD rowMax qk : DWord) : DWord :=
  sub32 (mul32 invSqrtD qk) rowMax

/-- **FlashAttention Stability Invariant Counterexample (`attn_score_fma_positive_overflow`)**:
At `inv_sqrt_d = qk = 1 + 2^-22 (0x3f800002)`, the exact row maximum of the scaled scores is
`row_max = mul32 inv_sqrt_d qk = 1 + 2^-21 (0x3f800004)`.
- Strictly-unfused `sub32 (mul32 inv_sqrt_d qk) row_max` produces exact `+0.0f (0x00000000)`,
  preserving the FlashAttention / Softmax invariant `s'[k] <= 0.0f` (`exp(s'[k]) <= 1.0f`).
- Compiler FMA contraction `fma(inv_sqrt_d, qk, -row_max)` produces `+2^-44 (0x29800000) > 0.0f`,
  strictly violating `s'[k] <= 0.0f`! -/
theorem attn_score_fma_positive_overflow :
    let invSqrtD : DWord := BitVec.ofNat 32 0x3f800002
    let qk       : DWord := BitVec.ofNat 32 0x3f800002
    let rowMax   : DWord := mul32 invSqrtD qk
    let negMax   : DWord := BitVec.ofNat 32 (rowMax.toNat ^^^ 0x80000000)
    rowMax = BitVec.ofNat 32 0x3f800004 ∧
    attnScoreLaneX86 invSqrtD rowMax qk = BitVec.ofNat 32 0x00000000 ∧
    fmadd32 invSqrtD qk negMax = BitVec.ofNat 32 0x29800000 ∧
    attnScoreLaneX86 invSqrtD rowMax qk ≠ fmadd32 invSqrtD qk negMax := by
  decide +kernel

private theorem evalAddr_addrOf (s : Machine) (r : Reg) : evalAddr s (addrOf r) = s.reg r := by
  simp [evalAddr, addrOf]

private theorem eval_ops_summary (s : Machine) :
    let e := eval s ops
    let invSqrtD : DWord := s.zmm z0 ⟨0, by decide⟩
    let rowMax   : DWord := s.zmm z1 ⟨0, by decide⟩
    let out : ZVal := fun i =>
      attnScoreLaneX86 invSqrtD rowMax (readD s.mem ((s.reg rsi).toNat + 4 * i.val))
    (∀ reg : Reg, e.reg reg = s.reg reg) ∧
    e.mxcsr = s.mxcsr ∧
    e.mem = writeZMM s.mem (s.reg rdi).toNat out := by
  dsimp only
  simp [ops, eval, ISA.step, evalAddr_addrOf, evalVecSrc, applyMask32, maskActive,
    fpBin32, writeZMMMasked32, writeZMM, Machine.putZMM, ZVal.broadcast32, attnScoreLaneX86,
    k0, z0, z1, z2, z3, rdi, rsi]

/-- **End-to-End Raw-ELF Machine-Code Theorem for `as_if_attn_score_shift16_avx512` (40 B ELF `.text`)**. -/
theorem attn_score_shift16_avx512_correct {p : Permissions} {s : Machine}
    (hpqk   : ∀ i : Fin 16, p.read  ((s.reg rsi).toNat + 4 * i.val) 4)
    (hpdst  : ∀ i : Fin 16, p.write ((s.reg rdi).toNat + 4 * i.val) 4)
    (hpstk  : p.stack (s.reg rsp).toNat)
    (hdisj  : (s.reg rdi).toNat + 64 ≤ (s.reg rsp).toNat ∨
              (s.reg rsp).toNat + 8 ≤ (s.reg rdi).toNat) :
    ∃ t, ISA.Run p bytesAttnScore16 0 s t ∧
      Returns s.toCore t.toCore ∧
      (∀ a, ¬ ((s.reg rdi).toNat ≤ a ∧ a < (s.reg rdi).toNat + 64) →
        t.mem a = s.mem a) ∧
      (∀ i : Fin 16,
        readD t.mem ((s.reg rdi).toNat + 4 * i.val) =
          attnScoreLaneX86 (s.zmm z0 ⟨0, by decide⟩) (s.zmm z1 ⟨0, by decide⟩)
            (readD s.mem ((s.reg rsi).toNat + 4 * i.val))) := by
  have hsafe : Safe p s ops := by
    simp only [ops, Safe, Allowed, AllowedSrc, evalAddr_addrOf, ISA.step, maskActive,
      putZMM_reg, ↓reduceIte]
    exact ⟨trivial, trivial, fun i _ => hpqk i, trivial, trivial, fun i _ => hpdst i, trivial, trivial⟩
  have ⟨hreg, hmxcsr, hmem⟩ := eval_ops_summary s
  have hrsp : (eval s ops).reg rsp = s.reg rsp := hreg rsp
  have hstk' : p.stack ((eval s ops).reg rsp).toNat := by rwa [hrsp]
  refine ⟨{ eval s ops with toCore := (eval s ops).toCore.ret },
    ISA.Run.ret decode_attn_score16 hsafe hstk', ?_, ?_, ?_⟩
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

end AsIf.X86.AttnScoreShift
