import AsIf.X86.ISA.Semantics
import AsIf.Optimizations.SciLinAlg

/-!
End-to-end **Raw-ELF x86-64 AVX-512F Cooley-Tukey Radix-2 FFT Butterfly Verification**
(`AsIf.X86.FFTBfly`, `kernels/x86_64/fft_bfly.S`, 124 bytes, SHA-256 `8f03ef0552cc0d54...`).

Directly decodes all 124 raw ELF `.text` bytes of `as_if_fft_bfly16_avx512` (using all
six System V AMD64 integer argument registers `rdi, rsi, rdx, rcx, r8, r9`) via
`AsIf.X86.ISA.decodeAt` and proves:
1. Unique terminating execution (`ISA.Run`) obeying the System V AMD64 ABI
   callee-saved register and stack-return contract (`Core.Returns`).
2. Exact memory frame preservation outside `[ar, ar+64) ∪ [ai, ai+64) ∪ [br, br+64) ∪ [bi, bi+64)`.
3. Exact strictly-unfused per-lane Cooley-Tukey radix-2 butterfly across all 16 lanes `i : Fin 16`:
   - `tr = (br * wr) - (bi * wi)`, `ti = (br * wi) + (bi * wr)`
   - `ar' = ar + tr`, `ai' = ai + ti`, `br' = ar - tr`, `bi' = ai - ti`
-/

namespace AsIf.X86.FFTBfly

open AsIf AsIf.X86 AsIf.X86.ISA AsIf.X86.ISA.FloatOps

/-- Exact 124-byte `.text` section of `as_if_fft_bfly16_avx512` (`build/fft_bfly-x86_64.o`,
SHA-256 `8f03ef0552cc0d545946b00d569abb9b3d62443bc2efec6071d923ba395b7bc7`). -/
def bytesBfly16 : Code :=
  [ 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x07, 0x62, 0xf1,
    0x7c, 0x48, 0x10, 0x0e, 0x62, 0xf1, 0x7c, 0x48,
    0x10, 0x12, 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x19,
    0x62, 0xd1, 0x7c, 0x48, 0x10, 0x20, 0x62, 0xd1,
    0x7c, 0x48, 0x10, 0x29, 0x62, 0xf1, 0x6c, 0x48,
    0x59, 0xf4, 0x62, 0xf1, 0x64, 0x48, 0x59, 0xfd,
    0x62, 0xf1, 0x4c, 0x48, 0x5c, 0xf7, 0x62, 0xf1,
    0x6c, 0x48, 0x59, 0xfd, 0x62, 0x71, 0x64, 0x48,
    0x59, 0xc4, 0x62, 0xd1, 0x44, 0x48, 0x58, 0xf8,
    0x62, 0xf1, 0x7c, 0x48, 0x58, 0xd6, 0x62, 0xf1,
    0x7c, 0x48, 0x5c, 0xc6, 0x62, 0xf1, 0x74, 0x48,
    0x58, 0xdf, 0x62, 0xf1, 0x74, 0x48, 0x5c, 0xcf,
    0x62, 0xf1, 0x7c, 0x48, 0x11, 0x17, 0x62, 0xf1,
    0x7c, 0x48, 0x11, 0x1e, 0x62, 0xf1, 0x7c, 0x48,
    0x11, 0x02, 0x62, 0xf1, 0x7c, 0x48, 0x11, 0x09,
    0xc5, 0xf8, 0x77, 0xc3 ]

private abbrev r8 : Reg := ⟨8, by decide⟩
private abbrev r9 : Reg := ⟨9, by decide⟩
private abbrev z0 : ZReg := ⟨0, by decide⟩
private abbrev z1 : ZReg := ⟨1, by decide⟩
private abbrev z2 : ZReg := ⟨2, by decide⟩
private abbrev z3 : ZReg := ⟨3, by decide⟩
private abbrev z4 : ZReg := ⟨4, by decide⟩
private abbrev z5 : ZReg := ⟨5, by decide⟩
private abbrev z6 : ZReg := ⟨6, by decide⟩
private abbrev z7 : ZReg := ⟨7, by decide⟩
private abbrev z8 : ZReg := ⟨8, by decide⟩
private abbrev k0 : KReg := ⟨0, by decide⟩
private def addrOf (r : Reg) : Addr := ⟨some r, none, 0⟩

private def ops : List Instr :=
  [ .vmovLoad32 z0 k0 false (addrOf rdi),
    .vmovLoad32 z1 k0 false (addrOf rsi),
    .vmovLoad32 z2 k0 false (addrOf rdx),
    .vmovLoad32 z3 k0 false (addrOf rcx),
    .vmovLoad32 z4 k0 false (addrOf r8),
    .vmovLoad32 z5 k0 false (addrOf r9),
    .vfp32 .mul z6 k0 false z2 (.reg z4),
    .vfp32 .mul z7 k0 false z3 (.reg z5),
    .vfp32 .sub z6 k0 false z6 (.reg z7),
    .vfp32 .mul z7 k0 false z2 (.reg z5),
    .vfp32 .mul z8 k0 false z3 (.reg z4),
    .vfp32 .add z7 k0 false z7 (.reg z8),
    .vfp32 .add z2 k0 false z0 (.reg z6),
    .vfp32 .sub z0 k0 false z0 (.reg z6),
    .vfp32 .add z3 k0 false z1 (.reg z7),
    .vfp32 .sub z1 k0 false z1 (.reg z7),
    .vmovStore32 (addrOf rdi) k0 z2,
    .vmovStore32 (addrOf rsi) k0 z3,
    .vmovStore32 (addrOf rdx) k0 z0,
    .vmovStore32 (addrOf rcx) k0 z1,
    .vzeroupper ]

/-- Kernel-checked decoding of all 124 bytes of `as_if_fft_bfly16_avx512`. -/
theorem decode_bfly16 : decodeAt bytesBfly16 0 = some (ops, .ret) := by decide +kernel

/-- Strictly unfused per-lane x86-64 AVX-512F Cooley-Tukey radix-2 butterfly `(ar', ai', br', bi')`. -/
def fftBflyX86 (ar ai br bi wr wi : DWord) : (DWord × DWord) × (DWord × DWord) :=
  let tr := sub32 (mul32 br wr) (mul32 bi wi)
  let ti := add32 (mul32 br wi) (mul32 bi wr)
  ((add32 ar tr, add32 ai ti), (sub32 ar tr, sub32 ai ti))

private theorem evalAddr_addrOf (s : Machine) (r : Reg) : evalAddr s (addrOf r) = s.reg r := by
  simp [evalAddr, addrOf]

private theorem eval_ops_summary (s : Machine) :
    let e := eval s ops
    let vAr : Fin 16 → DWord := fun i => readD s.mem ((s.reg rdi).toNat + 4 * i.val)
    let vAi : Fin 16 → DWord := fun i => readD s.mem ((s.reg rsi).toNat + 4 * i.val)
    let vBr : Fin 16 → DWord := fun i => readD s.mem ((s.reg rdx).toNat + 4 * i.val)
    let vBi : Fin 16 → DWord := fun i => readD s.mem ((s.reg rcx).toNat + 4 * i.val)
    let vWr : Fin 16 → DWord := fun i => readD s.mem ((s.reg r8).toNat  + 4 * i.val)
    let vWi : Fin 16 → DWord := fun i => readD s.mem ((s.reg r9).toNat  + 4 * i.val)
    let outAr : ZVal := fun i => (fftBflyX86 (vAr i) (vAi i) (vBr i) (vBi i) (vWr i) (vWi i)).1.1
    let outAi : ZVal := fun i => (fftBflyX86 (vAr i) (vAi i) (vBr i) (vBi i) (vWr i) (vWi i)).1.2
    let outBr : ZVal := fun i => (fftBflyX86 (vAr i) (vAi i) (vBr i) (vBi i) (vWr i) (vWi i)).2.1
    let outBi : ZVal := fun i => (fftBflyX86 (vAr i) (vAi i) (vBr i) (vBi i) (vWr i) (vWi i)).2.2
    (∀ reg : Reg, e.reg reg = s.reg reg) ∧
    e.mxcsr = s.mxcsr ∧
    e.mem = writeZMM (writeZMM (writeZMM (writeZMM s.mem
              (s.reg rdi).toNat outAr)
              (s.reg rsi).toNat outAi)
              (s.reg rdx).toNat outBr)
              (s.reg rcx).toNat outBi := by
  dsimp only
  simp [ops, eval, ISA.step, evalAddr_addrOf, evalVecSrc, applyMask32, maskActive,
    fpBin32, writeZMMMasked32, writeZMM, Machine.putZMM, fftBflyX86,
    k0, z0, z1, z2, z3, z4, z5, z6, z7, z8, rdi, rsi, rdx, rcx, r8, r9]

private theorem readD_writeZMM_disjoint (m : Memory) {base a : Nat} (v : ZVal)
    (h : base + 64 ≤ a ∨ a + 4 ≤ base) :
    readD (writeZMM m base v) a = readD m a :=
  congrArg (BitVec.ofNat 32) (readLE_writeZMM_disjoint h)

/-- **End-to-End Raw-ELF Machine-Code Theorem for `as_if_fft_bfly16_avx512` (124 B ELF `.text`)**:
Executing all 124 decoded Zen 5 AVX-512F ELF bytes on pairwise-disjoint 64-byte
`(ar, ai, br, bi)` buffers and twiddle tables `(wr, wi)`:
1. Terminates cleanly obeying the System V AMD64 ABI (`Core.Returns`).
2. Writes ONLY `[ar, ar+64) ∪ [ai, ai+64) ∪ [br, br+64) ∪ [bi, bi+64)`.
3. Updates every lane `i : Fin 16` in-place to the exact non-contracted `fftBflyX86`. -/
theorem fft_bfly16_avx512_correct {p : Permissions} {s : Machine}
    (hpAr_r : ∀ i : Fin 16, p.read  ((s.reg rdi).toNat + 4 * i.val) 4)
    (hpAr_w : ∀ i : Fin 16, p.write ((s.reg rdi).toNat + 4 * i.val) 4)
    (hpAi_r : ∀ i : Fin 16, p.read  ((s.reg rsi).toNat + 4 * i.val) 4)
    (hpAi_w : ∀ i : Fin 16, p.write ((s.reg rsi).toNat + 4 * i.val) 4)
    (hpBr_r : ∀ i : Fin 16, p.read  ((s.reg rdx).toNat + 4 * i.val) 4)
    (hpBr_w : ∀ i : Fin 16, p.write ((s.reg rdx).toNat + 4 * i.val) 4)
    (hpBi_r : ∀ i : Fin 16, p.read  ((s.reg rcx).toNat + 4 * i.val) 4)
    (hpBi_w : ∀ i : Fin 16, p.write ((s.reg rcx).toNat + 4 * i.val) 4)
    (hpWr   : ∀ i : Fin 16, p.read  ((s.reg r8).toNat  + 4 * i.val) 4)
    (hpWi   : ∀ i : Fin 16, p.read  ((s.reg r9).toNat  + 4 * i.val) 4)
    (hpstk  : p.stack (s.reg rsp).toNat)
    (hd01 : (s.reg rdi).toNat + 64 ≤ (s.reg rsi).toNat ∨ (s.reg rsi).toNat + 64 ≤ (s.reg rdi).toNat)
    (hd02 : (s.reg rdi).toNat + 64 ≤ (s.reg rdx).toNat ∨ (s.reg rdx).toNat + 64 ≤ (s.reg rdi).toNat)
    (hd03 : (s.reg rdi).toNat + 64 ≤ (s.reg rcx).toNat ∨ (s.reg rcx).toNat + 64 ≤ (s.reg rdi).toNat)
    (hd12 : (s.reg rsi).toNat + 64 ≤ (s.reg rdx).toNat ∨ (s.reg rdx).toNat + 64 ≤ (s.reg rsi).toNat)
    (hd13 : (s.reg rsi).toNat + 64 ≤ (s.reg rcx).toNat ∨ (s.reg rcx).toNat + 64 ≤ (s.reg rsi).toNat)
    (hd23 : (s.reg rdx).toNat + 64 ≤ (s.reg rcx).toNat ∨ (s.reg rcx).toNat + 64 ≤ (s.reg rdx).toNat)
    (hd0s : (s.reg rdi).toNat + 64 ≤ (s.reg rsp).toNat ∨ (s.reg rsp).toNat + 8  ≤ (s.reg rdi).toNat)
    (hd1s : (s.reg rsi).toNat + 64 ≤ (s.reg rsp).toNat ∨ (s.reg rsp).toNat + 8  ≤ (s.reg rsi).toNat)
    (hd2s : (s.reg rdx).toNat + 64 ≤ (s.reg rsp).toNat ∨ (s.reg rsp).toNat + 8  ≤ (s.reg rdx).toNat)
    (hd3s : (s.reg rcx).toNat + 64 ≤ (s.reg rsp).toNat ∨ (s.reg rsp).toNat + 8  ≤ (s.reg rcx).toNat) :
    ∃ t, ISA.Run p bytesBfly16 0 s t ∧
      Returns s.toCore t.toCore ∧
      (∀ a, ¬ ((s.reg rdi).toNat ≤ a ∧ a < (s.reg rdi).toNat + 64) →
            ¬ ((s.reg rsi).toNat ≤ a ∧ a < (s.reg rsi).toNat + 64) →
            ¬ ((s.reg rdx).toNat ≤ a ∧ a < (s.reg rdx).toNat + 64) →
            ¬ ((s.reg rcx).toNat ≤ a ∧ a < (s.reg rcx).toNat + 64) →
            t.mem a = s.mem a) ∧
      (∀ i : Fin 16,
        let res := fftBflyX86
          (readD s.mem ((s.reg rdi).toNat + 4 * i.val))
          (readD s.mem ((s.reg rsi).toNat + 4 * i.val))
          (readD s.mem ((s.reg rdx).toNat + 4 * i.val))
          (readD s.mem ((s.reg rcx).toNat + 4 * i.val))
          (readD s.mem ((s.reg r8).toNat  + 4 * i.val))
          (readD s.mem ((s.reg r9).toNat  + 4 * i.val))
        readD t.mem ((s.reg rdi).toNat + 4 * i.val) = res.1.1 ∧
        readD t.mem ((s.reg rsi).toNat + 4 * i.val) = res.1.2 ∧
        readD t.mem ((s.reg rdx).toNat + 4 * i.val) = res.2.1 ∧
        readD t.mem ((s.reg rcx).toNat + 4 * i.val) = res.2.2) := by
  have hsafe : Safe p s ops := by
    simp only [ops, Safe, Allowed, AllowedSrc, evalAddr_addrOf, ISA.step, maskActive,
      putZMM_reg, ↓reduceIte]
    exact ⟨fun i _ => hpAr_r i, fun i _ => hpAi_r i, fun i _ => hpBr_r i,
      fun i _ => hpBi_r i, fun i _ => hpWr i, fun i _ => hpWi i,
      trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial, trivial,
      fun i _ => hpAr_w i, fun i _ => hpAi_w i, fun i _ => hpBr_w i, fun i _ => hpBi_w i,
      trivial, trivial⟩
  have ⟨hreg, hmxcsr, hmem⟩ := eval_ops_summary s
  have hrsp : (eval s ops).reg rsp = s.reg rsp := hreg rsp
  have hstk' : p.stack ((eval s ops).reg rsp).toNat := by rwa [hrsp]
  refine ⟨{ eval s ops with toCore := (eval s ops).toCore.ret },
    ISA.Run.ret decode_bfly16 hsafe hstk', ?_, ?_, ?_⟩
  · have hmem_stk : readLE (eval s ops).mem (s.reg rsp).toNat 8 = readLE s.mem (s.reg rsp).toNat 8 := by
      rw [hmem, readLE_writeZMM_disjoint hd3s, readLE_writeZMM_disjoint hd2s,
          readLE_writeZMM_disjoint hd1s, readLE_writeZMM_disjoint hd0s]
    refine ⟨?_, ?_, hmxcsr, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Core.ret, Core.write, hrsp]
    · simp [Core.ret, Core.write, hrsp, hmem_stk]
    · simp [Core.ret, Core.write, show rbx ≠ rsp by decide, hreg rbx]
    · simp [Core.ret, Core.write, show rbp ≠ rsp by decide, hreg rbp]
    · simp [Core.ret, Core.write, show (12 : Reg) ≠ rsp by decide, hreg 12]
    · simp [Core.ret, Core.write, show (13 : Reg) ≠ rsp by decide, hreg 13]
    · simp [Core.ret, Core.write, show (14 : Reg) ≠ rsp by decide, hreg 14]
    · simp [Core.ret, Core.write, show (15 : Reg) ≠ rsp by decide, hreg 15]
  · intro a hna0 hna1 hna2 hna3
    change (eval s ops).mem a = s.mem a
    rw [hmem, writeZMM_ne (by omega), writeZMM_ne (by omega),
        writeZMM_ne (by omega), writeZMM_ne (by omega)]
  · intro i
    have hi : i.val < 16 := i.isLt
    refine ⟨?_, ?_, ?_, ?_⟩
    · change readD (eval s ops).mem ((s.reg rdi).toNat + 4 * i.val) = _
      rw [hmem, readD_writeZMM_disjoint _ _ (by omega),
          readD_writeZMM_disjoint _ _ (by omega),
          readD_writeZMM_disjoint _ _ (by omega), readD_writeZMM]
    · change readD (eval s ops).mem ((s.reg rsi).toNat + 4 * i.val) = _
      rw [hmem, readD_writeZMM_disjoint _ _ (by omega),
          readD_writeZMM_disjoint _ _ (by omega), readD_writeZMM]
    · change readD (eval s ops).mem ((s.reg rdx).toNat + 4 * i.val) = _
      rw [hmem, readD_writeZMM_disjoint _ _ (by omega), readD_writeZMM]
    · change readD (eval s ops).mem ((s.reg rcx).toNat + 4 * i.val) = _
      rw [hmem, readD_writeZMM]

end AsIf.X86.FFTBfly
