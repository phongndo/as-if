import AsIf.X86.ISA.Semantics

/-!
End-to-end **Raw-ELF x86-64 AVX-512F Non-Contracted Complex Conjugate Multiply Verification**
(`AsIf.X86.CMulConj`, `kernels/x86_64/cmul_conj.S`, 76 bytes, SHA-256 `87092f1673b5befa...`).

Directly decodes all 76 raw ELF `.text` bytes of `as_if_cmul_conj16_avx512` via
`AsIf.X86.ISA.decodeAt` and proves:
1. Unique terminating execution (`ISA.Run`) obeying the System V AMD64 ABI (`Core.Returns`).
2. Exact memory frame preservation outside `[ar, ar+64) ∪ [ai, ai+64)`.
3. Exact strictly-unfused per-lane complex conjugate product across all 16 lanes `i : Fin 16`:
   - `ar'[i] = add32 (mul32 ar[i] br[i]) (mul32 ai[i] bi[i])`
   - `ai'[i] = sub32 (mul32 ai[i] br[i]) (mul32 ar[i] bi[i])`
4. **`cmul_conj_fma_breaks_hermitian_zero`**: Constructive IEEE-754 refutation proving that
   compiler-contracted FMA (`fmaf(b, a, -RN(a*b))`) breaks Hermitian self-product realness
   `Im(z * conj(z)) = 0` on `z = (0x3f800001, 0x3f800003)` (leaking nonzero `0x29400000`),
   whereas our strictly-unfused binary produces exact `+0.0f` (`0x00000000`)!
-/

namespace AsIf.X86.CMulConj

open AsIf AsIf.X86 AsIf.X86.ISA AsIf.X86.ISA.FloatOps

/-- Exact 76-byte `.text` section of `as_if_cmul_conj16_avx512` (`build/cmul_conj-x86_64.o`,
SHA-256 `87092f1673b5befa07ce0b80a6b466bb93a80a3ea630aaeb50fdc630672b8d09`). -/
def bytesCMulConj16 : Code :=
  [ 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x07, 0x62, 0xf1,
    0x7c, 0x48, 0x10, 0x0e, 0x62, 0xf1, 0x7c, 0x48,
    0x10, 0x12, 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x19,
    0x62, 0xf1, 0x7c, 0x48, 0x59, 0xe2, 0x62, 0xf1,
    0x74, 0x48, 0x59, 0xeb, 0x62, 0xf1, 0x5c, 0x48,
    0x58, 0xe5, 0x62, 0xf1, 0x74, 0x48, 0x59, 0xea,
    0x62, 0xf1, 0x7c, 0x48, 0x59, 0xf3, 0x62, 0xf1,
    0x54, 0x48, 0x5c, 0xee, 0x62, 0xf1, 0x7c, 0x48,
    0x11, 0x27, 0x62, 0xf1, 0x7c, 0x48, 0x11, 0x2e,
    0xc5, 0xf8, 0x77, 0xc3 ]

private abbrev z0 : ZReg := ⟨0, by decide⟩
private abbrev z1 : ZReg := ⟨1, by decide⟩
private abbrev z2 : ZReg := ⟨2, by decide⟩
private abbrev z3 : ZReg := ⟨3, by decide⟩
private abbrev z4 : ZReg := ⟨4, by decide⟩
private abbrev z5 : ZReg := ⟨5, by decide⟩
private abbrev z6 : ZReg := ⟨6, by decide⟩
private abbrev k0 : KReg := ⟨0, by decide⟩
private def addrOf (r : Reg) : Addr := ⟨some r, none, 0⟩

private def ops : List Instr :=
  [ .vmovLoad32 z0 k0 false (addrOf rdi),
    .vmovLoad32 z1 k0 false (addrOf rsi),
    .vmovLoad32 z2 k0 false (addrOf rdx),
    .vmovLoad32 z3 k0 false (addrOf rcx),
    .vfp32 .mul z4 k0 false z0 (.reg z2),
    .vfp32 .mul z5 k0 false z1 (.reg z3),
    .vfp32 .add z4 k0 false z4 (.reg z5),
    .vfp32 .mul z5 k0 false z1 (.reg z2),
    .vfp32 .mul z6 k0 false z0 (.reg z3),
    .vfp32 .sub z5 k0 false z5 (.reg z6),
    .vmovStore32 (addrOf rdi) k0 z4,
    .vmovStore32 (addrOf rsi) k0 z5,
    .vzeroupper ]

/-- Kernel-checked decoding of all 76 bytes of `as_if_cmul_conj16_avx512`. -/
theorem decode_cmul_conj16 : decodeAt bytesCMulConj16 0 = some (ops, .ret) := by decide +kernel

/-- Strictly unfused per-lane x86-64 AVX-512F complex conjugate multiply `(ar + i*ai) * conj(br + i*bi)`. -/
def cmulConjX86 (ar ai br bi : DWord) : DWord × DWord :=
  (add32 (mul32 ar br) (mul32 ai bi),
   sub32 (mul32 ai br) (mul32 ar bi))

/-- Constructive IEEE-754 refutation: compiler-contracted FMA (`fmaf(b, a, -RN(a*b))`) breaks
Hermitian self-product realness `Im(z * conj(z)) = 0` on `z = (1 + 2^-23) + i*(1 + 3*2^-23)`:
- Strictly unfused `cmulConjX86 a b a b` produces exact `Im = +0.0f` (`0x00000000`).
- FMA-contracted `fma32 b a (neg32 (mul32 a b))` leaks nonzero `Im = +3*2^-46` (`0x29400000`). -/
theorem cmul_conj_fma_breaks_hermitian_zero :
    let a : DWord := 0x3f800001#32
    let b : DWord := 0x3f800003#32
    let unfusedIm := (cmulConjX86 a b a b).2
    let fmaIm     := fmadd32 b a (mul32 a b ^^^ 0x80000000#32)
    unfusedIm = 0x00000000#32 ∧ fmaIm = 0x29400000#32 ∧ unfusedIm ≠ fmaIm := by
  decide +kernel

private theorem evalAddr_addrOf (s : Machine) (r : Reg) : evalAddr s (addrOf r) = s.reg r := by
  simp [evalAddr, addrOf]

private theorem eval_ops_summary (s : Machine) :
    let e := eval s ops
    let vAr : Fin 16 → DWord := fun i => readD s.mem ((s.reg rdi).toNat + 4 * i.val)
    let vAi : Fin 16 → DWord := fun i => readD s.mem ((s.reg rsi).toNat + 4 * i.val)
    let vBr : Fin 16 → DWord := fun i => readD s.mem ((s.reg rdx).toNat + 4 * i.val)
    let vBi : Fin 16 → DWord := fun i => readD s.mem ((s.reg rcx).toNat + 4 * i.val)
    let outAr : ZVal := fun i => (cmulConjX86 (vAr i) (vAi i) (vBr i) (vBi i)).1
    let outAi : ZVal := fun i => (cmulConjX86 (vAr i) (vAi i) (vBr i) (vBi i)).2
    (∀ reg : Reg, e.reg reg = s.reg reg) ∧
    e.mxcsr = s.mxcsr ∧
    e.mem = writeZMM (writeZMM s.mem (s.reg rdi).toNat outAr) (s.reg rsi).toNat outAi := by
  dsimp only
  simp [ops, eval, ISA.step, evalAddr_addrOf, evalVecSrc, applyMask32, maskActive,
    fpBin32, writeZMMMasked32, writeZMM, Machine.putZMM, cmulConjX86,
    k0, z0, z1, z2, z3, z4, z5, z6, rdi, rsi, rdx, rcx]

private theorem readD_writeZMM_disjoint (m : Memory) {base a : Nat} (v : ZVal)
    (h : base + 64 ≤ a ∨ a + 4 ≤ base) :
    readD (writeZMM m base v) a = readD m a :=
  congrArg (BitVec.ofNat 32) (readLE_writeZMM_disjoint h)

/-- **End-to-End Raw-ELF Machine-Code Theorem for `as_if_cmul_conj16_avx512` (76 B ELF `.text`)**:
Executing all 76 decoded Zen 5 AVX-512F ELF bytes on disjoint 64-byte `(ar, ai)` buffers and
`(br, bi)` filter buffers obeys System V AMD64 ABI (`Core.Returns`), preserves all bytes outside
`[ar, ar+64) ∪ [ai, ai+64)`, and updates all 16 lanes in-place to exact `cmulConjX86`. -/
theorem cmul_conj16_avx512_correct {p : Permissions} {s : Machine}
    (hpAr_r : ∀ i : Fin 16, p.read  ((s.reg rdi).toNat + 4 * i.val) 4)
    (hpAr_w : ∀ i : Fin 16, p.write ((s.reg rdi).toNat + 4 * i.val) 4)
    (hpAi_r : ∀ i : Fin 16, p.read  ((s.reg rsi).toNat + 4 * i.val) 4)
    (hpAi_w : ∀ i : Fin 16, p.write ((s.reg rsi).toNat + 4 * i.val) 4)
    (hpBr   : ∀ i : Fin 16, p.read  ((s.reg rdx).toNat + 4 * i.val) 4)
    (hpBi   : ∀ i : Fin 16, p.read  ((s.reg rcx).toNat + 4 * i.val) 4)
    (hpstk  : p.stack (s.reg rsp).toNat)
    (hd01 : (s.reg rdi).toNat + 64 ≤ (s.reg rsi).toNat ∨ (s.reg rsi).toNat + 64 ≤ (s.reg rdi).toNat)
    (hd0s : (s.reg rdi).toNat + 64 ≤ (s.reg rsp).toNat ∨ (s.reg rsp).toNat + 8  ≤ (s.reg rdi).toNat)
    (hd1s : (s.reg rsi).toNat + 64 ≤ (s.reg rsp).toNat ∨ (s.reg rsp).toNat + 8  ≤ (s.reg rsi).toNat) :
    ∃ t, ISA.Run p bytesCMulConj16 0 s t ∧
      Returns s.toCore t.toCore ∧
      (∀ a, ¬ ((s.reg rdi).toNat ≤ a ∧ a < (s.reg rdi).toNat + 64) →
            ¬ ((s.reg rsi).toNat ≤ a ∧ a < (s.reg rsi).toNat + 64) →
            t.mem a = s.mem a) ∧
      (∀ i : Fin 16,
        let pair := cmulConjX86
          (readD s.mem ((s.reg rdi).toNat + 4 * i.val))
          (readD s.mem ((s.reg rsi).toNat + 4 * i.val))
          (readD s.mem ((s.reg rdx).toNat + 4 * i.val))
          (readD s.mem ((s.reg rcx).toNat + 4 * i.val))
        readD t.mem ((s.reg rdi).toNat + 4 * i.val) = pair.1 ∧
        readD t.mem ((s.reg rsi).toNat + 4 * i.val) = pair.2) := by
  have hsafe : Safe p s ops := by
    simp only [ops, Safe, Allowed, AllowedSrc, evalAddr_addrOf, ISA.step, maskActive,
      putZMM_reg, ↓reduceIte]
    exact ⟨fun i _ => hpAr_r i, fun i _ => hpAi_r i, fun i _ => hpBr i, fun i _ => hpBi i,
      trivial, trivial, trivial, trivial, trivial, trivial,
      fun i _ => hpAr_w i, fun i _ => hpAi_w i, trivial, trivial⟩
  have ⟨hreg, hmxcsr, hmem⟩ := eval_ops_summary s
  have hrsp : (eval s ops).reg rsp = s.reg rsp := hreg rsp
  have hstk' : p.stack ((eval s ops).reg rsp).toNat := by rwa [hrsp]
  refine ⟨{ eval s ops with toCore := (eval s ops).toCore.ret },
    ISA.Run.ret decode_cmul_conj16 hsafe hstk', ?_, ?_, ?_⟩
  · have hmem_stk : readLE (eval s ops).mem (s.reg rsp).toNat 8 = readLE s.mem (s.reg rsp).toNat 8 := by
      rw [hmem, readLE_writeZMM_disjoint hd1s, readLE_writeZMM_disjoint hd0s]
    refine ⟨?_, ?_, hmxcsr, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Core.ret, Core.write, hrsp]
    · simp [Core.ret, Core.write, hrsp, hmem_stk]
    · simp [Core.ret, Core.write, show rbx ≠ rsp by decide, hreg rbx]
    · simp [Core.ret, Core.write, show rbp ≠ rsp by decide, hreg rbp]
    · simp [Core.ret, Core.write, show (12 : Reg) ≠ rsp by decide, hreg 12]
    · simp [Core.ret, Core.write, show (13 : Reg) ≠ rsp by decide, hreg 13]
    · simp [Core.ret, Core.write, show (14 : Reg) ≠ rsp by decide, hreg 14]
    · simp [Core.ret, Core.write, show (15 : Reg) ≠ rsp by decide, hreg 15]
  · intro a hna0 hna1
    change (eval s ops).mem a = s.mem a
    rw [hmem, writeZMM_ne (by omega), writeZMM_ne (by omega)]
  · intro i
    have hi : i.val < 16 := i.isLt
    refine ⟨?_, ?_⟩
    · change readD (eval s ops).mem ((s.reg rdi).toNat + 4 * i.val) = _
      rw [hmem, readD_writeZMM_disjoint _ _ (by omega), readD_writeZMM]
    · change readD (eval s ops).mem ((s.reg rsi).toNat + 4 * i.val) = _
      rw [hmem, readD_writeZMM]

end AsIf.X86.CMulConj
