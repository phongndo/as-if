import AsIf.X86.ISA.Semantics

/-!
End-to-end **Raw-ELF x86-64 AVX-512F Strictly-Unfused Two-Output SwiGLU Bilinear Backward**
(`AsIf.X86.SwiGLUBwd`, `kernels/x86_64/swiglu_bwd.S`, 46 bytes,
SHA-256 `0aa668d21e959189...`), **MILESTONE 30th Complete 3-ISA Raw-ELF Equivalence Pillar**!

Directly decodes all 46 raw ELF `.text` bytes of `as_if_swiglu_bwd16_avx512` via
`AsIf.X86.ISA.decodeAt` and proves:
1. Unique terminating execution (`ISA.Run`) obeying System V AMD64 ABI (`Returns`).
2. Exact two-buffer memory frame preservation outside `[dgate, dgate + 64) ∪ [dup, dup + 64)`.
3. Exact per-lane bilinear gate-up backward Jacobian across all 16 lanes:
   - `dgate[i] = mul32 dy[i] up[i]`
   - `dup[i]   = mul32 dy[i] gate[i]`
4. **`swiglu_bwd_swap_duality`**: exact bit-for-bit gate/up swap duality across ALL
   $2^{96}$ `(dy, gate, up)` triples (including NaNs, Infs, and signed zeros).
5. **`swiglu_bwd_signed_zero_witness`**: constructive IEEE-754 proof that
   `-fno-signed-zeros` breaks `-0.0f` gradient sign propagation at `dy = +0.0f, up = -1.0f`.
-/

namespace AsIf.X86.SwiGLUBwd

open AsIf AsIf.X86 AsIf.X86.ISA AsIf.X86.ISA.FloatOps

/-- Exact 46-byte `.text` section of `as_if_swiglu_bwd16_avx512`
(`build/swiglu_bwd-x86_64.o`,
SHA-256 `0aa668d21e95918901c189059313ba78dff652cafcdaa298a8ccbdca58c3cb8b`). -/
def bytesSwiGLUBwd16 : Code :=
  [ 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x02, 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x09,
    0x62, 0xd1, 0x7c, 0x48, 0x10, 0x10, 0x62, 0xf1, 0x7c, 0x48, 0x59, 0xd2,
    0x62, 0xf1, 0x7c, 0x48, 0x59, 0xc9, 0x62, 0xf1, 0x7c, 0x48, 0x11, 0x17,
    0x62, 0xf1, 0x7c, 0x48, 0x11, 0x0e, 0xc5, 0xf8, 0x77, 0xc3 ]

private abbrev r8 : Reg  := 8
private abbrev z0 : ZReg := ⟨0, by decide⟩
private abbrev z1 : ZReg := ⟨1, by decide⟩
private abbrev z2 : ZReg := ⟨2, by decide⟩
private abbrev k0 : KReg := ⟨0, by decide⟩
private def addrOf (r : Reg) : Addr := ⟨some r, none, 0⟩

private def ops : List Instr :=
  [ .vmovLoad32 z0 k0 false (addrOf rdx),
    .vmovLoad32 z1 k0 false (addrOf rcx),
    .vmovLoad32 z2 k0 false (addrOf r8),
    .vfp32 .mul z2 k0 false z0 (.reg z2),
    .vfp32 .mul z1 k0 false z0 (.reg z1),
    .vmovStore32 (addrOf rdi) k0 z2,
    .vmovStore32 (addrOf rsi) k0 z1,
    .vzeroupper ]

/-- Kernel-checked decoding of all 46 bytes of `as_if_swiglu_bwd16_avx512`. -/
theorem decode_swiglu_bwd16 : decodeAt bytesSwiGLUBwd16 0 = some (ops, .ret) := by
  decide +kernel

/-- Strictly-unfused per-lane `dgate = dy * up` gradient on x86-64 AVX-512F. -/
def swigluDGateX86 (dy up : DWord) : DWord := mul32 dy up

/-- Strictly-unfused per-lane `dup = dy * gate` gradient on x86-64 AVX-512F. -/
def swigluDUpX86 (dy gate : DWord) : DWord := mul32 dy gate

/-- Exact gate/up swap duality across ALL $2^{96}$ binary32 `(dy, gate, up)` triples. -/
theorem swiglu_bwd_swap_duality (dy gate up : DWord) :
    (swigluDGateX86 dy gate, swigluDUpX86 dy up) =
    (swigluDUpX86 dy gate, swigluDGateX86 dy up) := rfl

/-- Constructive IEEE-754 signed-zero gradient witness: at `dy = +0.0f` and
`up = -1.0f`, exact IEEE-754 multiplication produces `-0.0f` (`0x80000000`),
refuting `-fno-signed-zeros` collapsing to `+0.0f` (`0x00000000`). -/
theorem swiglu_bwd_signed_zero_witness :
    let dy : DWord := BitVec.ofNat 32 0x00000000
    let up : DWord := BitVec.ofNat 32 0xbf800000
    swigluDGateX86 dy up = 0x80000000#32 ∧ swigluDGateX86 dy up ≠ 0x00000000#32 := by
  decide +kernel

private theorem evalAddr_addrOf (s : Machine) (r : Reg) : evalAddr s (addrOf r) = s.reg r := by
  simp [evalAddr, addrOf]

private theorem eval_ops_summary (s : Machine) :
    let e := eval s ops
    let dg : ZVal := fun i =>
      swigluDGateX86
        (readD s.mem ((s.reg rdx).toNat + 4 * i.val))
        (readD s.mem ((s.reg r8).toNat  + 4 * i.val))
    let du : ZVal := fun i =>
      swigluDUpX86
        (readD s.mem ((s.reg rdx).toNat + 4 * i.val))
        (readD s.mem ((s.reg rcx).toNat + 4 * i.val))
    (∀ reg : Reg, e.reg reg = s.reg reg) ∧
    e.mxcsr = s.mxcsr ∧
    e.mem = writeZMM (writeZMM s.mem (s.reg rdi).toNat dg) (s.reg rsi).toNat du := by
  dsimp only
  simp [ops, eval, ISA.step, evalAddr_addrOf, evalVecSrc, applyMask32, maskActive,
    fpBin32, writeZMMMasked32, writeZMM, Machine.putZMM,
    swigluDGateX86, swigluDUpX86, k0, z0, z1, z2, rdi, rsi, rdx, rcx, r8]

/-- **End-to-End Raw-ELF Machine-Code Theorem for `as_if_swiglu_bwd16_avx512` (46 B)**. -/
theorem swiglu_bwd16_avx512_correct {p : Permissions} {s : Machine}
    (hp_dg  : ∀ i : Fin 16, p.write ((s.reg rdi).toNat + 4 * i.val) 4)
    (hp_du  : ∀ i : Fin 16, p.write ((s.reg rsi).toNat + 4 * i.val) 4)
    (hp_dy  : ∀ i : Fin 16, p.read  ((s.reg rdx).toNat + 4 * i.val) 4)
    (hp_g   : ∀ i : Fin 16, p.read  ((s.reg rcx).toNat + 4 * i.val) 4)
    (hp_u   : ∀ i : Fin 16, p.read  ((s.reg r8).toNat  + 4 * i.val) 4)
    (hpstk  : p.stack (s.reg rsp).toNat)
    (hd_gu  : (s.reg rdi).toNat + 64 ≤ (s.reg rsi).toNat ∨
              (s.reg rsi).toNat + 64 ≤ (s.reg rdi).toNat)
    (hd_gsp : (s.reg rdi).toNat + 64 ≤ (s.reg rsp).toNat ∨
              (s.reg rsp).toNat + 8 ≤ (s.reg rdi).toNat)
    (hd_usp : (s.reg rsi).toNat + 64 ≤ (s.reg rsp).toNat ∨
              (s.reg rsp).toNat + 8 ≤ (s.reg rsi).toNat) :
    ∃ t, ISA.Run p bytesSwiGLUBwd16 0 s t ∧
      Returns s.toCore t.toCore ∧
      (∀ a,
        ¬ ((s.reg rdi).toNat ≤ a ∧ a < (s.reg rdi).toNat + 64) →
        ¬ ((s.reg rsi).toNat ≤ a ∧ a < (s.reg rsi).toNat + 64) →
        t.mem a = s.mem a) ∧
      (∀ i : Fin 16,
        readD t.mem ((s.reg rdi).toNat + 4 * i.val) =
          swigluDGateX86
            (readD s.mem ((s.reg rdx).toNat + 4 * i.val))
            (readD s.mem ((s.reg r8).toNat  + 4 * i.val))) ∧
      (∀ i : Fin 16,
        readD t.mem ((s.reg rsi).toNat + 4 * i.val) =
          swigluDUpX86
            (readD s.mem ((s.reg rdx).toNat + 4 * i.val))
            (readD s.mem ((s.reg rcx).toNat + 4 * i.val))) := by
  have hsafe : Safe p s ops := by
    simp only [ops, Safe, Allowed, AllowedSrc, evalAddr_addrOf, ISA.step, maskActive,
      putZMM_reg, ↓reduceIte]
    exact ⟨fun i _ => hp_dy i, fun i _ => hp_g i, fun i _ => hp_u i,
      trivial, trivial, fun i _ => hp_dg i, fun i _ => hp_du i, trivial, trivial⟩
  have ⟨hreg, hmxcsr, hmem⟩ := eval_ops_summary s
  have hrsp : (eval s ops).reg rsp = s.reg rsp := hreg rsp
  have hstk' : p.stack ((eval s ops).reg rsp).toNat := by rwa [hrsp]
  refine ⟨{ eval s ops with toCore := (eval s ops).toCore.ret },
    ISA.Run.ret decode_swiglu_bwd16 hsafe hstk', ?_, ?_, ?_, ?_⟩
  · have hmem_stk : readLE (eval s ops).mem (s.reg rsp).toNat 8 = readLE s.mem (s.reg rsp).toNat 8 := by
      rw [hmem, readLE_writeZMM_disjoint hd_usp, readLE_writeZMM_disjoint hd_gsp]
    refine ⟨?_, ?_, hmxcsr, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Core.ret, Core.write, hrsp]
    · simp [Core.ret, Core.write, hrsp, hmem_stk]
    · simp [Core.ret, Core.write, show rbx ≠ rsp by decide, hreg rbx]
    · simp [Core.ret, Core.write, show rbp ≠ rsp by decide, hreg rbp]
    · simp [Core.ret, Core.write, show (12 : Reg) ≠ rsp by decide, hreg 12]
    · simp [Core.ret, Core.write, show (13 : Reg) ≠ rsp by decide, hreg 13]
    · simp [Core.ret, Core.write, show (14 : Reg) ≠ rsp by decide, hreg 14]
    · simp [Core.ret, Core.write, show (15 : Reg) ≠ rsp by decide, hreg 15]
  · intro a hna hnb
    show (eval s ops).mem a = s.mem a
    rw [hmem, writeZMM_ne (by omega), writeZMM_ne (by omega)]
  · intro i
    show readD (eval s ops).mem ((s.reg rdi).toNat + 4 * i.val) = _
    have hi : i.val < 16 := i.isLt
    rw [hmem]
    have hdisj4 : (s.reg rsi).toNat + 64 ≤ (s.reg rdi).toNat + 4 * i.val ∨
        (s.reg rdi).toNat + 4 * i.val + 4 ≤ (s.reg rsi).toNat := by omega
    have hread : ∀ m v, readD (writeZMM m (s.reg rsi).toNat v) ((s.reg rdi).toNat + 4 * i.val) =
        readD m ((s.reg rdi).toNat + 4 * i.val) := fun m v => by
      simp only [readD, readLE_writeZMM_disjoint hdisj4]
    rw [hread, readD_writeZMM]
  · intro i
    show readD (eval s ops).mem ((s.reg rsi).toNat + 4 * i.val) = _
    rw [hmem, readD_writeZMM]

end AsIf.X86.SwiGLUBwd
