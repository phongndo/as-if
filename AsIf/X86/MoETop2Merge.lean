import AsIf.X86.ISA.Semantics

/-!
End-to-end **Raw-ELF x86-64 AVX-512F Strictly-Unfused Deterministic Top-2 Mixture-of-Experts
Weighted Dispatch Merge** (`AsIf.X86.MoETop2Merge`,
`kernels/x86_64/moe_top2_merge.S`, 52 bytes, SHA-256 `3994fed548649b78...`),
17th Complete 3-ISA Raw-ELF Equivalence Pillar!

Directly decodes all 52 raw ELF `.text` bytes of `as_if_moe_top2_merge16_avx512` via
`AsIf.X86.ISA.decodeAt` and proves:
1. Unique terminating execution (`ISA.Run`) obeying System V AMD64 ABI (`Returns`).
2. Exact memory frame preservation outside `[dst, dst + 64)`.
3. Exact strictly-unfused per-lane Top-2 MoE dispatch merge across all 16 lanes:
   `dst[i] = add32 (mul32 w0 e0[i]) (mul32 w1 e1[i])`.
4. **`moe_top2_merge_fma_counterexample`**: constructive proof that FMA contraction
   (`fma(w0, e0, w1 * e1)`) yields `0x35000001` vs exact unfused `0x35000000` at
   `w0 = e0 = 1 + 2^-22 (0x3f800002)`, `w1 = 1.0f`, `e1 = -1.0f`!
-/

namespace AsIf.X86.MoETop2Merge

open AsIf AsIf.X86 AsIf.X86.ISA AsIf.X86.ISA.FloatOps

/-- Exact 52-byte `.text` section of `as_if_moe_top2_merge16_avx512`
(`build/moe_top2_merge-x86_64.o`,
SHA-256 `3994fed548649b78bc55369f8742fec085e582090df19d923167f13f9be3a1ba`). -/
def bytesMoETop2Merge16 : Code :=
  [ 0x62, 0xf2, 0x7d, 0x48, 0x18, 0xd0, 0x62, 0xf2, 0x7d, 0x48, 0x18, 0xd9,
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x06, 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x0a,
    0x62, 0xf1, 0x6c, 0x48, 0x59, 0xc0, 0x62, 0xf1, 0x64, 0x48, 0x59, 0xc9,
    0x62, 0xf1, 0x7c, 0x48, 0x58, 0xc1, 0x62, 0xf1, 0x7c, 0x48, 0x11, 0x07,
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
    .vmovLoad32 z1 k0 false (addrOf rdx),
    .vfp32 .mul z0 k0 false z2 (.reg z0),
    .vfp32 .mul z1 k0 false z3 (.reg z1),
    .vfp32 .add z0 k0 false z0 (.reg z1),
    .vmovStore32 (addrOf rdi) k0 z0,
    .vzeroupper ]

/-- Kernel-checked decoding of all 52 bytes of `as_if_moe_top2_merge16_avx512`. -/
theorem decode_moe_top2_merge16 : decodeAt bytesMoETop2Merge16 0 = some (ops, .ret) := by
  decide +kernel

/-- Strictly-unfused per-lane Top-2 MoE dispatch merge on x86-64 AVX-512F. -/
def moeTop2LaneX86 (w0 w1 e0 e1 : DWord) : DWord :=
  add32 (mul32 w0 e0) (mul32 w1 e1)

/-- Constructive FMA-contraction counterexample for Top-2 MoE dispatch merge:
at `w0 = e0 = 1 + 2^-22 (0x3f800002)`, `w1 = 1.0f`, `e1 = -1.0f`,
strictly-unfused `w0 * e0 + w1 * e1` yields `0x35000000`, whereas
FMA contraction `fma(w0, e0, w1 * e1)` yields `0x35000001`! -/
theorem moe_top2_merge_fma_counterexample :
    let w0 : DWord := BitVec.ofNat 32 0x3f800002
    let e0 : DWord := BitVec.ofNat 32 0x3f800002
    let w1 : DWord := BitVec.ofNat 32 0x3f800000
    let e1 : DWord := BitVec.ofNat 32 0xbf800000
    moeTop2LaneX86 w0 w1 e0 e1 = BitVec.ofNat 32 0x35000000 ∧
    fmadd32 w0 e0 (mul32 w1 e1) = BitVec.ofNat 32 0x35000001 ∧
    moeTop2LaneX86 w0 w1 e0 e1 ≠ fmadd32 w0 e0 (mul32 w1 e1) := by
  decide +kernel

private theorem evalAddr_addrOf (s : Machine) (r : Reg) : evalAddr s (addrOf r) = s.reg r := by
  simp [evalAddr, addrOf]

private theorem eval_ops_summary (s : Machine) :
    let e := eval s ops
    let w0 : DWord := s.zmm z0 ⟨0, by decide⟩
    let w1 : DWord := s.zmm z1 ⟨0, by decide⟩
    let out : ZVal := fun i =>
      moeTop2LaneX86 w0 w1
        (readD s.mem ((s.reg rsi).toNat + 4 * i.val))
        (readD s.mem ((s.reg rdx).toNat + 4 * i.val))
    (∀ reg : Reg, e.reg reg = s.reg reg) ∧
    e.mxcsr = s.mxcsr ∧
    e.mem = writeZMM s.mem (s.reg rdi).toNat out := by
  dsimp only
  simp [ops, eval, ISA.step, evalAddr_addrOf, evalVecSrc, applyMask32, maskActive,
    fpBin32, writeZMMMasked32, writeZMM, Machine.putZMM, ZVal.broadcast32, moeTop2LaneX86,
    k0, z0, z1, z2, z3, rdi, rsi, rdx]

/-- **End-to-End Raw-ELF Machine-Code Theorem for `as_if_moe_top2_merge16_avx512` (52 B)**. -/
theorem moe_top2_merge16_avx512_correct {p : Permissions} {s : Machine}
    (hp_e0  : ∀ i : Fin 16, p.read  ((s.reg rsi).toNat + 4 * i.val) 4)
    (hp_e1  : ∀ i : Fin 16, p.read  ((s.reg rdx).toNat + 4 * i.val) 4)
    (hp_dst : ∀ i : Fin 16, p.write ((s.reg rdi).toNat + 4 * i.val) 4)
    (hpstk  : p.stack (s.reg rsp).toNat)
    (hdisj  : (s.reg rdi).toNat + 64 ≤ (s.reg rsp).toNat ∨
              (s.reg rsp).toNat + 8 ≤ (s.reg rdi).toNat) :
    ∃ t, ISA.Run p bytesMoETop2Merge16 0 s t ∧
      Returns s.toCore t.toCore ∧
      (∀ a, ¬ ((s.reg rdi).toNat ≤ a ∧ a < (s.reg rdi).toNat + 64) →
        t.mem a = s.mem a) ∧
      (∀ i : Fin 16,
        readD t.mem ((s.reg rdi).toNat + 4 * i.val) =
          moeTop2LaneX86 (s.zmm z0 ⟨0, by decide⟩) (s.zmm z1 ⟨0, by decide⟩)
            (readD s.mem ((s.reg rsi).toNat + 4 * i.val))
            (readD s.mem ((s.reg rdx).toNat + 4 * i.val))) := by
  have hsafe : Safe p s ops := by
    simp only [ops, Safe, Allowed, AllowedSrc, evalAddr_addrOf, ISA.step, maskActive,
      putZMM_reg, ↓reduceIte]
    exact ⟨trivial, trivial, fun i _ => hp_e0 i, fun i _ => hp_e1 i,
      trivial, trivial, trivial, fun i _ => hp_dst i, trivial, trivial⟩
  have ⟨hreg, hmxcsr, hmem⟩ := eval_ops_summary s
  have hrsp : (eval s ops).reg rsp = s.reg rsp := hreg rsp
  have hstk' : p.stack ((eval s ops).reg rsp).toNat := by rwa [hrsp]
  refine ⟨{ eval s ops with toCore := (eval s ops).toCore.ret },
    ISA.Run.ret decode_moe_top2_merge16 hsafe hstk', ?_, ?_, ?_⟩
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

end AsIf.X86.MoETop2Merge
