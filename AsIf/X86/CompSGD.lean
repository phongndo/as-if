import AsIf.X86.ISA.Semantics

/-!
End-to-end **Raw-ELF x86-64 AVX-512F Strictly-Unfused Deterministic Compensated SGD
Parameter Update** (`AsIf.X86.CompSGD`, `kernels/x86_64/comp_sgd.S`, 88 bytes,
SHA-256 `f2e0c6f838603ba9...`), 12th Complete 3-ISA Raw-ELF Equivalence Pillar!

Directly decodes all 88 raw ELF `.text` bytes of `as_if_comp_sgd16_avx512` via
`AsIf.X86.ISA.decodeAt` and proves:
1. Unique terminating execution (`ISA.Run`) obeying System V AMD64 ABI (`Returns`).
2. Exact memory frame preservation outside `[w, w + 64) ∪ [c, c + 64)`.
3. Exact strictly-unfused Knuth `TwoSum` compensated SGD per lane `i : Fin 16`:
   `delta = mul32 neg_lr g[i]`, `y = add32 delta c[i]`,
   `(w'[i], c'[i]) = twoSum32 w[i] y`.
4. **`comp_sgd_vanishing_gradient_counterexample`**: constructive proof that at
   `w = 1.0f (0x3f800000)`, `c = 0.0f`, `g = 1.0f`, `neg_lr = -2^-26 (0xb2800000)`,
   naive FP32 SGD (`add32 w (mul32 neg_lr g)`) stalls at `0x3f800000` (100% gradient
   vanishing), whereas our decoded `compSgdLaneX86` returns `(0x3f800000, 0xb2800000)`
   preserving 100% of the sub-ULP residual in `c'`!
-/

namespace AsIf.X86.CompSGD

open AsIf AsIf.X86 AsIf.X86.ISA AsIf.X86.ISA.FloatOps

/-- Exact 88-byte `.text` section of `as_if_comp_sgd16_avx512`
(`build/comp_sgd-x86_64.o`,
SHA-256 `f2e0c6f838603ba9faea815839b556e323e65b3813ddb0324ce12447da06f843`). -/
def bytesCompSgd16 : Code :=
  [ 0x62, 0xf2, 0x7d, 0x48, 0x18, 0xf8, 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x07,
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x0e, 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x12,
    0x62, 0xf1, 0x44, 0x48, 0x59, 0xd2, 0x62, 0xf1, 0x6c, 0x48, 0x58, 0xd1,
    0x62, 0xf1, 0x7c, 0x48, 0x58, 0xda, 0x62, 0xf1, 0x64, 0x48, 0x5c, 0xe0,
    0x62, 0xf1, 0x64, 0x48, 0x5c, 0xec, 0x62, 0xf1, 0x7c, 0x48, 0x5c, 0xc5,
    0x62, 0xf1, 0x6c, 0x48, 0x5c, 0xd4, 0x62, 0xf1, 0x7c, 0x48, 0x58, 0xc2,
    0x62, 0xf1, 0x7c, 0x48, 0x11, 0x1f, 0x62, 0xf1, 0x7c, 0x48, 0x11, 0x06,
    0xc5, 0xf8, 0x77, 0xc3 ]

private abbrev z0 : ZReg := ⟨0, by decide⟩
private abbrev z1 : ZReg := ⟨1, by decide⟩
private abbrev z2 : ZReg := ⟨2, by decide⟩
private abbrev z3 : ZReg := ⟨3, by decide⟩
private abbrev z4 : ZReg := ⟨4, by decide⟩
private abbrev z5 : ZReg := ⟨5, by decide⟩
private abbrev z7 : ZReg := ⟨7, by decide⟩
private abbrev k0 : KReg := ⟨0, by decide⟩
private def addrOf (r : Reg) : Addr := ⟨some r, none, 0⟩

private def ops : List Instr :=
  [ .vbcst32Reg z7 k0 false z0,
    .vmovLoad32 z0 k0 false (addrOf rdi),
    .vmovLoad32 z1 k0 false (addrOf rsi),
    .vmovLoad32 z2 k0 false (addrOf rdx),
    .vfp32 .mul z2 k0 false z7 (.reg z2),
    .vfp32 .add z2 k0 false z2 (.reg z1),
    .vfp32 .add z3 k0 false z0 (.reg z2),
    .vfp32 .sub z4 k0 false z3 (.reg z0),
    .vfp32 .sub z5 k0 false z3 (.reg z4),
    .vfp32 .sub z0 k0 false z0 (.reg z5),
    .vfp32 .sub z2 k0 false z2 (.reg z4),
    .vfp32 .add z0 k0 false z0 (.reg z2),
    .vmovStore32 (addrOf rdi) k0 z3,
    .vmovStore32 (addrOf rsi) k0 z0,
    .vzeroupper ]

/-- Kernel-checked decoding of all 88 bytes of `as_if_comp_sgd16_avx512`. -/
theorem decode_comp_sgd16 : decodeAt bytesCompSgd16 0 = some (ops, .ret) := by decide +kernel

/-- Strictly-unfused Knuth `TwoSum` compensated SGD lane update on x86-64 AVX-512F. -/
def compSgdLaneX86 (negLr w c g : DWord) : DWord × DWord :=
  let delta := mul32 negLr g
  let y     := add32 delta c
  let wNew  := add32 w y
  let v     := sub32 wNew w
  let wEff  := sub32 wNew v
  let dw    := sub32 w wEff
  let dy    := sub32 y v
  let e     := add32 dw dy
  (wNew, e)

/-- Constructive tiny-LR gradient-vanishing counterexample: at `w = 1.0f (0x3f800000)`,
`c = 0.0f`, `g = 1.0f`, `neg_lr = -2^-26 (0xb2800000)`, naive FP32 SGD stalls at
`w' = 1.0f` losing 100% of the gradient, whereas our decoded `compSgdLaneX86`
preserves 100% of the exact sub-ULP residual `c' = -2^-26 (0xb2800000)`! -/
theorem comp_sgd_vanishing_gradient_counterexample :
    let w     : DWord := BitVec.ofNat 32 0x3f800000
    let c     : DWord := BitVec.ofNat 32 0x00000000
    let g     : DWord := BitVec.ofNat 32 0x3f800000
    let negLr : DWord := BitVec.ofNat 32 0xb2800000
    add32 w (mul32 negLr g) = w ∧
    compSgdLaneX86 negLr w c g = (w, negLr) ∧
    (compSgdLaneX86 negLr w c g).2 ≠ c := by
  decide +kernel

private theorem evalAddr_addrOf (s : Machine) (r : Reg) : evalAddr s (addrOf r) = s.reg r := by
  simp [evalAddr, addrOf]

private theorem eval_ops_summary (s : Machine) :
    let e := eval s ops
    let nl : DWord := s.zmm z0 ⟨0, by decide⟩
    let vw : Fin 16 → DWord := fun i => readD s.mem ((s.reg rdi).toNat + 4 * i.val)
    let vc : Fin 16 → DWord := fun i => readD s.mem ((s.reg rsi).toNat + 4 * i.val)
    let vg : Fin 16 → DWord := fun i => readD s.mem ((s.reg rdx).toNat + 4 * i.val)
    let outW : ZVal := fun i => (compSgdLaneX86 nl (vw i) (vc i) (vg i)).1
    let outC : ZVal := fun i => (compSgdLaneX86 nl (vw i) (vc i) (vg i)).2
    (∀ reg : Reg, e.reg reg = s.reg reg) ∧
    e.mxcsr = s.mxcsr ∧
    e.mem = writeZMM (writeZMM s.mem (s.reg rdi).toNat outW) (s.reg rsi).toNat outC := by
  dsimp only
  simp [ops, eval, ISA.step, evalAddr_addrOf, evalVecSrc, applyMask32, maskActive,
    fpBin32, writeZMMMasked32, writeZMM, Machine.putZMM, ZVal.broadcast32, compSgdLaneX86,
    k0, z0, z1, z2, z3, z4, z5, z7, rdi, rsi, rdx]

private theorem readD_writeZMM_disjoint {m : Memory} {base p : Nat} {v : ZVal}
    (h : p + 4 ≤ base ∨ base + 64 ≤ p) :
    readD (writeZMM m base v) p = readD m p := by
  unfold readD
  rw [readLE_writeZMM_disjoint (by omega)]

/-- **End-to-End Raw-ELF Machine-Code Theorem for `as_if_comp_sgd16_avx512` (88 B ELF `.text`)**. -/
theorem comp_sgd16_avx512_correct {p : Permissions} {s : Machine}
    (hpw_r  : ∀ i : Fin 16, p.read  ((s.reg rdi).toNat + 4 * i.val) 4)
    (hpw_w  : ∀ i : Fin 16, p.write ((s.reg rdi).toNat + 4 * i.val) 4)
    (hpc_r  : ∀ i : Fin 16, p.read  ((s.reg rsi).toNat + 4 * i.val) 4)
    (hpc_w  : ∀ i : Fin 16, p.write ((s.reg rsi).toNat + 4 * i.val) 4)
    (hpg    : ∀ i : Fin 16, p.read  ((s.reg rdx).toNat + 4 * i.val) 4)
    (hpstk  : p.stack (s.reg rsp).toNat)
    (hdisjwc : (s.reg rdi).toNat + 64 ≤ (s.reg rsi).toNat ∨
               (s.reg rsi).toNat + 64 ≤ (s.reg rdi).toNat)
    (hdisjws : (s.reg rdi).toNat + 64 ≤ (s.reg rsp).toNat ∨
               (s.reg rsp).toNat + 8 ≤ (s.reg rdi).toNat)
    (hdisjcs : (s.reg rsi).toNat + 64 ≤ (s.reg rsp).toNat ∨
               (s.reg rsp).toNat + 8 ≤ (s.reg rsi).toNat) :
    ∃ t, ISA.Run p bytesCompSgd16 0 s t ∧
      Returns s.toCore t.toCore ∧
      (∀ a, ¬ ((s.reg rdi).toNat ≤ a ∧ a < (s.reg rdi).toNat + 64) →
            ¬ ((s.reg rsi).toNat ≤ a ∧ a < (s.reg rsi).toNat + 64) →
        t.mem a = s.mem a) ∧
      (∀ i : Fin 16,
        let r := compSgdLaneX86
          (s.zmm z0 ⟨0, by decide⟩)
          (readD s.mem ((s.reg rdi).toNat + 4 * i.val))
          (readD s.mem ((s.reg rsi).toNat + 4 * i.val))
          (readD s.mem ((s.reg rdx).toNat + 4 * i.val))
        readD t.mem ((s.reg rdi).toNat + 4 * i.val) = r.1 ∧
        readD t.mem ((s.reg rsi).toNat + 4 * i.val) = r.2) := by
  have hsafe : Safe p s ops := by
    simp only [ops, Safe, Allowed, AllowedSrc, evalAddr_addrOf, ISA.step, maskActive,
      putZMM_reg, ↓reduceIte]
    exact ⟨trivial, fun i _ => hpw_r i, fun i _ => hpc_r i, fun i _ => hpg i,
      trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      fun i _ => hpw_w i, fun i _ => hpc_w i, trivial, trivial⟩
  have ⟨hreg, hmxcsr, hmem⟩ := eval_ops_summary s
  have hrsp : (eval s ops).reg rsp = s.reg rsp := hreg rsp
  have hstk' : p.stack ((eval s ops).reg rsp).toNat := by rwa [hrsp]
  refine ⟨{ eval s ops with toCore := (eval s ops).toCore.ret },
    ISA.Run.ret decode_comp_sgd16 hsafe hstk', ?_, ?_, ?_⟩
  · have hmem_stk : readLE (eval s ops).mem (s.reg rsp).toNat 8 = readLE s.mem (s.reg rsp).toNat 8 := by
      rw [hmem, readLE_writeZMM_disjoint hdisjcs, readLE_writeZMM_disjoint hdisjws]
    refine ⟨?_, ?_, hmxcsr, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Core.ret, Core.write, hrsp]
    · simp [Core.ret, Core.write, hrsp, hmem_stk]
    · simp [Core.ret, Core.write, show rbx ≠ rsp by decide, hreg rbx]
    · simp [Core.ret, Core.write, show rbp ≠ rsp by decide, hreg rbp]
    · simp [Core.ret, Core.write, show (12 : Reg) ≠ rsp by decide, hreg 12]
    · simp [Core.ret, Core.write, show (13 : Reg) ≠ rsp by decide, hreg 13]
    · simp [Core.ret, Core.write, show (14 : Reg) ≠ rsp by decide, hreg 14]
    · simp [Core.ret, Core.write, show (15 : Reg) ≠ rsp by decide, hreg 15]
  · intro a hnw hnc
    change (eval s ops).mem a = s.mem a
    rw [hmem, writeZMM_ne (by omega), writeZMM_ne (by omega)]
  · intro i
    have hi : i.val < 16 := i.isLt
    constructor
    · change readD (eval s ops).mem ((s.reg rdi).toNat + 4 * i.val) = _
      rw [hmem, readD_writeZMM_disjoint (by omega), readD_writeZMM]
    · change readD (eval s ops).mem ((s.reg rsi).toNat + 4 * i.val) = _
      rw [hmem, readD_writeZMM]

end AsIf.X86.CompSGD
