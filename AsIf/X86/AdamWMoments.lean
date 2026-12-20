import AsIf.X86.ISA.Semantics

/-!
End-to-end **Raw-ELF x86-64 AVX-512F Strictly-Unfused Deterministic AdamW First & Second
Moment EMA Update** (`AsIf.X86.AdamWMoments`, `kernels/x86_64/adamw_moments.S`, 100 bytes,
SHA-256 `2e7eecca1b60a845...`), 13th Complete 3-ISA Raw-ELF Equivalence Pillar!

Directly decodes all 100 raw ELF `.text` bytes of `as_if_adamw_moments16_avx512` via
`AsIf.X86.ISA.decodeAt` and proves:
1. Unique terminating execution (`ISA.Run`) obeying System V AMD64 ABI (`Returns`).
2. Exact memory frame preservation outside `[m, m + 64) ∪ [v, v + 64)`.
3. Exact strictly-unfused per-lane AdamW moment update across all 16 lanes `i : Fin 16`:
   `m'[i] = add32 (mul32 b1 m[i]) (mul32 om1 g[i])`
   `v'[i] = add32 (mul32 b2 v[i]) (mul32 om2 (mul32 g[i] g[i]))`
4. **`adamw_fma_contraction_counterexample`**: constructive proof that FMA contraction
   (`fma(b1, m, om1 * g)`) yields `0x35000001` vs exact unfused `0x35000000` at
   `b1 = m = 1 + 2^-22`, `om1 = -1.0`, `g = 1.0`.
-/

namespace AsIf.X86.AdamWMoments

open AsIf AsIf.X86 AsIf.X86.ISA AsIf.X86.ISA.FloatOps

/-- Exact 100-byte `.text` section of `as_if_adamw_moments16_avx512`
(`build/adamw_moments-x86_64.o`,
SHA-256 `2e7eecca1b60a8455174b0d380dd5b256f29a097631ae05db21e348fdff6c81c`). -/
def bytesAdamW16 : Code :=
  [ 0x62, 0xf2, 0x7d, 0x48, 0x18, 0xe0, 0x62, 0xf2, 0x7d, 0x48, 0x18, 0xe9,
    0x62, 0xf2, 0x7d, 0x48, 0x18, 0xf2, 0x62, 0xf2, 0x7d, 0x48, 0x18, 0xfb,
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x07, 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x0e,
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x12, 0x62, 0xf1, 0x5c, 0x48, 0x59, 0xc0,
    0x62, 0xf1, 0x54, 0x48, 0x59, 0xda, 0x62, 0xf1, 0x7c, 0x48, 0x58, 0xc3,
    0x62, 0xf1, 0x6c, 0x48, 0x59, 0xd2, 0x62, 0xf1, 0x4c, 0x48, 0x59, 0xc9,
    0x62, 0xf1, 0x44, 0x48, 0x59, 0xd2, 0x62, 0xf1, 0x74, 0x48, 0x58, 0xca,
    0x62, 0xf1, 0x7c, 0x48, 0x11, 0x07, 0x62, 0xf1, 0x7c, 0x48, 0x11, 0x0e,
    0xc5, 0xf8, 0x77, 0xc3 ]

private abbrev z0 : ZReg := ⟨0, by decide⟩
private abbrev z1 : ZReg := ⟨1, by decide⟩
private abbrev z2 : ZReg := ⟨2, by decide⟩
private abbrev z3 : ZReg := ⟨3, by decide⟩
private abbrev z4 : ZReg := ⟨4, by decide⟩
private abbrev z5 : ZReg := ⟨5, by decide⟩
private abbrev z6 : ZReg := ⟨6, by decide⟩
private abbrev z7 : ZReg := ⟨7, by decide⟩
private abbrev k0 : KReg := ⟨0, by decide⟩
private def addrOf (r : Reg) : Addr := ⟨some r, none, 0⟩

private def ops : List Instr :=
  [ .vbcst32Reg z4 k0 false z0,
    .vbcst32Reg z5 k0 false z1,
    .vbcst32Reg z6 k0 false z2,
    .vbcst32Reg z7 k0 false z3,
    .vmovLoad32 z0 k0 false (addrOf rdi),
    .vmovLoad32 z1 k0 false (addrOf rsi),
    .vmovLoad32 z2 k0 false (addrOf rdx),
    .vfp32 .mul z0 k0 false z4 (.reg z0),
    .vfp32 .mul z3 k0 false z5 (.reg z2),
    .vfp32 .add z0 k0 false z0 (.reg z3),
    .vfp32 .mul z2 k0 false z2 (.reg z2),
    .vfp32 .mul z1 k0 false z6 (.reg z1),
    .vfp32 .mul z2 k0 false z7 (.reg z2),
    .vfp32 .add z1 k0 false z1 (.reg z2),
    .vmovStore32 (addrOf rdi) k0 z0,
    .vmovStore32 (addrOf rsi) k0 z1,
    .vzeroupper ]

/-- Kernel-checked decoding of all 100 bytes of `as_if_adamw_moments16_avx512`. -/
theorem decode_adamw16 : decodeAt bytesAdamW16 0 = some (ops, .ret) := by decide +kernel

/-- Strictly-unfused per-lane AdamW 1st & 2nd moment update on x86-64 AVX-512F. -/
def adamwLaneX86 (b1 om1 b2 om2 m v g : DWord) : DWord × DWord :=
  let mNew := add32 (mul32 b1 m) (mul32 om1 g)
  let g2   := mul32 g g
  let vNew := add32 (mul32 b2 v) (mul32 om2 g2)
  (mNew, vNew)

/-- Constructive FMA-contraction counterexample for AdamW moment EMA: at
`b1 = m = 1 + 2^-22 (0x3f800002)`, `om1 = -1.0 (0xbf800000)`, `g = 1.0 (0x3f800000)`,
unfused `b1*m + om1*g` yields `0x35000000`, whereas FMA `fma(b1, m, om1*g)` yields `0x35000001`! -/
theorem adamw_fma_contraction_counterexample :
    let b1  : DWord := BitVec.ofNat 32 0x3f800002
    let m   : DWord := BitVec.ofNat 32 0x3f800002
    let om1 : DWord := BitVec.ofNat 32 0xbf800000
    let g   : DWord := BitVec.ofNat 32 0x3f800000
    (adamwLaneX86 b1 om1 b1 om1 m m g).1 = BitVec.ofNat 32 0x35000000 ∧
    fmadd32 b1 m (mul32 om1 g) = BitVec.ofNat 32 0x35000001 ∧
    (adamwLaneX86 b1 om1 b1 om1 m m g).1 ≠ fmadd32 b1 m (mul32 om1 g) := by
  decide +kernel

private theorem evalAddr_addrOf (s : Machine) (r : Reg) : evalAddr s (addrOf r) = s.reg r := by
  simp [evalAddr, addrOf]

private theorem eval_ops_summary (s : Machine) :
    let e := eval s ops
    let b1  : DWord := s.zmm z0 ⟨0, by decide⟩
    let om1 : DWord := s.zmm z1 ⟨0, by decide⟩
    let b2  : DWord := s.zmm z2 ⟨0, by decide⟩
    let om2 : DWord := s.zmm z3 ⟨0, by decide⟩
    let vm : Fin 16 → DWord := fun i => readD s.mem ((s.reg rdi).toNat + 4 * i.val)
    let vv : Fin 16 → DWord := fun i => readD s.mem ((s.reg rsi).toNat + 4 * i.val)
    let vg : Fin 16 → DWord := fun i => readD s.mem ((s.reg rdx).toNat + 4 * i.val)
    let outM : ZVal := fun i => (adamwLaneX86 b1 om1 b2 om2 (vm i) (vv i) (vg i)).1
    let outV : ZVal := fun i => (adamwLaneX86 b1 om1 b2 om2 (vm i) (vv i) (vg i)).2
    (∀ reg : Reg, e.reg reg = s.reg reg) ∧
    e.mxcsr = s.mxcsr ∧
    e.mem = writeZMM (writeZMM s.mem (s.reg rdi).toNat outM) (s.reg rsi).toNat outV := by
  dsimp only
  simp [ops, eval, ISA.step, evalAddr_addrOf, evalVecSrc, applyMask32, maskActive,
    fpBin32, writeZMMMasked32, writeZMM, Machine.putZMM, ZVal.broadcast32, adamwLaneX86,
    k0, z0, z1, z2, z3, z4, z5, z6, z7, rdi, rsi, rdx]

private theorem readD_writeZMM_disjoint {m : Memory} {base p : Nat} {v : ZVal}
    (h : p + 4 ≤ base ∨ base + 64 ≤ p) :
    readD (writeZMM m base v) p = readD m p := by
  unfold readD
  rw [readLE_writeZMM_disjoint (by omega)]

/-- **End-to-End Raw-ELF Machine-Code Theorem for `as_if_adamw_moments16_avx512` (100 B ELF `.text`)**. -/
theorem adamw_moments16_avx512_correct {p : Permissions} {s : Machine}
    (hpm_r  : ∀ i : Fin 16, p.read  ((s.reg rdi).toNat + 4 * i.val) 4)
    (hpm_w  : ∀ i : Fin 16, p.write ((s.reg rdi).toNat + 4 * i.val) 4)
    (hpv_r  : ∀ i : Fin 16, p.read  ((s.reg rsi).toNat + 4 * i.val) 4)
    (hpv_w  : ∀ i : Fin 16, p.write ((s.reg rsi).toNat + 4 * i.val) 4)
    (hpg    : ∀ i : Fin 16, p.read  ((s.reg rdx).toNat + 4 * i.val) 4)
    (hpstk  : p.stack (s.reg rsp).toNat)
    (hdisjmv : (s.reg rdi).toNat + 64 ≤ (s.reg rsi).toNat ∨
               (s.reg rsi).toNat + 64 ≤ (s.reg rdi).toNat)
    (hdisjms : (s.reg rdi).toNat + 64 ≤ (s.reg rsp).toNat ∨
               (s.reg rsp).toNat + 8 ≤ (s.reg rdi).toNat)
    (hdisjvs : (s.reg rsi).toNat + 64 ≤ (s.reg rsp).toNat ∨
               (s.reg rsp).toNat + 8 ≤ (s.reg rsi).toNat) :
    ∃ t, ISA.Run p bytesAdamW16 0 s t ∧
      Returns s.toCore t.toCore ∧
      (∀ a, ¬ ((s.reg rdi).toNat ≤ a ∧ a < (s.reg rdi).toNat + 64) →
            ¬ ((s.reg rsi).toNat ≤ a ∧ a < (s.reg rsi).toNat + 64) →
        t.mem a = s.mem a) ∧
      (∀ i : Fin 16,
        let r := adamwLaneX86
          (s.zmm z0 ⟨0, by decide⟩) (s.zmm z1 ⟨0, by decide⟩)
          (s.zmm z2 ⟨0, by decide⟩) (s.zmm z3 ⟨0, by decide⟩)
          (readD s.mem ((s.reg rdi).toNat + 4 * i.val))
          (readD s.mem ((s.reg rsi).toNat + 4 * i.val))
          (readD s.mem ((s.reg rdx).toNat + 4 * i.val))
        readD t.mem ((s.reg rdi).toNat + 4 * i.val) = r.1 ∧
        readD t.mem ((s.reg rsi).toNat + 4 * i.val) = r.2) := by
  have hsafe : Safe p s ops := by
    simp only [ops, Safe, Allowed, AllowedSrc, evalAddr_addrOf, ISA.step, maskActive,
      putZMM_reg, ↓reduceIte]
    exact ⟨trivial, trivial, trivial, trivial,
      fun i _ => hpm_r i, fun i _ => hpv_r i, fun i _ => hpg i,
      trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      fun i _ => hpm_w i, fun i _ => hpv_w i, trivial, trivial⟩
  have ⟨hreg, hmxcsr, hmem⟩ := eval_ops_summary s
  have hrsp : (eval s ops).reg rsp = s.reg rsp := hreg rsp
  have hstk' : p.stack ((eval s ops).reg rsp).toNat := by rwa [hrsp]
  refine ⟨{ eval s ops with toCore := (eval s ops).toCore.ret },
    ISA.Run.ret decode_adamw16 hsafe hstk', ?_, ?_, ?_⟩
  · have hmem_stk : readLE (eval s ops).mem (s.reg rsp).toNat 8 = readLE s.mem (s.reg rsp).toNat 8 := by
      rw [hmem, readLE_writeZMM_disjoint hdisjvs, readLE_writeZMM_disjoint hdisjms]
    refine ⟨?_, ?_, hmxcsr, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Core.ret, Core.write, hrsp]
    · simp [Core.ret, Core.write, hrsp, hmem_stk]
    · simp [Core.ret, Core.write, show rbx ≠ rsp by decide, hreg rbx]
    · simp [Core.ret, Core.write, show rbp ≠ rsp by decide, hreg rbp]
    · simp [Core.ret, Core.write, show (12 : Reg) ≠ rsp by decide, hreg 12]
    · simp [Core.ret, Core.write, show (13 : Reg) ≠ rsp by decide, hreg 13]
    · simp [Core.ret, Core.write, show (14 : Reg) ≠ rsp by decide, hreg 14]
    · simp [Core.ret, Core.write, show (15 : Reg) ≠ rsp by decide, hreg 15]
  · intro a hnm hnv
    change (eval s ops).mem a = s.mem a
    rw [hmem, writeZMM_ne (by omega), writeZMM_ne (by omega)]
  · intro i
    have hi : i.val < 16 := i.isLt
    constructor
    · change readD (eval s ops).mem ((s.reg rdi).toNat + 4 * i.val) = _
      rw [hmem, readD_writeZMM_disjoint (by omega), readD_writeZMM]
    · change readD (eval s ops).mem ((s.reg rsi).toNat + 4 * i.val) = _
      rw [hmem, readD_writeZMM]

end AsIf.X86.AdamWMoments
