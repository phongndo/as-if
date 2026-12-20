import AsIf.X86.ISA.Semantics

/-!
End-to-end **Raw-ELF x86-64 AVX-512F Strictly-Unfused Heavy-Ball Momentum SGD**
(`AsIf.X86.MomentumSGD`, `kernels/x86_64/momentum_sgd.S`, 70 bytes,
SHA-256 `6fed828e147ef700...`), **29th Complete 3-ISA Raw-ELF Equivalence Pillar**!

Directly decodes all 70 raw ELF `.text` bytes of `as_if_momentum_sgd16_avx512` via
`AsIf.X86.ISA.decodeAt` and proves:
1. Unique terminating execution (`ISA.Run`) obeying System V AMD64 ABI (`Returns`).
2. Exact two-buffer memory frame preservation outside `[w_out, w_out + 64) ∪ [v_out, v_out + 64)`.
3. Exact strictly-unfused per-lane velocity and weight updates across all 16 lanes:
   - `v_out[i] = add32 (mul32 mu v_in[i]) g[i]`
   - `w_out[i] = sub32 w_in[i] (mul32 lr v_out[i])`
4. **`momentum_sgd_fma_breaks_stationarity`**: constructive IEEE-754 refutation proving
   that FMA contraction (`vfmadd213ps`) breaks exact zero-step stationarity when gradient
   cancels rounded momentum (`mu = 0.9f, v = 1 + 2^-23, g = -rn(mu*v), w = 2^-24, lr = 1.0f`):
   - Strictly unfused `momentumSgdX86` gives `v_out = +0.0f` and `w_out = w` (`0x33800000`).
   - FMA contraction leaks velocity `0xb24cccd0`, mutating `w_out` by **+20%** (`0x3399999a`)!
-/

namespace AsIf.X86.MomentumSGD

open AsIf AsIf.X86 AsIf.X86.ISA AsIf.X86.ISA.FloatOps

/-- Exact 70-byte `.text` section of `as_if_momentum_sgd16_avx512`
(`build/momentum_sgd-x86_64.o`,
SHA-256 `6fed828e147ef700ace9e2a3fde0ead6812baf949b8af55b9fd395fe6cf10f70`). -/
def bytesMomentumSGD16 : Code :=
  [ 0x62, 0xf2, 0x7d, 0x48, 0x18, 0xd8, 0x62, 0xf2, 0x7d, 0x48, 0x18, 0xe1,
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x02, 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x09,
    0x62, 0xd1, 0x7c, 0x48, 0x10, 0x10, 0x62, 0xf1, 0x64, 0x48, 0x59, 0xc9,
    0x62, 0xf1, 0x74, 0x48, 0x58, 0xca, 0x62, 0xf1, 0x7c, 0x48, 0x11, 0x0e,
    0x62, 0xf1, 0x5c, 0x48, 0x59, 0xd1, 0x62, 0xf1, 0x7c, 0x48, 0x5c, 0xc2,
    0x62, 0xf1, 0x7c, 0x48, 0x11, 0x07, 0xc5, 0xf8, 0x77, 0xc3 ]

private abbrev r8 : Reg  := 8
private abbrev z0 : ZReg := ⟨0, by decide⟩
private abbrev z1 : ZReg := ⟨1, by decide⟩
private abbrev z2 : ZReg := ⟨2, by decide⟩
private abbrev z3 : ZReg := ⟨3, by decide⟩
private abbrev z4 : ZReg := ⟨4, by decide⟩
private abbrev k0 : KReg := ⟨0, by decide⟩
private def addrOf (r : Reg) : Addr := ⟨some r, none, 0⟩

private def ops : List Instr :=
  [ .vbcst32Reg z3 k0 false z0,
    .vbcst32Reg z4 k0 false z1,
    .vmovLoad32 z0 k0 false (addrOf rdx),
    .vmovLoad32 z1 k0 false (addrOf rcx),
    .vmovLoad32 z2 k0 false (addrOf r8),
    .vfp32 .mul z1 k0 false z3 (.reg z1),
    .vfp32 .add z1 k0 false z1 (.reg z2),
    .vmovStore32 (addrOf rsi) k0 z1,
    .vfp32 .mul z2 k0 false z4 (.reg z1),
    .vfp32 .sub z0 k0 false z0 (.reg z2),
    .vmovStore32 (addrOf rdi) k0 z0,
    .vzeroupper ]

/-- Kernel-checked decoding of all 70 bytes of `as_if_momentum_sgd16_avx512`. -/
theorem decode_momentum_sgd16 : decodeAt bytesMomentumSGD16 0 = some (ops, .ret) := by
  decide +kernel

/-- Strictly-unfused per-lane Heavy-Ball Momentum velocity update on x86-64 AVX-512F. -/
def momentumVelX86 (mu v g : DWord) : DWord :=
  add32 (mul32 mu v) g

/-- Strictly-unfused per-lane Heavy-Ball Momentum weight update on x86-64 AVX-512F. -/
def momentumWeightX86 (mu lr w v g : DWord) : DWord :=
  sub32 w (mul32 lr (momentumVelX86 mu v g))

/-- Constructive IEEE-754 refutation: FMA contraction in Heavy-Ball Momentum SGD
(`v_fma = fma(mu, v, g)`) breaks exact zero-step stationarity when gradient
cancels rounded momentum (`mu = 0.9f, v = 1 + 2^-23, g = -rn(mu*v), w = 2^-24, lr = 1.0f`):
- Strictly unfused: `v_out = +0.0f` (`0x00000000`), `w_out = w` (`0x33800000`).
- FMA contraction: `v_fma = 0xb24cccd0`, mutating `w_out` by **+20%** (`0x3399999a`)! -/
theorem momentum_sgd_fma_breaks_stationarity :
    let mu : DWord := BitVec.ofNat 32 0x3f666666
    let v  : DWord := BitVec.ofNat 32 0x3f800001
    let g  : DWord := BitVec.ofNat 32 0xbf666668
    let w  : DWord := BitVec.ofNat 32 0x33800000
    let lr : DWord := BitVec.ofNat 32 0x3f800000
    let vUnf := momentumVelX86 mu v g
    let wUnf := momentumWeightX86 mu lr w v g
    let vFma := fmadd32 mu v g
    let wFma := sub32 w (mul32 lr vFma)
    vUnf = 0x00000000#32 ∧ wUnf = w ∧
    vFma = 0xb24cccd0#32 ∧ wFma = 0x3399999a#32 ∧ wUnf ≠ wFma := by
  decide +kernel

private theorem evalAddr_addrOf (s : Machine) (r : Reg) : evalAddr s (addrOf r) = s.reg r := by
  simp [evalAddr, addrOf]

private theorem eval_ops_summary (s : Machine) :
    let e := eval s ops
    let mu : DWord := s.zmm z0 ⟨0, by decide⟩
    let lr : DWord := s.zmm z1 ⟨0, by decide⟩
    let vout : ZVal := fun i =>
      momentumVelX86 mu
        (readD s.mem ((s.reg rcx).toNat + 4 * i.val))
        (readD s.mem ((s.reg r8).toNat + 4 * i.val))
    let wout : ZVal := fun i =>
      momentumWeightX86 mu lr
        (readD s.mem ((s.reg rdx).toNat + 4 * i.val))
        (readD s.mem ((s.reg rcx).toNat + 4 * i.val))
        (readD s.mem ((s.reg r8).toNat + 4 * i.val))
    (∀ reg : Reg, e.reg reg = s.reg reg) ∧
    e.mxcsr = s.mxcsr ∧
    e.mem = writeZMM (writeZMM s.mem (s.reg rsi).toNat vout) (s.reg rdi).toNat wout := by
  dsimp only
  simp [ops, eval, ISA.step, evalAddr_addrOf, evalVecSrc, applyMask32, maskActive,
    fpBin32, writeZMMMasked32, writeZMM, Machine.putZMM, ZVal.broadcast32,
    momentumVelX86, momentumWeightX86, k0, z0, z1, z2, z3, z4, rdi, rsi, rdx, rcx, r8]

/-- **End-to-End Raw-ELF Machine-Code Theorem for `as_if_momentum_sgd16_avx512` (70 B)**. -/
theorem momentum_sgd16_avx512_correct {p : Permissions} {s : Machine}
    (hp_wout : ∀ i : Fin 16, p.write ((s.reg rdi).toNat + 4 * i.val) 4)
    (hp_vout : ∀ i : Fin 16, p.write ((s.reg rsi).toNat + 4 * i.val) 4)
    (hp_win  : ∀ i : Fin 16, p.read  ((s.reg rdx).toNat + 4 * i.val) 4)
    (hp_vin  : ∀ i : Fin 16, p.read  ((s.reg rcx).toNat + 4 * i.val) 4)
    (hp_g    : ∀ i : Fin 16, p.read  ((s.reg r8).toNat  + 4 * i.val) 4)
    (hpstk   : p.stack (s.reg rsp).toNat)
    (hd_wv   : (s.reg rdi).toNat + 64 ≤ (s.reg rsi).toNat ∨
               (s.reg rsi).toNat + 64 ≤ (s.reg rdi).toNat)
    (hd_wsp  : (s.reg rdi).toNat + 64 ≤ (s.reg rsp).toNat ∨
               (s.reg rsp).toNat + 8 ≤ (s.reg rdi).toNat)
    (hd_vsp  : (s.reg rsi).toNat + 64 ≤ (s.reg rsp).toNat ∨
               (s.reg rsp).toNat + 8 ≤ (s.reg rsi).toNat) :
    ∃ t, ISA.Run p bytesMomentumSGD16 0 s t ∧
      Returns s.toCore t.toCore ∧
      (∀ a,
        ¬ ((s.reg rdi).toNat ≤ a ∧ a < (s.reg rdi).toNat + 64) →
        ¬ ((s.reg rsi).toNat ≤ a ∧ a < (s.reg rsi).toNat + 64) →
        t.mem a = s.mem a) ∧
      (∀ i : Fin 16,
        readD t.mem ((s.reg rsi).toNat + 4 * i.val) =
          momentumVelX86 (s.zmm z0 ⟨0, by decide⟩)
            (readD s.mem ((s.reg rcx).toNat + 4 * i.val))
            (readD s.mem ((s.reg r8).toNat  + 4 * i.val))) ∧
      (∀ i : Fin 16,
        readD t.mem ((s.reg rdi).toNat + 4 * i.val) =
          momentumWeightX86 (s.zmm z0 ⟨0, by decide⟩) (s.zmm z1 ⟨0, by decide⟩)
            (readD s.mem ((s.reg rdx).toNat + 4 * i.val))
            (readD s.mem ((s.reg rcx).toNat + 4 * i.val))
            (readD s.mem ((s.reg r8).toNat  + 4 * i.val))) := by
  have hsafe : Safe p s ops := by
    simp only [ops, Safe, Allowed, AllowedSrc, evalAddr_addrOf, ISA.step, maskActive,
      putZMM_reg, ↓reduceIte]
    exact ⟨trivial, trivial,
      fun i _ => hp_win i, fun i _ => hp_vin i, fun i _ => hp_g i,
      trivial, trivial, fun i _ => hp_vout i,
      trivial, trivial, fun i _ => hp_wout i, trivial, trivial⟩
  have ⟨hreg, hmxcsr, hmem⟩ := eval_ops_summary s
  have hrsp : (eval s ops).reg rsp = s.reg rsp := hreg rsp
  have hstk' : p.stack ((eval s ops).reg rsp).toNat := by rwa [hrsp]
  refine ⟨{ eval s ops with toCore := (eval s ops).toCore.ret },
    ISA.Run.ret decode_momentum_sgd16 hsafe hstk', ?_, ?_, ?_, ?_⟩
  · have hmem_stk : readLE (eval s ops).mem (s.reg rsp).toNat 8 = readLE s.mem (s.reg rsp).toNat 8 := by
      rw [hmem, readLE_writeZMM_disjoint hd_wsp, readLE_writeZMM_disjoint hd_vsp]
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
    show readD (eval s ops).mem ((s.reg rsi).toNat + 4 * i.val) = _
    have hi : i.val < 16 := i.isLt
    rw [hmem]
    have hdisj4 : (s.reg rdi).toNat + 64 ≤ (s.reg rsi).toNat + 4 * i.val ∨
        (s.reg rsi).toNat + 4 * i.val + 4 ≤ (s.reg rdi).toNat := by omega
    have hread : ∀ m v, readD (writeZMM m (s.reg rdi).toNat v) ((s.reg rsi).toNat + 4 * i.val) =
        readD m ((s.reg rsi).toNat + 4 * i.val) := fun m v => by
      simp only [readD, readLE_writeZMM_disjoint hdisj4]
    rw [hread, readD_writeZMM]
  · intro i
    show readD (eval s ops).mem ((s.reg rdi).toNat + 4 * i.val) = _
    rw [hmem, readD_writeZMM]

end AsIf.X86.MomentumSGD
