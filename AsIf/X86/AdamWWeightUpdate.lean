import AsIf.X86.ISA.Semantics

/-!
End-to-end **Raw-ELF x86-64 AVX-512F Strictly-Unfused Deterministic AdamW Pass-2 Decoupled
Weight-Decay + Parameter Update** (`AsIf.X86.AdamWWeightUpdate`,
`kernels/x86_64/adamw_weight_update.S`, 52 bytes, SHA-256 `1f2f688099c3498e...`),
15th Complete 3-ISA Raw-ELF Equivalence Pillar — completing ALL of AdamW (Pass-1 Moments EMA
+ Pass-2 Decoupled Weight-Decay Parameter Update) in raw decoded 3-ISA machine code!

Directly decodes all 52 raw ELF `.text` bytes of `as_if_adamw_weight_update16_avx512` via
`AsIf.X86.ISA.decodeAt` and proves:
1. Unique terminating execution (`ISA.Run`) obeying System V AMD64 ABI (`Returns`).
2. Exact memory frame preservation outside `[w, w + 64)`.
3. Exact strictly-unfused per-lane decoupled weight-decay + parameter update across all 16 lanes:
   `w'[i] = sub32 (mul32 wd_scale w[i]) (mul32 lr_hat step[i])`.
4. **`adamw_weight_update_fma_counterexample`**: constructive proof that FMA contraction
   (`fma(wd_scale, w, -(lr_hat * step))`) yields `0x35000001` vs exact unfused `0x35000000` at
   `wd_scale = w = 1 + 2^-22 (0x3f800002)`, `lr_hat = 1.0f`, `step = 1.0f`!
-/

namespace AsIf.X86.AdamWWeightUpdate

open AsIf AsIf.X86 AsIf.X86.ISA AsIf.X86.ISA.FloatOps

/-- Exact 52-byte `.text` section of `as_if_adamw_weight_update16_avx512`
(`build/adamw_weight_update-x86_64.o`,
SHA-256 `1f2f688099c3498e389eb51f67b62d3705277ed27004bc70dcede8ebad0031ca`). -/
def bytesAdamWUpdate16 : Code :=
  [ 0x62, 0xf2, 0x7d, 0x48, 0x18, 0xd0, 0x62, 0xf2, 0x7d, 0x48, 0x18, 0xd9,
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x07, 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x0e,
    0x62, 0xf1, 0x6c, 0x48, 0x59, 0xc0, 0x62, 0xf1, 0x64, 0x48, 0x59, 0xc9,
    0x62, 0xf1, 0x7c, 0x48, 0x5c, 0xc1, 0x62, 0xf1, 0x7c, 0x48, 0x11, 0x07,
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
    .vmovLoad32 z0 k0 false (addrOf rdi),
    .vmovLoad32 z1 k0 false (addrOf rsi),
    .vfp32 .mul z0 k0 false z2 (.reg z0),
    .vfp32 .mul z1 k0 false z3 (.reg z1),
    .vfp32 .sub z0 k0 false z0 (.reg z1),
    .vmovStore32 (addrOf rdi) k0 z0,
    .vzeroupper ]

/-- Kernel-checked decoding of all 52 bytes of `as_if_adamw_weight_update16_avx512`. -/
theorem decode_adamw_update16 : decodeAt bytesAdamWUpdate16 0 = some (ops, .ret) := by decide +kernel

/-- Strictly-unfused per-lane AdamW Pass-2 weight update on x86-64 AVX-512F. -/
def adamwUpdateLaneX86 (wdScale lrHat w step : DWord) : DWord :=
  sub32 (mul32 wdScale w) (mul32 lrHat step)

/-- Constructive FMA-contraction counterexample for AdamW Pass-2 weight update:
at `wd_scale = w = 1 + 2^-22 (0x3f800002)`, `lr_hat = 1.0f`, `step = 1.0f`,
strictly-unfused `wd_scale * w - lr_hat * step` yields `0x35000000`, whereas
FMA contraction `fma(wd_scale, w, -(lr_hat * step))` yields `0x35000001`! -/
theorem adamw_weight_update_fma_counterexample :
    let wdScale : DWord := BitVec.ofNat 32 0x3f800002
    let w       : DWord := BitVec.ofNat 32 0x3f800002
    let lrHat   : DWord := BitVec.ofNat 32 0x3f800000
    let st      : DWord := BitVec.ofNat 32 0x3f800000
    let negSt   : DWord := BitVec.ofNat 32 ((mul32 lrHat st).toNat ^^^ 0x80000000)
    adamwUpdateLaneX86 wdScale lrHat w st = BitVec.ofNat 32 0x35000000 ∧
    fmadd32 wdScale w negSt = BitVec.ofNat 32 0x35000001 ∧
    adamwUpdateLaneX86 wdScale lrHat w st ≠ fmadd32 wdScale w negSt := by
  decide +kernel

private theorem evalAddr_addrOf (s : Machine) (r : Reg) : evalAddr s (addrOf r) = s.reg r := by
  simp [evalAddr, addrOf]

private theorem eval_ops_summary (s : Machine) :
    let e := eval s ops
    let wdScale : DWord := s.zmm z0 ⟨0, by decide⟩
    let lrHat   : DWord := s.zmm z1 ⟨0, by decide⟩
    let out : ZVal := fun i =>
      adamwUpdateLaneX86 wdScale lrHat
        (readD s.mem ((s.reg rdi).toNat + 4 * i.val))
        (readD s.mem ((s.reg rsi).toNat + 4 * i.val))
    (∀ reg : Reg, e.reg reg = s.reg reg) ∧
    e.mxcsr = s.mxcsr ∧
    e.mem = writeZMM s.mem (s.reg rdi).toNat out := by
  dsimp only
  simp [ops, eval, ISA.step, evalAddr_addrOf, evalVecSrc, applyMask32, maskActive,
    fpBin32, writeZMMMasked32, writeZMM, Machine.putZMM, ZVal.broadcast32, adamwUpdateLaneX86,
    k0, z0, z1, z2, z3, rdi, rsi]

/-- **End-to-End Raw-ELF Machine-Code Theorem for `as_if_adamw_weight_update16_avx512` (52 B)**. -/
theorem adamw_weight_update16_avx512_correct {p : Permissions} {s : Machine}
    (hpw_r  : ∀ i : Fin 16, p.read  ((s.reg rdi).toNat + 4 * i.val) 4)
    (hpw_w  : ∀ i : Fin 16, p.write ((s.reg rdi).toNat + 4 * i.val) 4)
    (hpst   : ∀ i : Fin 16, p.read  ((s.reg rsi).toNat + 4 * i.val) 4)
    (hpstk  : p.stack (s.reg rsp).toNat)
    (hdisj  : (s.reg rdi).toNat + 64 ≤ (s.reg rsp).toNat ∨
              (s.reg rsp).toNat + 8 ≤ (s.reg rdi).toNat) :
    ∃ t, ISA.Run p bytesAdamWUpdate16 0 s t ∧
      Returns s.toCore t.toCore ∧
      (∀ a, ¬ ((s.reg rdi).toNat ≤ a ∧ a < (s.reg rdi).toNat + 64) →
        t.mem a = s.mem a) ∧
      (∀ i : Fin 16,
        readD t.mem ((s.reg rdi).toNat + 4 * i.val) =
          adamwUpdateLaneX86 (s.zmm z0 ⟨0, by decide⟩) (s.zmm z1 ⟨0, by decide⟩)
            (readD s.mem ((s.reg rdi).toNat + 4 * i.val))
            (readD s.mem ((s.reg rsi).toNat + 4 * i.val))) := by
  have hsafe : Safe p s ops := by
    simp only [ops, Safe, Allowed, AllowedSrc, evalAddr_addrOf, ISA.step, maskActive,
      putZMM_reg, ↓reduceIte]
    exact ⟨trivial, trivial, fun i _ => hpw_r i, fun i _ => hpst i,
      trivial, trivial, trivial, fun i _ => hpw_w i, trivial, trivial⟩
  have ⟨hreg, hmxcsr, hmem⟩ := eval_ops_summary s
  have hrsp : (eval s ops).reg rsp = s.reg rsp := hreg rsp
  have hstk' : p.stack ((eval s ops).reg rsp).toNat := by rwa [hrsp]
  refine ⟨{ eval s ops with toCore := (eval s ops).toCore.ret },
    ISA.Run.ret decode_adamw_update16 hsafe hstk', ?_, ?_, ?_⟩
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

end AsIf.X86.AdamWWeightUpdate
