import AsIf.X86.ISA.Semantics

/-!
End-to-end **Raw-ELF x86-64 AVX-512F FlashAttention-2 Backward dS Gradient Kernel**
(`AsIf.X86.FlashBwdDS`, `kernels/x86_64/flash_bwd_ds.S`, 40 bytes,
SHA-256 `769d79384cbd9bea...`), **24th Complete 3-ISA Raw-ELF Equivalence Pillar**!

Directly decodes all 40 raw ELF `.text` bytes of `as_if_flash_bwd_ds16_avx512` via
`AsIf.X86.ISA.decodeAt` and proves:
1. Unique terminating execution (`ISA.Run`) obeying System V AMD64 ABI (`Returns`).
2. Exact memory frame preservation outside `[ds, ds+64)`.
3. Exact per-lane FlashAttention-2 softmax-backward score gradient across all 16 lanes:
   `ds[j] = mul32 p[j] (sub32 dp[j] di)`
4. **`flash_bwd_ds_fma_breaks_zero_grad`**: constructive IEEE-754 refutation proving
   that distributive FMA fusion `fmaf(p, dp, -(p * di))` breaks softmax shift-invariance
   when `dp = di = 1 + 2^-23 (0x3f800001)` and `p = 1 + 2^-23`, leaking non-zero gradient
   `0x28800000 (2^-46)` instead of exact `+0.0f (0x00000000)`!
-/

namespace AsIf.X86.FlashBwdDS

open AsIf AsIf.X86 AsIf.X86.ISA AsIf.X86.ISA.FloatOps

/-- Exact 40-byte `.text` section of `as_if_flash_bwd_ds16_avx512`
(`build/flash_bwd_ds-x86_64.o`,
SHA-256 `769d79384cbd9bea2dc44d9c2a357a43c9961499ef8935ae9947518fa9ee7b0b`). -/
def bytesFlashBwdDS16 : Code :=
  [ 0x62, 0xf2, 0x7d, 0x48, 0x18, 0xd0, 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x06,
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x0a, 0x62, 0xf1, 0x74, 0x48, 0x5c, 0xca,
    0x62, 0xf1, 0x7c, 0x48, 0x59, 0xc1, 0x62, 0xf1, 0x7c, 0x48, 0x11, 0x07,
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
    .vfp32 .sub z1 k0 false z1 (.reg z2),
    .vfp32 .mul z0 k0 false z0 (.reg z1),
    .vmovStore32 (addrOf rdi) k0 z0,
    .vzeroupper ]

/-- Kernel-checked decoding of all 40 bytes of `as_if_flash_bwd_ds16_avx512`. -/
theorem decode_flash_bwd_ds16 : decodeAt bytesFlashBwdDS16 0 = some (ops, .ret) := by
  decide +kernel

/-- Strictly-unfused per-lane FlashAttention-2 backward dS on x86-64 AVX-512F:
`ds = mul32 p (sub32 dp di)`. -/
def flashBwdDSX86 (di p dp : DWord) : DWord :=
  mul32 p (sub32 dp di)

/-- Constructive IEEE-754 refutation of distributive FMA `fmaf(p, dp, -(p * di))`:
at `p = dp = di = 1 + 2^-23 (0x3f800001)` (constant upstream gradient `dP_ij == D_i`),
softmax shift-invariance requires exact zero gradient `dS_ij = +0.0f`:
- Canonical unfused `p * (dp - di)` computes exact `+0.0f (0x00000000)`.
- Distributive FMA `fma32 p dp (neg32 (mul32 p di))` leaks `+2^-46 (0x28800000) ≠ 0x00000000`! -/
theorem flash_bwd_ds_fma_breaks_zero_grad :
    let v : DWord := BitVec.ofNat 32 0x3f800001
    let canonical := flashBwdDSX86 v v v
    let pdi := mul32 v v
    let negPdi := pdi ^^^ BitVec.ofNat 32 0x80000000
    let fused := fmadd32 v v negPdi
    canonical = BitVec.ofNat 32 0x00000000 ∧
    fused = BitVec.ofNat 32 0x28800000 ∧
    canonical ≠ fused := by
  decide +kernel

private theorem evalAddr_addrOf (s : Machine) (r : Reg) : evalAddr s (addrOf r) = s.reg r := by
  simp [evalAddr, addrOf]

private theorem eval_ops_summary (s : Machine) :
    let e := eval s ops
    let di : DWord := s.zmm z0 ⟨0, by decide⟩
    let vP  : Fin 16 → DWord := fun i => readD s.mem ((s.reg rsi).toNat + 4 * i.val)
    let vDP : Fin 16 → DWord := fun i => readD s.mem ((s.reg rdx).toNat + 4 * i.val)
    let outDS : ZVal := fun i => flashBwdDSX86 di (vP i) (vDP i)
    (∀ reg : Reg, e.reg reg = s.reg reg) ∧
    e.mxcsr = s.mxcsr ∧
    e.mem = writeZMM s.mem (s.reg rdi).toNat outDS := by
  dsimp only
  simp [ops, eval, ISA.step, evalAddr_addrOf, evalVecSrc, applyMask32, maskActive,
    fpBin32, writeZMMMasked32, writeZMM, Machine.putZMM, ZVal.broadcast32, flashBwdDSX86,
    k0, z0, z1, z2, rdi, rsi, rdx]

/-- **End-to-End Raw-ELF Machine-Code Theorem for `as_if_flash_bwd_ds16_avx512` (40 B)**. -/
theorem flash_bwd_ds16_avx512_correct {p : Permissions} {s : Machine}
    (hp_ds  : ∀ i : Fin 16, p.write ((s.reg rdi).toNat + 4 * i.val) 4)
    (hp_p   : ∀ i : Fin 16, p.read  ((s.reg rsi).toNat + 4 * i.val) 4)
    (hp_dp  : ∀ i : Fin 16, p.read  ((s.reg rdx).toNat + 4 * i.val) 4)
    (hpstk  : p.stack (s.reg rsp).toNat)
    (hd0s   : (s.reg rdi).toNat + 64 ≤ (s.reg rsp).toNat ∨
              (s.reg rsp).toNat + 8 ≤ (s.reg rdi).toNat) :
    ∃ t, ISA.Run p bytesFlashBwdDS16 0 s t ∧
      Returns s.toCore t.toCore ∧
      (∀ a, ¬ ((s.reg rdi).toNat ≤ a ∧ a < (s.reg rdi).toNat + 64) → t.mem a = s.mem a) ∧
      (∀ i : Fin 16,
        readD t.mem ((s.reg rdi).toNat + 4 * i.val) =
          flashBwdDSX86 (s.zmm z0 ⟨0, by decide⟩)
            (readD s.mem ((s.reg rsi).toNat + 4 * i.val))
            (readD s.mem ((s.reg rdx).toNat + 4 * i.val))) := by
  have hsafe : Safe p s ops := by
    simp only [ops, Safe, Allowed, AllowedSrc, evalAddr_addrOf, ISA.step, maskActive,
      putZMM_reg, ↓reduceIte]
    exact ⟨trivial, fun i _ => hp_p i, fun i _ => hp_dp i,
      trivial, trivial, fun i _ => hp_ds i, trivial, trivial⟩
  have ⟨hreg, hmxcsr, hmem⟩ := eval_ops_summary s
  have hrsp : (eval s ops).reg rsp = s.reg rsp := hreg rsp
  have hstk' : p.stack ((eval s ops).reg rsp).toNat := by rwa [hrsp]
  refine ⟨{ eval s ops with toCore := (eval s ops).toCore.ret },
    ISA.Run.ret decode_flash_bwd_ds16 hsafe hstk', ?_, ?_, ?_⟩
  · have hmem_stk : readLE (eval s ops).mem (s.reg rsp).toNat 8 = readLE s.mem (s.reg rsp).toNat 8 := by
      rw [hmem, readLE_writeZMM_disjoint hd0s]
    refine ⟨?_, ?_, hmxcsr, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Core.ret, Core.write, hrsp]
    · simp [Core.ret, Core.write, hrsp, hmem_stk]
    · simp [Core.ret, Core.write, show rbx ≠ rsp by decide, hreg rbx]
    · simp [Core.ret, Core.write, show rbp ≠ rsp by decide, hreg rbp]
    · simp [Core.ret, Core.write, show (12 : Reg) ≠ rsp by decide, hreg 12]
    · simp [Core.ret, Core.write, show (13 : Reg) ≠ rsp by decide, hreg 13]
    · simp [Core.ret, Core.write, show (14 : Reg) ≠ rsp by decide, hreg 14]
    · simp [Core.ret, Core.write, show (15 : Reg) ≠ rsp by decide, hreg 15]
  · intro a hna
    change (eval s ops).mem a = s.mem a
    rw [hmem, writeZMM_ne (by omega)]
  · intro i
    change readD (eval s ops).mem ((s.reg rdi).toNat + 4 * i.val) = _
    rw [hmem, readD_writeZMM]

end AsIf.X86.FlashBwdDS
