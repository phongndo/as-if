import AsIf.X86.ISA.Semantics

/-!
End-to-end **Raw-ELF x86-64 AVX-512F Strictly-Unfused Deterministic FlashAttention-2 Online
Value-Accumulate Step** (`AsIf.X86.FlashAttnVAcc`, `kernels/x86_64/flash_attn_vacc.S`,
52 bytes, SHA-256 `f5e25bdca56943a7...`), 19th Complete 3-ISA Raw-ELF Equivalence Pillar —
completing the ENTIRE FlashAttention-2 streaming inner loop (together with `AttnScoreShift`
Pillar #14 and `OnlineRescale` Pillar #5) in raw decoded 3-ISA machine code!

Directly decodes all 52 raw ELF `.text` bytes of `as_if_flash_attn_vacc16_avx512` via
`AsIf.X86.ISA.decodeAt` and proves:
1. Unique terminating execution (`ISA.Run`) obeying System V AMD64 ABI (`Returns`).
2. Exact memory frame preservation outside `[acc, acc + 64)`.
3. Exact strictly-unfused per-lane online value-accumulate across all 16 lanes:
   `acc'[i] = add32 (mul32 alpha acc[i]) (mul32 prob v[i])`.
4. **`flash_attn_vacc_fma_counterexample`**: constructive proof that FMA contraction
   (`fma(alpha, acc, prob * v)`) yields `0x35000001` vs exact unfused `0x35000000` at
   `alpha = acc = 1 + 2^-22 (0x3f800002)`, `prob = 1.0f`, `v = -1.0f`!
-/

namespace AsIf.X86.FlashAttnVAcc

open AsIf AsIf.X86 AsIf.X86.ISA AsIf.X86.ISA.FloatOps

/-- Exact 52-byte `.text` section of `as_if_flash_attn_vacc16_avx512`
(`build/flash_attn_vacc-x86_64.o`,
SHA-256 `f5e25bdca56943a75e4da5c1d2cc11da00bdf3da6a47eeb5e47685b61c854e2d`). -/
def bytesFlashAttnVAcc16 : Code :=
  [ 0x62, 0xf2, 0x7d, 0x48, 0x18, 0xd0, 0x62, 0xf2, 0x7d, 0x48, 0x18, 0xd9,
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x07, 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x0e,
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
    .vmovLoad32 z0 k0 false (addrOf rdi),
    .vmovLoad32 z1 k0 false (addrOf rsi),
    .vfp32 .mul z0 k0 false z2 (.reg z0),
    .vfp32 .mul z1 k0 false z3 (.reg z1),
    .vfp32 .add z0 k0 false z0 (.reg z1),
    .vmovStore32 (addrOf rdi) k0 z0,
    .vzeroupper ]

/-- Kernel-checked decoding of all 52 bytes of `as_if_flash_attn_vacc16_avx512`. -/
theorem decode_flash_attn_vacc16 : decodeAt bytesFlashAttnVAcc16 0 = some (ops, .ret) := by
  decide +kernel

/-- Strictly-unfused per-lane FlashAttention-2 online value-accumulate on x86-64 AVX-512F. -/
def flashAttnVAccLaneX86 (alpha prob acc v : DWord) : DWord :=
  add32 (mul32 alpha acc) (mul32 prob v)

/-- Constructive FMA-contraction counterexample for FlashAttention-2 value-accumulate:
at `alpha = acc = 1 + 2^-22 (0x3f800002)`, `prob = 1.0f`, `v = -1.0f`,
strictly-unfused `alpha * acc + prob * v` yields `0x35000000`, whereas
FMA contraction `fma(alpha, acc, prob * v)` yields `0x35000001`! -/
theorem flash_attn_vacc_fma_counterexample :
    let alpha : DWord := BitVec.ofNat 32 0x3f800002
    let acc   : DWord := BitVec.ofNat 32 0x3f800002
    let prob  : DWord := BitVec.ofNat 32 0x3f800000
    let v     : DWord := BitVec.ofNat 32 0xbf800000
    flashAttnVAccLaneX86 alpha prob acc v = BitVec.ofNat 32 0x35000000 ∧
    fmadd32 alpha acc (mul32 prob v) = BitVec.ofNat 32 0x35000001 ∧
    flashAttnVAccLaneX86 alpha prob acc v ≠ fmadd32 alpha acc (mul32 prob v) := by
  decide +kernel

private theorem evalAddr_addrOf (s : Machine) (r : Reg) : evalAddr s (addrOf r) = s.reg r := by
  simp [evalAddr, addrOf]

private theorem eval_ops_summary (s : Machine) :
    let e := eval s ops
    let alpha : DWord := s.zmm z0 ⟨0, by decide⟩
    let prob  : DWord := s.zmm z1 ⟨0, by decide⟩
    let out : ZVal := fun i =>
      flashAttnVAccLaneX86 alpha prob
        (readD s.mem ((s.reg rdi).toNat + 4 * i.val))
        (readD s.mem ((s.reg rsi).toNat + 4 * i.val))
    (∀ reg : Reg, e.reg reg = s.reg reg) ∧
    e.mxcsr = s.mxcsr ∧
    e.mem = writeZMM s.mem (s.reg rdi).toNat out := by
  dsimp only
  simp [ops, eval, ISA.step, evalAddr_addrOf, evalVecSrc, applyMask32, maskActive,
    fpBin32, writeZMMMasked32, writeZMM, Machine.putZMM, ZVal.broadcast32, flashAttnVAccLaneX86,
    k0, z0, z1, z2, z3, rdi, rsi]

/-- **End-to-End Raw-ELF Machine-Code Theorem for `as_if_flash_attn_vacc16_avx512` (52 B)**. -/
theorem flash_attn_vacc16_avx512_correct {p : Permissions} {s : Machine}
    (hp_ar : ∀ i : Fin 16, p.read  ((s.reg rdi).toNat + 4 * i.val) 4)
    (hp_aw : ∀ i : Fin 16, p.write ((s.reg rdi).toNat + 4 * i.val) 4)
    (hp_v  : ∀ i : Fin 16, p.read  ((s.reg rsi).toNat + 4 * i.val) 4)
    (hpstk : p.stack (s.reg rsp).toNat)
    (hdisj : (s.reg rdi).toNat + 64 ≤ (s.reg rsp).toNat ∨
             (s.reg rsp).toNat + 8 ≤ (s.reg rdi).toNat) :
    ∃ t, ISA.Run p bytesFlashAttnVAcc16 0 s t ∧
      Returns s.toCore t.toCore ∧
      (∀ a, ¬ ((s.reg rdi).toNat ≤ a ∧ a < (s.reg rdi).toNat + 64) →
        t.mem a = s.mem a) ∧
      (∀ i : Fin 16,
        readD t.mem ((s.reg rdi).toNat + 4 * i.val) =
          flashAttnVAccLaneX86 (s.zmm z0 ⟨0, by decide⟩) (s.zmm z1 ⟨0, by decide⟩)
            (readD s.mem ((s.reg rdi).toNat + 4 * i.val))
            (readD s.mem ((s.reg rsi).toNat + 4 * i.val))) := by
  have hsafe : Safe p s ops := by
    simp only [ops, Safe, Allowed, AllowedSrc, evalAddr_addrOf, ISA.step, maskActive,
      putZMM_reg, ↓reduceIte]
    exact ⟨trivial, trivial, fun i _ => hp_ar i, fun i _ => hp_v i,
      trivial, trivial, trivial, fun i _ => hp_aw i, trivial, trivial⟩
  have ⟨hreg, hmxcsr, hmem⟩ := eval_ops_summary s
  have hrsp : (eval s ops).reg rsp = s.reg rsp := hreg rsp
  have hstk' : p.stack ((eval s ops).reg rsp).toNat := by rwa [hrsp]
  refine ⟨{ eval s ops with toCore := (eval s ops).toCore.ret },
    ISA.Run.ret decode_flash_attn_vacc16 hsafe hstk', ?_, ?_, ?_⟩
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

end AsIf.X86.FlashAttnVAcc
