import AsIf.X86.ISA.Semantics

/-!
End-to-end **Raw-ELF x86-64 AVX-512F Strictly-Unfused Complex Power Spectrum**
(`AsIf.X86.PowerSpec`, `kernels/x86_64/power_spec.S`, 40 bytes,
SHA-256 `bc421154b24781f1...`), **27th Complete 3-ISA Raw-ELF Equivalence Pillar**!

Directly decodes all 40 raw ELF `.text` bytes of `as_if_power_spec16_avx512` via
`AsIf.X86.ISA.decodeAt` and proves:
1. Unique terminating execution (`ISA.Run`) obeying System V AMD64 ABI (`Returns`).
2. Exact memory frame preservation outside `[out, out + 64)`.
3. Exact strictly-unfused per-lane magnitude-squared across all 16 lanes:
   `out[i] = add32 (mul32 re[i] re[i]) (mul32 im[i] im[i])`.
4. **`power_spec_fma_breaks_swap_symmetry`**: constructive IEEE-754 refutation proving
   that compiler FMA contraction (`fmaf(re, re, im * im)`) breaks exact 90-degree
   rotation / swap symmetry `|re + i*im|^2 == |im + i*re|^2` at
   `re = 0x3f800b52 (1 + 2898*2^-23), im = 0x3f800000 (1.0f)`:
   - Unfused `powerSpecX86` gives `0x40000b52` for BOTH `(re, im)` and `(im, re)`!
   - FMA-contracted `fma(re, re, im*im)` gives `0x40000b53` while `fma(im, im, re*re)` gives `0x40000b52`!
-/

namespace AsIf.X86.PowerSpec

open AsIf AsIf.X86 AsIf.X86.ISA AsIf.X86.ISA.FloatOps

/-- Exact 40-byte `.text` section of `as_if_power_spec16_avx512`
(`build/power_spec-x86_64.o`,
SHA-256 `bc421154b24781f1fe136b3d832dbdc1ec92ead7d88aef84985ddb8ccecabba4`). -/
def bytesPowerSpec16 : Code :=
  [ 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x06, 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x0a,
    0x62, 0xf1, 0x7c, 0x48, 0x59, 0xc0, 0x62, 0xf1, 0x74, 0x48, 0x59, 0xc9,
    0x62, 0xf1, 0x7c, 0x48, 0x58, 0xc1, 0x62, 0xf1, 0x7c, 0x48, 0x11, 0x07,
    0xc5, 0xf8, 0x77, 0xc3 ]

private abbrev z0 : ZReg := ⟨0, by decide⟩
private abbrev z1 : ZReg := ⟨1, by decide⟩
private abbrev k0 : KReg := ⟨0, by decide⟩
private def addrOf (r : Reg) : Addr := ⟨some r, none, 0⟩

private def ops : List Instr :=
  [ .vmovLoad32 z0 k0 false (addrOf rsi),
    .vmovLoad32 z1 k0 false (addrOf rdx),
    .vfp32 .mul z0 k0 false z0 (.reg z0),
    .vfp32 .mul z1 k0 false z1 (.reg z1),
    .vfp32 .add z0 k0 false z0 (.reg z1),
    .vmovStore32 (addrOf rdi) k0 z0,
    .vzeroupper ]

/-- Kernel-checked decoding of all 40 bytes of `as_if_power_spec16_avx512`. -/
theorem decode_power_spec16 : decodeAt bytesPowerSpec16 0 = some (ops, .ret) := by
  decide +kernel

/-- Strictly-unfused per-lane complex magnitude-squared on x86-64 AVX-512F. -/
def powerSpecX86 (re im : DWord) : DWord :=
  add32 (mul32 re re) (mul32 im im)

/-- Constructive IEEE-754 refutation: FMA contraction `fmaf(re, re, im * im)` breaks
exact 90-degree rotation / swap symmetry (`|re + i*im|^2 == |im + i*re|^2`) at
`re = 0x3f800b52 (1 + 2898*2^-23)`, `im = 0x3f800000 (1.0f)`:
- Strictly unfused `powerSpecX86` yields `0x40000b52` for BOTH `(re, im)` and `(im, re)`.
- FMA-contracted `fmaf(re, re, im * im)` yields `0x40000b53` while `fmaf(im, im, re * re)` yields `0x40000b52`! -/
theorem power_spec_fma_breaks_swap_symmetry :
    let re : DWord := BitVec.ofNat 32 0x3f800b52
    let im : DWord := BitVec.ofNat 32 0x3f800000
    let u1 := powerSpecX86 re im
    let u2 := powerSpecX86 im re
    let f1 := fmadd32 re re (mul32 im im)
    let f2 := fmadd32 im im (mul32 re re)
    u1 = 0x40000b52#32 ∧ u1 = u2 ∧ f1 = 0x40000b53#32 ∧ f2 = 0x40000b52#32 ∧ f1 ≠ f2 := by
  decide +kernel

private theorem evalAddr_addrOf (s : Machine) (r : Reg) : evalAddr s (addrOf r) = s.reg r := by
  simp [evalAddr, addrOf]

private theorem eval_ops_summary (s : Machine) :
    let e := eval s ops
    let out : ZVal := fun i =>
      powerSpecX86
        (readD s.mem ((s.reg rsi).toNat + 4 * i.val))
        (readD s.mem ((s.reg rdx).toNat + 4 * i.val))
    (∀ reg : Reg, e.reg reg = s.reg reg) ∧
    e.mxcsr = s.mxcsr ∧
    e.mem = writeZMM s.mem (s.reg rdi).toNat out := by
  dsimp only
  simp [ops, eval, ISA.step, evalAddr_addrOf, evalVecSrc, applyMask32, maskActive,
    fpBin32, writeZMMMasked32, writeZMM, Machine.putZMM, powerSpecX86,
    k0, z0, z1, rdi, rsi, rdx]

/-- **End-to-End Raw-ELF Machine-Code Theorem for `as_if_power_spec16_avx512` (40 B)**. -/
theorem power_spec16_avx512_correct {p : Permissions} {s : Machine}
    (hp_out : ∀ i : Fin 16, p.write ((s.reg rdi).toNat + 4 * i.val) 4)
    (hp_re  : ∀ i : Fin 16, p.read  ((s.reg rsi).toNat + 4 * i.val) 4)
    (hp_im  : ∀ i : Fin 16, p.read  ((s.reg rdx).toNat + 4 * i.val) 4)
    (hpstk  : p.stack (s.reg rsp).toNat)
    (hdisj  : (s.reg rdi).toNat + 64 ≤ (s.reg rsp).toNat ∨
              (s.reg rsp).toNat + 8 ≤ (s.reg rdi).toNat) :
    ∃ t, ISA.Run p bytesPowerSpec16 0 s t ∧
      Returns s.toCore t.toCore ∧
      (∀ a, ¬ ((s.reg rdi).toNat ≤ a ∧ a < (s.reg rdi).toNat + 64) →
        t.mem a = s.mem a) ∧
      (∀ i : Fin 16,
        readD t.mem ((s.reg rdi).toNat + 4 * i.val) =
          powerSpecX86
            (readD s.mem ((s.reg rsi).toNat + 4 * i.val))
            (readD s.mem ((s.reg rdx).toNat + 4 * i.val))) := by
  have hsafe : Safe p s ops := by
    simp only [ops, Safe, Allowed, AllowedSrc, evalAddr_addrOf, ISA.step, maskActive,
      putZMM_reg, ↓reduceIte]
    exact ⟨fun i _ => hp_re i, fun i _ => hp_im i, trivial, trivial, trivial,
      fun i _ => hp_out i, trivial, trivial⟩
  have ⟨hreg, hmxcsr, hmem⟩ := eval_ops_summary s
  have hrsp : (eval s ops).reg rsp = s.reg rsp := hreg rsp
  have hstk' : p.stack ((eval s ops).reg rsp).toNat := by rwa [hrsp]
  refine ⟨{ eval s ops with toCore := (eval s ops).toCore.ret },
    ISA.Run.ret decode_power_spec16 hsafe hstk', ?_, ?_, ?_⟩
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
  · intro a ha
    change (eval s ops).mem a = s.mem a
    rw [hmem, writeZMM_ne (by omega)]
  · intro i
    change readD (eval s ops).mem ((s.reg rdi).toNat + 4 * i.val) = _
    rw [hmem, readD_writeZMM]

end AsIf.X86.PowerSpec
