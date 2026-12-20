import AsIf.X86.ISA.Semantics
import AsIf.Optimizations.RoPE

/-!
End-to-end **Raw-ELF x86-64 AVX-512F Non-Contracted RoPE Verification**
(`AsIf.X86.RoPE`, `kernels/x86_64/rope.S`, 76 bytes, SHA-256 `2f012f0361cf2d63...`).

Directly decodes all 76 raw ELF `.text` bytes of `as_if_rope16_avx512` via
`AsIf.X86.ISA.decodeAt` and proves:
1. Unique terminating execution (`ISA.Run`) obeying the System V AMD64 ABI
   callee-saved register and stack-return contract (`Core.Returns`).
2. Exact memory frame preservation outside `[x0, x0+64) ∪ [x1, x1+64)`.
3. Exact strictly-unfused per-lane complex rotation across all 16 lanes `i : Fin 16`:
   - `x0'[i] = sub32 (mul32 x0[i] c[i]) (mul32 x1[i] s[i])`
   - `x1'[i] = add32 (mul32 x0[i] s[i]) (mul32 x1[i] c[i])`
   (NO FMA contraction, obeying `AsIf.RoPE.rope_fma_vs_mulsub_counterexample`!).
4. Exact bridge to `AsIf.RoPE.ropePair .binary32 AsIf.RoPE.qnan32` for all finite
   non-overflowing binary32 inputs.
-/

namespace AsIf.X86.RoPE

open AsIf AsIf.X86 AsIf.X86.ISA AsIf.X86.ISA.FloatOps
open AsIf.Format AsIf.IEEE754 AsIf.RoPE

/-- Exact 76-byte `.text` section of `as_if_rope16_avx512` (`build/rope-x86_64.o`,
SHA-256 `2f012f0361cf2d632e5f9b3c9ecb040cf7f7f5312361be96abb1a70c0899a701`). -/
def bytesRope16 : Code :=
  [ 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x07, 0x62, 0xf1,
    0x7c, 0x48, 0x10, 0x0e, 0x62, 0xf1, 0x7c, 0x48,
    0x10, 0x12, 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x19,
    0x62, 0xf1, 0x7c, 0x48, 0x59, 0xe2, 0x62, 0xf1,
    0x74, 0x48, 0x59, 0xeb, 0x62, 0xf1, 0x5c, 0x48,
    0x5c, 0xe5, 0x62, 0xf1, 0x7c, 0x48, 0x59, 0xeb,
    0x62, 0xf1, 0x74, 0x48, 0x59, 0xf2, 0x62, 0xf1,
    0x54, 0x48, 0x58, 0xee, 0x62, 0xf1, 0x7c, 0x48,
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
    .vfp32 .sub z4 k0 false z4 (.reg z5),
    .vfp32 .mul z5 k0 false z0 (.reg z3),
    .vfp32 .mul z6 k0 false z1 (.reg z2),
    .vfp32 .add z5 k0 false z5 (.reg z6),
    .vmovStore32 (addrOf rdi) k0 z4,
    .vmovStore32 (addrOf rsi) k0 z5,
    .vzeroupper ]

/-- Kernel-checked decoding of all 76 bytes of `as_if_rope16_avx512`. -/
theorem decode_rope16 : decodeAt bytesRope16 0 = some (ops, .ret) := by decide +kernel

/-- Strictly unfused per-lane x86-64 AVX-512F RoPE complex rotation. -/
def ropePairX86 (x0 x1 c s : DWord) : DWord × DWord :=
  (sub32 (mul32 x0 c) (mul32 x1 s),
   add32 (mul32 x0 s) (mul32 x1 c))

private theorem evalAddr_addrOf (s : Machine) (r : Reg) : evalAddr s (addrOf r) = s.reg r := by
  simp [evalAddr, addrOf]

private theorem eval_ops_summary (s : Machine) :
    let e := eval s ops
    let vx0 : Fin 16 → DWord := fun i => readD s.mem ((s.reg rdi).toNat + 4 * i.val)
    let vx1 : Fin 16 → DWord := fun i => readD s.mem ((s.reg rsi).toNat + 4 * i.val)
    let vc  : Fin 16 → DWord := fun i => readD s.mem ((s.reg rdx).toNat + 4 * i.val)
    let vs  : Fin 16 → DWord := fun i => readD s.mem ((s.reg rcx).toNat + 4 * i.val)
    let out0 : ZVal := fun i => (ropePairX86 (vx0 i) (vx1 i) (vc i) (vs i)).1
    let out1 : ZVal := fun i => (ropePairX86 (vx0 i) (vx1 i) (vc i) (vs i)).2
    (∀ reg : Reg, e.reg reg = s.reg reg) ∧
    e.mxcsr = s.mxcsr ∧
    e.mem = writeZMM (writeZMM s.mem (s.reg rdi).toNat out0) (s.reg rsi).toNat out1 := by
  dsimp only
  simp [ops, eval, ISA.step, evalAddr_addrOf, evalVecSrc, applyMask32, maskActive,
    fpBin32, writeZMMMasked32, writeZMM, Machine.putZMM, ropePairX86,
    k0, z0, z1, z2, z3, z4, z5, z6, rdi, rsi, rdx, rcx]

private theorem read_finite {w : DWord} (h : w.toNat % 0x80000000 < 0x7f800000) :
    ∃ v z, AsIf.Fused.read .binary32 w.toNat = .finite v z := by
  unfold AsIf.Fused.read Format.binary32
  dsimp only
  have h1 : ¬ (0x7f800000 < w.toNat % 0x80000000) := by omega
  have h2 : ¬ (w.toNat % 0x80000000 = 0x7f800000) := by omega
  simp only [h1, h2, ↓reduceIte]
  exact ⟨_, _, rfl⟩

private theorem finite_write_lt (v : Int) (z : Bool) (nan : Nat) :
    AsIf.Fused.write .binary32 .nearest nan (.finite v z) < 2 ^ 32 := by
  unfold AsIf.Fused.write Format.pack
  have hd : 0 < 2 ^ Format.binary32.q := Nat.pow_pos (by decide)
  have hmag : ∀ s, AsIf.Fused.magnitude .binary32 .nearest s v.natAbs =
      IEEE754.roundMag .binary32 .rn s (2 ^ Format.binary32.q) v.natAbs := fun _ => rfl
  have hbd := IEEE754.roundMag_bound .binary32 .rn (AsIf.Fused.negative v z) hd v.natAbs
  have hinf : Format.binary32.inf = 0x7f800000 := rfl
  have hsign : Format.binary32.sign = 0x80000000 := rfl
  cases hneg : AsIf.Fused.negative v z <;> simp only [hneg, hmag] at hbd ⊢ <;> simp <;> omega

private theorem mul32_toNat_eq_ieee {a b : DWord}
    (ha : a.toNat % 0x80000000 < 0x7f800000) (hb : b.toNat % 0x80000000 < 0x7f800000) :
    (mul32 a b).toNat = IEEE754.fmul .binary32 .rn AsIf.RoPE.qnan32 a.toNat b.toNat := by
  rcases read_finite ha with ⟨va, za, hra⟩
  rcases read_finite hb with ⟨vb, zb, hrb⟩
  unfold mul32 FloatOps.fmul IEEE754.fmul IEEE754.writeMode
  rw [hra, hrb]
  simp only [AsIf.Fused.Exact.mul]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (finite_write_lt _ _ _)]
  rfl

private theorem add32_toNat_eq_ieee {a b : DWord}
    (ha : a.toNat % 0x80000000 < 0x7f800000) (hb : b.toNat % 0x80000000 < 0x7f800000) :
    (add32 a b).toNat = IEEE754.fadd .binary32 .rn AsIf.RoPE.qnan32 a.toNat b.toNat := by
  rcases read_finite ha with ⟨va, za, hra⟩
  rcases read_finite hb with ⟨vb, zb, hrb⟩
  unfold add32 FloatOps.fadd IEEE754.fadd IEEE754.writeMode IEEE754.addExact
  rw [hra, hrb]
  simp only [AsIf.Fused.Exact.add, AsIf.Fused.Exact.scale]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (finite_write_lt _ _ _)]
  rfl

private theorem sub32_toNat_eq_ieee {a b : DWord}
    (ha : a.toNat % 0x80000000 < 0x7f800000) (hb : b.toNat % 0x80000000 < 0x7f800000) :
    (sub32 a b).toNat = IEEE754.fsub .binary32 .rn AsIf.RoPE.qnan32 a.toNat b.toNat := by
  have hbneg_lt : (FloatOps.fneg .binary32 b.toNat) % 0x80000000 < 0x7f800000 := by
    unfold FloatOps.fneg Format.binary32
    dsimp only
    have hxor : (b.toNat ^^^ 0x80000000) % 0x80000000 = b.toNat % 0x80000000 := by
      change (b.toNat ^^^ 2 ^ 31) % 2 ^ 31 = b.toNat % 2 ^ 31
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_two_pow]
      by_cases hi : i < 31
      · have hne : 31 ≠ i := by omega
        simp [hi, hne]
      · simp [hi]
    rw [hxor]; exact hb
  have hneg_read : ∃ vb zb, AsIf.Fused.read .binary32 (FloatOps.fneg .binary32 b.toNat) = .finite vb zb := by
    have h1 : ¬ (Format.binary32.inf < (FloatOps.fneg .binary32 b.toNat) % Format.binary32.sign) := by
      change ¬ (0x7f800000 < (FloatOps.fneg .binary32 b.toNat) % 0x80000000); omega
    have h2 : ¬ ((FloatOps.fneg .binary32 b.toNat) % Format.binary32.sign = Format.binary32.inf) := by
      change ¬ ((FloatOps.fneg .binary32 b.toNat) % 0x80000000 = 0x7f800000); omega
    unfold AsIf.Fused.read
    simp only [h1, h2, ↓reduceIte]
    exact ⟨_, _, rfl⟩
  rcases read_finite ha with ⟨va, za, hra⟩
  rcases hneg_read with ⟨vb, zb, hrb⟩
  unfold sub32 FloatOps.fsub IEEE754.fsub IEEE754.writeMode IEEE754.addExact
  change (BitVec.ofNat 32 (AsIf.Fused.write .binary32 .nearest
      (nan2 .binary32 qbit32 FloatOps.qnan32 a.toNat b.toNat)
      (((AsIf.Fused.read .binary32 a.toNat).add .nearest
        (AsIf.Fused.read .binary32 (FloatOps.fneg .binary32 b.toNat))).scale Format.binary32.q))).toNat =
    AsIf.Fused.write .binary32 .nearest AsIf.RoPE.qnan32
      (((AsIf.Fused.read .binary32 a.toNat).add .nearest
        (AsIf.Fused.read .binary32 (FloatOps.fneg .binary32 b.toNat))).scale Format.binary32.q)
  rw [hra, hrb]
  simp only [AsIf.Fused.Exact.add, AsIf.Fused.Exact.scale]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (finite_write_lt _ _ _)]
  rfl

/-- Bridge from decoded x86-64 AVX-512F machine-code lane semantics to `AsIf.RoPE.ropePair`. -/
theorem ropePairX86_eq_spec (x0 x1 c s : DWord)
    (hx0 : x0.toNat % 0x80000000 < 0x7f800000)
    (hx1 : x1.toNat % 0x80000000 < 0x7f800000)
    (hc  : c.toNat  % 0x80000000 < 0x7f800000)
    (hs  : s.toNat  % 0x80000000 < 0x7f800000)
    (hm0c : (mul32 x0 c).toNat % 0x80000000 < 0x7f800000)
    (hm1s : (mul32 x1 s).toNat % 0x80000000 < 0x7f800000)
    (hm0s : (mul32 x0 s).toNat % 0x80000000 < 0x7f800000)
    (hm1c : (mul32 x1 c).toNat % 0x80000000 < 0x7f800000) :
    ((ropePairX86 x0 x1 c s).1.toNat, (ropePairX86 x0 x1 c s).2.toNat) =
    AsIf.RoPE.ropePair .binary32 AsIf.RoPE.qnan32 x0.toNat x1.toNat c.toNat s.toNat := by
  unfold ropePairX86 AsIf.RoPE.ropePair
  dsimp only
  rw [sub32_toNat_eq_ieee hm0c hm1s, add32_toNat_eq_ieee hm0s hm1c,
      mul32_toNat_eq_ieee hx0 hc, mul32_toNat_eq_ieee hx1 hs,
      mul32_toNat_eq_ieee hx0 hs, mul32_toNat_eq_ieee hx1 hc]

/-- **End-to-End Raw-ELF Machine-Code Theorem for `as_if_rope16_avx512` (76 B ELF `.text`)**:
Executing all 76 decoded Zen 5 AVX-512F ELF bytes on disjoint 64-byte `(x0, x1)` buffers
and cosine/sine tables `(c, s)`:
1. Terminates cleanly obeying the System V AMD64 ABI (`Core.Returns`).
2. Writes ONLY `[x0, x0+64)` and `[x1, x1+64)` (all other memory preserved).
3. Updates every lane `i : Fin 16` in-place to the exact non-contracted `ropePairX86`. -/
theorem rope16_avx512_correct {p : Permissions} {s : Machine}
    (hpx0_r : ∀ i : Fin 16, p.read ((s.reg rdi).toNat + 4 * i.val) 4)
    (hpx0_w : ∀ i : Fin 16, p.write ((s.reg rdi).toNat + 4 * i.val) 4)
    (hpx1_r : ∀ i : Fin 16, p.read ((s.reg rsi).toNat + 4 * i.val) 4)
    (hpx1_w : ∀ i : Fin 16, p.write ((s.reg rsi).toNat + 4 * i.val) 4)
    (hpc    : ∀ i : Fin 16, p.read ((s.reg rdx).toNat + 4 * i.val) 4)
    (hps    : ∀ i : Fin 16, p.read ((s.reg rcx).toNat + 4 * i.val) 4)
    (hpstk  : p.stack (s.reg rsp).toNat)
    (hdisj01 : (s.reg rdi).toNat + 64 ≤ (s.reg rsi).toNat ∨ (s.reg rsi).toNat + 64 ≤ (s.reg rdi).toNat)
    (hdisj0s : (s.reg rdi).toNat + 64 ≤ (s.reg rsp).toNat ∨ (s.reg rsp).toNat + 8 ≤ (s.reg rdi).toNat)
    (hdisj1s : (s.reg rsi).toNat + 64 ≤ (s.reg rsp).toNat ∨ (s.reg rsp).toNat + 8 ≤ (s.reg rsi).toNat) :
    ∃ t, ISA.Run p bytesRope16 0 s t ∧
      Returns s.toCore t.toCore ∧
      (∀ a, ¬ ((s.reg rdi).toNat ≤ a ∧ a < (s.reg rdi).toNat + 64) →
            ¬ ((s.reg rsi).toNat ≤ a ∧ a < (s.reg rsi).toNat + 64) →
            t.mem a = s.mem a) ∧
      (∀ i : Fin 16,
        let pair := ropePairX86
          (readD s.mem ((s.reg rdi).toNat + 4 * i.val))
          (readD s.mem ((s.reg rsi).toNat + 4 * i.val))
          (readD s.mem ((s.reg rdx).toNat + 4 * i.val))
          (readD s.mem ((s.reg rcx).toNat + 4 * i.val))
        readD t.mem ((s.reg rdi).toNat + 4 * i.val) = pair.1 ∧
        readD t.mem ((s.reg rsi).toNat + 4 * i.val) = pair.2) := by
  have hsafe : Safe p s ops := by
    simp only [ops, Safe, Allowed, AllowedSrc, evalAddr_addrOf, ISA.step, maskActive,
      putZMM_reg, ↓reduceIte]
    exact ⟨fun i _ => hpx0_r i, fun i _ => hpx1_r i, fun i _ => hpc i, fun i _ => hps i,
      trivial, trivial, trivial, trivial, trivial, trivial,
      fun i _ => hpx0_w i, fun i _ => hpx1_w i, trivial, trivial⟩
  have ⟨hreg, hmxcsr, hmem⟩ := eval_ops_summary s
  have hrsp : (eval s ops).reg rsp = s.reg rsp := hreg rsp
  have hstk' : p.stack ((eval s ops).reg rsp).toNat := by rwa [hrsp]
  refine ⟨{ eval s ops with toCore := (eval s ops).toCore.ret },
    ISA.Run.ret decode_rope16 hsafe hstk', ?_, ?_, ?_⟩
  · have hmem_stk : readLE (eval s ops).mem (s.reg rsp).toNat 8 = readLE s.mem (s.reg rsp).toNat 8 := by
      rw [hmem, readLE_writeZMM_disjoint hdisj1s, readLE_writeZMM_disjoint hdisj0s]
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
    have hdisj_i : (s.reg rsi).toNat + 64 ≤ (s.reg rdi).toNat + 4 * i.val ∨
        ((s.reg rdi).toNat + 4 * i.val) + 4 ≤ (s.reg rsi).toNat := by omega
    refine ⟨?_, ?_⟩
    · change readD (eval s ops).mem ((s.reg rdi).toNat + 4 * i.val) = _
      rw [hmem]
      have hskip : readLE (writeZMM (writeZMM s.mem (s.reg rdi).toNat (fun j : Fin 16 =>
            (ropePairX86 (readD s.mem ((s.reg rdi).toNat + 4 * j.val))
              (readD s.mem ((s.reg rsi).toNat + 4 * j.val))
              (readD s.mem ((s.reg rdx).toNat + 4 * j.val))
              (readD s.mem ((s.reg rcx).toNat + 4 * j.val))).1))
          (s.reg rsi).toNat (fun j : Fin 16 =>
            (ropePairX86 (readD s.mem ((s.reg rdi).toNat + 4 * j.val))
              (readD s.mem ((s.reg rsi).toNat + 4 * j.val))
              (readD s.mem ((s.reg rdx).toNat + 4 * j.val))
              (readD s.mem ((s.reg rcx).toNat + 4 * j.val))).2))
          ((s.reg rdi).toNat + 4 * i.val) 4 =
        readLE (writeZMM s.mem (s.reg rdi).toNat (fun j : Fin 16 =>
            (ropePairX86 (readD s.mem ((s.reg rdi).toNat + 4 * j.val))
              (readD s.mem ((s.reg rsi).toNat + 4 * j.val))
              (readD s.mem ((s.reg rdx).toNat + 4 * j.val))
              (readD s.mem ((s.reg rcx).toNat + 4 * j.val))).1))
          ((s.reg rdi).toNat + 4 * i.val) 4 :=
        readLE_writeZMM_disjoint hdisj_i
      have hread_skip : readD (writeZMM (writeZMM s.mem (s.reg rdi).toNat (fun j : Fin 16 =>
            (ropePairX86 (readD s.mem ((s.reg rdi).toNat + 4 * j.val))
              (readD s.mem ((s.reg rsi).toNat + 4 * j.val))
              (readD s.mem ((s.reg rdx).toNat + 4 * j.val))
              (readD s.mem ((s.reg rcx).toNat + 4 * j.val))).1))
          (s.reg rsi).toNat (fun j : Fin 16 =>
            (ropePairX86 (readD s.mem ((s.reg rdi).toNat + 4 * j.val))
              (readD s.mem ((s.reg rsi).toNat + 4 * j.val))
              (readD s.mem ((s.reg rdx).toNat + 4 * j.val))
              (readD s.mem ((s.reg rcx).toNat + 4 * j.val))).2))
          ((s.reg rdi).toNat + 4 * i.val) =
        readD (writeZMM s.mem (s.reg rdi).toNat (fun j : Fin 16 =>
            (ropePairX86 (readD s.mem ((s.reg rdi).toNat + 4 * j.val))
              (readD s.mem ((s.reg rsi).toNat + 4 * j.val))
              (readD s.mem ((s.reg rdx).toNat + 4 * j.val))
              (readD s.mem ((s.reg rcx).toNat + 4 * j.val))).1))
          ((s.reg rdi).toNat + 4 * i.val) :=
        congrArg (BitVec.ofNat 32) hskip
      rw [hread_skip, readD_writeZMM]
    · change readD (eval s ops).mem ((s.reg rsi).toNat + 4 * i.val) = _
      rw [hmem, readD_writeZMM]

end AsIf.X86.RoPE
