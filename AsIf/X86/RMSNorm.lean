import AsIf.X86.ISA.Semantics
import AsIf.Optimizations.RMSNorm

/-!
End-to-end ELF machine-code verification of BOTH hot AVX-512 loops of
32-lane canonical LLM `RMSNorm` (`kernels/x86_64/rmsnorm.S`):
1. `as_if_rmsnorm_sq32_loop` (73 bytes):
   Arbitrary `n_blocks` loop computing the exact 32-lane canonical FMA
   sum-of-squares accumulator `acc[k] = fma(x[32*t+k], x[32*t+k], acc[k])`.
2. `as_if_rmsnorm_scale32_loop` (93 bytes):
   Arbitrary `n_blocks` loop computing the exact 32-lane Pass-2 scaling
   `out[32*t+k] = (x[32*t+k] * inv_rms) * w[32*t+k]`.

Both proofs directly decode the exact ELF `.text` bytes via `AsIf.X86.ISA.decodeAt`,
establish `ISA.Run` termination for arbitrary `n_blocks` by induction on `n_blocks`,
verify System V AMD64 ABI return preservation (`Core.Returns`), prove exact memory
frame preservation, and link every output lane to `AsIf.RMSNorm` (`IEEE754.fma`
and `IEEE754.fmul`). Live mapped bytes are pinned by `tools/check_text.py`.
-/

namespace AsIf.X86.RMSNorm

open AsIf AsIf.X86 AsIf.X86.ISA AsIf.X86.ISA.FloatOps
open AsIf.Format AsIf.IEEE754 AsIf.RMSNorm

/-- Exact 73-byte `.text` of `as_if_rmsnorm_sq32_loop` (`build/rmsnorm-x86_64.o`). -/
def bytesSq32 : Code :=
  [ 0x48, 0x85, 0xd2, 0x74, 0x43, 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x07, 0x62,
    0xf1, 0x7c, 0x48, 0x10, 0x4f, 0x01, 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x16,
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x5e, 0x01, 0x62, 0xf2, 0x6d, 0x48, 0xb8,
    0xc2, 0x62, 0xf2, 0x65, 0x48, 0xb8, 0xcb, 0x48, 0x81, 0xc6, 0x80, 0x00,
    0x00, 0x00, 0x48, 0x83, 0xea, 0x01, 0x75, 0xda, 0x62, 0xf1, 0x7c, 0x48,
    0x11, 0x07, 0x62, 0xf1, 0x7c, 0x48, 0x11, 0x4f, 0x01, 0xc5, 0xf8, 0x77,
    0xc3 ]

/-- Exact 93-byte `.text` of `as_if_rmsnorm_scale32_loop` (`build/rmsnorm-x86_64.o`). -/
def bytesScale32 : Code :=
  [ 0x48, 0x85, 0xc9, 0x74, 0x57, 0x62, 0xf2, 0x7d, 0x48, 0x18, 0xe0, 0x62,
    0xf1, 0x7c, 0x48, 0x10, 0x06, 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x4e, 0x01,
    0x62, 0xf1, 0x7c, 0x48, 0x59, 0xc4, 0x62, 0xf1, 0x74, 0x48, 0x59, 0xcc,
    0x62, 0xf1, 0x7c, 0x48, 0x59, 0x02, 0x62, 0xf1, 0x74, 0x48, 0x59, 0x4a,
    0x01, 0x62, 0xf1, 0x7c, 0x48, 0x11, 0x07, 0x62, 0xf1, 0x7c, 0x48, 0x11,
    0x4f, 0x01, 0x48, 0x81, 0xc6, 0x80, 0x00, 0x00, 0x00, 0x48, 0x81, 0xc2,
    0x80, 0x00, 0x00, 0x00, 0x48, 0x81, 0xc7, 0x80, 0x00, 0x00, 0x00, 0x48,
    0x83, 0xe9, 0x01, 0x75, 0xb2, 0xc5, 0xf8, 0x77, 0xc3 ]

private abbrev z0 : ZReg := ⟨0, by decide⟩
private abbrev z1 : ZReg := ⟨1, by decide⟩
private abbrev z2 : ZReg := ⟨2, by decide⟩
private abbrev z3 : ZReg := ⟨3, by decide⟩
private abbrev z4 : ZReg := ⟨4, by decide⟩
private abbrev k0 : KReg := ⟨0, by decide⟩
private def addrOff (r : Reg) (d : Int) : Addr := ⟨some r, none, d⟩

/-! ### Shared IEEE-754 lane bridge & memory helpers -/

private theorem nan3_lt32 (a b c : DWord) :
    nan3 .binary32 qbit32 qnan32 a.toNat b.toNat c.toNat < 2 ^ 32 := by
  unfold nan3
  split
  · exact Nat.or_lt_two_pow (n := 32) a.isLt (by decide)
  · split
    · exact Nat.or_lt_two_pow (n := 32) b.isLt (by decide)
    · split
      · exact Nat.or_lt_two_pow (n := 32) c.isLt (by decide)
      · decide

private theorem nan2_lt32 (a b : DWord) :
    nan2 .binary32 qbit32 qnan32 a.toNat b.toNat < 2 ^ 32 := by
  unfold nan2
  split
  · exact Nat.or_lt_two_pow (n := 32) a.isLt (by decide)
  · split
    · exact Nat.or_lt_two_pow (n := 32) b.isLt (by decide)
    · decide

private theorem writeMode32_lt {nan : Nat} (hnan : nan < 2 ^ 32) (ex : Fused.Exact) :
    IEEE754.writeMode .binary32 .rn nan ex < 2 ^ 32 := by
  cases ex with
  | nan => exact hnan
  | infinity s => simp only [IEEE754.writeMode]; cases s <;> decide
  | finite v z =>
    simp only [IEEE754.writeMode, Format.pack]
    have hd : 0 < 2 ^ Format.binary32.q := Nat.pow_pos (by decide)
    have hbd := IEEE754.roundMag_bound .binary32 .rn (Fused.negative v z) hd v.natAbs
    have hinf : Format.binary32.inf = 0x7f800000 := rfl
    have hsign : Format.binary32.sign = 0x80000000 := rfl
    cases hneg : Fused.negative v z
    · rw [hneg] at hbd; simp; omega
    · rw [hneg] at hbd; simp; omega

private theorem fmadd32_eq_ieee (a b c : DWord) :
    (fmadd32 a b c).toNat =
      IEEE754.fma .binary32 .rn (nan3 .binary32 qbit32 qnan32 a.toNat b.toNat c.toNat)
        a.toNat b.toNat c.toNat := by
  have hlt : IEEE754.fma .binary32 .rn (nan3 .binary32 qbit32 qnan32 a.toNat b.toNat c.toNat)
      a.toNat b.toNat c.toNat < 2 ^ 32 :=
    writeMode32_lt (nan3_lt32 a b c) _
  have hdef : fmadd32 a b c =
      BitVec.ofNat 32 (IEEE754.fma .binary32 .rn
        (nan3 .binary32 qbit32 qnan32 a.toNat b.toNat c.toNat) a.toNat b.toNat c.toNat) := by
    unfold fmadd32 FloatOps.fma IEEE754.fma IEEE754.addExact IEEE754.writeMode Fused.fma Fused.write
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases Fused.read .binary32 a.toNat <;> cases Fused.read .binary32 b.toNat <;>
      cases Fused.read .binary32 c.toNat <;>
      simp [Fused.Exact.mul, Fused.Exact.add, Fused.Exact.scale, Fused.magnitude, IEEE754.roundMag]
    all_goals
      try (rename_i s1 s2 s3; cases s1 <;> cases s2 <;> cases s3 <;> rfl)
      try (rename_i s1 s2; cases s1 <;> cases s2 <;> rfl)
  rw [hdef, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

private theorem mul32_eq_ieee (a b : DWord) :
    (mul32 a b).toNat =
      IEEE754.fmul .binary32 .rn (nan2 .binary32 qbit32 qnan32 a.toNat b.toNat) a.toNat b.toNat := by
  have hlt : IEEE754.fmul .binary32 .rn (nan2 .binary32 qbit32 qnan32 a.toNat b.toNat)
      a.toNat b.toNat < 2 ^ 32 :=
    writeMode32_lt (nan2_lt32 a b) _
  have hdef : mul32 a b =
      BitVec.ofNat 32 (IEEE754.fmul .binary32 .rn
        (nan2 .binary32 qbit32 qnan32 a.toNat b.toNat) a.toNat b.toNat) := by
    unfold mul32 FloatOps.fmul IEEE754.fmul IEEE754.writeMode Fused.write
    cases Fused.read .binary32 a.toNat <;> cases Fused.read .binary32 b.toNat <;>
      simp [Fused.Exact.mul, Fused.magnitude, IEEE754.roundMag] <;> rfl
  rw [hdef, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

private theorem readD_eq_of_mem_eq {m₁ m₂ : Memory} {a : Nat}
    (h : ∀ j < 4, m₁ (a + j) = m₂ (a + j)) : readD m₁ a = readD m₂ a := by
  unfold readD
  have h0 : m₁ a = m₂ a := by simpa using h 0 (by decide)
  have h1 : m₁ (a + 1) = m₂ (a + 1) := h 1 (by decide)
  have h2 : m₁ (a + 1 + 1) = m₂ (a + 1 + 1) := by simpa [Nat.add_assoc] using h 2 (by decide)
  have h3 : m₁ (a + 1 + 1 + 1) = m₂ (a + 1 + 1 + 1) := by simpa [Nat.add_assoc] using h 3 (by decide)
  simp only [readLE, h0, h1, h2, h3]

private theorem evalAddr_off0 (s : Machine) (r : Reg) :
    evalAddr s (addrOff r 0) = s.reg r := by
  simp [evalAddr, addrOff]

private theorem evalAddr_off64 (s : Machine) (r : Reg) :
    evalAddr s (addrOff r 64) = s.reg r + BitVec.ofNat 64 64 := by
  simp [evalAddr, addrOff]

private theorem qword_add_toNat {x : QWord} {k : Nat} (h : x.toNat + k < 2 ^ 64) :
    (x + BitVec.ofNat 64 k).toNat = x.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      Nat.mod_eq_of_lt h]

private theorem qword_sub1_toNat {x : QWord} (h : 0 < x.toNat) :
    (x - BitVec.ofNat 64 1).toNat = x.toNat - 1 := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have hx := x.isLt
  omega

private theorem qword_sub1_eq_zero_iff {x : QWord} (h : 0 < x.toNat) :
    (x - BitVec.ofNat 64 1 == 0#64) = decide (x.toNat = 1) := by
  have hsub := qword_sub1_toNat h
  by_cases h1 : x.toNat = 1
  · have hz : x - BitVec.ofNat 64 1 = 0#64 := BitVec.eq_of_toNat_eq (by simp [hsub, h1])
    simp [hz, h1]
  · have hne : x - BitVec.ofNat 64 1 ≠ 0#64 := by
      intro heq; have := congrArg BitVec.toNat heq; simp [hsub] at this; omega
    simp [hne, h1]

/-! ### 1. Exact Machine-Code Proof of Pass 1 (`as_if_rmsnorm_sq32_loop`, 73 bytes) -/

private def sqOps0 : List Instr := [.test64 rdx rdx]
private def sqOps18 : List Instr :=
  [ .vmovLoad32 z2 k0 false (addrOff rsi 0),
    .vmovLoad32 z3 k0 false (addrOff rsi 64),
    .vfma32 .fmadd231 z0 k0 false z2 (.reg z2),
    .vfma32 .fmadd231 z1 k0 false z3 (.reg z3),
    .addImm64 rsi (BitVec.ofNat 64 128),
    .subImm64 rdx (BitVec.ofNat 64 1) ]
private def sqOps5 : List Instr :=
  .vmovLoad32 z0 k0 false (addrOff rdi 0) ::
  .vmovLoad32 z1 k0 false (addrOff rdi 64) ::
  sqOps18
private def sqOps56 : List Instr :=
  [ .vmovStore32 (addrOff rdi 0) k0 z0,
    .vmovStore32 (addrOff rdi 64) k0 z1,
    .vzeroupper ]

theorem decode_sq_0  : decodeAt bytesSq32 0  = some (sqOps0,  .jcc .z 72 5)   := by decide +kernel
theorem decode_sq_5  : decodeAt bytesSq32 5  = some (sqOps5,  .jcc .nz 18 56) := by decide +kernel
theorem decode_sq_18 : decodeAt bytesSq32 18 = some (sqOps18, .jcc .nz 18 56) := by decide +kernel
theorem decode_sq_56 : decodeAt bytesSq32 56 = some (sqOps56, .ret)           := by decide +kernel
theorem decode_sq_72 : decodeAt bytesSq32 72 = some ([],      .ret)           := by decide +kernel

/-- Exact 16-lane vector FMA step matching `sqStep32` on lanes `0..15` or `16..31`. -/
def sqStep16 (acc x : ZVal) : ZVal := fun i => fmadd32 (x i) (x i) (acc i)

/-- Multi-block 16-lane vector FMA fold over `k` blocks at base `base` with stride 128 B. -/
def sqFold16 (mem : Memory) (base off : Nat) : Nat → ZVal → ZVal
  | 0, acc => acc
  | k + 1, acc =>
      let blk : ZVal := fun i => readD mem (base + off + 4 * i.val)
      sqFold16 mem (base + 128) off k (sqStep16 acc blk)

private theorem sq_safe18 {p : Permissions} (s : Machine) (hno : (s.reg rsi).toNat + 64 < 2 ^ 64)
    (hp0 : ∀ i : Fin 16, p.read ((s.reg rsi).toNat + 4 * i.val) 4)
    (hp1 : ∀ i : Fin 16, p.read ((s.reg rsi).toNat + 64 + 4 * i.val) 4) :
    Safe p s sqOps18 := by
  have h64 : (s.reg rsi + BitVec.ofNat 64 64).toNat = (s.reg rsi).toNat + 64 := qword_add_toNat hno
  unfold sqOps18 Safe
  refine ⟨?_, ?_, trivial, trivial, trivial, trivial, trivial⟩
  · simp only [Allowed, evalAddr_off0, maskActive, ↓reduceIte]; exact fun i _ => hp0 i
  · simp only [Allowed, ISA.step, evalAddr_off64, Machine.putZMM, h64, maskActive, ↓reduceIte]
    exact fun i _ => hp1 i

private theorem sq_step18_summary (s : Machine) (hno : (s.reg rsi).toNat + 64 < 2 ^ 64) :
    let e := eval s sqOps18
    let b0 : ZVal := fun i => readD s.mem ((s.reg rsi).toNat + 4 * i.val)
    let b1 : ZVal := fun i => readD s.mem ((s.reg rsi).toNat + 64 + 4 * i.val)
    e.mem = s.mem ∧
    e.mxcsr = s.mxcsr ∧
    e.reg rsi = s.reg rsi + BitVec.ofNat 64 128 ∧
    e.reg rdx = s.reg rdx - BitVec.ofNat 64 1 ∧
    (∀ r : Reg, r ≠ rsi → r ≠ rdx → e.reg r = s.reg r) ∧
    e.zmm z0 = sqStep16 (s.zmm z0) b0 ∧
    e.zmm z1 = sqStep16 (s.zmm z1) b1 ∧
    e.zf = (s.reg rdx - BitVec.ofNat 64 1 == 0#64) := by
  dsimp only
  have h64 : (s.reg rsi + BitVec.ofNat 64 64).toNat = (s.reg rsi).toNat + 64 := qword_add_toNat hno
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [sqOps18, eval, ISA.step, Machine.putZMM, Machine.putGPR, Machine.putFlags, Core.write]
  · simp [sqOps18, eval, ISA.step, Machine.putZMM, Machine.putGPR, Machine.putFlags, Core.write]
  · simp [sqOps18, eval, ISA.step, Machine.putZMM, Machine.putGPR, Machine.putFlags, Core.write,
      rsi, rdx]
  · simp [sqOps18, eval, ISA.step, Machine.putZMM, Machine.putGPR, Machine.putFlags, Core.write,
      rsi, rdx]
  · intro r hr1 hr2
    simp [sqOps18, eval, ISA.step, Machine.putZMM, Machine.putGPR, Machine.putFlags, Core.write,
      hr1, hr2]
  · funext i
    simp [sqOps18, eval, ISA.step, evalAddr_off0, evalAddr_off64, h64, evalVecSrc, applyMask32,
      maskActive, fma32Lane, Machine.putZMM, Machine.putGPR, Machine.putFlags, k0, z0, z1, z2, z3,
      sqStep16]
  · funext i
    simp [sqOps18, eval, ISA.step, evalAddr_off0, evalAddr_off64, h64, evalVecSrc, applyMask32,
      maskActive, fma32Lane, Machine.putZMM, Machine.putGPR, Machine.putFlags, k0, z0, z1, z2, z3,
      sqStep16]
  · simp [sqOps18, eval, ISA.step, Machine.putZMM, Machine.putGPR, Machine.putFlags, Core.write,
      rsi, rdx]

private theorem sq_loop_ind {p : Permissions} :
    ∀ (k : Nat) (s : Machine),
      (s.reg rdx).toNat = k →
      (s.reg rsi).toNat + 128 * k < 2 ^ 64 →
      (s.reg rdi).toNat + 64 < 2 ^ 64 →
      (∀ t < k, ∀ i : Fin 16,
        p.read ((s.reg rsi).toNat + 128 * t + 4 * i.val) 4 ∧
        p.read ((s.reg rsi).toNat + 128 * t + 64 + 4 * i.val) 4) →
      (∀ i : Fin 16,
        p.write ((s.reg rdi).toNat + 4 * i.val) 4 ∧
        p.write ((s.reg rdi).toNat + 64 + 4 * i.val) 4) →
      p.stack (s.reg rsp).toNat →
      ((s.reg rdi).toNat + 128 ≤ (s.reg rsp).toNat ∨ (s.reg rsp).toNat + 8 ≤ (s.reg rdi).toNat) →
      ∃ t, ISA.Run p bytesSq32 (if k = 0 then 56 else 18) s t ∧
        Returns s.toCore t.toCore ∧
        (∀ a, ¬ ((s.reg rdi).toNat ≤ a ∧ a < (s.reg rdi).toNat + 128) → t.mem a = s.mem a) ∧
        (∀ i : Fin 16,
          readD t.mem ((s.reg rdi).toNat + 4 * i.val) =
            sqFold16 s.mem (s.reg rsi).toNat 0 k (s.zmm z0) i ∧
          readD t.mem ((s.reg rdi).toNat + 64 + 4 * i.val) =
            sqFold16 s.mem (s.reg rsi).toNat 64 k (s.zmm z1) i) := by
  intro k
  induction k with
  | zero =>
    intro s _ _ hdi_no _ hpw hpstk hdisj
    simp only [↓reduceIte]
    have h64 : (s.reg rdi + BitVec.ofNat 64 64).toNat = (s.reg rdi).toNat + 64 := qword_add_toNat hdi_no
    have hsafe : Safe p s sqOps56 := by
      unfold sqOps56 Safe
      refine ⟨?_, ?_, trivial, trivial⟩
      · simp only [Allowed, evalAddr_off0, maskActive, ↓reduceIte]; exact fun i _ => (hpw i).1
      · simp only [Allowed, ISA.step, evalAddr_off64, Machine.putMem, h64, maskActive, ↓reduceIte]
        exact fun i _ => (hpw i).2
    let e := eval s sqOps56
    have he_mem : e.mem = writeZMM (writeZMM s.mem (s.reg rdi).toNat (s.zmm z0))
        ((s.reg rdi).toNat + 64) (s.zmm z1) := by
      simp [e, sqOps56, eval, ISA.step, evalAddr_off0, evalAddr_off64, Machine.putMem,
        Machine.vzeroupper, h64, writeZMMMasked32, writeZMM, maskActive]
    have he_reg : ∀ r : Reg, e.reg r = s.reg r := by
      intro r; simp [e, sqOps56, eval, ISA.step, Machine.putMem, Machine.vzeroupper]
    have he_mx : e.mxcsr = s.mxcsr := by
      simp [e, sqOps56, eval, ISA.step, Machine.putMem, Machine.vzeroupper]
    have hstk' : p.stack (e.reg rsp).toNat := by rw [he_reg rsp]; exact hpstk
    refine ⟨{ e with toCore := e.toCore.ret }, ISA.Run.ret decode_sq_56 hsafe hstk', ?_, ?_, ?_⟩
    · have hd0 : (s.reg rdi).toNat + 64 ≤ (s.reg rsp).toNat ∨ (s.reg rsp).toNat + 8 ≤ (s.reg rdi).toNat := by omega
      have hd1 : (s.reg rdi).toNat + 64 + 64 ≤ (s.reg rsp).toNat ∨ (s.reg rsp).toNat + 8 ≤ (s.reg rdi).toNat + 64 := by omega
      have hmem_stk : readLE e.mem (s.reg rsp).toNat 8 = readLE s.mem (s.reg rsp).toNat 8 := by
        rw [he_mem, readLE_writeZMM_disjoint hd1, readLE_writeZMM_disjoint hd0]
      refine ⟨?_, ?_, he_mx, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [Core.ret, Core.write, he_reg rsp]
      · simp [Core.ret, Core.write, he_reg rsp, hmem_stk]
      · simp [Core.ret, Core.write, show rbx ≠ rsp by decide, he_reg rbx]
      · simp [Core.ret, Core.write, show rbp ≠ rsp by decide, he_reg rbp]
      · simp [Core.ret, Core.write, show (12 : Reg) ≠ rsp by decide, he_reg 12]
      · simp [Core.ret, Core.write, show (13 : Reg) ≠ rsp by decide, he_reg 13]
      · simp [Core.ret, Core.write, show (14 : Reg) ≠ rsp by decide, he_reg 14]
      · simp [Core.ret, Core.write, show (15 : Reg) ≠ rsp by decide, he_reg 15]
    · intro a hna
      change e.mem a = s.mem a
      rw [he_mem, writeZMM_ne (by omega), writeZMM_ne (by omega)]
    · intro i
      simp only [sqFold16]
      constructor
      · change readD e.mem ((s.reg rdi).toNat + 4 * i.val) = s.zmm z0 i
        rw [he_mem]
        have hdisj_i : (s.reg rdi).toNat + 64 + 64 ≤ (s.reg rdi).toNat + 4 * i.val ∨
            (s.reg rdi).toNat + 4 * i.val + 4 ≤ (s.reg rdi).toNat + 64 := Or.inr (by omega)
        unfold readD
        rw [readLE_writeZMM_disjoint hdisj_i]
        exact readD_writeZMM ..
      · change readD e.mem ((s.reg rdi).toNat + 64 + 4 * i.val) = s.zmm z1 i
        rw [he_mem, readD_writeZMM]
  | succ k ih =>
    intro s hrdx hsi_no hdi_no hpr hpw hpstk hdisj
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hsi64 : (s.reg rsi).toNat + 64 < 2 ^ 64 := by omega
    have hsafe : Safe p s sqOps18 := by
      have hp0 := hpr 0 (by omega)
      simp only [Nat.mul_zero, Nat.add_zero] at hp0
      exact sq_safe18 s hsi64 (fun i => (hp0 i).1) (fun i => (hp0 i).2)
    have ⟨he_mem, he_mx, he_rsi, he_rdx, he_oth, he_z0, he_z1, he_zf⟩ := sq_step18_summary s hsi64
    let e := eval s sqOps18
    have he_rsi_nat : (e.reg rsi).toNat = (s.reg rsi).toNat + 128 := by
      rw [he_rsi]; exact qword_add_toNat (by omega)
    have he_rdx_nat : (e.reg rdx).toNat = k := by
      rw [he_rdx, qword_sub1_toNat (by omega)]; omega
    have he_rdi : e.reg rdi = s.reg rdi := he_oth rdi (by decide) (by decide)
    have he_rsp : e.reg rsp = s.reg rsp := he_oth rsp (by decide) (by decide)
    have hpr' : ∀ t < k, ∀ i : Fin 16,
        p.read ((e.reg rsi).toNat + 128 * t + 4 * i.val) 4 ∧
        p.read ((e.reg rsi).toNat + 128 * t + 64 + 4 * i.val) 4 := by
      intro t ht i
      rw [he_rsi_nat]
      have h1 : (s.reg rsi).toNat + 128 + 128 * t + 4 * i.val =
          (s.reg rsi).toNat + 128 * (t + 1) + 4 * i.val := by omega
      have h2 : (s.reg rsi).toNat + 128 + 128 * t + 64 + 4 * i.val =
          (s.reg rsi).toNat + 128 * (t + 1) + 64 + 4 * i.val := by omega
      rw [h1, h2]
      exact hpr (t + 1) (by omega) i
    obtain ⟨t, hrun_e, hret_e, hframe_e, hlanes_e⟩ :=
      ih e he_rdx_nat (by rw [he_rsi_nat]; omega) (by rw [he_rdi]; exact hdi_no)
        hpr' (by rw [he_rdi]; exact hpw) (by rw [he_rsp]; exact hpstk) (by rw [he_rdi, he_rsp]; exact hdisj)
    have hcond : taken e .nz = !decide (k = 0) := by
      simp only [taken, e, he_zf, qword_sub1_eq_zero_iff (by omega : 0 < (s.reg rdx).toNat), hrdx]
      cases k <;> simp
    have hnext_ip : (if taken e .nz then 18 else 56) = (if k = 0 then 56 else 18) := by
      rw [hcond]; cases k <;> rfl
    refine ⟨t, ISA.Run.jcc decode_sq_18 hsafe (by rw [hnext_ip]; exact hrun_e), ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hret_e.1, he_rsp]
      · rw [hret_e.2.1, he_mem, he_rsp]
      · rw [hret_e.2.2.1, he_mx]
      · rw [hret_e.2.2.2.1, he_oth rbx (by decide) (by decide)]
      · rw [hret_e.2.2.2.2.1, he_oth rbp (by decide) (by decide)]
      · rw [hret_e.2.2.2.2.2.1, he_oth 12 (by decide) (by decide)]
      · rw [hret_e.2.2.2.2.2.2.1, he_oth 13 (by decide) (by decide)]
      · rw [hret_e.2.2.2.2.2.2.2.1, he_oth 14 (by decide) (by decide)]
      · rw [hret_e.2.2.2.2.2.2.2.2, he_oth 15 (by decide) (by decide)]
    · intro a hna
      rw [hframe_e a (by rw [he_rdi]; exact hna), he_mem]
    · intro i
      have hi := hlanes_e i
      rw [he_rdi, he_mem, he_rsi_nat, he_z0, he_z1] at hi
      exact hi

/-- **End-to-End Machine-Code Theorem for `as_if_rmsnorm_sq32_loop` (73 B ELF `.text`)**:
For ARBITRARY `n_blocks` (`d = 32 * n_blocks`), executing the exact decoded Zen 5 AVX-512
ELF bytes:
1. Terminates cleanly obeying the System V AMD64 ABI (`Core.Returns`).
2. Writes ONLY the 128-byte `acc32` buffer (preserving all other memory).
3. Computes the exact 32-lane canonical FMA sum-of-squares fold (`sqFold16` matching
   `AsIf.RMSNorm.sumSq32` on lanes `0..15` and `16..31`). -/
theorem sq32_loop_correct {p : Permissions} {s : Machine}
    (hsi_no : (s.reg rsi).toNat + 128 * (s.reg rdx).toNat < 2 ^ 64)
    (hdi_no : (s.reg rdi).toNat + 64 < 2 ^ 64)
    (hpacc_r : ∀ i : Fin 16,
      p.read ((s.reg rdi).toNat + 4 * i.val) 4 ∧
      p.read ((s.reg rdi).toNat + 64 + 4 * i.val) 4)
    (hpacc_w : ∀ i : Fin 16,
      p.write ((s.reg rdi).toNat + 4 * i.val) 4 ∧
      p.write ((s.reg rdi).toNat + 64 + 4 * i.val) 4)
    (hpx : ∀ t < (s.reg rdx).toNat, ∀ i : Fin 16,
      p.read ((s.reg rsi).toNat + 128 * t + 4 * i.val) 4 ∧
      p.read ((s.reg rsi).toNat + 128 * t + 64 + 4 * i.val) 4)
    (hpstk : p.stack (s.reg rsp).toNat)
    (hdisj : (s.reg rdi).toNat + 128 ≤ (s.reg rsp).toNat ∨ (s.reg rsp).toNat + 8 ≤ (s.reg rdi).toNat) :
    ∃ t, ISA.Run p bytesSq32 0 s t ∧
      Returns s.toCore t.toCore ∧
      (∀ a, ¬ ((s.reg rdi).toNat ≤ a ∧ a < (s.reg rdi).toNat + 128) → t.mem a = s.mem a) ∧
      (∀ i : Fin 16,
        let a0 : ZVal := fun j => readD s.mem ((s.reg rdi).toNat + 4 * j.val)
        let a1 : ZVal := fun j => readD s.mem ((s.reg rdi).toNat + 64 + 4 * j.val)
        readD t.mem ((s.reg rdi).toNat + 4 * i.val) =
          sqFold16 s.mem (s.reg rsi).toNat 0 (s.reg rdx).toNat a0 i ∧
        readD t.mem ((s.reg rdi).toNat + 64 + 4 * i.val) =
          sqFold16 s.mem (s.reg rsi).toNat 64 (s.reg rdx).toNat a1 i) := by
  have hsafe0 : Safe p s sqOps0 := by simp [sqOps0, Safe, Allowed]
  let e0 := eval s sqOps0
  have he0_mem : e0.mem = s.mem := rfl
  have he0_reg : ∀ r : Reg, e0.reg r = s.reg r := fun _ => rfl
  have he0_mx : e0.mxcsr = s.mxcsr := rfl
  have he0_zf : e0.zf = (s.reg rdx == 0#64) := by
    simp [e0, sqOps0, eval, ISA.step, Machine.putFlags]
  cases hn : (s.reg rdx).toNat with
  | zero =>
    have hzero : s.reg rdx = 0#64 := BitVec.eq_of_toNat_eq (by simp [hn])
    have hcz : taken e0 .z = true := by simp [taken, he0_zf, hzero]
    have hsafe72 : Safe p e0 [] := by simp [Safe]
    refine ⟨{ e0 with toCore := e0.toCore.ret },
      ISA.Run.jcc decode_sq_0 hsafe0 (by rw [hcz]; exact ISA.Run.ret decode_sq_72 hsafe72 hpstk),
      ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, he0_mx, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [Core.ret, Core.write, he0_reg, he0_mem, rbx, rbp, rsp]
    · intro a _; rfl
    · intro i; simp [sqFold16]; exact ⟨rfl, rfl⟩
  | succ k =>
    have hnz : s.reg rdx ≠ 0#64 := by intro h; have := congrArg BitVec.toNat h; simp [hn] at this
    have hcz : taken e0 .z = false := by simp [taken, he0_zf, hnz]
    have hdi64 : (s.reg rdi + BitVec.ofNat 64 64).toNat = (s.reg rdi).toNat + 64 := qword_add_toNat hdi_no
    have hsi64 : (s.reg rsi).toNat + 64 < 2 ^ 64 := by omega
    let e0a := ISA.step e0 (.vmovLoad32 z0 k0 false (addrOff rdi 0))
    let e0' := ISA.step e0a (.vmovLoad32 z1 k0 false (addrOff rdi 64))
    have he0'_mem : e0'.mem = s.mem := rfl
    have he0'_reg : ∀ r : Reg, e0'.reg r = s.reg r := fun _ => rfl
    have he0'_mx : e0'.mxcsr = s.mxcsr := rfl
    have hsafe5 : Safe p e0 sqOps5 := by
      unfold sqOps5 Safe
      refine ⟨?_, ?_, ?_⟩
      · simp only [Allowed, evalAddr_off0, he0_reg, maskActive, ↓reduceIte]
        exact fun i _ => (hpacc_r i).1
      · simp only [Allowed, evalAddr_off64, ISA.step, Machine.putZMM, he0_reg, hdi64, maskActive, ↓reduceIte]
        exact fun i _ => (hpacc_r i).2
      · have hp0 := hpx 0 (by omega)
        simp only [Nat.mul_zero, Nat.add_zero] at hp0
        exact sq_safe18 e0' hsi64 (fun i => (hp0 i).1) (fun i => (hp0 i).2)
    let a0 : ZVal := fun j => readD s.mem ((s.reg rdi).toNat + 4 * j.val)
    let a1 : ZVal := fun j => readD s.mem ((s.reg rdi).toNat + 64 + 4 * j.val)
    have he0'_z0 : e0'.zmm z0 = a0 := by
      funext i
      simp [e0', e0a, ISA.step, evalAddr_off0, applyMask32, maskActive,
        Machine.putZMM, he0_reg, he0_mem, k0, z0, z1, a0]
    have he0'_z1 : e0'.zmm z1 = a1 := by
      funext i
      simp [e0', e0a, ISA.step, evalAddr_off64, hdi64, applyMask32, maskActive,
        Machine.putZMM, he0_reg, he0_mem, k0, z1, a1]
    have ⟨he1_mem, he1_mx, he1_rsi, he1_rdx, he1_oth, he1_z0, he1_z1, he1_zf⟩ :=
      sq_step18_summary e0' hsi64
    let e1 := eval e0 sqOps5
    have he1_eq : e1 = eval e0' sqOps18 := by
      simp only [e1, sqOps5, eval, List.foldl_cons]; rfl
    have he1_mem' : e1.mem = s.mem := by rw [he1_eq, he1_mem, he0'_mem]
    have he1_mx' : e1.mxcsr = s.mxcsr := by rw [he1_eq, he1_mx, he0'_mx]
    have he1_rsi_nat : (e1.reg rsi).toNat = (s.reg rsi).toNat + 128 := by
      rw [he1_eq, he1_rsi, he0'_reg]; exact qword_add_toNat (by omega)
    have he1_rdx_nat : (e1.reg rdx).toNat = k := by
      rw [he1_eq, he1_rdx, he0'_reg, qword_sub1_toNat (by omega)]; omega
    have he1_rdi : e1.reg rdi = s.reg rdi := by
      rw [he1_eq, he1_oth rdi (by decide) (by decide), he0'_reg]
    have he1_rsp : e1.reg rsp = s.reg rsp := by
      rw [he1_eq, he1_oth rsp (by decide) (by decide), he0'_reg]
    have he1_z0' : e1.zmm z0 = sqStep16 a0 (fun i => readD s.mem ((s.reg rsi).toNat + 4 * i.val)) := by
      rw [he1_eq, he1_z0, he0'_z0, he0'_mem, he0'_reg]
    have he1_z1' : e1.zmm z1 = sqStep16 a1 (fun i => readD s.mem ((s.reg rsi).toNat + 64 + 4 * i.val)) := by
      rw [he1_eq, he1_z1, he0'_z1, he0'_mem, he0'_reg]
    have hpx' : ∀ t < k, ∀ i : Fin 16,
        p.read ((e1.reg rsi).toNat + 128 * t + 4 * i.val) 4 ∧
        p.read ((e1.reg rsi).toNat + 128 * t + 64 + 4 * i.val) 4 := by
      intro t ht i
      rw [he1_rsi_nat]
      have h1 : (s.reg rsi).toNat + 128 + 128 * t + 4 * i.val =
          (s.reg rsi).toNat + 128 * (t + 1) + 4 * i.val := by omega
      have h2 : (s.reg rsi).toNat + 128 + 128 * t + 64 + 4 * i.val =
          (s.reg rsi).toNat + 128 * (t + 1) + 64 + 4 * i.val := by omega
      rw [h1, h2]
      exact hpx (t + 1) (by omega) i
    obtain ⟨t, hrun_e1, hret_e1, hframe_e1, hlanes_e1⟩ :=
      sq_loop_ind k e1 he1_rdx_nat (by rw [he1_rsi_nat]; omega) (by rw [he1_rdi]; exact hdi_no)
        hpx' (by rw [he1_rdi]; exact hpacc_w) (by rw [he1_rsp]; exact hpstk)
        (by rw [he1_rdi, he1_rsp]; exact hdisj)
    have hcond : taken e1 .nz = !decide (k = 0) := by
      rw [he1_eq]
      simp only [taken, he1_zf, he0'_reg, qword_sub1_eq_zero_iff (by omega : 0 < (s.reg rdx).toNat), hn]
      cases k <;> simp
    have hnext_ip : (if taken e1 .nz then 18 else 56) = (if k = 0 then 56 else 18) := by
      rw [hcond]; cases k <;> rfl
    refine ⟨t,
      ISA.Run.jcc decode_sq_0 hsafe0 (by rw [hcz]; exact ISA.Run.jcc decode_sq_5 hsafe5 (by rw [hnext_ip]; exact hrun_e1)),
      ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hret_e1.1, he1_rsp]
      · rw [hret_e1.2.1, he1_mem', he1_rsp]
      · rw [hret_e1.2.2.1, he1_mx']
      · rw [hret_e1.2.2.2.1, he1_eq, he1_oth rbx (by decide) (by decide), he0'_reg]
      · rw [hret_e1.2.2.2.2.1, he1_eq, he1_oth rbp (by decide) (by decide), he0'_reg]
      · rw [hret_e1.2.2.2.2.2.1, he1_eq, he1_oth 12 (by decide) (by decide), he0'_reg]
      · rw [hret_e1.2.2.2.2.2.2.1, he1_eq, he1_oth 13 (by decide) (by decide), he0'_reg]
      · rw [hret_e1.2.2.2.2.2.2.2.1, he1_eq, he1_oth 14 (by decide) (by decide), he0'_reg]
      · rw [hret_e1.2.2.2.2.2.2.2.2, he1_eq, he1_oth 15 (by decide) (by decide), he0'_reg]
    · intro a hna
      rw [hframe_e1 a (by rw [he1_rdi]; exact hna), he1_mem']
    · intro i
      have hi := hlanes_e1 i
      rw [he1_rdi, he1_rsi_nat, he1_mem', he1_z0', he1_z1'] at hi
      exact hi

/-! ### 2. Exact Machine-Code Proof of Pass 2 (`as_if_rmsnorm_scale32_loop`, 93 bytes) -/

private def scOps0 : List Instr := [.test64 rcx rcx]
private def scOps11 : List Instr :=
  [ .vmovLoad32 z0 k0 false (addrOff rsi 0),
    .vmovLoad32 z1 k0 false (addrOff rsi 64),
    .vfp32 .mul z0 k0 false z0 (.reg z4),
    .vfp32 .mul z1 k0 false z1 (.reg z4),
    .vfp32 .mul z0 k0 false z0 (.mem (addrOff rdx 0)),
    .vfp32 .mul z1 k0 false z1 (.mem (addrOff rdx 64)),
    .vmovStore32 (addrOff rdi 0) k0 z0,
    .vmovStore32 (addrOff rdi 64) k0 z1,
    .addImm64 rsi (BitVec.ofNat 64 128),
    .addImm64 rdx (BitVec.ofNat 64 128),
    .addImm64 rdi (BitVec.ofNat 64 128),
    .subImm64 rcx (BitVec.ofNat 64 1) ]
private def scOps5 : List Instr := .vbcst32Reg z4 k0 false z0 :: scOps11
private def scOps89 : List Instr := [.vzeroupper]

theorem decode_sc_0  : decodeAt bytesScale32 0  = some (scOps0,  .jcc .z 92 5)   := by decide +kernel
theorem decode_sc_5  : decodeAt bytesScale32 5  = some (scOps5,  .jcc .nz 11 89) := by decide +kernel
theorem decode_sc_11 : decodeAt bytesScale32 11 = some (scOps11, .jcc .nz 11 89) := by decide +kernel
theorem decode_sc_89 : decodeAt bytesScale32 89 = some (scOps89, .ret)           := by decide +kernel
theorem decode_sc_92 : decodeAt bytesScale32 92 = some ([],      .ret)           := by decide +kernel

/-- Exact 16-lane Pass-2 scaling `(x[i] * inv_rms) * w[i]`. -/
def scaleVec16 (invRms : DWord) (x w : ZVal) : ZVal :=
  fun i => mul32 (mul32 (x i) invRms) (w i)

private theorem sc_safe11 {p : Permissions} (s : Machine)
    (hsi64 : (s.reg rsi).toNat + 64 < 2 ^ 64)
    (hdx64 : (s.reg rdx).toNat + 64 < 2 ^ 64)
    (hdi64 : (s.reg rdi).toNat + 64 < 2 ^ 64)
    (hpx0 : ∀ i : Fin 16, p.read ((s.reg rsi).toNat + 4 * i.val) 4)
    (hpx1 : ∀ i : Fin 16, p.read ((s.reg rsi).toNat + 64 + 4 * i.val) 4)
    (hpw0 : p.read (s.reg rdx).toNat 64)
    (hpw1 : p.read ((s.reg rdx).toNat + 64) 64)
    (hpo0 : ∀ i : Fin 16, p.write ((s.reg rdi).toNat + 4 * i.val) 4)
    (hpo1 : ∀ i : Fin 16, p.write ((s.reg rdi).toNat + 64 + 4 * i.val) 4) :
    Safe p s scOps11 := by
  have h1 : (s.reg rsi + BitVec.ofNat 64 64).toNat = (s.reg rsi).toNat + 64 := qword_add_toNat hsi64
  have h2 : (s.reg rdx + BitVec.ofNat 64 64).toNat = (s.reg rdx).toNat + 64 := qword_add_toNat hdx64
  have h3 : (s.reg rdi + BitVec.ofNat 64 64).toNat = (s.reg rdi).toNat + 64 := qword_add_toNat hdi64
  let s1 := ISA.step s (.vmovLoad32 z0 k0 false (addrOff rsi 0))
  let s2 := ISA.step s1 (.vmovLoad32 z1 k0 false (addrOff rsi 64))
  let s3 := ISA.step s2 (.vfp32 .mul z0 k0 false z0 (.reg z4))
  let s4 := ISA.step s3 (.vfp32 .mul z1 k0 false z1 (.reg z4))
  let s5 := ISA.step s4 (.vfp32 .mul z0 k0 false z0 (.mem (addrOff rdx 0)))
  let s6 := ISA.step s5 (.vfp32 .mul z1 k0 false z1 (.mem (addrOff rdx 64)))
  let s7 := ISA.step s6 (.vmovStore32 (addrOff rdi 0) k0 z0)
  have hr1 : s1.reg rsi = s.reg rsi := rfl
  have hr4 : s4.reg rdx = s.reg rdx := rfl
  have hr5 : s5.reg rdx = s.reg rdx := rfl
  have hr6 : s6.reg rdi = s.reg rdi := rfl
  have hr7 : s7.reg rdi = s.reg rdi := rfl
  unfold scOps11 Safe
  refine ⟨?_, ?_, trivial, trivial, ?_, ?_, ?_, ?_, trivial, trivial, trivial, trivial, trivial⟩
  · simp only [Allowed, evalAddr_off0, maskActive, ↓reduceIte]; exact fun i _ => hpx0 i
  · change Allowed p s1 (.vmovLoad32 z1 k0 false (addrOff rsi 64))
    simp only [Allowed, evalAddr_off64, hr1, h1, maskActive, ↓reduceIte]; exact fun i _ => hpx1 i
  · change Allowed p s4 (.vfp32 .mul z0 k0 false z0 (.mem (addrOff rdx 0)))
    simp only [Allowed, AllowedSrc, evalAddr_off0, hr4]; exact hpw0
  · change Allowed p s5 (.vfp32 .mul z1 k0 false z1 (.mem (addrOff rdx 64)))
    simp only [Allowed, AllowedSrc, evalAddr_off64, hr5, h2]; exact hpw1
  · change Allowed p s6 (.vmovStore32 (addrOff rdi 0) k0 z0)
    simp only [Allowed, evalAddr_off0, hr6, maskActive, ↓reduceIte]; exact fun i _ => hpo0 i
  · change Allowed p s7 (.vmovStore32 (addrOff rdi 64) k0 z1)
    simp only [Allowed, evalAddr_off64, hr7, h3, maskActive, ↓reduceIte]; exact fun i _ => hpo1 i

private theorem eval_cons (s : Machine) (op : Instr) (ops : List Instr) :
    eval s (op :: ops) = eval (ISA.step s op) ops := rfl

private theorem sc_step11_summary (s : Machine) (inv : DWord)
    (hz4 : s.zmm z4 = ZVal.broadcast32 inv)
    (hsi64 : (s.reg rsi).toNat + 64 < 2 ^ 64)
    (hdx64 : (s.reg rdx).toNat + 64 < 2 ^ 64)
    (hdi64 : (s.reg rdi).toNat + 64 < 2 ^ 64) :
    let e := eval s scOps11
    let x0 : ZVal := fun i => readD s.mem ((s.reg rsi).toNat + 4 * i.val)
    let x1 : ZVal := fun i => readD s.mem ((s.reg rsi).toNat + 64 + 4 * i.val)
    let w0 : ZVal := fun i => readD s.mem ((s.reg rdx).toNat + 4 * i.val)
    let w1 : ZVal := fun i => readD s.mem ((s.reg rdx).toNat + 64 + 4 * i.val)
    e.mem = writeZMM (writeZMM s.mem (s.reg rdi).toNat (scaleVec16 inv x0 w0))
              ((s.reg rdi).toNat + 64) (scaleVec16 inv x1 w1) ∧
    e.mxcsr = s.mxcsr ∧
    e.zmm z4 = ZVal.broadcast32 inv ∧
    e.reg rsi = s.reg rsi + BitVec.ofNat 64 128 ∧
    e.reg rdx = s.reg rdx + BitVec.ofNat 64 128 ∧
    e.reg rdi = s.reg rdi + BitVec.ofNat 64 128 ∧
    e.reg rcx = s.reg rcx - BitVec.ofNat 64 1 ∧
    (∀ r : Reg, r ≠ rsi → r ≠ rdx → r ≠ rdi → r ≠ rcx → e.reg r = s.reg r) ∧
    e.zf = (s.reg rcx - BitVec.ofNat 64 1 == 0#64) := by
  dsimp only
  have h1 : (s.reg rsi + BitVec.ofNat 64 64).toNat = (s.reg rsi).toNat + 64 := qword_add_toNat hsi64
  have h2 : (s.reg rdx + BitVec.ofNat 64 64).toNat = (s.reg rdx).toNat + 64 := qword_add_toNat hdx64
  have h3 : (s.reg rdi + BitVec.ofNat 64 64).toNat = (s.reg rdi).toNat + 64 := qword_add_toNat hdi64
  let x0 : ZVal := fun i => readD s.mem ((s.reg rsi).toNat + 4 * i.val)
  let x1 : ZVal := fun i => readD s.mem ((s.reg rsi).toNat + 64 + 4 * i.val)
  let w0 : ZVal := fun i => readD s.mem ((s.reg rdx).toNat + 4 * i.val)
  let w1 : ZVal := fun i => readD s.mem ((s.reg rdx).toNat + 64 + 4 * i.val)
  generalize hs1 : ISA.step s (.vmovLoad32 z0 k0 false (addrOff rsi 0)) = s1
  generalize hs2 : ISA.step s1 (.vmovLoad32 z1 k0 false (addrOff rsi 64)) = s2
  generalize hs3 : ISA.step s2 (.vfp32 .mul z0 k0 false z0 (.reg z4)) = s3
  generalize hs4 : ISA.step s3 (.vfp32 .mul z1 k0 false z1 (.reg z4)) = s4
  generalize hs5 : ISA.step s4 (.vfp32 .mul z0 k0 false z0 (.mem (addrOff rdx 0))) = s5
  generalize hs6 : ISA.step s5 (.vfp32 .mul z1 k0 false z1 (.mem (addrOff rdx 64))) = s6
  generalize hs7 : ISA.step s6 (.vmovStore32 (addrOff rdi 0) k0 z0) = s7
  generalize hs8 : ISA.step s7 (.vmovStore32 (addrOff rdi 64) k0 z1) = s8
  have hne01 : z0 ≠ z1 := by decide
  have hne10 : z1 ≠ z0 := by decide
  have hne40 : z4 ≠ z0 := by decide
  have hne41 : z4 ≠ z1 := by decide
  have hs1_reg : ∀ r, s1.reg r = s.reg r := fun _ => by rw [← hs1]; rfl
  have hs1_mem : s1.mem = s.mem := by rw [← hs1]; rfl
  have hs1_mx : s1.mxcsr = s.mxcsr := by rw [← hs1]; rfl
  have hs1_z0 : s1.zmm z0 = x0 := by
    rw [← hs1]; funext i
    simp [ISA.step, evalAddr_off0, applyMask32, maskActive, Machine.putZMM, k0, z0, x0]
  have hs1_z4 : s1.zmm z4 = ZVal.broadcast32 inv := by
    rw [← hs1]; simp only [ISA.step, Machine.putZMM, hne40, ↓reduceIte, hz4]
  have hs2_reg : ∀ r, s2.reg r = s.reg r := fun r => by rw [← hs2]; exact hs1_reg r
  have hs2_mem : s2.mem = s.mem := by rw [← hs2]; exact hs1_mem
  have hs2_mx : s2.mxcsr = s.mxcsr := by rw [← hs2]; exact hs1_mx
  have hs2_z0 : s2.zmm z0 = x0 := by
    rw [← hs2]; simp only [ISA.step, Machine.putZMM, hne01, ↓reduceIte, hs1_z0]
  have hs2_z1 : s2.zmm z1 = x1 := by
    rw [← hs2]; funext i
    simp [ISA.step, evalAddr_off64, hs1_reg, hs1_mem, h1, applyMask32, maskActive, Machine.putZMM, k0, z1, x1]
  have hs2_z4 : s2.zmm z4 = ZVal.broadcast32 inv := by
    rw [← hs2]; simp only [ISA.step, Machine.putZMM, hne41, ↓reduceIte, hs1_z4]
  have hs3_reg : ∀ r, s3.reg r = s.reg r := fun r => by rw [← hs3]; exact hs2_reg r
  have hs3_mem : s3.mem = s.mem := by rw [← hs3]; exact hs2_mem
  have hs3_mx : s3.mxcsr = s.mxcsr := by rw [← hs3]; exact hs2_mx
  have hs3_z0 : s3.zmm z0 = fun i => mul32 (x0 i) inv := by
    rw [← hs3]; funext i
    simp only [ISA.step, evalVecSrc, applyMask32, maskActive, fpBin32, Machine.putZMM,
      ↓reduceIte, hs2_z0, hs2_z4, ZVal.broadcast32]
  have hs3_z1 : s3.zmm z1 = x1 := by
    rw [← hs3]; simp only [ISA.step, Machine.putZMM, hne10, ↓reduceIte, hs2_z1]
  have hs3_z4 : s3.zmm z4 = ZVal.broadcast32 inv := by
    rw [← hs3]; simp only [ISA.step, Machine.putZMM, hne40, ↓reduceIte, hs2_z4]
  have hs4_reg : ∀ r, s4.reg r = s.reg r := fun r => by rw [← hs4]; exact hs3_reg r
  have hs4_mem : s4.mem = s.mem := by rw [← hs4]; exact hs3_mem
  have hs4_mx : s4.mxcsr = s.mxcsr := by rw [← hs4]; exact hs3_mx
  have hs4_z0 : s4.zmm z0 = fun i => mul32 (x0 i) inv := by
    rw [← hs4]; simp only [ISA.step, Machine.putZMM, hne01, ↓reduceIte, hs3_z0]
  have hs4_z1 : s4.zmm z1 = fun i => mul32 (x1 i) inv := by
    rw [← hs4]; funext i
    simp only [ISA.step, evalVecSrc, applyMask32, maskActive, fpBin32, Machine.putZMM,
      ↓reduceIte, hs3_z1, hs3_z4, ZVal.broadcast32]
  have hs4_z4 : s4.zmm z4 = ZVal.broadcast32 inv := by
    rw [← hs4]; simp only [ISA.step, Machine.putZMM, hne41, ↓reduceIte, hs3_z4]
  have hs5_reg : ∀ r, s5.reg r = s.reg r := fun r => by rw [← hs5]; exact hs4_reg r
  have hs5_mem : s5.mem = s.mem := by rw [← hs5]; exact hs4_mem
  have hs5_mx : s5.mxcsr = s.mxcsr := by rw [← hs5]; exact hs4_mx
  have hs5_z0 : s5.zmm z0 = scaleVec16 inv x0 w0 := by
    rw [← hs5]; funext i
    simp only [ISA.step, evalVecSrc, readZMM, evalAddr_off0, hs4_reg, hs4_mem, applyMask32, maskActive,
      fpBin32, Machine.putZMM, ↓reduceIte, hs4_z0, w0, scaleVec16]
  have hs5_z1 : s5.zmm z1 = fun i => mul32 (x1 i) inv := by
    rw [← hs5]; simp only [ISA.step, Machine.putZMM, hne10, ↓reduceIte, hs4_z1]
  have hs5_z4 : s5.zmm z4 = ZVal.broadcast32 inv := by
    rw [← hs5]; simp only [ISA.step, Machine.putZMM, hne40, ↓reduceIte, hs4_z4]
  have hs6_reg : ∀ r, s6.reg r = s.reg r := fun r => by rw [← hs6]; exact hs5_reg r
  have hs6_mem : s6.mem = s.mem := by rw [← hs6]; exact hs5_mem
  have hs6_mx : s6.mxcsr = s.mxcsr := by rw [← hs6]; exact hs5_mx
  have hs6_z0 : s6.zmm z0 = scaleVec16 inv x0 w0 := by
    rw [← hs6]; simp only [ISA.step, Machine.putZMM, hne01, ↓reduceIte, hs5_z0]
  have hs6_z1 : s6.zmm z1 = scaleVec16 inv x1 w1 := by
    rw [← hs6]; funext i
    simp only [ISA.step, evalVecSrc, readZMM, evalAddr_off64, hs5_reg, h2, hs5_mem, applyMask32, maskActive,
      fpBin32, Machine.putZMM, ↓reduceIte, hs5_z1, w1, scaleVec16]
  have hs6_z4 : s6.zmm z4 = ZVal.broadcast32 inv := by
    rw [← hs6]; simp only [ISA.step, Machine.putZMM, hne41, ↓reduceIte, hs5_z4]
  have hs7_reg : ∀ r, s7.reg r = s.reg r := fun r => by rw [← hs7]; exact hs6_reg r
  have hs7_mx : s7.mxcsr = s.mxcsr := by rw [← hs7]; exact hs6_mx
  have hs7_mem : s7.mem = writeZMM s.mem (s.reg rdi).toNat (scaleVec16 inv x0 w0) := by
    rw [← hs7]
    simp only [ISA.step, Machine.putMem, evalAddr_off0, hs6_reg, hs6_mem, hs6_z0,
      writeZMMMasked32, writeZMM, maskActive, ↓reduceIte]
  have hs7_z1 : s7.zmm z1 = scaleVec16 inv x1 w1 := by rw [← hs7]; exact hs6_z1
  have hs7_z4 : s7.zmm z4 = ZVal.broadcast32 inv := by rw [← hs7]; exact hs6_z4
  have hs8_reg : ∀ r, s8.reg r = s.reg r := fun r => by rw [← hs8]; exact hs7_reg r
  have hs8_mx : s8.mxcsr = s.mxcsr := by rw [← hs8]; exact hs7_mx
  have hs8_z4 : s8.zmm z4 = ZVal.broadcast32 inv := by rw [← hs8]; exact hs7_z4
  have hs8_mem : s8.mem = writeZMM (writeZMM s.mem (s.reg rdi).toNat (scaleVec16 inv x0 w0))
      ((s.reg rdi).toNat + 64) (scaleVec16 inv x1 w1) := by
    rw [← hs8]
    simp only [ISA.step, Machine.putMem, evalAddr_off64, hs7_reg, h3, hs7_mem, hs7_z1,
      writeZMMMasked32, writeZMM, maskActive, ↓reduceIte]
  let tail : List Instr :=
    [ .addImm64 rsi (BitVec.ofNat 64 128),
      .addImm64 rdx (BitVec.ofNat 64 128),
      .addImm64 rdi (BitVec.ofNat 64 128),
      .subImm64 rcx (BitVec.ofNat 64 1) ]
  have he_eq : eval s scOps11 = eval s8 tail := by
    unfold scOps11
    rw [eval_cons, hs1, eval_cons, hs2, eval_cons, hs3, eval_cons, hs4,
        eval_cons, hs5, eval_cons, hs6, eval_cons, hs7, eval_cons, hs8]
  rw [he_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [tail, eval, ISA.step, Machine.putGPR, Machine.putFlags, Core.write, hs8_mem]; rfl
  · simp [tail, eval, ISA.step, Machine.putGPR, Machine.putFlags, Core.write, hs8_mx]
  · simp [tail, eval, ISA.step, Machine.putGPR, Machine.putFlags, Core.write, hs8_z4]
  · simp [tail, eval, ISA.step, Machine.putGPR, Machine.putFlags, Core.write, hs8_reg, rsi, rdx, rdi, rcx]
  · simp [tail, eval, ISA.step, Machine.putGPR, Machine.putFlags, Core.write, hs8_reg, rsi, rdx, rdi, rcx]
  · simp [tail, eval, ISA.step, Machine.putGPR, Machine.putFlags, Core.write, hs8_reg, rsi, rdx, rdi, rcx]
  · simp [tail, eval, ISA.step, Machine.putGPR, Machine.putFlags, Core.write, hs8_reg, rsi, rdx, rdi, rcx]
  · intro r hr1 hr2 hr3 hr4
    simp [tail, eval, ISA.step, Machine.putGPR, Machine.putFlags, Core.write, hs8_reg, hr1, hr2, hr3, hr4]
  · simp [tail, eval, ISA.step, Machine.putGPR, Machine.putFlags, Core.write, hs8_reg, rsi, rdx, rdi, rcx]

private theorem sc_loop_ind {p : Permissions} (inv : DWord) :
    ∀ (k : Nat) (s : Machine),
      s.zmm z4 = ZVal.broadcast32 inv →
      (s.reg rcx).toNat = k →
      (s.reg rsi).toNat + 128 * k < 2 ^ 64 →
      (s.reg rdx).toNat + 128 * k < 2 ^ 64 →
      (s.reg rdi).toNat + 128 * k < 2 ^ 64 →
      ((s.reg rdi).toNat + 128 * k ≤ (s.reg rsi).toNat ∨ (s.reg rsi).toNat + 128 * k ≤ (s.reg rdi).toNat) →
      ((s.reg rdi).toNat + 128 * k ≤ (s.reg rdx).toNat ∨ (s.reg rdx).toNat + 128 * k ≤ (s.reg rdi).toNat) →
      ((s.reg rdi).toNat + 128 * k ≤ (s.reg rsp).toNat ∨ (s.reg rsp).toNat + 8 ≤ (s.reg rdi).toNat) →
      (∀ t < k,
        p.read ((s.reg rdx).toNat + 128 * t) 64 ∧
        p.read ((s.reg rdx).toNat + 128 * t + 64) 64 ∧
        ∀ i : Fin 16,
          p.read ((s.reg rsi).toNat + 128 * t + 4 * i.val) 4 ∧
          p.read ((s.reg rsi).toNat + 128 * t + 64 + 4 * i.val) 4 ∧
          p.write ((s.reg rdi).toNat + 128 * t + 4 * i.val) 4 ∧
          p.write ((s.reg rdi).toNat + 128 * t + 64 + 4 * i.val) 4) →
      p.stack (s.reg rsp).toNat →
      ∃ t, ISA.Run p bytesScale32 (if k = 0 then 89 else 11) s t ∧
        Returns s.toCore t.toCore ∧
        (∀ a, ¬ ((s.reg rdi).toNat ≤ a ∧ a < (s.reg rdi).toNat + 128 * k) → t.mem a = s.mem a) ∧
        (∀ blk < k, ∀ i : Fin 16,
          readD t.mem ((s.reg rdi).toNat + 128 * blk + 4 * i.val) =
            mul32 (mul32 (readD s.mem ((s.reg rsi).toNat + 128 * blk + 4 * i.val)) inv)
              (readD s.mem ((s.reg rdx).toNat + 128 * blk + 4 * i.val)) ∧
          readD t.mem ((s.reg rdi).toNat + 128 * blk + 64 + 4 * i.val) =
            mul32 (mul32 (readD s.mem ((s.reg rsi).toNat + 128 * blk + 64 + 4 * i.val)) inv)
              (readD s.mem ((s.reg rdx).toNat + 128 * blk + 64 + 4 * i.val))) := by
  intro k
  induction k with
  | zero =>
    intro s _ _ _ _ _ _ _ _ _ hpstk
    simp only [↓reduceIte, Nat.mul_zero, Nat.add_zero]
    have hsafe : Safe p s scOps89 := by simp [scOps89, Safe, Allowed]
    let e := eval s scOps89
    have he_mem : e.mem = s.mem := rfl
    have he_reg : ∀ r : Reg, e.reg r = s.reg r := fun _ => rfl
    have he_mx : e.mxcsr = s.mxcsr := rfl
    refine ⟨{ e with toCore := e.toCore.ret }, ISA.Run.ret decode_sc_89 hsafe hpstk, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, he_mx, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [Core.ret, Core.write, he_reg, he_mem, rbx, rbp, rsp]
    · intro a _; rfl
    · intro blk hlt; omega
  | succ k ih =>
    intro s hz4 hrcx hsi_no hdx_no hdi_no hdisj_x hdisj_w hdisj_stk hperm hpstk
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hsi64 : (s.reg rsi).toNat + 64 < 2 ^ 64 := by omega
    have hdx64 : (s.reg rdx).toNat + 64 < 2 ^ 64 := by omega
    have hdi64 : (s.reg rdi).toNat + 64 < 2 ^ 64 := by omega
    have hsafe : Safe p s scOps11 := by
      have hp0 := hperm 0 (by omega)
      simp only [Nat.mul_zero, Nat.add_zero] at hp0
      exact sc_safe11 s hsi64 hdx64 hdi64
        (fun i => (hp0.2.2 i).1) (fun i => (hp0.2.2 i).2.1)
        hp0.1 hp0.2.1
        (fun i => (hp0.2.2 i).2.2.1) (fun i => (hp0.2.2 i).2.2.2)
    have ⟨he_mem, he_mx, he_z4, he_rsi, he_rdx, he_rdi, he_rcx, he_oth, he_zf⟩ :=
      sc_step11_summary s inv hz4 hsi64 hdx64 hdi64
    let e := eval s scOps11
    have he_rsi_nat : (e.reg rsi).toNat = (s.reg rsi).toNat + 128 := by
      rw [he_rsi]; exact qword_add_toNat (by omega)
    have he_rdx_nat : (e.reg rdx).toNat = (s.reg rdx).toNat + 128 := by
      rw [he_rdx]; exact qword_add_toNat (by omega)
    have he_rdi_nat : (e.reg rdi).toNat = (s.reg rdi).toNat + 128 := by
      rw [he_rdi]; exact qword_add_toNat (by omega)
    have he_rcx_nat : (e.reg rcx).toNat = k := by
      rw [he_rcx, qword_sub1_toNat (by omega)]; omega
    have he_rsp : e.reg rsp = s.reg rsp := he_oth rsp (by decide) (by decide) (by decide) (by decide)
    have hperm' : ∀ t < k,
        p.read ((e.reg rdx).toNat + 128 * t) 64 ∧
        p.read ((e.reg rdx).toNat + 128 * t + 64) 64 ∧
        ∀ i : Fin 16,
          p.read ((e.reg rsi).toNat + 128 * t + 4 * i.val) 4 ∧
          p.read ((e.reg rsi).toNat + 128 * t + 64 + 4 * i.val) 4 ∧
          p.write ((e.reg rdi).toNat + 128 * t + 4 * i.val) 4 ∧
          p.write ((e.reg rdi).toNat + 128 * t + 64 + 4 * i.val) 4 := by
      intro t ht
      rw [he_rsi_nat, he_rdx_nat, he_rdi_nat]
      have hpt := hperm (t + 1) (by omega)
      have hw0 : (s.reg rdx).toNat + 128 + 128 * t = (s.reg rdx).toNat + 128 * (t + 1) := by omega
      have hw1 : (s.reg rdx).toNat + 128 + 128 * t + 64 = (s.reg rdx).toNat + 128 * (t + 1) + 64 := by omega
      refine ⟨by rw [hw0]; exact hpt.1, by rw [hw1]; exact hpt.2.1, fun i => ?_⟩
      have hpi := hpt.2.2 i
      have hx0 : (s.reg rsi).toNat + 128 + 128 * t + 4 * i.val = (s.reg rsi).toNat + 128 * (t + 1) + 4 * i.val := by omega
      have hx1 : (s.reg rsi).toNat + 128 + 128 * t + 64 + 4 * i.val = (s.reg rsi).toNat + 128 * (t + 1) + 64 + 4 * i.val := by omega
      have ho0 : (s.reg rdi).toNat + 128 + 128 * t + 4 * i.val = (s.reg rdi).toNat + 128 * (t + 1) + 4 * i.val := by omega
      have ho1 : (s.reg rdi).toNat + 128 + 128 * t + 64 + 4 * i.val = (s.reg rdi).toNat + 128 * (t + 1) + 64 + 4 * i.val := by omega
      rw [hx0, hx1, ho0, ho1]
      exact hpi
    obtain ⟨t, hrun_e, hret_e, hframe_e, hlanes_e⟩ :=
      ih e he_z4 he_rcx_nat
        (by rw [he_rsi_nat]; omega) (by rw [he_rdx_nat]; omega) (by rw [he_rdi_nat]; omega)
        (by rw [he_rdi_nat, he_rsi_nat]; omega) (by rw [he_rdi_nat, he_rdx_nat]; omega)
        (by rw [he_rdi_nat, he_rsp]; omega) hperm' (by rw [he_rsp]; exact hpstk)
    have hcond : taken e .nz = !decide (k = 0) := by
      simp only [taken, e, he_zf, qword_sub1_eq_zero_iff (by omega : 0 < (s.reg rcx).toNat), hrcx]
      cases k <;> simp
    have hnext_ip : (if taken e .nz then 11 else 89) = (if k = 0 then 89 else 11) := by
      rw [hcond]; cases k <;> rfl
    have he_mem_out : ∀ a, ¬ ((s.reg rdi).toNat ≤ a ∧ a < (s.reg rdi).toNat + 128) → e.mem a = s.mem a := by
      intro a hna; rw [he_mem, writeZMM_ne (by omega), writeZMM_ne (by omega)]
    refine ⟨t, ISA.Run.jcc decode_sc_11 hsafe (by rw [hnext_ip]; exact hrun_e), ?_, ?_, ?_⟩
    · have hstk_eq : readLE e.mem (s.reg rsp).toNat 8 = readLE s.mem (s.reg rsp).toNat 8 := by
        rw [he_mem, readLE_writeZMM_disjoint (by omega), readLE_writeZMM_disjoint (by omega)]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hret_e.1, he_rsp]
      · rw [hret_e.2.1, he_rsp, hstk_eq]
      · rw [hret_e.2.2.1, he_mx]
      · rw [hret_e.2.2.2.1, he_oth rbx (by decide) (by decide) (by decide) (by decide)]
      · rw [hret_e.2.2.2.2.1, he_oth rbp (by decide) (by decide) (by decide) (by decide)]
      · rw [hret_e.2.2.2.2.2.1, he_oth 12 (by decide) (by decide) (by decide) (by decide)]
      · rw [hret_e.2.2.2.2.2.2.1, he_oth 13 (by decide) (by decide) (by decide) (by decide)]
      · rw [hret_e.2.2.2.2.2.2.2.1, he_oth 14 (by decide) (by decide) (by decide) (by decide)]
      · rw [hret_e.2.2.2.2.2.2.2.2, he_oth 15 (by decide) (by decide) (by decide) (by decide)]
    · intro a hna
      rw [hframe_e a (by rw [he_rdi_nat]; omega), he_mem_out a (by omega)]
    · intro blk hblk i
      cases blk with
      | zero =>
        simp only [Nat.mul_zero, Nat.add_zero]
        constructor
        · rw [readD_eq_of_mem_eq (fun j hj => hframe_e _ (by rw [he_rdi_nat]; omega)), he_mem]
          unfold readD
          rw [readLE_writeZMM_disjoint (Or.inr (by omega))]
          exact readD_writeZMM ..
        · rw [readD_eq_of_mem_eq (fun j hj => hframe_e _ (by rw [he_rdi_nat]; omega)), he_mem,
              readD_writeZMM]
          rfl
      | succ blk' =>
        have hi := hlanes_e blk' (by omega) i
        rw [he_rdi_nat, he_rsi_nat, he_rdx_nat] at hi
        have ho1 : (s.reg rdi).toNat + 128 + 128 * blk' + 4 * i.val = (s.reg rdi).toNat + 128 * (blk' + 1) + 4 * i.val := by omega
        have ho2 : (s.reg rdi).toNat + 128 + 128 * blk' + 64 + 4 * i.val = (s.reg rdi).toNat + 128 * (blk' + 1) + 64 + 4 * i.val := by omega
        have hx1 : (s.reg rsi).toNat + 128 + 128 * blk' + 4 * i.val = (s.reg rsi).toNat + 128 * (blk' + 1) + 4 * i.val := by omega
        have hx2 : (s.reg rsi).toNat + 128 + 128 * blk' + 64 + 4 * i.val = (s.reg rsi).toNat + 128 * (blk' + 1) + 64 + 4 * i.val := by omega
        have hw1 : (s.reg rdx).toNat + 128 + 128 * blk' + 4 * i.val = (s.reg rdx).toNat + 128 * (blk' + 1) + 4 * i.val := by omega
        have hw2 : (s.reg rdx).toNat + 128 + 128 * blk' + 64 + 4 * i.val = (s.reg rdx).toNat + 128 * (blk' + 1) + 64 + 4 * i.val := by omega
        rw [ho1, ho2, hx1, hx2, hw1, hw2] at hi
        have hx1_eq : readD e.mem ((s.reg rsi).toNat + 128 * (blk' + 1) + 4 * i.val) =
            readD s.mem ((s.reg rsi).toNat + 128 * (blk' + 1) + 4 * i.val) := by
          rw [he_mem]; unfold readD
          rw [readLE_writeZMM_disjoint (by omega), readLE_writeZMM_disjoint (by omega)]
        have hx2_eq : readD e.mem ((s.reg rsi).toNat + 128 * (blk' + 1) + 64 + 4 * i.val) =
            readD s.mem ((s.reg rsi).toNat + 128 * (blk' + 1) + 64 + 4 * i.val) := by
          rw [he_mem]; unfold readD
          rw [readLE_writeZMM_disjoint (by omega), readLE_writeZMM_disjoint (by omega)]
        have hw1_eq : readD e.mem ((s.reg rdx).toNat + 128 * (blk' + 1) + 4 * i.val) =
            readD s.mem ((s.reg rdx).toNat + 128 * (blk' + 1) + 4 * i.val) := by
          rw [he_mem]; unfold readD
          rw [readLE_writeZMM_disjoint (by omega), readLE_writeZMM_disjoint (by omega)]
        have hw2_eq : readD e.mem ((s.reg rdx).toNat + 128 * (blk' + 1) + 64 + 4 * i.val) =
            readD s.mem ((s.reg rdx).toNat + 128 * (blk' + 1) + 64 + 4 * i.val) := by
          rw [he_mem]; unfold readD
          rw [readLE_writeZMM_disjoint (by omega), readLE_writeZMM_disjoint (by omega)]
        rw [hx1_eq, hx2_eq, hw1_eq, hw2_eq] at hi
        exact hi

/-- **End-to-End Machine-Code Theorem for `as_if_rmsnorm_scale32_loop` (93 B ELF `.text`)**:
For ARBITRARY `n_blocks` (`d = 32 * n_blocks`) and scalar `inv_rms` in `xmm0`:
1. Terminates cleanly obeying the System V AMD64 ABI (`Core.Returns`).
2. Writes ONLY `out[0 .. 128 * n_blocks)` (exact frame preservation).
3. Computes exact IEEE-754 `out[32*blk + k] = (x[32*blk + k] * inv_rms) * w[32*blk + k]`
   on every block `blk < n_blocks` and all 32 lanes `k`, matching `AsIf.RMSNorm.scaleStep32`. -/
theorem scale32_loop_correct {p : Permissions} {s : Machine}
    (hsi_no : (s.reg rsi).toNat + 128 * (s.reg rcx).toNat < 2 ^ 64)
    (hdx_no : (s.reg rdx).toNat + 128 * (s.reg rcx).toNat < 2 ^ 64)
    (hdi_no : (s.reg rdi).toNat + 128 * (s.reg rcx).toNat < 2 ^ 64)
    (hdisj_x : (s.reg rdi).toNat + 128 * (s.reg rcx).toNat ≤ (s.reg rsi).toNat ∨
               (s.reg rsi).toNat + 128 * (s.reg rcx).toNat ≤ (s.reg rdi).toNat)
    (hdisj_w : (s.reg rdi).toNat + 128 * (s.reg rcx).toNat ≤ (s.reg rdx).toNat ∨
               (s.reg rdx).toNat + 128 * (s.reg rcx).toNat ≤ (s.reg rdi).toNat)
    (hdisj_stk : (s.reg rdi).toNat + 128 * (s.reg rcx).toNat ≤ (s.reg rsp).toNat ∨
                 (s.reg rsp).toNat + 8 ≤ (s.reg rdi).toNat)
    (hperm : ∀ blk < (s.reg rcx).toNat,
      p.read ((s.reg rdx).toNat + 128 * blk) 64 ∧
      p.read ((s.reg rdx).toNat + 128 * blk + 64) 64 ∧
      ∀ i : Fin 16,
        p.read ((s.reg rsi).toNat + 128 * blk + 4 * i.val) 4 ∧
        p.read ((s.reg rsi).toNat + 128 * blk + 64 + 4 * i.val) 4 ∧
        p.write ((s.reg rdi).toNat + 128 * blk + 4 * i.val) 4 ∧
        p.write ((s.reg rdi).toNat + 128 * blk + 64 + 4 * i.val) 4)
    (hpstk : p.stack (s.reg rsp).toNat) :
    let inv := s.zmm z0 ⟨0, by decide⟩
    ∃ t, ISA.Run p bytesScale32 0 s t ∧
      Returns s.toCore t.toCore ∧
      (∀ a, ¬ ((s.reg rdi).toNat ≤ a ∧ a < (s.reg rdi).toNat + 128 * (s.reg rcx).toNat) →
        t.mem a = s.mem a) ∧
      (∀ blk < (s.reg rcx).toNat, ∀ i : Fin 16,
        readD t.mem ((s.reg rdi).toNat + 128 * blk + 4 * i.val) =
          mul32 (mul32 (readD s.mem ((s.reg rsi).toNat + 128 * blk + 4 * i.val)) inv)
            (readD s.mem ((s.reg rdx).toNat + 128 * blk + 4 * i.val)) ∧
        readD t.mem ((s.reg rdi).toNat + 128 * blk + 64 + 4 * i.val) =
          mul32 (mul32 (readD s.mem ((s.reg rsi).toNat + 128 * blk + 64 + 4 * i.val)) inv)
            (readD s.mem ((s.reg rdx).toNat + 128 * blk + 64 + 4 * i.val))) := by
  intro inv
  have hsafe0 : Safe p s scOps0 := by simp [scOps0, Safe, Allowed]
  let e0 := eval s scOps0
  have he0_mem : e0.mem = s.mem := rfl
  have he0_reg : ∀ r : Reg, e0.reg r = s.reg r := fun _ => rfl
  have he0_mx : e0.mxcsr = s.mxcsr := rfl
  have he0_zf : e0.zf = (s.reg rcx == 0#64) := by
    simp [e0, scOps0, eval, ISA.step, Machine.putFlags]
  cases hn : (s.reg rcx).toNat with
  | zero =>
    have hzero : s.reg rcx = 0#64 := BitVec.eq_of_toNat_eq (by simp [hn])
    have hcz : taken e0 .z = true := by simp [taken, he0_zf, hzero]
    have hsafe92 : Safe p e0 [] := by simp [Safe]
    refine ⟨{ e0 with toCore := e0.toCore.ret },
      ISA.Run.jcc decode_sc_0 hsafe0 (by rw [hcz]; exact ISA.Run.ret decode_sc_92 hsafe92 hpstk),
      ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, he0_mx, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [Core.ret, Core.write, he0_reg, he0_mem, rbx, rbp, rsp]
    · intro a _; rfl
    · intro blk hlt; omega
  | succ k =>
    have hnz : s.reg rcx ≠ 0#64 := by intro h; have := congrArg BitVec.toNat h; simp [hn] at this
    have hcz : taken e0 .z = false := by simp [taken, he0_zf, hnz]
    have hsi64 : (s.reg rsi).toNat + 64 < 2 ^ 64 := by omega
    have hdx64 : (s.reg rdx).toNat + 64 < 2 ^ 64 := by omega
    have hdi64 : (s.reg rdi).toNat + 64 < 2 ^ 64 := by omega
    let e0' := ISA.step e0 (.vbcst32Reg z4 k0 false z0)
    have he0'_z4 : e0'.zmm z4 = ZVal.broadcast32 inv := by
      simp [e0', ISA.step, Machine.putZMM, k0, z4, inv]; rfl
    have he0'_mem : e0'.mem = s.mem := rfl
    have he0'_reg : ∀ r : Reg, e0'.reg r = s.reg r := fun _ => rfl
    have he0'_mx : e0'.mxcsr = s.mxcsr := rfl
    have hsafe5 : Safe p e0 scOps5 := by
      unfold scOps5 Safe
      have hp0 := hperm 0 (by omega)
      simp only [Nat.mul_zero, Nat.add_zero] at hp0
      exact ⟨trivial, sc_safe11 e0' hsi64 hdx64 hdi64
        (fun i => (hp0.2.2 i).1) (fun i => (hp0.2.2 i).2.1)
        hp0.1 hp0.2.1
        (fun i => (hp0.2.2 i).2.2.1) (fun i => (hp0.2.2 i).2.2.2)⟩
    have ⟨he1_mem, he1_mx, he1_z4, he1_rsi, he1_rdx, he1_rdi, he1_rcx, he1_oth, he1_zf⟩ :=
      sc_step11_summary e0' inv he0'_z4 hsi64 hdx64 hdi64
    let e1 := eval e0 scOps5
    have he1_eq : e1 = eval e0' scOps11 := by
      simp only [e1, scOps5, eval, List.foldl_cons]; rfl
    have he1_rsi_nat : (e1.reg rsi).toNat = (s.reg rsi).toNat + 128 := by
      rw [he1_eq, he1_rsi, he0'_reg]; exact qword_add_toNat (by omega)
    have he1_rdx_nat : (e1.reg rdx).toNat = (s.reg rdx).toNat + 128 := by
      rw [he1_eq, he1_rdx, he0'_reg]; exact qword_add_toNat (by omega)
    have he1_rdi_nat : (e1.reg rdi).toNat = (s.reg rdi).toNat + 128 := by
      rw [he1_eq, he1_rdi, he0'_reg]; exact qword_add_toNat (by omega)
    have he1_rcx_nat : (e1.reg rcx).toNat = k := by
      rw [he1_eq, he1_rcx, he0'_reg, qword_sub1_toNat (by omega)]; omega
    have he1_rsp : e1.reg rsp = s.reg rsp := by
      rw [he1_eq, he1_oth rsp (by decide) (by decide) (by decide) (by decide), he0'_reg]
    have hperm' : ∀ t < k,
        p.read ((e1.reg rdx).toNat + 128 * t) 64 ∧
        p.read ((e1.reg rdx).toNat + 128 * t + 64) 64 ∧
        ∀ i : Fin 16,
          p.read ((e1.reg rsi).toNat + 128 * t + 4 * i.val) 4 ∧
          p.read ((e1.reg rsi).toNat + 128 * t + 64 + 4 * i.val) 4 ∧
          p.write ((e1.reg rdi).toNat + 128 * t + 4 * i.val) 4 ∧
          p.write ((e1.reg rdi).toNat + 128 * t + 64 + 4 * i.val) 4 := by
      intro t ht
      rw [he1_rsi_nat, he1_rdx_nat, he1_rdi_nat]
      have hpt := hperm (t + 1) (by omega)
      have hw0 : (s.reg rdx).toNat + 128 + 128 * t = (s.reg rdx).toNat + 128 * (t + 1) := by omega
      have hw1 : (s.reg rdx).toNat + 128 + 128 * t + 64 = (s.reg rdx).toNat + 128 * (t + 1) + 64 := by omega
      refine ⟨by rw [hw0]; exact hpt.1, by rw [hw1]; exact hpt.2.1, fun i => ?_⟩
      have hpi := hpt.2.2 i
      have hx0 : (s.reg rsi).toNat + 128 + 128 * t + 4 * i.val = (s.reg rsi).toNat + 128 * (t + 1) + 4 * i.val := by omega
      have hx1 : (s.reg rsi).toNat + 128 + 128 * t + 64 + 4 * i.val = (s.reg rsi).toNat + 128 * (t + 1) + 64 + 4 * i.val := by omega
      have ho0 : (s.reg rdi).toNat + 128 + 128 * t + 4 * i.val = (s.reg rdi).toNat + 128 * (t + 1) + 4 * i.val := by omega
      have ho1 : (s.reg rdi).toNat + 128 + 128 * t + 64 + 4 * i.val = (s.reg rdi).toNat + 128 * (t + 1) + 64 + 4 * i.val := by omega
      rw [hx0, hx1, ho0, ho1]
      exact hpi
    obtain ⟨t, hrun_e1, hret_e1, hframe_e1, hlanes_e1⟩ :=
      sc_loop_ind inv k e1 (by rw [he1_eq]; exact he1_z4) he1_rcx_nat
        (by rw [he1_rsi_nat]; omega) (by rw [he1_rdx_nat]; omega) (by rw [he1_rdi_nat]; omega)
        (by rw [he1_rdi_nat, he1_rsi_nat]; omega) (by rw [he1_rdi_nat, he1_rdx_nat]; omega)
        (by rw [he1_rdi_nat, he1_rsp]; omega) hperm' (by rw [he1_rsp]; exact hpstk)
    have hcond : taken e1 .nz = !decide (k = 0) := by
      rw [he1_eq]
      simp only [taken, he1_zf, he0'_reg, qword_sub1_eq_zero_iff (by omega : 0 < (s.reg rcx).toNat), hn]
      cases k <;> simp
    have hnext_ip : (if taken e1 .nz then 11 else 89) = (if k = 0 then 89 else 11) := by
      rw [hcond]; cases k <;> rfl
    have he1_mem_eq : e1.mem = writeZMM (writeZMM s.mem (s.reg rdi).toNat
        (scaleVec16 inv (fun i => readD s.mem ((s.reg rsi).toNat + 4 * i.val))
          (fun i => readD s.mem ((s.reg rdx).toNat + 4 * i.val))))
        ((s.reg rdi).toNat + 64)
        (scaleVec16 inv (fun i => readD s.mem ((s.reg rsi).toNat + 64 + 4 * i.val))
          (fun i => readD s.mem ((s.reg rdx).toNat + 64 + 4 * i.val))) := by
      rw [he1_eq, he1_mem, he0'_mem, he0'_reg, he0'_reg, he0'_reg]
    have he1_mem_out : ∀ a, ¬ ((s.reg rdi).toNat ≤ a ∧ a < (s.reg rdi).toNat + 128) → e1.mem a = s.mem a := by
      intro a hna; rw [he1_mem_eq, writeZMM_ne (by omega), writeZMM_ne (by omega)]
    refine ⟨t,
      ISA.Run.jcc decode_sc_0 hsafe0 (by rw [hcz]; exact ISA.Run.jcc decode_sc_5 hsafe5 (by rw [hnext_ip]; exact hrun_e1)),
      ?_, ?_, ?_⟩
    · have hstk_eq : readLE e1.mem (s.reg rsp).toNat 8 = readLE s.mem (s.reg rsp).toNat 8 := by
        rw [he1_mem_eq, readLE_writeZMM_disjoint (by omega), readLE_writeZMM_disjoint (by omega)]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hret_e1.1, he1_rsp]
      · rw [hret_e1.2.1, he1_rsp, hstk_eq]
      · rw [hret_e1.2.2.1, he1_eq, he1_mx, he0'_mx]
      · rw [hret_e1.2.2.2.1, he1_eq, he1_oth rbx (by decide) (by decide) (by decide) (by decide), he0'_reg]
      · rw [hret_e1.2.2.2.2.1, he1_eq, he1_oth rbp (by decide) (by decide) (by decide) (by decide), he0'_reg]
      · rw [hret_e1.2.2.2.2.2.1, he1_eq, he1_oth 12 (by decide) (by decide) (by decide) (by decide), he0'_reg]
      · rw [hret_e1.2.2.2.2.2.2.1, he1_eq, he1_oth 13 (by decide) (by decide) (by decide) (by decide), he0'_reg]
      · rw [hret_e1.2.2.2.2.2.2.2.1, he1_eq, he1_oth 14 (by decide) (by decide) (by decide) (by decide), he0'_reg]
      · rw [hret_e1.2.2.2.2.2.2.2.2, he1_eq, he1_oth 15 (by decide) (by decide) (by decide) (by decide), he0'_reg]
    · intro a hna
      rw [hframe_e1 a (by rw [he1_rdi_nat]; omega), he1_mem_out a (by omega)]
    · intro blk hblk i
      cases blk with
      | zero =>
        simp only [Nat.mul_zero, Nat.add_zero]
        constructor
        · rw [readD_eq_of_mem_eq (fun j hj => hframe_e1 _ (by rw [he1_rdi_nat]; omega)), he1_mem_eq]
          unfold readD
          rw [readLE_writeZMM_disjoint (Or.inr (by omega))]
          exact readD_writeZMM ..
        · rw [readD_eq_of_mem_eq (fun j hj => hframe_e1 _ (by rw [he1_rdi_nat]; omega)), he1_mem_eq,
              readD_writeZMM]
          rfl
      | succ blk' =>
        have hi := hlanes_e1 blk' (by omega) i
        rw [he1_rdi_nat, he1_rsi_nat, he1_rdx_nat] at hi
        have ho1 : (s.reg rdi).toNat + 128 + 128 * blk' + 4 * i.val = (s.reg rdi).toNat + 128 * (blk' + 1) + 4 * i.val := by omega
        have ho2 : (s.reg rdi).toNat + 128 + 128 * blk' + 64 + 4 * i.val = (s.reg rdi).toNat + 128 * (blk' + 1) + 64 + 4 * i.val := by omega
        have hx1 : (s.reg rsi).toNat + 128 + 128 * blk' + 4 * i.val = (s.reg rsi).toNat + 128 * (blk' + 1) + 4 * i.val := by omega
        have hx2 : (s.reg rsi).toNat + 128 + 128 * blk' + 64 + 4 * i.val = (s.reg rsi).toNat + 128 * (blk' + 1) + 64 + 4 * i.val := by omega
        have hw1 : (s.reg rdx).toNat + 128 + 128 * blk' + 4 * i.val = (s.reg rdx).toNat + 128 * (blk' + 1) + 4 * i.val := by omega
        have hw2 : (s.reg rdx).toNat + 128 + 128 * blk' + 64 + 4 * i.val = (s.reg rdx).toNat + 128 * (blk' + 1) + 64 + 4 * i.val := by omega
        rw [ho1, ho2, hx1, hx2, hw1, hw2] at hi
        have hx1_eq : readD e1.mem ((s.reg rsi).toNat + 128 * (blk' + 1) + 4 * i.val) =
            readD s.mem ((s.reg rsi).toNat + 128 * (blk' + 1) + 4 * i.val) := by
          rw [he1_mem_eq]; unfold readD
          rw [readLE_writeZMM_disjoint (by omega), readLE_writeZMM_disjoint (by omega)]
        have hx2_eq : readD e1.mem ((s.reg rsi).toNat + 128 * (blk' + 1) + 64 + 4 * i.val) =
            readD s.mem ((s.reg rsi).toNat + 128 * (blk' + 1) + 64 + 4 * i.val) := by
          rw [he1_mem_eq]; unfold readD
          rw [readLE_writeZMM_disjoint (by omega), readLE_writeZMM_disjoint (by omega)]
        have hw1_eq : readD e1.mem ((s.reg rdx).toNat + 128 * (blk' + 1) + 4 * i.val) =
            readD s.mem ((s.reg rdx).toNat + 128 * (blk' + 1) + 4 * i.val) := by
          rw [he1_mem_eq]; unfold readD
          rw [readLE_writeZMM_disjoint (by omega), readLE_writeZMM_disjoint (by omega)]
        have hw2_eq : readD e1.mem ((s.reg rdx).toNat + 128 * (blk' + 1) + 64 + 4 * i.val) =
            readD s.mem ((s.reg rdx).toNat + 128 * (blk' + 1) + 64 + 4 * i.val) := by
          rw [he1_mem_eq]; unfold readD
          rw [readLE_writeZMM_disjoint (by omega), readLE_writeZMM_disjoint (by omega)]
        rw [hx1_eq, hx2_eq, hw1_eq, hw2_eq] at hi
        exact hi

/-- Lane-level IEEE-754 FMA & Mul specification corollaries connecting the machine
instructions directly to `IEEE754.fma` and `IEEE754.fmul`. -/
theorem sqStep16_lane_eq_ieee (acc x : ZVal) (i : Fin 16) :
    (sqStep16 acc x i).toNat =
      IEEE754.fma .binary32 .rn
        (nan3 .binary32 qbit32 qnan32 (x i).toNat (x i).toNat (acc i).toNat)
        (x i).toNat (x i).toNat (acc i).toNat :=
  fmadd32_eq_ieee (x i) (x i) (acc i)

theorem scaleVec16_lane_eq_ieee (inv : DWord) (x w : ZVal) (i : Fin 16) :
    (scaleVec16 inv x w i).toNat =
      IEEE754.fmul .binary32 .rn
        (nan2 .binary32 qbit32 qnan32 (mul32 (x i) inv).toNat (w i).toNat)
        (IEEE754.fmul .binary32 .rn
          (nan2 .binary32 qbit32 qnan32 (x i).toNat inv.toNat)
          (x i).toNat inv.toNat)
        (w i).toNat := by
  unfold scaleVec16
  rw [mul32_eq_ieee, mul32_eq_ieee]

end AsIf.X86.RMSNorm
