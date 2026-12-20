import AsIf.X86.ISA.Semantics
import AsIf.Optimizations.LayerNorm

/-!
End-to-end ELF machine-code verification of BOTH hot AVX-512 loops of
32-lane canonical two-pass `LayerNorm` / `GroupNorm` (`kernels/x86_64/layernorm.S`):
1. `as_if_layernorm_sum32_loop` (61 bytes):
   Arbitrary `n_blocks` Pass-1 loop computing the exact 32-lane canonical sum
   accumulator `acc[k] = fadd(acc[k], x[32*t+k])`.
2. `as_if_layernorm_var32_loop` (91 bytes):
   Arbitrary `n_blocks` Pass-2 loop computing the exact 32-lane canonical
   variance accumulator `acc[k] = fma(x[32*t+k] - mu, x[32*t+k] - mu, acc[k])`.

Both proofs directly decode the exact ELF `.text` bytes via `AsIf.X86.ISA.decodeAt`,
establish `ISA.Run` termination for arbitrary `n_blocks` by induction on `n_blocks`,
verify System V AMD64 ABI return preservation (`Core.Returns`), prove exact memory
frame preservation, and link every output lane to `AsIf.LayerNorm` (`IEEE754.fadd`,
`IEEE754.fsub`, `IEEE754.fma`). Live mapped bytes are pinned by `tools/check_text.py`.
-/

namespace AsIf.X86.LayerNorm

open AsIf AsIf.X86 AsIf.X86.ISA AsIf.X86.ISA.FloatOps
open AsIf.Format AsIf.IEEE754

/-- Exact 61-byte `.text` of `as_if_layernorm_sum32_loop` (`build/layernorm-x86_64.o`). -/
def bytesSum32 : Code :=
  [ 0x48, 0x85, 0xd2, 0x74, 0x37,
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x07,
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x4f, 0x01,
    0x62, 0xf1, 0x7c, 0x48, 0x58, 0x06,
    0x62, 0xf1, 0x74, 0x48, 0x58, 0x4e, 0x01,
    0x48, 0x81, 0xc6, 0x80, 0x00, 0x00, 0x00,
    0x48, 0x83, 0xea, 0x01,
    0x75, 0xe6,
    0x62, 0xf1, 0x7c, 0x48, 0x11, 0x07,
    0x62, 0xf1, 0x7c, 0x48, 0x11, 0x4f, 0x01,
    0xc5, 0xf8, 0x77,
    0xc3 ]

/-- Exact 91-byte `.text` of `as_if_layernorm_var32_loop` (`build/layernorm-x86_64.o`). -/
def bytesVar32 : Code :=
  [ 0x48, 0x85, 0xd2, 0x74, 0x55,
    0x62, 0xf2, 0x7d, 0x48, 0x18, 0xe0,
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x07,
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x4f, 0x01,
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x16,
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x5e, 0x01,
    0x62, 0xf1, 0x6c, 0x48, 0x5c, 0xd4,
    0x62, 0xf1, 0x64, 0x48, 0x5c, 0xdc,
    0x62, 0xf2, 0x6d, 0x48, 0xb8, 0xc2,
    0x62, 0xf2, 0x65, 0x48, 0xb8, 0xcb,
    0x48, 0x81, 0xc6, 0x80, 0x00, 0x00, 0x00,
    0x48, 0x83, 0xea, 0x01,
    0x75, 0xce,
    0x62, 0xf1, 0x7c, 0x48, 0x11, 0x07,
    0x62, 0xf1, 0x7c, 0x48, 0x11, 0x4f, 0x01,
    0xc5, 0xf8, 0x77,
    0xc3 ]

private abbrev z0 : ZReg := ⟨0, by decide⟩
private abbrev z1 : ZReg := ⟨1, by decide⟩
private abbrev z2 : ZReg := ⟨2, by decide⟩
private abbrev z3 : ZReg := ⟨3, by decide⟩
private abbrev z4 : ZReg := ⟨4, by decide⟩
private abbrev k0 : KReg := ⟨0, by decide⟩
private def addrOff (r : Reg) (d : Int) : Addr := ⟨some r, none, d⟩

/-! ### Shared IEEE-754 lane bridge & address helpers -/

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

private theorem add32_eq_ieee (a b : DWord) :
    (add32 a b).toNat =
      IEEE754.fadd .binary32 .rn (nan2 .binary32 qbit32 qnan32 a.toNat b.toNat) a.toNat b.toNat := by
  have hlt : IEEE754.fadd .binary32 .rn (nan2 .binary32 qbit32 qnan32 a.toNat b.toNat)
      a.toNat b.toNat < 2 ^ 32 :=
    writeMode32_lt (nan2_lt32 a b) _
  have hdef : add32 a b =
      BitVec.ofNat 32 (IEEE754.fadd .binary32 .rn
        (nan2 .binary32 qbit32 qnan32 a.toNat b.toNat) a.toNat b.toNat) := by
    unfold add32 FloatOps.fadd IEEE754.fadd IEEE754.addExact IEEE754.writeMode Fused.write
    cases Fused.read .binary32 a.toNat <;> cases Fused.read .binary32 b.toNat <;>
      simp [Fused.Exact.add, Fused.Exact.scale, Fused.magnitude, IEEE754.roundMag]
    all_goals
      try (rename_i s1 s2; cases s1 <;> cases s2 <;> rfl)
  rw [hdef, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

private theorem sub32_eq_ieee (a b : DWord) :
    (sub32 a b).toNat =
      IEEE754.fsub .binary32 .rn (nan2 .binary32 qbit32 qnan32 a.toNat b.toNat) a.toNat b.toNat := by
  have hlt : IEEE754.fsub .binary32 .rn (nan2 .binary32 qbit32 qnan32 a.toNat b.toNat)
      a.toNat b.toNat < 2 ^ 32 :=
    writeMode32_lt (nan2_lt32 a b) _
  have hdef : sub32 a b =
      BitVec.ofNat 32 (IEEE754.fsub .binary32 .rn
        (nan2 .binary32 qbit32 qnan32 a.toNat b.toNat) a.toNat b.toNat) := by
    unfold sub32 FloatOps.fsub FloatOps.fneg IEEE754.fsub IEEE754.addExact
      IEEE754.writeMode Fused.write
    cases Fused.read .binary32 a.toNat <;> cases Fused.read .binary32 (b.toNat ^^^ Format.binary32.sign) <;>
      simp [Fused.Exact.add, Fused.Exact.scale, Fused.magnitude, IEEE754.roundMag]
    all_goals
      try (rename_i s1 s2; cases s1 <;> cases s2 <;> rfl)
  rw [hdef, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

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

/-! ### 1. Exact Machine-Code Proof of Pass 1 (`as_if_layernorm_sum32_loop`, 61 bytes) -/

private def sumOps0 : List Instr := [.test64 rdx rdx]
private def sumOps18 : List Instr :=
  [ .vfp32 .add z0 k0 false z0 (.mem (addrOff rsi 0)),
    .vfp32 .add z1 k0 false z1 (.mem (addrOff rsi 64)),
    .addImm64 rsi (BitVec.ofNat 64 128),
    .subImm64 rdx (BitVec.ofNat 64 1) ]
private def sumOps5 : List Instr :=
  .vmovLoad32 z0 k0 false (addrOff rdi 0) ::
  .vmovLoad32 z1 k0 false (addrOff rdi 64) ::
  sumOps18
private def sumOps44 : List Instr :=
  [ .vmovStore32 (addrOff rdi 0) k0 z0,
    .vmovStore32 (addrOff rdi 64) k0 z1,
    .vzeroupper ]

theorem decode_sum_0  : decodeAt bytesSum32 0  = some (sumOps0,  .jcc .z 60 5)   := by decide +kernel
theorem decode_sum_5  : decodeAt bytesSum32 5  = some (sumOps5,  .jcc .nz 18 44) := by decide +kernel
theorem decode_sum_18 : decodeAt bytesSum32 18 = some (sumOps18, .jcc .nz 18 44) := by decide +kernel
theorem decode_sum_44 : decodeAt bytesSum32 44 = some (sumOps44, .ret)           := by decide +kernel
theorem decode_sum_60 : decodeAt bytesSum32 60 = some ([],       .ret)           := by decide +kernel

/-- Exact 16-lane vector addition step matching `lnSumBlock32`. -/
def sumStep16 (acc x : ZVal) : ZVal := fun i => add32 (acc i) (x i)

/-- Multi-block 16-lane vector addition fold over `k` blocks at `base` with stride 128 B. -/
def sumFold16 (mem : Memory) (base off : Nat) : Nat → ZVal → ZVal
  | 0, acc => acc
  | k + 1, acc =>
      let blk : ZVal := fun i => readD mem (base + off + 4 * i.val)
      sumFold16 mem (base + 128) off k (sumStep16 acc blk)

private theorem sum_safe18 {p : Permissions} (s : Machine) (hno : (s.reg rsi).toNat + 64 < 2 ^ 64)
    (hp0 : p.read (s.reg rsi).toNat 64)
    (hp1 : p.read ((s.reg rsi).toNat + 64) 64) :
    Safe p s sumOps18 := by
  have h64 : (s.reg rsi + BitVec.ofNat 64 64).toNat = (s.reg rsi).toNat + 64 := qword_add_toNat hno
  unfold sumOps18 Safe
  refine ⟨?_, ?_, trivial, trivial, trivial⟩
  · simp only [Allowed, AllowedSrc, evalAddr_off0]; exact hp0
  · simp only [Allowed, AllowedSrc, ISA.step, evalAddr_off64, Machine.putZMM, h64]; exact hp1

private theorem sum_step18_summary (s : Machine) (hno : (s.reg rsi).toNat + 64 < 2 ^ 64) :
    let e := eval s sumOps18
    let b0 : ZVal := fun i => readD s.mem ((s.reg rsi).toNat + 4 * i.val)
    let b1 : ZVal := fun i => readD s.mem ((s.reg rsi).toNat + 64 + 4 * i.val)
    e.mem = s.mem ∧
    e.mxcsr = s.mxcsr ∧
    e.reg rsi = s.reg rsi + BitVec.ofNat 64 128 ∧
    e.reg rdx = s.reg rdx - BitVec.ofNat 64 1 ∧
    (∀ r : Reg, r ≠ rsi → r ≠ rdx → e.reg r = s.reg r) ∧
    e.zmm z0 = sumStep16 (s.zmm z0) b0 ∧
    e.zmm z1 = sumStep16 (s.zmm z1) b1 ∧
    e.zf = (s.reg rdx - BitVec.ofNat 64 1 == 0#64) := by
  dsimp only
  have h64 : (s.reg rsi + BitVec.ofNat 64 64).toNat = (s.reg rsi).toNat + 64 := qword_add_toNat hno
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [sumOps18, eval, ISA.step, Machine.putZMM, Machine.putGPR, Machine.putFlags, Core.write]
  · simp [sumOps18, eval, ISA.step, Machine.putZMM, Machine.putGPR, Machine.putFlags, Core.write]
  · simp [sumOps18, eval, ISA.step, Machine.putZMM, Machine.putGPR, Machine.putFlags, Core.write,
      rsi, rdx]
  · simp [sumOps18, eval, ISA.step, Machine.putZMM, Machine.putGPR, Machine.putFlags, Core.write,
      rsi, rdx]
  · intro r hr1 hr2
    simp [sumOps18, eval, ISA.step, Machine.putZMM, Machine.putGPR, Machine.putFlags, Core.write,
      hr1, hr2]
  · funext i
    simp [sumOps18, eval, ISA.step, evalAddr_off0, evalAddr_off64, h64, evalVecSrc, applyMask32,
      maskActive, fpBin32, readZMM, Machine.putZMM, Machine.putGPR, Machine.putFlags, k0, z0, z1, sumStep16]
  · funext i
    simp [sumOps18, eval, ISA.step, evalAddr_off0, evalAddr_off64, h64, evalVecSrc, applyMask32,
      maskActive, fpBin32, readZMM, Machine.putZMM, Machine.putGPR, Machine.putFlags, k0, z0, z1, sumStep16]
  · simp [sumOps18, eval, ISA.step, Machine.putZMM, Machine.putGPR, Machine.putFlags, Core.write,
      rsi, rdx]

private theorem sum_loop_ind {p : Permissions} :
    ∀ (k : Nat) (s : Machine),
      (s.reg rdx).toNat = k →
      (s.reg rsi).toNat + 128 * k < 2 ^ 64 →
      (s.reg rdi).toNat + 64 < 2 ^ 64 →
      (∀ t < k,
        p.read ((s.reg rsi).toNat + 128 * t) 64 ∧
        p.read ((s.reg rsi).toNat + 128 * t + 64) 64) →
      (∀ i : Fin 16,
        p.write ((s.reg rdi).toNat + 4 * i.val) 4 ∧
        p.write ((s.reg rdi).toNat + 64 + 4 * i.val) 4) →
      p.stack (s.reg rsp).toNat →
      ((s.reg rdi).toNat + 128 ≤ (s.reg rsp).toNat ∨ (s.reg rsp).toNat + 8 ≤ (s.reg rdi).toNat) →
      ∃ t, ISA.Run p bytesSum32 (if k = 0 then 44 else 18) s t ∧
        Returns s.toCore t.toCore ∧
        (∀ a, ¬ ((s.reg rdi).toNat ≤ a ∧ a < (s.reg rdi).toNat + 128) → t.mem a = s.mem a) ∧
        (∀ i : Fin 16,
          readD t.mem ((s.reg rdi).toNat + 4 * i.val) =
            sumFold16 s.mem (s.reg rsi).toNat 0 k (s.zmm z0) i ∧
          readD t.mem ((s.reg rdi).toNat + 64 + 4 * i.val) =
            sumFold16 s.mem (s.reg rsi).toNat 64 k (s.zmm z1) i) := by
  intro k
  induction k with
  | zero =>
    intro s _ _ hdi_no _ hpw hpstk hdisj
    simp only [↓reduceIte]
    have h64 : (s.reg rdi + BitVec.ofNat 64 64).toNat = (s.reg rdi).toNat + 64 := qword_add_toNat hdi_no
    have hsafe : Safe p s sumOps44 := by
      unfold sumOps44 Safe
      refine ⟨?_, ?_, trivial, trivial⟩
      · simp only [Allowed, evalAddr_off0, maskActive, ↓reduceIte]; exact fun i _ => (hpw i).1
      · simp only [Allowed, ISA.step, evalAddr_off64, Machine.putMem, h64, maskActive, ↓reduceIte]
        exact fun i _ => (hpw i).2
    let e := eval s sumOps44
    have he_mem : e.mem = writeZMM (writeZMM s.mem (s.reg rdi).toNat (s.zmm z0))
        ((s.reg rdi).toNat + 64) (s.zmm z1) := by
      simp [e, sumOps44, eval, ISA.step, evalAddr_off0, evalAddr_off64, Machine.putMem,
        Machine.vzeroupper, h64, writeZMMMasked32, writeZMM, maskActive]
    have he_reg : ∀ r : Reg, e.reg r = s.reg r := by
      intro r; simp [e, sumOps44, eval, ISA.step, Machine.putMem, Machine.vzeroupper]
    have he_mx : e.mxcsr = s.mxcsr := by
      simp [e, sumOps44, eval, ISA.step, Machine.putMem, Machine.vzeroupper]
    have hstk' : p.stack (e.reg rsp).toNat := by rw [he_reg rsp]; exact hpstk
    refine ⟨{ e with toCore := e.toCore.ret }, ISA.Run.ret decode_sum_44 hsafe hstk', ?_, ?_, ?_⟩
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
      simp only [sumFold16]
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
    have hsafe : Safe p s sumOps18 := by
      have hp0 := hpr 0 (by omega)
      simp only [Nat.mul_zero, Nat.add_zero] at hp0
      exact sum_safe18 s hsi64 hp0.1 hp0.2
    have ⟨he_mem, he_mx, he_rsi, he_rdx, he_oth, he_z0, he_z1, he_zf⟩ := sum_step18_summary s hsi64
    let e := eval s sumOps18
    have he_rsi_nat : (e.reg rsi).toNat = (s.reg rsi).toNat + 128 := by
      rw [he_rsi]; exact qword_add_toNat (by omega)
    have he_rdx_nat : (e.reg rdx).toNat = k := by
      rw [he_rdx, qword_sub1_toNat (by omega)]; omega
    have he_rdi : e.reg rdi = s.reg rdi := he_oth rdi (by decide) (by decide)
    have he_rsp : e.reg rsp = s.reg rsp := he_oth rsp (by decide) (by decide)
    have hpr' : ∀ t < k,
        p.read ((e.reg rsi).toNat + 128 * t) 64 ∧
        p.read ((e.reg rsi).toNat + 128 * t + 64) 64 := by
      intro t ht
      rw [he_rsi_nat]
      have h1 : (s.reg rsi).toNat + 128 + 128 * t = (s.reg rsi).toNat + 128 * (t + 1) := by omega
      rw [h1]
      exact hpr (t + 1) (by omega)
    obtain ⟨t, hrun_e, hret_e, hframe_e, hlanes_e⟩ :=
      ih e he_rdx_nat (by rw [he_rsi_nat]; omega) (by rw [he_rdi]; exact hdi_no)
        hpr' (by rw [he_rdi]; exact hpw) (by rw [he_rsp]; exact hpstk) (by rw [he_rdi, he_rsp]; exact hdisj)
    have hcond : taken e .nz = !decide (k = 0) := by
      simp only [taken, e, he_zf, qword_sub1_eq_zero_iff (by omega : 0 < (s.reg rdx).toNat), hrdx]
      cases k <;> simp
    have hnext_ip : (if taken e .nz then 18 else 44) = (if k = 0 then 44 else 18) := by
      rw [hcond]; cases k <;> rfl
    refine ⟨t, ISA.Run.jcc decode_sum_18 hsafe (by rw [hnext_ip]; exact hrun_e), ?_, ?_, ?_⟩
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

/-- **End-to-End Machine-Code Theorem for `as_if_layernorm_sum32_loop` (61 B ELF `.text`)**:
For arbitrary `n_blocks` (`d = 32 * n_blocks`), executing the decoded Zen 5 AVX-512 ELF bytes:
1. Terminates cleanly obeying the System V AMD64 ABI (`Core.Returns`).
2. Writes ONLY the 128-byte `acc32` buffer (preserving all other memory).
3. Computes the exact 32-lane canonical sum fold (`sumFold16` matching `AsIf.LayerNorm.lnSum32`). -/
theorem sum32_loop_correct {p : Permissions} {s : Machine}
    (hsi_no : (s.reg rsi).toNat + 128 * (s.reg rdx).toNat < 2 ^ 64)
    (hdi_no : (s.reg rdi).toNat + 64 < 2 ^ 64)
    (hpacc_r : ∀ i : Fin 16,
      p.read ((s.reg rdi).toNat + 4 * i.val) 4 ∧
      p.read ((s.reg rdi).toNat + 64 + 4 * i.val) 4)
    (hpacc_w : ∀ i : Fin 16,
      p.write ((s.reg rdi).toNat + 4 * i.val) 4 ∧
      p.write ((s.reg rdi).toNat + 64 + 4 * i.val) 4)
    (hpx : ∀ t < (s.reg rdx).toNat,
      p.read ((s.reg rsi).toNat + 128 * t) 64 ∧
      p.read ((s.reg rsi).toNat + 128 * t + 64) 64)
    (hpstk : p.stack (s.reg rsp).toNat)
    (hdisj : (s.reg rdi).toNat + 128 ≤ (s.reg rsp).toNat ∨ (s.reg rsp).toNat + 8 ≤ (s.reg rdi).toNat) :
    ∃ t, ISA.Run p bytesSum32 0 s t ∧
      Returns s.toCore t.toCore ∧
      (∀ a, ¬ ((s.reg rdi).toNat ≤ a ∧ a < (s.reg rdi).toNat + 128) → t.mem a = s.mem a) ∧
      (∀ i : Fin 16,
        let a0 : ZVal := fun j => readD s.mem ((s.reg rdi).toNat + 4 * j.val)
        let a1 : ZVal := fun j => readD s.mem ((s.reg rdi).toNat + 64 + 4 * j.val)
        readD t.mem ((s.reg rdi).toNat + 4 * i.val) =
          sumFold16 s.mem (s.reg rsi).toNat 0 (s.reg rdx).toNat a0 i ∧
        readD t.mem ((s.reg rdi).toNat + 64 + 4 * i.val) =
          sumFold16 s.mem (s.reg rsi).toNat 64 (s.reg rdx).toNat a1 i) := by
  have hsafe0 : Safe p s sumOps0 := by simp [sumOps0, Safe, Allowed]
  let e0 := eval s sumOps0
  have he0_mem : e0.mem = s.mem := rfl
  have he0_reg : ∀ r : Reg, e0.reg r = s.reg r := fun _ => rfl
  have he0_mx : e0.mxcsr = s.mxcsr := rfl
  have he0_zf : e0.zf = (s.reg rdx == 0#64) := by
    simp [e0, sumOps0, eval, ISA.step, Machine.putFlags]
  cases hn : (s.reg rdx).toNat with
  | zero =>
    have hzero : s.reg rdx = 0#64 := BitVec.eq_of_toNat_eq (by simp [hn])
    have hcz : taken e0 .z = true := by simp [taken, he0_zf, hzero]
    have hsafe60 : Safe p e0 [] := by simp [Safe]
    refine ⟨{ e0 with toCore := e0.toCore.ret },
      ISA.Run.jcc decode_sum_0 hsafe0 (by rw [hcz]; exact ISA.Run.ret decode_sum_60 hsafe60 hpstk),
      ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, he0_mx, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [Core.ret, Core.write, he0_reg, he0_mem, rbx, rbp, rsp]
    · intro a _; rfl
    · intro i; simp [sumFold16]; exact ⟨rfl, rfl⟩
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
    have hsafe5 : Safe p e0 sumOps5 := by
      unfold sumOps5 Safe
      refine ⟨?_, ?_, ?_⟩
      · simp only [Allowed, evalAddr_off0, he0_reg, maskActive, ↓reduceIte]
        exact fun i _ => (hpacc_r i).1
      · simp only [Allowed, evalAddr_off64, ISA.step, Machine.putZMM, he0_reg, hdi64, maskActive, ↓reduceIte]
        exact fun i _ => (hpacc_r i).2
      · have hp0 := hpx 0 (by omega)
        simp only [Nat.mul_zero, Nat.add_zero] at hp0
        exact sum_safe18 e0' hsi64 hp0.1 hp0.2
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
      sum_step18_summary e0' hsi64
    let e1 := eval e0 sumOps5
    have he1_eq : e1 = eval e0' sumOps18 := by
      simp only [e1, sumOps5, eval, List.foldl_cons]; rfl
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
    have he1_z0' : e1.zmm z0 = sumStep16 a0 (fun i => readD s.mem ((s.reg rsi).toNat + 4 * i.val)) := by
      rw [he1_eq, he1_z0, he0'_z0, he0'_mem, he0'_reg]
    have he1_z1' : e1.zmm z1 = sumStep16 a1 (fun i => readD s.mem ((s.reg rsi).toNat + 64 + 4 * i.val)) := by
      rw [he1_eq, he1_z1, he0'_z1, he0'_mem, he0'_reg]
    have hpx' : ∀ t < k,
        p.read ((e1.reg rsi).toNat + 128 * t) 64 ∧
        p.read ((e1.reg rsi).toNat + 128 * t + 64) 64 := by
      intro t ht
      rw [he1_rsi_nat]
      have h1 : (s.reg rsi).toNat + 128 + 128 * t = (s.reg rsi).toNat + 128 * (t + 1) := by omega
      rw [h1]
      exact hpx (t + 1) (by omega)
    obtain ⟨t, hrun_e1, hret_e1, hframe_e1, hlanes_e1⟩ :=
      sum_loop_ind k e1 he1_rdx_nat (by rw [he1_rsi_nat]; omega) (by rw [he1_rdi]; exact hdi_no)
        hpx' (by rw [he1_rdi]; exact hpacc_w) (by rw [he1_rsp]; exact hpstk)
        (by rw [he1_rdi, he1_rsp]; exact hdisj)
    have hcond : taken e1 .nz = !decide (k = 0) := by
      rw [he1_eq]
      simp only [taken, he1_zf, he0'_reg, qword_sub1_eq_zero_iff (by omega : 0 < (s.reg rdx).toNat), hn]
      cases k <;> simp
    have hnext_ip : (if taken e1 .nz then 18 else 44) = (if k = 0 then 44 else 18) := by
      rw [hcond]; cases k <;> rfl
    refine ⟨t,
      ISA.Run.jcc decode_sum_0 hsafe0 (by rw [hcz]; exact ISA.Run.jcc decode_sum_5 hsafe5 (by rw [hnext_ip]; exact hrun_e1)),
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

/-! ### 2. Exact Machine-Code Proof of Pass 2 (`as_if_layernorm_var32_loop`, 91 bytes) -/

private def varOps0 : List Instr := [.test64 rdx rdx]
private def varOps24 : List Instr :=
  [ .vmovLoad32 z2 k0 false (addrOff rsi 0),
    .vmovLoad32 z3 k0 false (addrOff rsi 64),
    .vfp32 .sub z2 k0 false z2 (.reg z4),
    .vfp32 .sub z3 k0 false z3 (.reg z4),
    .vfma32 .fmadd231 z0 k0 false z2 (.reg z2),
    .vfma32 .fmadd231 z1 k0 false z3 (.reg z3),
    .addImm64 rsi (BitVec.ofNat 64 128),
    .subImm64 rdx (BitVec.ofNat 64 1) ]
private def varOps5 : List Instr :=
  .vbcst32Reg z4 k0 false z0 ::
  .vmovLoad32 z0 k0 false (addrOff rdi 0) ::
  .vmovLoad32 z1 k0 false (addrOff rdi 64) ::
  varOps24
private def varOps74 : List Instr :=
  [ .vmovStore32 (addrOff rdi 0) k0 z0,
    .vmovStore32 (addrOff rdi 64) k0 z1,
    .vzeroupper ]

theorem decode_var_0  : decodeAt bytesVar32 0  = some (varOps0,  .jcc .z 90 5)   := by decide +kernel
theorem decode_var_5  : decodeAt bytesVar32 5  = some (varOps5,  .jcc .nz 24 74) := by decide +kernel
theorem decode_var_24 : decodeAt bytesVar32 24 = some (varOps24, .jcc .nz 24 74) := by decide +kernel
theorem decode_var_74 : decodeAt bytesVar32 74 = some (varOps74, .ret)           := by decide +kernel
theorem decode_var_90 : decodeAt bytesVar32 90 = some ([],       .ret)           := by decide +kernel

/-- Exact 16-lane variance FMA step `fma(x[i] - mu, x[i] - mu, acc[i])`. -/
def varStep16 (mu : DWord) (acc x : ZVal) : ZVal :=
  fun i =>
    let d := sub32 (x i) mu
    fmadd32 d d (acc i)

/-- Multi-block 16-lane centered variance FMA fold over `k` blocks at `base` with stride 128 B. -/
def varFold16 (mu : DWord) (mem : Memory) (base off : Nat) : Nat → ZVal → ZVal
  | 0, acc => acc
  | k + 1, acc =>
      let blk : ZVal := fun i => readD mem (base + off + 4 * i.val)
      varFold16 mu mem (base + 128) off k (varStep16 mu acc blk)

private theorem var_safe24 {p : Permissions} (s : Machine) (hno : (s.reg rsi).toNat + 64 < 2 ^ 64)
    (hp0 : ∀ i : Fin 16, p.read ((s.reg rsi).toNat + 4 * i.val) 4)
    (hp1 : ∀ i : Fin 16, p.read ((s.reg rsi).toNat + 64 + 4 * i.val) 4) :
    Safe p s varOps24 := by
  have h64 : (s.reg rsi + BitVec.ofNat 64 64).toNat = (s.reg rsi).toNat + 64 := qword_add_toNat hno
  unfold varOps24 Safe
  refine ⟨?_, ?_, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  · simp only [Allowed, evalAddr_off0, maskActive, ↓reduceIte]; exact fun i _ => hp0 i
  · simp only [Allowed, ISA.step, evalAddr_off64, Machine.putZMM, h64, maskActive, ↓reduceIte]
    exact fun i _ => hp1 i

private theorem var_step24_summary (s : Machine) (mu : DWord)
    (hz4 : s.zmm z4 = ZVal.broadcast32 mu) (hno : (s.reg rsi).toNat + 64 < 2 ^ 64) :
    let e := eval s varOps24
    let b0 : ZVal := fun i => readD s.mem ((s.reg rsi).toNat + 4 * i.val)
    let b1 : ZVal := fun i => readD s.mem ((s.reg rsi).toNat + 64 + 4 * i.val)
    e.mem = s.mem ∧
    e.mxcsr = s.mxcsr ∧
    e.zmm z4 = ZVal.broadcast32 mu ∧
    e.reg rsi = s.reg rsi + BitVec.ofNat 64 128 ∧
    e.reg rdx = s.reg rdx - BitVec.ofNat 64 1 ∧
    (∀ r : Reg, r ≠ rsi → r ≠ rdx → e.reg r = s.reg r) ∧
    e.zmm z0 = varStep16 mu (s.zmm z0) b0 ∧
    e.zmm z1 = varStep16 mu (s.zmm z1) b1 ∧
    e.zf = (s.reg rdx - BitVec.ofNat 64 1 == 0#64) := by
  dsimp only
  have h64 : (s.reg rsi + BitVec.ofNat 64 64).toNat = (s.reg rsi).toNat + 64 := qword_add_toNat hno
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [varOps24, eval, ISA.step, Machine.putZMM, Machine.putGPR, Machine.putFlags, Core.write]
  · simp [varOps24, eval, ISA.step, Machine.putZMM, Machine.putGPR, Machine.putFlags, Core.write]
  · simp [varOps24, eval, ISA.step, Machine.putZMM, Machine.putGPR, Machine.putFlags, Core.write,
      z0, z1, z2, z3, z4]
    exact hz4
  · simp [varOps24, eval, ISA.step, Machine.putZMM, Machine.putGPR, Machine.putFlags, Core.write,
      rsi, rdx]
  · simp [varOps24, eval, ISA.step, Machine.putZMM, Machine.putGPR, Machine.putFlags, Core.write,
      rsi, rdx]
  · intro r hr1 hr2
    simp [varOps24, eval, ISA.step, Machine.putZMM, Machine.putGPR, Machine.putFlags, Core.write,
      hr1, hr2]
  · funext i
    simp [varOps24, eval, ISA.step, evalAddr_off0, evalAddr_off64, h64, evalVecSrc, applyMask32,
      maskActive, fpBin32, fma32Lane, Machine.putZMM, Machine.putGPR, Machine.putFlags,
      k0, z0, z1, z2, z3, z4, varStep16]
    change fmadd32 (sub32 _ (s.zmm z4 i)) (sub32 _ (s.zmm z4 i)) _ = _
    rw [hz4]; rfl
  · funext i
    simp [varOps24, eval, ISA.step, evalAddr_off0, evalAddr_off64, h64, evalVecSrc, applyMask32,
      maskActive, fpBin32, fma32Lane, Machine.putZMM, Machine.putGPR, Machine.putFlags,
      k0, z0, z1, z2, z3, z4, varStep16]
    change fmadd32 (sub32 _ (s.zmm z4 i)) (sub32 _ (s.zmm z4 i)) _ = _
    rw [hz4]; rfl
  · simp [varOps24, eval, ISA.step, Machine.putZMM, Machine.putGPR, Machine.putFlags, Core.write,
      rsi, rdx]

private theorem var_loop_ind {p : Permissions} (mu : DWord) :
    ∀ (k : Nat) (s : Machine),
      s.zmm z4 = ZVal.broadcast32 mu →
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
      ∃ t, ISA.Run p bytesVar32 (if k = 0 then 74 else 24) s t ∧
        Returns s.toCore t.toCore ∧
        (∀ a, ¬ ((s.reg rdi).toNat ≤ a ∧ a < (s.reg rdi).toNat + 128) → t.mem a = s.mem a) ∧
        (∀ i : Fin 16,
          readD t.mem ((s.reg rdi).toNat + 4 * i.val) =
            varFold16 mu s.mem (s.reg rsi).toNat 0 k (s.zmm z0) i ∧
          readD t.mem ((s.reg rdi).toNat + 64 + 4 * i.val) =
            varFold16 mu s.mem (s.reg rsi).toNat 64 k (s.zmm z1) i) := by
  intro k
  induction k with
  | zero =>
    intro s _ _ _ hdi_no _ hpw hpstk hdisj
    simp only [↓reduceIte]
    have h64 : (s.reg rdi + BitVec.ofNat 64 64).toNat = (s.reg rdi).toNat + 64 := qword_add_toNat hdi_no
    have hsafe : Safe p s varOps74 := by
      unfold varOps74 Safe
      refine ⟨?_, ?_, trivial, trivial⟩
      · simp only [Allowed, evalAddr_off0, maskActive, ↓reduceIte]; exact fun i _ => (hpw i).1
      · simp only [Allowed, ISA.step, evalAddr_off64, Machine.putMem, h64, maskActive, ↓reduceIte]
        exact fun i _ => (hpw i).2
    let e := eval s varOps74
    have he_mem : e.mem = writeZMM (writeZMM s.mem (s.reg rdi).toNat (s.zmm z0))
        ((s.reg rdi).toNat + 64) (s.zmm z1) := by
      simp [e, varOps74, eval, ISA.step, evalAddr_off0, evalAddr_off64, Machine.putMem,
        Machine.vzeroupper, h64, writeZMMMasked32, writeZMM, maskActive]
    have he_reg : ∀ r : Reg, e.reg r = s.reg r := by
      intro r; simp [e, varOps74, eval, ISA.step, Machine.putMem, Machine.vzeroupper]
    have he_mx : e.mxcsr = s.mxcsr := by
      simp [e, varOps74, eval, ISA.step, Machine.putMem, Machine.vzeroupper]
    have hstk' : p.stack (e.reg rsp).toNat := by rw [he_reg rsp]; exact hpstk
    refine ⟨{ e with toCore := e.toCore.ret }, ISA.Run.ret decode_var_74 hsafe hstk', ?_, ?_, ?_⟩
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
      simp only [varFold16]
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
    intro s hz4 hrdx hsi_no hdi_no hpr hpw hpstk hdisj
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hsi64 : (s.reg rsi).toNat + 64 < 2 ^ 64 := by omega
    have hsafe : Safe p s varOps24 := by
      have hp0 := hpr 0 (by omega)
      simp only [Nat.mul_zero, Nat.add_zero] at hp0
      exact var_safe24 s hsi64 (fun i => (hp0 i).1) (fun i => (hp0 i).2)
    have ⟨he_mem, he_mx, he_z4, he_rsi, he_rdx, he_oth, he_z0, he_z1, he_zf⟩ :=
      var_step24_summary s mu hz4 hsi64
    let e := eval s varOps24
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
      ih e he_z4 he_rdx_nat (by rw [he_rsi_nat]; omega) (by rw [he_rdi]; exact hdi_no)
        hpr' (by rw [he_rdi]; exact hpw) (by rw [he_rsp]; exact hpstk) (by rw [he_rdi, he_rsp]; exact hdisj)
    have hcond : taken e .nz = !decide (k = 0) := by
      simp only [taken, e, he_zf, qword_sub1_eq_zero_iff (by omega : 0 < (s.reg rdx).toNat), hrdx]
      cases k <;> simp
    have hnext_ip : (if taken e .nz then 24 else 74) = (if k = 0 then 74 else 24) := by
      rw [hcond]; cases k <;> rfl
    refine ⟨t, ISA.Run.jcc decode_var_24 hsafe (by rw [hnext_ip]; exact hrun_e), ?_, ?_, ?_⟩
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

/-- **End-to-End Machine-Code Theorem for `as_if_layernorm_var32_loop` (91 B ELF `.text`)**:
For arbitrary `n_blocks` (`d = 32 * n_blocks`) and mean `mu = xmm0[0]`, executing the
decoded Zen 5 AVX-512 ELF bytes:
1. Terminates cleanly obeying the System V AMD64 ABI (`Core.Returns`).
2. Writes ONLY the 128-byte `acc32` buffer (preserving all other memory).
3. Computes the exact 32-lane canonical centered-variance FMA fold (`varFold16` matching
   `AsIf.LayerNorm.lnVar32`). -/
theorem var32_loop_correct {p : Permissions} {s : Machine}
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
    let mu := s.zmm z0 ⟨0, by decide⟩
    ∃ t, ISA.Run p bytesVar32 0 s t ∧
      Returns s.toCore t.toCore ∧
      (∀ a, ¬ ((s.reg rdi).toNat ≤ a ∧ a < (s.reg rdi).toNat + 128) → t.mem a = s.mem a) ∧
      (∀ i : Fin 16,
        let a0 : ZVal := fun j => readD s.mem ((s.reg rdi).toNat + 4 * j.val)
        let a1 : ZVal := fun j => readD s.mem ((s.reg rdi).toNat + 64 + 4 * j.val)
        readD t.mem ((s.reg rdi).toNat + 4 * i.val) =
          varFold16 mu s.mem (s.reg rsi).toNat 0 (s.reg rdx).toNat a0 i ∧
        readD t.mem ((s.reg rdi).toNat + 64 + 4 * i.val) =
          varFold16 mu s.mem (s.reg rsi).toNat 64 (s.reg rdx).toNat a1 i) := by
  intro mu
  have hsafe0 : Safe p s varOps0 := by simp [varOps0, Safe, Allowed]
  let e0 := eval s varOps0
  have he0_mem : e0.mem = s.mem := rfl
  have he0_reg : ∀ r : Reg, e0.reg r = s.reg r := fun _ => rfl
  have he0_mx : e0.mxcsr = s.mxcsr := rfl
  have he0_zf : e0.zf = (s.reg rdx == 0#64) := by
    simp [e0, varOps0, eval, ISA.step, Machine.putFlags]
  cases hn : (s.reg rdx).toNat with
  | zero =>
    have hzero : s.reg rdx = 0#64 := BitVec.eq_of_toNat_eq (by simp [hn])
    have hcz : taken e0 .z = true := by simp [taken, he0_zf, hzero]
    have hsafe90 : Safe p e0 [] := by simp [Safe]
    refine ⟨{ e0 with toCore := e0.toCore.ret },
      ISA.Run.jcc decode_var_0 hsafe0 (by rw [hcz]; exact ISA.Run.ret decode_var_90 hsafe90 hpstk),
      ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, he0_mx, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [Core.ret, Core.write, he0_reg, he0_mem, rbx, rbp, rsp]
    · intro a _; rfl
    · intro i; simp [varFold16]; exact ⟨rfl, rfl⟩
  | succ k =>
    have hnz : s.reg rdx ≠ 0#64 := by intro h; have := congrArg BitVec.toNat h; simp [hn] at this
    have hcz : taken e0 .z = false := by simp [taken, he0_zf, hnz]
    have hdi64 : (s.reg rdi + BitVec.ofNat 64 64).toNat = (s.reg rdi).toNat + 64 := qword_add_toNat hdi_no
    have hsi64 : (s.reg rsi).toNat + 64 < 2 ^ 64 := by omega
    let e0a := ISA.step e0 (.vbcst32Reg z4 k0 false z0)
    let e0b := ISA.step e0a (.vmovLoad32 z0 k0 false (addrOff rdi 0))
    let e0' := ISA.step e0b (.vmovLoad32 z1 k0 false (addrOff rdi 64))
    have he0'_mem : e0'.mem = s.mem := rfl
    have he0'_reg : ∀ r : Reg, e0'.reg r = s.reg r := fun _ => rfl
    have he0'_mx : e0'.mxcsr = s.mxcsr := rfl
    have hsafe5 : Safe p e0 varOps5 := by
      unfold varOps5 Safe
      refine ⟨trivial, ?_, ?_, ?_⟩
      · simp only [Allowed, evalAddr_off0, ISA.step, Machine.putZMM, he0_reg, maskActive, ↓reduceIte]
        exact fun i _ => (hpacc_r i).1
      · simp only [Allowed, evalAddr_off64, ISA.step, Machine.putZMM, he0_reg, hdi64, maskActive, ↓reduceIte]
        exact fun i _ => (hpacc_r i).2
      · have hp0 := hpx 0 (by omega)
        simp only [Nat.mul_zero, Nat.add_zero] at hp0
        exact var_safe24 e0' hsi64 (fun i => (hp0 i).1) (fun i => (hp0 i).2)
    let a0 : ZVal := fun j => readD s.mem ((s.reg rdi).toNat + 4 * j.val)
    let a1 : ZVal := fun j => readD s.mem ((s.reg rdi).toNat + 64 + 4 * j.val)
    have he0'_z4 : e0'.zmm z4 = ZVal.broadcast32 mu := by
      simp [e0', e0b, e0a, ISA.step, Machine.putZMM, k0, z0, z1, z4, mu]; rfl
    have he0'_z0 : e0'.zmm z0 = a0 := by
      funext i
      simp [e0', e0b, e0a, ISA.step, evalAddr_off0, applyMask32, maskActive,
        Machine.putZMM, he0_reg, he0_mem, k0, z0, z1, z4, a0]
    have he0'_z1 : e0'.zmm z1 = a1 := by
      funext i
      simp [e0', e0b, e0a, ISA.step, evalAddr_off64, hdi64, applyMask32, maskActive,
        Machine.putZMM, he0_reg, he0_mem, k0, z1, z4, a1]
    have ⟨he1_mem, he1_mx, he1_z4, he1_rsi, he1_rdx, he1_oth, he1_z0, he1_z1, he1_zf⟩ :=
      var_step24_summary e0' mu he0'_z4 hsi64
    let e1 := eval e0 varOps5
    have he1_eq : e1 = eval e0' varOps24 := by
      simp only [e1, varOps5, eval, List.foldl_cons]; rfl
    have he1_mem' : e1.mem = s.mem := by rw [he1_eq, he1_mem, he0'_mem]
    have he1_mx' : e1.mxcsr = s.mxcsr := by rw [he1_eq, he1_mx, he0'_mx]
    have he1_z4' : e1.zmm z4 = ZVal.broadcast32 mu := by rw [he1_eq]; exact he1_z4
    have he1_rsi_nat : (e1.reg rsi).toNat = (s.reg rsi).toNat + 128 := by
      rw [he1_eq, he1_rsi, he0'_reg]; exact qword_add_toNat (by omega)
    have he1_rdx_nat : (e1.reg rdx).toNat = k := by
      rw [he1_eq, he1_rdx, he0'_reg, qword_sub1_toNat (by omega)]; omega
    have he1_rdi : e1.reg rdi = s.reg rdi := by
      rw [he1_eq, he1_oth rdi (by decide) (by decide), he0'_reg]
    have he1_rsp : e1.reg rsp = s.reg rsp := by
      rw [he1_eq, he1_oth rsp (by decide) (by decide), he0'_reg]
    have he1_z0' : e1.zmm z0 = varStep16 mu a0 (fun i => readD s.mem ((s.reg rsi).toNat + 4 * i.val)) := by
      rw [he1_eq, he1_z0, he0'_z0, he0'_mem, he0'_reg]
    have he1_z1' : e1.zmm z1 = varStep16 mu a1 (fun i => readD s.mem ((s.reg rsi).toNat + 64 + 4 * i.val)) := by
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
      var_loop_ind mu k e1 he1_z4' he1_rdx_nat (by rw [he1_rsi_nat]; omega) (by rw [he1_rdi]; exact hdi_no)
        hpx' (by rw [he1_rdi]; exact hpacc_w) (by rw [he1_rsp]; exact hpstk)
        (by rw [he1_rdi, he1_rsp]; exact hdisj)
    have hcond : taken e1 .nz = !decide (k = 0) := by
      rw [he1_eq]
      simp only [taken, he1_zf, he0'_reg, qword_sub1_eq_zero_iff (by omega : 0 < (s.reg rdx).toNat), hn]
      cases k <;> simp
    have hnext_ip : (if taken e1 .nz then 24 else 74) = (if k = 0 then 74 else 24) := by
      rw [hcond]; cases k <;> rfl
    refine ⟨t,
      ISA.Run.jcc decode_var_0 hsafe0 (by rw [hcz]; exact ISA.Run.jcc decode_var_5 hsafe5 (by rw [hnext_ip]; exact hrun_e1)),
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

/-- Lane-level IEEE-754 Add, Sub & FMA specification corollaries connecting the decoded
AVX-512 machine instructions directly to `IEEE754.fadd`, `IEEE754.fsub`, and `IEEE754.fma`. -/
theorem sumStep16_lane_eq_ieee (acc x : ZVal) (i : Fin 16) :
    (sumStep16 acc x i).toNat =
      IEEE754.fadd .binary32 .rn
        (nan2 .binary32 qbit32 qnan32 (acc i).toNat (x i).toNat)
        (acc i).toNat (x i).toNat :=
  add32_eq_ieee (acc i) (x i)

theorem varStep16_lane_eq_ieee (mu : DWord) (acc x : ZVal) (i : Fin 16) :
    let d := sub32 (x i) mu
    (varStep16 mu acc x i).toNat =
      IEEE754.fma .binary32 .rn
        (nan3 .binary32 qbit32 qnan32 d.toNat d.toNat (acc i).toNat)
        (IEEE754.fsub .binary32 .rn
          (nan2 .binary32 qbit32 qnan32 (x i).toNat mu.toNat)
          (x i).toNat mu.toNat)
        (IEEE754.fsub .binary32 .rn
          (nan2 .binary32 qbit32 qnan32 (x i).toNat mu.toNat)
          (x i).toNat mu.toNat)
        (acc i).toNat := by
  intro d
  unfold varStep16
  rw [fmadd32_eq_ieee, sub32_eq_ieee]

end AsIf.X86.LayerNorm
