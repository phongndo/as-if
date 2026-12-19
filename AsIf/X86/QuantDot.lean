import AsIf.X86.ISA.Semantics
import AsIf.Optimizations.QuantDot

/-!
End-to-end ELF machine-code verification of the Zen 5 AVX-512 VNNI
64-byte quantized dot-product loop `as_if_vnni_dot64_loop`
(`kernels/x86_64/quantdot_vnni.S`, 47 bytes).

Directly decodes the exact ELF `.text` bytes (`VPDPBUSD`, EVEX `62 f2 75 48 50 06`)
via `AsIf.X86.ISA.decodeAt`, proves `ISA.Run` termination and System V AMD64 ABI
`Returns` + memory frame safety for arbitrary chunk count `n`, and bridges the live
machine output through `AsIf.QuantDot.vnni_unsigned_bias_identity` to the exact
signed `INT4 × INT8` block dot product `AsIf.QuantDot.intDot` with zero `INT32`
wraparound. Live mapped bytes are pinned by `tools/check_text.py`.
-/

namespace AsIf.X86.QuantDot

open AsIf AsIf.X86 AsIf.X86.ISA AsIf.QuantDot

/-- Exact 47-byte `.text` of `as_if_vnni_dot64_loop` (`build/quantdot_vnni-x86_64.o`). -/
def bytes : Code :=
  [ 0x62, 0xf1, 0x7d, 0x48, 0xef, 0xc0,
    0x48, 0x85, 0xc9,
    0x74, 0x1a,
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x0f,
    0x62, 0xf2, 0x75, 0x48, 0x50, 0x06,
    0x48, 0x83, 0xc7, 0x40,
    0x48, 0x83, 0xc6, 0x40,
    0x48, 0x83, 0xe9, 0x01,
    0x75, 0xe6,
    0x62, 0xf1, 0x7c, 0x48, 0x11, 0x02,
    0xc5, 0xf8, 0x77,
    0xc3 ]

private abbrev z0 : ZReg := ⟨0, by decide⟩
private abbrev z1 : ZReg := ⟨1, by decide⟩
private abbrev k0 : KReg := ⟨0, by decide⟩
private def addrOff (r : Reg) (d : Int) : Addr := ⟨some r, none, d⟩

/-! ### Decoded basic blocks from raw ELF `.text` bytes -/

private def opsEntry : List Instr :=
  [ .vint32 .bxor z0 k0 false z0 (.reg z0),
    .test64 rcx rcx ]

private def opsLoop : List Instr :=
  [ .vmovLoad32 z1 k0 false (addrOff rdi 0),
    .vpdpbusd z0 k0 false z1 (.mem (addrOff rsi 0)),
    .addImm64 rdi (BitVec.ofNat 64 64),
    .addImm64 rsi (BitVec.ofNat 64 64),
    .subImm64 rcx (BitVec.ofNat 64 1) ]

private def opsDone : List Instr :=
  [ .vmovStore32 (addrOff rdx 0) k0 z0,
    .vzeroupper ]

theorem decode_entry : decodeAt bytes 0  = some (opsEntry, .jcc .z 37 11) := by decide +kernel
theorem decode_loop  : decodeAt bytes 11 = some (opsLoop,  .jcc .nz 11 37) := by decide +kernel
theorem decode_done  : decodeAt bytes 37 = some (opsDone,  .ret) := by decide +kernel

/-! ### Pure 16-lane VNNI accumulator specification -/

/-- One 64-byte `VPDPBUSD` step over 16 lanes of 4 bytes each. -/
def vnniStep16 (acc wu qx : ZVal) : ZVal :=
  fun i => dpbusdLane (acc i) (wu i) (qx i)

/-- Multi-chunk 16-lane VNNI fold over `k` 64-byte chunks at `wu`, `qx`. -/
def vnniFold16 (mem : Memory) (wu qx : Nat) : Nat → ZVal → ZVal
  | 0, acc => acc
  | k + 1, acc =>
      let u : ZVal := fun i => readD mem (wu + 4 * i.val)
      let x : ZVal := fun i => readD mem (qx + 4 * i.val)
      vnniFold16 mem (wu + 64) (qx + 64) k (vnniStep16 acc u x)

/-- Exact 16-lane `int32` VNNI output starting from zero after `n` 64-byte chunks. -/
def vnniAcc (mem : Memory) (wu qx n : Nat) : ZVal :=
  vnniFold16 mem wu qx n (fun _ => 0#32)

/-! ### Helper lemmas -/

private theorem eval_cons (s : Machine) (op : Instr) (ops : List Instr) :
    eval s (op :: ops) = eval (ISA.step s op) ops := rfl

private theorem eval_nil (s : Machine) : eval s [] = s := rfl

private theorem evalAddr_off0 (s : Machine) (r : Reg) :
    evalAddr s (addrOff r 0) = s.reg r := by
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
      intro heq
      have := congrArg BitVec.toNat heq
      simp [hsub] at this
      omega
    simp [hne, h1]

private theorem applyMask32_k0 (kf : KReg → KVal) (old res : ZVal) :
    applyMask32 kf 0 false old res = res := by
  funext i
  simp [applyMask32, maskActive]

private theorem vpxord_self_zero (v : ZVal) :
    (fun i : Fin 16 => intVec32 .bxor (v i) (v i)) = fun _ => 0#32 := by
  funext i
  simp [intVec32]

/-! ### Loop-body summary & induction over `k` remaining chunks -/

private theorem loop_safe {p : Permissions} (s : Machine)
    (hp_wu : ∀ i : Fin 16, p.read ((s.reg rdi).toNat + 4 * i.val) 4)
    (hp_qx : p.read (s.reg rsi).toNat 64) :
    Safe p s opsLoop := by
  unfold opsLoop Safe
  refine ⟨?_, ?_, trivial, trivial, trivial, trivial⟩
  · simp only [Allowed, evalAddr_off0, maskActive, ↓reduceIte]
    exact fun i _ => hp_wu i
  · simp only [Allowed, AllowedSrc, ISA.step, evalAddr_off0, Machine.putZMM]
    exact hp_qx

private theorem loop_step_summary (s : Machine) :
    let e := eval s opsLoop
    let u : ZVal := fun i => readD s.mem ((s.reg rdi).toNat + 4 * i.val)
    let x : ZVal := fun i => readD s.mem ((s.reg rsi).toNat + 4 * i.val)
    e.mem = s.mem ∧
    e.mxcsr = s.mxcsr ∧
    e.reg rdi = s.reg rdi + BitVec.ofNat 64 64 ∧
    e.reg rsi = s.reg rsi + BitVec.ofNat 64 64 ∧
    e.reg rcx = s.reg rcx - BitVec.ofNat 64 1 ∧
    (∀ r : Reg, r ≠ rdi → r ≠ rsi → r ≠ rcx → e.reg r = s.reg r) ∧
    e.zmm z0 = vnniStep16 (s.zmm z0) u x ∧
    e.zf = (s.reg rcx - BitVec.ofNat 64 1 == 0#64) := by
  dsimp only
  generalize hs1 : ISA.step s (.vmovLoad32 z1 k0 false (addrOff rdi 0)) = s1
  generalize hs2 : ISA.step s1 (.vpdpbusd z0 k0 false z1 (.mem (addrOff rsi 0))) = s2
  generalize hs3 : ISA.step s2 (.addImm64 rdi (BitVec.ofNat 64 64)) = s3
  generalize hs4 : ISA.step s3 (.addImm64 rsi (BitVec.ofNat 64 64)) = s4
  generalize hs5 : ISA.step s4 (.subImm64 rcx (BitVec.ofNat 64 1)) = s5
  have he : eval s opsLoop = s5 := by
    simp only [opsLoop, eval_cons, eval_nil, hs1, hs2, hs3, hs4, hs5]
  rw [he]
  have hs1_mem : s1.mem = s.mem := by rw [← hs1]; rfl
  have hs1_mx : s1.mxcsr = s.mxcsr := by rw [← hs1]; rfl
  have hs1_reg : ∀ r, s1.reg r = s.reg r := fun r => by rw [← hs1]; rfl
  have hs1_z0 : s1.zmm z0 = s.zmm z0 := by
    rw [← hs1]; simp [ISA.step, Machine.putZMM, z0, z1]
  have hs1_z1 : s1.zmm z1 = fun i : Fin 16 => readD s.mem ((s.reg rdi).toNat + 4 * i.val) := by
    rw [← hs1]; simp [ISA.step, evalAddr_off0, applyMask32_k0, Machine.putZMM]
  have hs2_mem : s2.mem = s.mem := by rw [← hs2]; exact hs1_mem
  have hs2_mx : s2.mxcsr = s.mxcsr := by rw [← hs2]; exact hs1_mx
  have hs2_reg : ∀ r, s2.reg r = s.reg r := fun r => by rw [← hs2]; exact hs1_reg r
  have hs2_z0 : s2.zmm z0 =
      vnniStep16 (s.zmm z0)
        (fun i => readD s.mem ((s.reg rdi).toNat + 4 * i.val))
        (fun i => readD s.mem ((s.reg rsi).toNat + 4 * i.val)) := by
    rw [← hs2]
    simp only [ISA.step, evalVecSrc, evalAddr_off0, hs1_mem, hs1_reg, hs1_z0, hs1_z1,
      Machine.putZMM, ↓reduceIte, readZMM]
    rfl
  have hs3_mem : s3.mem = s.mem := by rw [← hs3]; exact hs2_mem
  have hs3_mx : s3.mxcsr = s.mxcsr := by rw [← hs3]; exact hs2_mx
  have hs3_z0 : s3.zmm z0 = s2.zmm z0 := by rw [← hs3]; rfl
  have hs3_rdi : s3.reg rdi = s.reg rdi + BitVec.ofNat 64 64 := by
    rw [← hs3]; simp [ISA.step, Machine.putFlags, Machine.putGPR, Core.write, hs2_reg]
  have hs3_ne : ∀ r, r ≠ rdi → s3.reg r = s.reg r := fun r hr => by
    rw [← hs3]; simp [ISA.step, Machine.putFlags, Machine.putGPR, Core.write, hr, hs2_reg]
  have hs4_mem : s4.mem = s.mem := by rw [← hs4]; exact hs3_mem
  have hs4_mx : s4.mxcsr = s.mxcsr := by rw [← hs4]; exact hs3_mx
  have hs4_z0 : s4.zmm z0 = s2.zmm z0 := by rw [← hs4]; exact hs3_z0
  have hs4_rdi : s4.reg rdi = s.reg rdi + BitVec.ofNat 64 64 := by
    rw [← hs4]; simp [ISA.step, Machine.putFlags, Machine.putGPR, Core.write,
      show rdi ≠ rsi by decide, hs3_rdi]
  have hs4_rsi : s4.reg rsi = s.reg rsi + BitVec.ofNat 64 64 := by
    rw [← hs4]; simp [ISA.step, Machine.putFlags, Machine.putGPR, Core.write,
      hs3_ne rsi (by decide)]
  have hs4_ne : ∀ r, r ≠ rdi → r ≠ rsi → s4.reg r = s.reg r := fun r h1 h2 => by
    rw [← hs4]; simp [ISA.step, Machine.putFlags, Machine.putGPR, Core.write, h2, hs3_ne r h1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hs5]; exact hs4_mem
  · rw [← hs5]; exact hs4_mx
  · rw [← hs5]; simp [ISA.step, Machine.putFlags, Machine.putGPR, Core.write,
      show rdi ≠ rcx by decide, hs4_rdi]
  · rw [← hs5]; simp [ISA.step, Machine.putFlags, Machine.putGPR, Core.write,
      show rsi ≠ rcx by decide, hs4_rsi]
  · rw [← hs5]; simp [ISA.step, Machine.putFlags, Machine.putGPR, Core.write,
      hs4_ne rcx (by decide) (by decide)]
  · intro r h1 h2 h3
    rw [← hs5]; simp [ISA.step, Machine.putFlags, Machine.putGPR, Core.write, h3, hs4_ne r h1 h2]
  · rw [← hs5]; exact hs4_z0.trans hs2_z0
  · rw [← hs5]; simp [ISA.step, Machine.putFlags, Machine.putGPR,
      hs4_ne rcx (by decide) (by decide)]

private theorem run_loop (p : Permissions) :
    ∀ (k : Nat) (s : Machine),
      (s.reg rcx).toNat = k →
      (s.reg rdi).toNat + 64 * k < 2 ^ 64 →
      (s.reg rsi).toNat + 64 * k < 2 ^ 64 →
      (∀ t < k, ∀ i : Fin 16, p.read ((s.reg rdi).toNat + 64 * t + 4 * i.val) 4) →
      (∀ t < k, p.read ((s.reg rsi).toNat + 64 * t) 64) →
      (∀ i : Fin 16, p.write ((s.reg rdx).toNat + 4 * i.val) 4) →
      p.stack (s.reg rsp).toNat →
      ((s.reg rdx).toNat + 64 ≤ (s.reg rsp).toNat ∨ (s.reg rsp).toNat + 8 ≤ (s.reg rdx).toNat) →
      ∃ t, ISA.Run p bytes (if k = 0 then 37 else 11) s t ∧
        Returns s.toCore t.toCore ∧
        (∀ a, ¬ ((s.reg rdx).toNat ≤ a ∧ a < (s.reg rdx).toNat + 64) → t.mem a = s.mem a) ∧
        (∀ i : Fin 16,
          readD t.mem ((s.reg rdx).toNat + 4 * i.val) =
            vnniFold16 s.mem (s.reg rdi).toNat (s.reg rsi).toNat k (s.zmm z0) i) := by
  intro k
  induction k with
  | zero =>
    intro s _ _ _ _ _ hpw hpstk hdisj
    simp only [↓reduceIte]
    have hsafe : Safe p s opsDone := by
      unfold opsDone Safe
      refine ⟨?_, trivial, trivial⟩
      simp only [Allowed, evalAddr_off0, maskActive, ↓reduceIte]
      exact fun i _ => hpw i
    let e := eval s opsDone
    have he_mem : e.mem = writeZMM s.mem (s.reg rdx).toNat (s.zmm z0) := by
      simp [e, opsDone, eval, ISA.step, evalAddr_off0, Machine.putMem,
        Machine.vzeroupper, writeZMMMasked32, writeZMM, maskActive, k0]
    have he_reg : ∀ r : Reg, e.reg r = s.reg r := by
      intro r; simp [e, opsDone, eval, ISA.step, Machine.putMem, Machine.vzeroupper]
    have he_mx : e.mxcsr = s.mxcsr := by
      simp [e, opsDone, eval, ISA.step, Machine.putMem, Machine.vzeroupper]
    have hstk' : p.stack (e.reg rsp).toNat := by rw [he_reg rsp]; exact hpstk
    refine ⟨{ e with toCore := e.toCore.ret }, ISA.Run.ret decode_done hsafe hstk', ?_, ?_, ?_⟩
    · have hmem_stk : readLE e.mem (s.reg rsp).toNat 8 = readLE s.mem (s.reg rsp).toNat 8 := by
        rw [he_mem, readLE_writeZMM_disjoint hdisj]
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
      rw [he_mem, writeZMM_ne (by omega)]
    · intro i
      simp only [vnniFold16]
      change readD e.mem ((s.reg rdx).toNat + 4 * i.val) = s.zmm z0 i
      rw [he_mem]
      exact readD_writeZMM ..
  | succ k ih =>
    intro s hrcx hwu hqx hr_wu hr_qx hpw hpstk hdisj
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hsafe : Safe p s opsLoop := by
      have h0u := hr_wu 0 (by omega)
      have h0x := hr_qx 0 (by omega)
      simp only [Nat.mul_zero, Nat.add_zero] at h0u h0x
      exact loop_safe s h0u h0x
    have ⟨he_mem, he_mx, he_rdi, he_rsi, he_rcx, he_oth, he_z0, he_zf⟩ := loop_step_summary s
    let e := eval s opsLoop
    have he_rdi_nat : (e.reg rdi).toNat = (s.reg rdi).toNat + 64 := by
      rw [he_rdi]; exact qword_add_toNat (by omega)
    have he_rsi_nat : (e.reg rsi).toNat = (s.reg rsi).toNat + 64 := by
      rw [he_rsi]; exact qword_add_toNat (by omega)
    have he_rcx_nat : (e.reg rcx).toNat = k := by
      rw [he_rcx, qword_sub1_toNat (by omega)]; omega
    have he_rdx : e.reg rdx = s.reg rdx := he_oth rdx (by decide) (by decide) (by decide)
    have he_rsp : e.reg rsp = s.reg rsp := he_oth rsp (by decide) (by decide) (by decide)
    have hr_wu' : ∀ t < k, ∀ i : Fin 16, p.read ((e.reg rdi).toNat + 64 * t + 4 * i.val) 4 := by
      intro t ht i
      rw [he_rdi_nat]
      have h1 : (s.reg rdi).toNat + 64 + 64 * t + 4 * i.val =
          (s.reg rdi).toNat + 64 * (t + 1) + 4 * i.val := by omega
      rw [h1]
      exact hr_wu (t + 1) (by omega) i
    have hr_qx' : ∀ t < k, p.read ((e.reg rsi).toNat + 64 * t) 64 := by
      intro t ht
      rw [he_rsi_nat]
      have h1 : (s.reg rsi).toNat + 64 + 64 * t = (s.reg rsi).toNat + 64 * (t + 1) := by omega
      rw [h1]
      exact hr_qx (t + 1) (by omega)
    obtain ⟨t, hrun_e, hret_e, hframe_e, hlanes_e⟩ :=
      ih e he_rcx_nat (by rw [he_rdi_nat]; omega) (by rw [he_rsi_nat]; omega)
        hr_wu' hr_qx' (by rw [he_rdx]; exact hpw) (by rw [he_rsp]; exact hpstk)
        (by rw [he_rdx, he_rsp]; exact hdisj)
    have hcond : taken e .nz = !decide (k = 0) := by
      simp only [taken, e, he_zf, qword_sub1_eq_zero_iff (by omega : 0 < (s.reg rcx).toNat), hrcx]
      cases k <;> simp
    have hnext_ip : (if taken e .nz then 11 else 37) = (if k = 0 then 37 else 11) := by
      rw [hcond]; cases k <;> rfl
    refine ⟨t, ISA.Run.jcc decode_loop hsafe (by rw [hnext_ip]; exact hrun_e), ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hret_e.1, he_rsp]
      · rw [hret_e.2.1, he_mem, he_rsp]
      · rw [hret_e.2.2.1, he_mx]
      · rw [hret_e.2.2.2.1, he_oth rbx (by decide) (by decide) (by decide)]
      · rw [hret_e.2.2.2.2.1, he_oth rbp (by decide) (by decide) (by decide)]
      · rw [hret_e.2.2.2.2.2.1, he_oth 12 (by decide) (by decide) (by decide)]
      · rw [hret_e.2.2.2.2.2.2.1, he_oth 13 (by decide) (by decide) (by decide)]
      · rw [hret_e.2.2.2.2.2.2.2.1, he_oth 14 (by decide) (by decide) (by decide)]
      · rw [hret_e.2.2.2.2.2.2.2.2, he_oth 15 (by decide) (by decide) (by decide)]
    · intro a hna
      rw [hframe_e a (by rw [he_rdx]; exact hna), he_mem]
    · intro i
      have hi := hlanes_e i
      rw [he_rdx, he_mem, he_rdi_nat, he_rsi_nat, he_z0] at hi
      exact hi

/-! ### Top-level arbitrary-`n` ELF machine-code theorem -/

/-- **Main ELF theorem for `as_if_vnni_dot64_loop` (47 bytes, arbitrary `n`)**:
Directly decodes `AsIf.X86.QuantDot.bytes`, proves finite `ISA.Run` execution,
System V AMD64 ABI `Returns` (preserving all callee-saved registers, `mxcsr`,
and return address), exact 16-lane AVX-512 VNNI output matching `vnniAcc`,
and exact memory frame outside `[out16, out16 + 64)`. -/
theorem vnni_dot64_loop_correct (p : Permissions) (s : Machine) (n : Nat)
    (hrcx : (s.reg rcx).toNat = n)
    (hwu : (s.reg rdi).toNat + 64 * n < 2 ^ 64)
    (hqx : (s.reg rsi).toNat + 64 * n < 2 ^ 64)
    (hr_wu : ∀ t < n, ∀ i : Fin 16, p.read ((s.reg rdi).toNat + 64 * t + 4 * i.val) 4)
    (hr_qx : ∀ t < n, p.read ((s.reg rsi).toNat + 64 * t) 64)
    (hpw : ∀ i : Fin 16, p.write ((s.reg rdx).toNat + 4 * i.val) 4)
    (hpstk : p.stack (s.reg rsp).toNat)
    (hdisj : (s.reg rdx).toNat + 64 ≤ (s.reg rsp).toNat ∨ (s.reg rsp).toNat + 8 ≤ (s.reg rdx).toNat) :
    ∃ t, ISA.Run p bytes 0 s t ∧
      Returns s.toCore t.toCore ∧
      (∀ a, ¬ ((s.reg rdx).toNat ≤ a ∧ a < (s.reg rdx).toNat + 64) → t.mem a = s.mem a) ∧
      (∀ i : Fin 16,
        readD t.mem ((s.reg rdx).toNat + 4 * i.val) =
          vnniAcc s.mem (s.reg rdi).toNat (s.reg rsi).toNat n i) := by
  have hsafe : Safe p s opsEntry := by
    simp [opsEntry, Safe, Allowed, AllowedSrc]
  let e := eval s opsEntry
  have he_mem : e.mem = s.mem := by
    simp [e, opsEntry, eval, ISA.step, Machine.putZMM, Machine.putFlags]
  have he_mx : e.mxcsr = s.mxcsr := by
    simp [e, opsEntry, eval, ISA.step, Machine.putZMM, Machine.putFlags]
  have he_reg : ∀ r : Reg, e.reg r = s.reg r := fun r => by
    simp [e, opsEntry, eval, ISA.step, Machine.putZMM, Machine.putFlags]
  have he_z0 : e.zmm z0 = fun _ => 0#32 := by
    simp [e, opsEntry, eval, ISA.step, evalVecSrc, applyMask32_k0, vpxord_self_zero,
      Machine.putZMM, Machine.putFlags]
  have he_zf : e.zf = decide (n = 0) := by
    have h1 : e.zf = ((s.reg rcx &&& s.reg rcx) == 0#64) := by
      simp [e, opsEntry, eval, ISA.step, Machine.putZMM, Machine.putFlags]
    rw [h1, BitVec.and_self]
    by_cases hn : n = 0
    · have hz : s.reg rcx = 0#64 := BitVec.eq_of_toNat_eq (by simp [hrcx, hn])
      simp [hz, hn]
    · have hne : s.reg rcx ≠ 0#64 := by
        intro heq; have := congrArg BitVec.toNat heq; simp [hrcx] at this; exact hn this
      simp [hne, hn]
  have hnext : (if taken e .z then 37 else 11) = (if n = 0 then 37 else 11) := by
    simp [taken, he_zf]
  obtain ⟨t, hrun_e, hret_e, hframe_e, hlanes_e⟩ :=
    run_loop p n e
      (by rw [he_reg]; exact hrcx)
      (by rw [he_reg]; exact hwu)
      (by rw [he_reg]; exact hqx)
      (by rw [he_reg]; exact hr_wu)
      (by rw [he_reg]; exact hr_qx)
      (by rw [he_reg]; exact hpw)
      (by rw [he_reg]; exact hpstk)
      (by rw [he_reg, he_reg]; exact hdisj)
  refine ⟨t, ISA.Run.jcc decode_entry hsafe (by rw [hnext]; exact hrun_e), ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hret_e.1, he_reg rsp]
    · rw [hret_e.2.1, he_mem, he_reg rsp]
    · rw [hret_e.2.2.1, he_mx]
    · rw [hret_e.2.2.2.1, he_reg rbx]
    · rw [hret_e.2.2.2.2.1, he_reg rbp]
    · rw [hret_e.2.2.2.2.2.1, he_reg 12]
    · rw [hret_e.2.2.2.2.2.2.1, he_reg 13]
    · rw [hret_e.2.2.2.2.2.2.2.1, he_reg 14]
    · rw [hret_e.2.2.2.2.2.2.2.2, he_reg 15]
  · intro a hna
    rw [hframe_e a (by rw [he_reg rdx]; exact hna), he_mem]
  · intro i
    have hi := hlanes_e i
    rw [he_reg rdx, he_mem, he_reg rdi, he_reg rsi, he_z0] at hi
    exact hi

/-! ### Semantic bridge from decoded `VPDPBUSD` bytes to `AsIf.QuantDot.intDot` -/

/-- Unsigned byte interpretation of a memory byte in `[0, 255]`. -/
def memU8 (mem : Memory) (a : Nat) : Int := ((mem a).toNat : Nat)

/-- Signed `int8` interpretation of a memory byte in `[-128, 127]`. -/
def memS8 (mem : Memory) (a : Nat) : Int :=
  let v := (mem a).toNat
  if v < 128 then (v : Int) else (v : Int) - 256

private theorem readD_toNat_eq (mem : Memory) (a : Nat) :
    (readD mem a).toNat =
      (mem a).toNat + 256 * (mem (a + 1)).toNat +
      65536 * (mem (a + 2)).toNat + 16777216 * (mem (a + 3)).toNat := by
  have h0 := (mem a).isLt
  have h1 := (mem (a + 1)).isLt
  have h2 := (mem (a + 2)).isLt
  have h3 := (mem (a + 3)).isLt
  have e2 : a + (1 + 1) = a + 2 := by omega
  have e3 : a + (1 + (1 + 1)) = a + 3 := by omega
  unfold readD
  simp only [readLE, BitVec.toNat_ofNat, Nat.add_assoc, e2, e3]
  omega

private theorem readD_byte0 (mem : Memory) (a : Nat) :
    (readD mem a).toNat % 256 = (mem a).toNat := by
  have h0 := (mem a).isLt
  rw [readD_toNat_eq]; omega

private theorem readD_byte1 (mem : Memory) (a : Nat) :
    ((readD mem a).toNat / 256) % 256 = (mem (a + 1)).toNat := by
  have h0 := (mem a).isLt; have h1 := (mem (a + 1)).isLt
  rw [readD_toNat_eq]; omega

private theorem readD_byte2 (mem : Memory) (a : Nat) :
    ((readD mem a).toNat / 65536) % 256 = (mem (a + 2)).toNat := by
  have h0 := (mem a).isLt; have h1 := (mem (a + 1)).isLt; have h2 := (mem (a + 2)).isLt
  rw [readD_toNat_eq]; omega

private theorem readD_byte3 (mem : Memory) (a : Nat) :
    ((readD mem a).toNat / 16777216) % 256 = (mem (a + 3)).toNat := by
  have h0 := (mem a).isLt; have h1 := (mem (a + 1)).isLt
  have h2 := (mem (a + 2)).isLt; have h3 := (mem (a + 3)).isLt
  rw [readD_toNat_eq]; omega

/-- Each 32-bit lane of `VPDPBUSD` (`n = 1`) computes the exact 4-byte unsigned × signed
dot product `intDot` of the 4 bytes at `wu + 4*i` and `qx + 4*i`, modulo `2^32`. -/
theorem vnniAcc1_lane_eq_intDot4 (mem : Memory) (wu qx : Nat) (i : Fin 16) :
    vnniAcc mem wu qx 1 i =
      BitVec.ofInt 32 (intDot
        [memU8 mem (wu + 4 * i.val), memU8 mem (wu + 4 * i.val + 1),
         memU8 mem (wu + 4 * i.val + 2), memU8 mem (wu + 4 * i.val + 3)]
        [memS8 mem (qx + 4 * i.val), memS8 mem (qx + 4 * i.val + 1),
         memS8 mem (qx + 4 * i.val + 2), memS8 mem (qx + 4 * i.val + 3)]) := by
  simp only [vnniAcc, vnniFold16, vnniStep16, dpbusdLane, uByte32, sByte32, memU8, memS8, intDot,
    BitVec.zero_add]
  have hu0 := readD_byte0 mem (wu + 4 * i.val)
  have hu1 := readD_byte1 mem (wu + 4 * i.val)
  have hu2 := readD_byte2 mem (wu + 4 * i.val)
  have hu3 := readD_byte3 mem (wu + 4 * i.val)
  have hx0 := readD_byte0 mem (qx + 4 * i.val)
  have hx1 := readD_byte1 mem (qx + 4 * i.val)
  have hx2 := readD_byte2 mem (qx + 4 * i.val)
  have hx3 := readD_byte3 mem (qx + 4 * i.val)
  simp only [show 8 * 0 = 0 by decide, show 8 * 1 = 8 by decide,
    show 8 * 2 = 16 by decide, show 8 * 3 = 24 by decide,
    show (2 : Nat) ^ 0 = 1 by decide, Nat.div_one,
    show (2 : Nat) ^ 8 = 256 by decide,
    show (2 : Nat) ^ 16 = 65536 by decide,
    show (2 : Nat) ^ 24 = 16777216 by decide,
    hu0, hu1, hu2, hu3, hx0, hx1, hx2, hx3]
  congr 1
  omega

/-- Signed `int32` value of a 32-bit machine word in `[-2^31, 2^31 - 1]`. -/
def toInt32 (w : DWord) : Int :=
  if w.toNat < 2 ^ 31 then (w.toNat : Int) else (w.toNat : Int) - 2 ^ 32

private theorem toInt32_ofInt {z : Int} (hlo : -(2 ^ 31 : Int) ≤ z) (hhi : z < 2 ^ 31) :
    toInt32 (BitVec.ofInt 32 z) = z := by
  unfold toInt32
  rw [BitVec.toNat_ofInt]
  have hmod : (z % ↑(2 ^ 32 : Nat)).toNat =
      if 0 ≤ z then z.toNat else (z + 2 ^ 32).toNat := by
    by_cases hz : 0 ≤ z
    · simp only [hz, ↓reduceIte]
      rw [Int.emod_eq_of_lt hz (by omega)]
    · simp only [hz, ↓reduceIte]
      have h1 : 0 ≤ z + 2 ^ 32 := by omega
      have h2 : z + 2 ^ 32 < (↑(2 ^ 32 : Nat) : Int) := by omega
      have h3 : z % (↑(2 ^ 32 : Nat) : Int) = (z + 2 ^ 32) % (↑(2 ^ 32 : Nat) : Int) := by
        rw [show (↑(2 ^ 32 : Nat) : Int) = (2 ^ 32 : Int) by decide, Int.add_emod_right]
      rw [h3, Int.emod_eq_of_lt h1 h2]
  rw [hmod]
  by_cases hz : 0 ≤ z
  · simp only [hz, ↓reduceIte]
    split <;> omega
  · simp only [hz, ↓reduceIte]
    split <;> omega

private theorem mul_bound_u4_s8 {u x : Int} (hu0 : 0 ≤ u) (hu1 : u ≤ 15)
    (hx0 : -128 ≤ x) (hx1 : x ≤ 127) : -1920 ≤ u * x ∧ u * x ≤ 1905 := by
  have h1 : 0 ≤ u * (x + 128) := Int.mul_nonneg hu0 (by omega)
  have h2 : 0 ≤ u * (127 - x) := Int.mul_nonneg hu0 (by omega)
  have h3 : 0 ≤ (15 - u) * 128 := Int.mul_nonneg (by omega) (by decide)
  have h4 : 0 ≤ (15 - u) * 127 := Int.mul_nonneg (by omega) (by decide)
  have e1 : u * (x + 128) = u * x + u * 128 := Int.mul_add u x 128
  have e2 : u * (127 - x) = u * 127 - u * x := Int.mul_sub u 127 x
  have e3 : (15 - u) * 128 = 1920 - u * 128 := by omega
  have e4 : (15 - u) * 127 = 1905 - u * 127 := by omega
  omega

/-- **End-to-End `Q4_0 × Q8_0` Block-32 Soundness Bridge**:
Summing 8 consecutive `int32` output lanes (`base .. base + 7`, covering 32 weights
and 32 activations — i.e., `base = 0` for block 0 or `base = 8` for block 1 of a
64-byte `VPDPBUSD` chunk) and subtracting `8 * intSum qx32` yields **EXACTLY**
`AsIf.QuantDot.intDot qw32 qx32` for every `Q4_0` weight `qw ∈ [-8, 7]` stored as
`wu = qw + 8 ∈ [0, 15]` and every `Q8_0` activation `qx ∈ [-128, 127]`! -/
theorem vnni_block32_eq_signed_intDot (mem : Memory) (wu qx : Nat) (base : Nat)
    (hbase : base + 8 ≤ 16)
    (qw : List Int) (hqw_len : qw.length = 32)
    (hqw_range : ∀ x ∈ qw, -8 ≤ x ∧ x ≤ 7)
    (hwu_enc : ∀ k (hk : k < 32),
      memU8 mem (wu + 4 * base + k) = qw[k]'(by omega) + 8) :
    let qx32 : List Int := List.ofFn (fun k : Fin 32 => memS8 mem (qx + 4 * base + k.val))
    let laneSum : Int :=
      ((List.finRange 8).map fun j =>
        toInt32 (vnniAcc mem wu qx 1 ⟨base + j.val, by omega⟩)).sum
    laneSum - 8 * intSum qx32 = intDot qw qx32 := by
  intro qx32 laneSum
  have hqx_bound : ∀ k : Fin 32, -128 ≤ memS8 mem (qx + 4 * base + k.val) ∧
      memS8 mem (qx + 4 * base + k.val) ≤ 127 := by
    intro k
    dsimp only [memS8]
    have hlt := (mem (qx + 4 * base + k.val)).isLt
    split <;> omega
  have hlane : ∀ j : Fin 8,
      toInt32 (vnniAcc mem wu qx 1 ⟨base + j.val, by omega⟩) =
        intDot
          [memU8 mem (wu + 4 * (base + j.val)),
           memU8 mem (wu + 4 * (base + j.val) + 1),
           memU8 mem (wu + 4 * (base + j.val) + 2),
           memU8 mem (wu + 4 * (base + j.val) + 3)]
          [memS8 mem (qx + 4 * (base + j.val)),
           memS8 mem (qx + 4 * (base + j.val) + 1),
           memS8 mem (qx + 4 * (base + j.val) + 2),
           memS8 mem (qx + 4 * (base + j.val) + 3)] := by
    intro j
    rw [vnniAcc1_lane_eq_intDot4]
    have hterm : ∀ c (hc : c < 4),
        -1920 ≤ memU8 mem (wu + 4 * (base + j.val) + c) *
                memS8 mem (qx + 4 * (base + j.val) + c) ∧
        memU8 mem (wu + 4 * (base + j.val) + c) *
                memS8 mem (qx + 4 * (base + j.val) + c) ≤ 1905 := by
      intro c hc
      have hidx : 4 * j.val + c < 32 := by omega
      have hu_eq : wu + 4 * (base + j.val) + c = wu + 4 * base + (4 * j.val + c) := by omega
      have hx_eq : qx + 4 * (base + j.val) + c = qx + 4 * base + (4 * j.val + c) := by omega
      rw [hu_eq, hx_eq, hwu_enc (4 * j.val + c) hidx]
      have hmem := hqw_range (qw[4 * j.val + c]'(by omega)) (List.getElem_mem _)
      have hxb := hqx_bound ⟨4 * j.val + c, hidx⟩
      exact mul_bound_u4_s8 (by omega) (by omega) hxb.1 hxb.2
    have t0 := hterm 0 (by decide)
    simp only [Nat.add_zero] at t0
    have t1 := hterm 1 (by decide)
    have t2 := hterm 2 (by decide)
    have t3 := hterm 3 (by decide)
    apply toInt32_ofInt
    · simp only [intDot]; omega
    · simp only [intDot]; omega
  have hsum_eq : laneSum = intDot (qw.map (· + 8)) qx32 := by
    let term : Nat → Int := fun k =>
      memU8 mem (wu + 4 * base + k) * memS8 mem (qx + 4 * base + k)
    have hmap : laneSum =
        ((List.finRange 8).map fun j =>
          term (4 * j.val) + term (4 * j.val + 1) +
          term (4 * j.val + 2) + term (4 * j.val + 3)).sum := by
      simp only [laneSum]
      congr 1
      apply List.map_congr_left
      intro j _
      rw [hlane j]
      have hu0 : wu + 4 * (base + j.val) = wu + 4 * base + 4 * j.val := by omega
      have hx0 : qx + 4 * (base + j.val) = qx + 4 * base + 4 * j.val := by omega
      simp only [intDot, term, hu0, hx0, Nat.add_assoc]
      omega
    have hrhs : intDot (qw.map (· + 8)) qx32 =
        ((List.finRange 32).map fun k => term k.val).sum := by
      have hqw_map : qw.map (· + 8) =
          (List.finRange 32).map (fun k : Fin 32 => memU8 mem (wu + 4 * base + k.val)) := by
        apply List.ext_getElem
        · simp [hqw_len]
        · intro i h1 h2
          simp only [List.getElem_map, List.getElem_finRange]
          exact (hwu_enc i (by simp [hqw_len] at h1; exact h1)).symm
      have hqx_map : qx32 =
          (List.finRange 32).map (fun k : Fin 32 => memS8 mem (qx + 4 * base + k.val)) := by
        apply List.ext_getElem
        · simp [qx32]
        · intro i h1 h2
          simp only [qx32, List.getElem_ofFn, List.getElem_map, List.getElem_finRange, Fin.val_cast]
      rw [hqw_map, hqx_map]
      have hdot_map : ∀ {α : Type} (l : List α) (f g : α → Int),
          intDot (l.map f) (l.map g) = (l.map fun a => f a * g a).sum := by
        intro α l f g
        induction l with
        | nil => rfl
        | cons a tl ih => simp only [List.map_cons, intDot, List.sum_cons, ih]
      exact hdot_map (List.finRange 32)
        (fun k => memU8 mem (wu + 4 * base + k.val))
        (fun k => memS8 mem (qx + 4 * base + k.val))
    rw [hmap, hrhs]
    -- Now purely arithmetic equality of 8 groups of 4 vs 32 terms of `term`!
    have hchunk : ∀ (f : Nat → Int) (m : Nat),
        ((List.finRange m).map fun j =>
          f (4 * j.val) + f (4 * j.val + 1) + f (4 * j.val + 2) + f (4 * j.val + 3)).sum =
        ((List.finRange (4 * m)).map fun k => f k.val).sum := by
      intro f m
      induction m generalizing f with
      | zero => rfl
      | succ n ih =>
        rw [List.finRange_succ, List.map_cons, List.sum_cons,
            show 4 * (n + 1) = (((4 * n + 1) + 1) + 1) + 1 by omega,
            List.finRange_succ, List.finRange_succ, List.finRange_succ, List.finRange_succ]
        simp only [List.map_cons, List.map_map, List.sum_cons, Function.comp_def,
          Fin.val_zero, Fin.val_succ, Nat.mul_zero]
        have ih' := ih (fun t => f (t + 4))
        have hL : (List.finRange n).map (fun j : Fin n =>
            f (4 * (j.val + 1)) + f (4 * (j.val + 1) + 1) +
            f (4 * (j.val + 1) + 2) + f (4 * (j.val + 1) + 3)) =
          (List.finRange n).map (fun j : Fin n =>
            f (4 * j.val + 4) + f (4 * j.val + 1 + 4) +
            f (4 * j.val + 2 + 4) + f (4 * j.val + 3 + 4)) := by
          apply List.map_congr_left
          intro j _
          have e0 : 4 * (j.val + 1) = 4 * j.val + 4 := by omega
          simp only [e0, Nat.add_right_comm]
        have hR : (List.finRange (4 * n)).map (fun k : Fin (4 * n) => f (k.val + 1 + 1 + 1 + 1)) =
            (List.finRange (4 * n)).map (fun k : Fin (4 * n) => f (k.val + 4)) := by
          apply List.map_congr_left; intro k _; rfl
        rw [hL, ih', ← hR,
            show 0 + 1 + 1 = 0 + 2 by decide,
            show 0 + 2 + 1 = 0 + 3 by decide]
        omega
    exact hchunk term 8
  rw [hsum_eq]
  exact vnni_unsigned_bias_identity qw qx32 (by simp [qx32, hqw_len])

end AsIf.X86.QuantDot
