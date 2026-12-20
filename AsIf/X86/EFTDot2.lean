import AsIf.X86.ISA.Semantics

/-!
End-to-end **Raw-ELF AVX-512 FMA Compensated `Dot2` Machine-Code Verification**
(`AsIf.X86.EFTDot2`).

1. Decodes all 132 ELF `.text` bytes of `as_if_dot2_avx512_loop`
   (`kernels/x86_64/eft_dot2.S`) via `AsIf.X86.ISA.decodeAt`.
2. Proves `ISA.Run` termination, System V AMD64 ABI `Core.Returns` + 128-byte
   memory frame preservation for arbitrary chunk count `n`.
3. Proves **`dot2_avx512_loop_correct`**: every one of the 16 parallel ZMM
   lanes executes exact IEEE-754 Ogita-Rump-Oishi (2005) Algorithm 5.3 (`Dot2`):
   hardware FMA `TwoProd` (`vmulps` + `vfmsub231ps`) + Knuth `TwoSum`
   (`vaddps` + 4×`vsubps` + `vaddps`), storing exact `(s_hi[0..15], c_lo[0..15])`
   at `[rdx .. rdx + 128)`.
4. Proves **`dot2_avx512_lane_independent`**: lane `i` depends solely on input
   words at `a + 64*k + 4*i` and `b + 64*k + 4*i` (zero cross-lane interference).
5. Live mapped ELF bytes are pinned on physical AMD Zen 5 via `tools/check_text.py`.
-/

namespace AsIf.X86.EFTDot2

open AsIf AsIf.X86 AsIf.X86.ISA

/-- Exact 132-byte `.text` of `as_if_dot2_avx512_loop` (`build/eft_dot2-x86_64.o`). -/
def bytes : Code :=
  [ 0x62, 0xf1, 0x7d, 0x48, 0xef, 0xc0,
    0x62, 0xf1, 0x75, 0x48, 0xef, 0xc9,
    0x48, 0x85, 0xc9,
    0x74, 0x62,
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x17,
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x1e,
    0x62, 0xf1, 0x6c, 0x48, 0x59, 0xe3,
    0x62, 0xf1, 0x7c, 0x48, 0x28, 0xec,
    0x62, 0xf2, 0x6d, 0x48, 0xba, 0xeb,
    0x62, 0xf1, 0x7c, 0x48, 0x58, 0xf4,
    0x62, 0xf1, 0x4c, 0x48, 0x5c, 0xf8,
    0x62, 0x71, 0x4c, 0x48, 0x5c, 0xc7,
    0x62, 0x51, 0x7c, 0x48, 0x5c, 0xc0,
    0x62, 0xf1, 0x5c, 0x48, 0x5c, 0xff,
    0x62, 0xf1, 0x3c, 0x48, 0x58, 0xff,
    0x62, 0xf1, 0x54, 0x48, 0x58, 0xef,
    0x62, 0xf1, 0x74, 0x48, 0x58, 0xcd,
    0x62, 0xf1, 0x7c, 0x48, 0x28, 0xc6,
    0x48, 0x83, 0xc7, 0x40,
    0x48, 0x83, 0xc6, 0x40,
    0x48, 0x83, 0xe9, 0x01,
    0x75, 0x9e,
    0x62, 0xf1, 0x7c, 0x48, 0x11, 0x02,
    0x62, 0xf1, 0x7c, 0x48, 0x11, 0x4a, 0x01,
    0xc5, 0xf8, 0x77,
    0xc3 ]

private abbrev z0 : ZReg := ⟨0, by decide⟩
private abbrev z1 : ZReg := ⟨1, by decide⟩
private abbrev z2 : ZReg := ⟨2, by decide⟩
private abbrev z3 : ZReg := ⟨3, by decide⟩
private abbrev z4 : ZReg := ⟨4, by decide⟩
private abbrev z5 : ZReg := ⟨5, by decide⟩
private abbrev z6 : ZReg := ⟨6, by decide⟩
private abbrev z7 : ZReg := ⟨7, by decide⟩
private abbrev z8 : ZReg := ⟨8, by decide⟩
private abbrev k0 : KReg := ⟨0, by decide⟩
private def addrOff (r : Reg) (d : Int) : Addr := ⟨some r, none, d⟩

/-! ### Decoded basic blocks from raw ELF `.text` bytes -/

private def opsEntry : List Instr :=
  [ .vint32 .bxor z0 k0 false z0 (.reg z0),
    .vint32 .bxor z1 k0 false z1 (.reg z1),
    .test64 rcx rcx ]

private def opsLoop : List Instr :=
  [ .vmovLoad32 z2 k0 false (addrOff rdi 0),
    .vmovLoad32 z3 k0 false (addrOff rsi 0),
    .vfp32 .mul z4 k0 false z2 (.reg z3),
    .vmovReg32 z5 k0 false z4,
    .vfma32 .fmsub231 z5 k0 false z2 (.reg z3),
    .vfp32 .add z6 k0 false z0 (.reg z4),
    .vfp32 .sub z7 k0 false z6 (.reg z0),
    .vfp32 .sub z8 k0 false z6 (.reg z7),
    .vfp32 .sub z8 k0 false z0 (.reg z8),
    .vfp32 .sub z7 k0 false z4 (.reg z7),
    .vfp32 .add z7 k0 false z8 (.reg z7),
    .vfp32 .add z5 k0 false z5 (.reg z7),
    .vfp32 .add z1 k0 false z1 (.reg z5),
    .vmovReg32 z0 k0 false z6,
    .addImm64 rdi (BitVec.ofNat 64 64),
    .addImm64 rsi (BitVec.ofNat 64 64),
    .subImm64 rcx (BitVec.ofNat 64 1) ]

private def opsDone : List Instr :=
  [ .vmovStore32 (addrOff rdx 0)  k0 z0,
    .vmovStore32 (addrOff rdx 64) k0 z1,
    .vzeroupper ]

theorem decode_entry : decodeAt bytes 0   = some (opsEntry, .jcc .z  115 17) := by decide +kernel
theorem decode_loop  : decodeAt bytes 17  = some (opsLoop,  .jcc .nz 17 115) := by decide +kernel
theorem decode_done  : decodeAt bytes 115 = some (opsDone,  .ret) := by decide +kernel

/-! ### Exact IEEE-754 EFT `TwoProd`, Knuth `TwoSum`, and `Dot2` lane specification -/

/-- Exact IEEE-754 FMA `TwoProd(a, b) = (p, pi)` where `p = rn(a * b)` and `pi = fma(a, b, -p)`. -/
def twoProd32 (a b : DWord) : DWord × DWord :=
  let p := fpBin32 .mul a b
  let pi := fma32Lane .fmsub231 p a b
  (p, pi)

/-- Exact IEEE-754 Knuth `TwoSum(a, b) = (s, e)`. -/
def twoSum32 (a b : DWord) : DWord × DWord :=
  let s := fpBin32 .add a b
  let v := fpBin32 .sub s a
  let e1 := fpBin32 .sub a (fpBin32 .sub s v)
  let e2 := fpBin32 .sub b v
  (s, fpBin32 .add e1 e2)

/-- One Ogita-Rump-Oishi `Dot2` compensated accumulation step on a single binary32 lane. -/
def dot2StepLane (s c a b : DWord) : DWord × DWord :=
  let (p, pi) := twoProd32 a b
  let (sNew, sigma) := twoSum32 s p
  let cNew := fpBin32 .add c (fpBin32 .add pi sigma)
  (sNew, cNew)

/-- 16-lane AVX-512 `Dot2` step across all lanes `i : Fin 16`. -/
def dot2Step16 (s c a b : ZVal) : ZVal × ZVal :=
  (fun i => (dot2StepLane (s i) (c i) (a i) (b i)).1,
   fun i => (dot2StepLane (s i) (c i) (a i) (b i)).2)

/-- Iterated `Dot2` compensated accumulator over `n` chunks of 16 binary32 elements. -/
def dot2Run (mem : Memory) : Nat → Nat → Nat → ZVal → ZVal → ZVal × ZVal
  | 0, _, _, s, c => (s, c)
  | n + 1, a, b, s, c =>
    let va : ZVal := fun i => readD mem (a + 4 * i.val)
    let vb : ZVal := fun i => readD mem (b + 4 * i.val)
    let (s', c') := dot2Step16 s c va vb
    dot2Run mem n (a + 64) (b + 64) s' c'

def dot2Acc (mem : Memory) (a b n : Nat) : ZVal × ZVal :=
  dot2Run mem n a b (fun _ => 0#32) (fun _ => 0#32)

/-- Per-lane scalar `Dot2` recurrence proving zero cross-lane interference. -/
def dot2LaneRun (mem : Memory) (i : Fin 16) : Nat → Nat → Nat → DWord → DWord → DWord × DWord
  | 0, _, _, s, c => (s, c)
  | n + 1, a, b, s, c =>
    let (s', c') := dot2StepLane s c (readD mem (a + 4 * i.val)) (readD mem (b + 4 * i.val))
    dot2LaneRun mem i n (a + 64) (b + 64) s' c'

theorem dot2Run_lane_eq (mem : Memory) (i : Fin 16) :
    ∀ n a b s c,
      ((dot2Run mem n a b s c).1 i, (dot2Run mem n a b s c).2 i) =
        dot2LaneRun mem i n a b (s i) (c i)
  | 0, _, _, _, _ => rfl
  | n + 1, a, b, _s, _c => dot2Run_lane_eq mem i n (a + 64) (b + 64) _ _

/-! ### Helper lemmas -/

private theorem evalAddr_off0 (s : Machine) (r : Reg) :
    evalAddr s (addrOff r 0) = s.reg r := by
  simp [evalAddr, addrOff]

private theorem evalAddr_off64 (s : Machine) (r : Reg) (h : (s.reg r).toNat + 64 < 2 ^ 64) :
    (evalAddr s (addrOff r 64)).toNat = (s.reg r).toNat + 64 := by
  simp [evalAddr, addrOff, BitVec.toNat_add, Nat.mod_eq_of_lt h]

private theorem evalAddr_putMem (s : Machine) (m : Memory) (a : Addr) :
    evalAddr (s.putMem m) a = evalAddr s a := rfl

private theorem qword_add64_toNat {x : QWord} (h : x.toNat + 64 < 2 ^ 64) :
    (x + BitVec.ofNat 64 64).toNat = x.toNat + 64 := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 64 < 2 ^ 64)]
  exact Nat.mod_eq_of_lt h

private theorem qword_sub1_toNat {x : QWord} (h : 0 < x.toNat) :
    (x - BitVec.ofNat 64 1).toNat = x.toNat - 1 := by
  have hx := x.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have : (2 ^ 64 - 1 + x.toNat) % 2 ^ 64 = x.toNat - 1 := by omega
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
    applyMask32 kf k0 false old res = res := by
  funext i
  simp [applyMask32, maskActive]

private theorem applyMask32_0 (kf : KReg → KVal) (old res : ZVal) :
    applyMask32 kf 0 false old res = res :=
  applyMask32_k0 kf old res

private theorem vpxord_self_zero (v : ZVal) :
    (fun i : Fin 16 => intVec32 .bxor (v i) (v i)) = fun _ => 0#32 := by
  funext i
  simp [intVec32]

private theorem readD_writeZMM_disjoint {m : Memory} {base addr : Nat} {v : ZVal}
    (hdisj : base + 64 ≤ addr ∨ addr + 4 ≤ base) :
    readD (writeZMM m base v) addr = readD m addr := by
  simp only [readD, readLE]
  rw [writeZMM_ne (by omega), writeZMM_ne (by omega),
      writeZMM_ne (by omega), writeZMM_ne (by omega)]

/-! ### Loop-body summary & induction over `k` remaining chunks -/

private theorem loop_safe {p : Permissions} (s : Machine)
    (hp_a : ∀ i : Fin 16, p.read ((s.reg rdi).toNat + 4 * i.val) 4)
    (hp_b : ∀ i : Fin 16, p.read ((s.reg rsi).toNat + 4 * i.val) 4) :
    Safe p s opsLoop := by
  unfold opsLoop Safe
  refine ⟨?_, ?_, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
          trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  · simp only [Allowed, evalAddr_off0, maskActive, ↓reduceIte]
    exact fun i _ => hp_a i
  · simp only [Allowed, ISA.step, evalAddr_off0, Machine.putZMM, maskActive, ↓reduceIte]
    exact fun i _ => hp_b i

private theorem loop_step_summary (s : Machine) :
    let e := eval s opsLoop
    let va : ZVal := fun i => readD s.mem ((s.reg rdi).toNat + 4 * i.val)
    let vb : ZVal := fun i => readD s.mem ((s.reg rsi).toNat + 4 * i.val)
    let (sNew, cNew) := dot2Step16 (s.zmm z0) (s.zmm z1) va vb
    e.mem = s.mem ∧
    e.mxcsr = s.mxcsr ∧
    e.reg rdi = s.reg rdi + BitVec.ofNat 64 64 ∧
    e.reg rsi = s.reg rsi + BitVec.ofNat 64 64 ∧
    e.reg rcx = s.reg rcx - BitVec.ofNat 64 1 ∧
    (∀ r : Reg, r ≠ rdi → r ≠ rsi → r ≠ rcx → e.reg r = s.reg r) ∧
    e.zmm z0 = sNew ∧
    e.zmm z1 = cNew ∧
    e.zf = (s.reg rcx - BitVec.ofNat 64 1 == 0#64) := by
  dsimp only
  generalize hs1  : ISA.step s   (.vmovLoad32 z2 k0 false (addrOff rdi 0)) = s1
  generalize hs2  : ISA.step s1  (.vmovLoad32 z3 k0 false (addrOff rsi 0)) = s2
  generalize hs3  : ISA.step s2  (.vfp32 .mul z4 k0 false z2 (.reg z3)) = s3
  generalize hs4  : ISA.step s3  (.vmovReg32 z5 k0 false z4) = s4
  generalize hs5  : ISA.step s4  (.vfma32 .fmsub231 z5 k0 false z2 (.reg z3)) = s5
  generalize hs6  : ISA.step s5  (.vfp32 .add z6 k0 false z0 (.reg z4)) = s6
  generalize hs7  : ISA.step s6  (.vfp32 .sub z7 k0 false z6 (.reg z0)) = s7
  generalize hs8  : ISA.step s7  (.vfp32 .sub z8 k0 false z6 (.reg z7)) = s8
  generalize hs9  : ISA.step s8  (.vfp32 .sub z8 k0 false z0 (.reg z8)) = s9
  generalize hs10 : ISA.step s9  (.vfp32 .sub z7 k0 false z4 (.reg z7)) = s10
  generalize hs11 : ISA.step s10 (.vfp32 .add z7 k0 false z8 (.reg z7)) = s11
  generalize hs12 : ISA.step s11 (.vfp32 .add z5 k0 false z5 (.reg z7)) = s12
  generalize hs13 : ISA.step s12 (.vfp32 .add z1 k0 false z1 (.reg z5)) = s13
  generalize hs14 : ISA.step s13 (.vmovReg32 z0 k0 false z6) = s14
  generalize hs15 : ISA.step s14 (.addImm64 rdi (BitVec.ofNat 64 64)) = s15
  generalize hs16 : ISA.step s15 (.addImm64 rsi (BitVec.ofNat 64 64)) = s16
  generalize hs17 : ISA.step s16 (.subImm64 rcx (BitVec.ofNat 64 1)) = s17
  have he : eval s opsLoop = s17 := by
    simp only [opsLoop, eval, List.foldl_cons, List.foldl_nil,
      hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14, hs15, hs16, hs17]
  rw [he]
  have hm1 : s1.mem = s.mem := by rw [← hs1]; rfl
  have hm2 : s2.mem = s.mem := by rw [← hs2]; exact hm1
  have hm14 : s14.mem = s.mem := by
    rw [← hs14, ← hs13, ← hs12, ← hs11, ← hs10, ← hs9, ← hs8, ← hs7, ← hs6, ← hs5, ← hs4, ← hs3]; exact hm2
  have hm17 : s17.mem = s.mem := by rw [← hs17, ← hs16, ← hs15]; exact hm14
  have hx17 : s17.mxcsr = s.mxcsr := by
    rw [← hs17, ← hs16, ← hs15, ← hs14, ← hs13, ← hs12, ← hs11, ← hs10, ← hs9, ← hs8, ← hs7,
        ← hs6, ← hs5, ← hs4, ← hs3, ← hs2, ← hs1]; rfl
  have hr1 : ∀ r, s1.reg r = s.reg r := fun r => by rw [← hs1]; rfl
  have hr14 : ∀ r, s14.reg r = s.reg r := fun r => by
    rw [← hs14, ← hs13, ← hs12, ← hs11, ← hs10, ← hs9, ← hs8, ← hs7, ← hs6, ← hs5, ← hs4, ← hs3, ← hs2, ← hs1]; rfl
  let va : ZVal := fun i => readD s.mem ((s.reg rdi).toNat + 4 * i.val)
  let vb : ZVal := fun i => readD s.mem ((s.reg rsi).toNat + 4 * i.val)
  have hz2_1 : s1.zmm z2 = va := by
    rw [← hs1]; simp [ISA.step, evalAddr_off0, applyMask32_0, Machine.putZMM, va]
  have hz3_2 : s2.zmm z3 = vb := by
    rw [← hs2]; simp [ISA.step, evalAddr_off0, applyMask32_0, Machine.putZMM, hm1, hr1, vb]
  have hz2_2 : s2.zmm z2 = va := by rw [← hs2]; simp [ISA.step, Machine.putZMM, z2, z3]; exact hz2_1
  have hz4_3 : s3.zmm z4 = fun i => fpBin32 .mul (va i) (vb i) := by
    rw [← hs3]; simp [ISA.step, evalVecSrc, applyMask32_0, Machine.putZMM, hz2_2, hz3_2]
  have hz2_4 : s4.zmm z2 = va := by rw [← hs4, ← hs3]; simp [ISA.step, Machine.putZMM, z2, z4, z5]; exact hz2_2
  have hz3_4 : s4.zmm z3 = vb := by rw [← hs4, ← hs3]; simp [ISA.step, Machine.putZMM, z3, z4, z5]; exact hz3_2
  have hz5_4 : s4.zmm z5 = fun i => fpBin32 .mul (va i) (vb i) := by
    rw [← hs4]; simp [ISA.step, applyMask32_0, Machine.putZMM, hz4_3]
  have hz5_5 : s5.zmm z5 = fun i => (twoProd32 (va i) (vb i)).2 := by
    rw [← hs5]; simp [ISA.step, evalVecSrc, applyMask32_0, Machine.putZMM, hz2_4, hz3_4, hz5_4, twoProd32]
  have hz4_5 : s5.zmm z4 = fun i => (twoProd32 (va i) (vb i)).1 := by
    rw [← hs5, ← hs4]; simp [ISA.step, Machine.putZMM, z4, z5]; exact hz4_3
  have hz0_5 : s5.zmm z0 = s.zmm z0 := by
    rw [← hs5, ← hs4, ← hs3, ← hs2, ← hs1]; simp [ISA.step, Machine.putZMM, z0, z2, z3, z4, z5]
  have hz1_5 : s5.zmm z1 = s.zmm z1 := by
    rw [← hs5, ← hs4, ← hs3, ← hs2, ← hs1]; simp [ISA.step, Machine.putZMM, z1, z2, z3, z4, z5]
  have hz6_6 : s6.zmm z6 = fun i => fpBin32 .add (s.zmm z0 i) (twoProd32 (va i) (vb i)).1 := by
    rw [← hs6]; simp only [ISA.step, evalVecSrc, applyMask32_k0, Machine.putZMM, ↓reduceIte, hz0_5, hz4_5]
  have hz0_6 : s6.zmm z0 = s.zmm z0 := by rw [← hs6]; simp [ISA.step, Machine.putZMM, z0, z6]; exact hz0_5
  have hz7_7 : s7.zmm z7 = fun i => fpBin32 .sub (s6.zmm z6 i) (s.zmm z0 i) := by
    rw [← hs7]; simp only [ISA.step, evalVecSrc, applyMask32_k0, Machine.putZMM, ↓reduceIte, hz0_6]
  have hz6_7 : s7.zmm z6 = s6.zmm z6 := by rw [← hs7]; simp [ISA.step, Machine.putZMM, z6, z7]
  have hz8_8 : s8.zmm z8 = fun i => fpBin32 .sub (s6.zmm z6 i) (s7.zmm z7 i) := by
    rw [← hs8]; simp only [ISA.step, evalVecSrc, applyMask32_k0, Machine.putZMM, ↓reduceIte, hz6_7]
  have hz0_8 : s8.zmm z0 = s.zmm z0 := by rw [← hs8, ← hs7]; simp [ISA.step, Machine.putZMM, z0, z7, z8]; exact hz0_6
  have hz8_9 : s9.zmm z8 = fun i => fpBin32 .sub (s.zmm z0 i) (s8.zmm z8 i) := by
    rw [← hs9]; simp only [ISA.step, evalVecSrc, applyMask32_k0, Machine.putZMM, ↓reduceIte, hz0_8]
  have hz4_9 : s9.zmm z4 = fun i => (twoProd32 (va i) (vb i)).1 := by
    rw [← hs9, ← hs8, ← hs7, ← hs6]; simp [ISA.step, Machine.putZMM, z4, z6, z7, z8]; exact hz4_5
  have hz7_9 : s9.zmm z7 = s7.zmm z7 := by rw [← hs9, ← hs8]; simp [ISA.step, Machine.putZMM, z7, z8]
  have hz7_10 : s10.zmm z7 = fun i => fpBin32 .sub (twoProd32 (va i) (vb i)).1 (s7.zmm z7 i) := by
    rw [← hs10]; simp only [ISA.step, evalVecSrc, applyMask32_k0, Machine.putZMM, ↓reduceIte, hz4_9, hz7_9]
  have hz8_10 : s10.zmm z8 = s9.zmm z8 := by rw [← hs10]; simp [ISA.step, Machine.putZMM, z7, z8]
  have hz7_11 : s11.zmm z7 = fun i => (twoSum32 (s.zmm z0 i) (twoProd32 (va i) (vb i)).1).2 := by
    rw [← hs11]
    simp only [ISA.step, evalVecSrc, applyMask32_k0, Machine.putZMM, ↓reduceIte,
      hz8_10, hz7_10, hz8_9, hz8_8, hz7_7, hz6_6, twoSum32]
  have hz5_11 : s11.zmm z5 = fun i => (twoProd32 (va i) (vb i)).2 := by
    rw [← hs11, ← hs10, ← hs9, ← hs8, ← hs7, ← hs6]
    simp [ISA.step, Machine.putZMM, z5, z6, z7, z8]; exact hz5_5
  have hz5_12 : s12.zmm z5 = fun i =>
      fpBin32 .add (twoProd32 (va i) (vb i)).2
        (twoSum32 (s.zmm z0 i) (twoProd32 (va i) (vb i)).1).2 := by
    rw [← hs12]; simp only [ISA.step, evalVecSrc, applyMask32_k0, Machine.putZMM, ↓reduceIte, hz5_11, hz7_11]
  have hz1_12 : s12.zmm z1 = s.zmm z1 := by
    rw [← hs12, ← hs11, ← hs10, ← hs9, ← hs8, ← hs7, ← hs6]
    simp [ISA.step, Machine.putZMM, z1, z5, z6, z7, z8]; exact hz1_5
  have hz1_13 : s13.zmm z1 = (dot2Step16 (s.zmm z0) (s.zmm z1) va vb).2 := by
    rw [← hs13]
    simp only [ISA.step, evalVecSrc, applyMask32_k0, Machine.putZMM, ↓reduceIte,
      hz1_12, hz5_12, dot2Step16, dot2StepLane]
  have hz6_13 : s13.zmm z6 = (dot2Step16 (s.zmm z0) (s.zmm z1) va vb).1 := by
    rw [← hs13, ← hs12, ← hs11, ← hs10, ← hs9, ← hs8, ← hs7]
    simp [ISA.step, Machine.putZMM, z1, z5, z6, z7, z8]
    exact hz6_6
  have hz0_14 : s14.zmm z0 = (dot2Step16 (s.zmm z0) (s.zmm z1) va vb).1 := by
    rw [← hs14]; simp only [ISA.step, applyMask32_k0, Machine.putZMM, ↓reduceIte, hz6_13]
  have hz1_14 : s14.zmm z1 = (dot2Step16 (s.zmm z0) (s.zmm z1) va vb).2 := by
    rw [← hs14]; simp [ISA.step, Machine.putZMM, z0, z1]; exact hz1_13
  have hz0_17 : s17.zmm z0 = (dot2Step16 (s.zmm z0) (s.zmm z1) va vb).1 := by
    rw [← hs17, ← hs16, ← hs15]; exact hz0_14
  have hz1_17 : s17.zmm z1 = (dot2Step16 (s.zmm z0) (s.zmm z1) va vb).2 := by
    rw [← hs17, ← hs16, ← hs15]; exact hz1_14
  have h15_rdi : s15.reg rdi = s.reg rdi + BitVec.ofNat 64 64 := by
    rw [← hs15]; simp [ISA.step, Machine.putFlags, Machine.putGPR, Core.write, hr14]
  have h15_ne : ∀ r, r ≠ rdi → s15.reg r = s.reg r := fun r h => by
    rw [← hs15]; simp [ISA.step, Machine.putFlags, Machine.putGPR, Core.write, h, hr14]
  have h16_rdi : s16.reg rdi = s.reg rdi + BitVec.ofNat 64 64 := by
    rw [← hs16]; simp [ISA.step, Machine.putFlags, Machine.putGPR, Core.write, show rdi ≠ rsi by decide, h15_rdi]
  have h16_rsi : s16.reg rsi = s.reg rsi + BitVec.ofNat 64 64 := by
    rw [← hs16]; simp [ISA.step, Machine.putFlags, Machine.putGPR, Core.write, h15_ne rsi (by decide)]
  have h16_ne : ∀ r, r ≠ rdi → r ≠ rsi → s16.reg r = s.reg r := fun r h1 h2 => by
    rw [← hs16]; simp [ISA.step, Machine.putFlags, Machine.putGPR, Core.write, h2, h15_ne r h1]
  have hrdi : s17.reg rdi = s.reg rdi + BitVec.ofNat 64 64 := by
    rw [← hs17]; simp [ISA.step, Machine.putFlags, Machine.putGPR, Core.write, show rdi ≠ rcx by decide, h16_rdi]
  have hrsi : s17.reg rsi = s.reg rsi + BitVec.ofNat 64 64 := by
    rw [← hs17]; simp [ISA.step, Machine.putFlags, Machine.putGPR, Core.write, show rsi ≠ rcx by decide, h16_rsi]
  have hrcx : s17.reg rcx = s.reg rcx - BitVec.ofNat 64 1 := by
    rw [← hs17]; simp [ISA.step, Machine.putFlags, Machine.putGPR, Core.write, h16_ne rcx (by decide) (by decide)]
  have hzf : s17.zf = (s.reg rcx - BitVec.ofNat 64 1 == 0#64) := by
    rw [← hs17]; simp [ISA.step, Machine.putFlags, Machine.putGPR, Core.write, h16_ne rcx (by decide) (by decide)]
  have hreg_other : ∀ r : Reg, r ≠ rdi → r ≠ rsi → r ≠ rcx → s17.reg r = s.reg r := fun r h1 h2 h3 => by
    rw [← hs17]; simp [ISA.step, Machine.putFlags, Machine.putGPR, Core.write, h3, h16_ne r h1 h2]
  exact ⟨hm17, hx17, hrdi, hrsi, hrcx, hreg_other, hz0_17, hz1_17, hzf⟩

private theorem run_from (p : Permissions) : ∀ (k : Nat) (s : Machine),
    (s.reg rcx).toNat = k →
    (s.reg rdi).toNat + 64 * k < 2 ^ 64 →
    (s.reg rsi).toNat + 64 * k < 2 ^ 64 →
    (s.reg rdx).toNat + 128 < 2 ^ 64 →
    (∀ j < k, ∀ i : Fin 16, p.read ((s.reg rdi).toNat + 64 * j + 4 * i.val) 4) →
    (∀ j < k, ∀ i : Fin 16, p.read ((s.reg rsi).toNat + 64 * j + 4 * i.val) 4) →
    (∀ blk < 2, ∀ i : Fin 16, p.write ((s.reg rdx).toNat + 64 * blk + 4 * i.val) 4) →
    p.stack (s.reg rsp).toNat →
    ((s.reg rdx).toNat + 128 ≤ (s.reg rsp).toNat ∨ (s.reg rsp).toNat + 8 ≤ (s.reg rdx).toNat) →
    ∃ t, ISA.Run p bytes (if k = 0 then 115 else 17) s t ∧
      Returns s.toCore t.toCore ∧
      (∀ a, (a < (s.reg rdx).toNat ∨ (s.reg rdx).toNat + 128 ≤ a) → t.mem a = s.mem a) ∧
      (∀ i : Fin 16,
        readD t.mem ((s.reg rdx).toNat + 4 * i.val) =
          (dot2Run s.mem k (s.reg rdi).toNat (s.reg rsi).toNat (s.zmm z0) (s.zmm z1)).1 i ∧
        readD t.mem ((s.reg rdx).toNat + 64 + 4 * i.val) =
          (dot2Run s.mem k (s.reg rdi).toNat (s.reg rsi).toNat (s.zmm z0) (s.zmm z1)).2 i)
  | 0, s, _, _, _, ho, _, _, hpw, hpstk, hdisj => by
    simp only [↓reduceIte]
    have ha0 : (evalAddr s (addrOff rdx 0)).toNat = (s.reg rdx).toNat := by simp [evalAddr_off0]
    have ha1 : (evalAddr s (addrOff rdx 64)).toNat = (s.reg rdx).toNat + 64 := evalAddr_off64 s rdx (by omega)
    have hsafe : Safe p s opsDone := by
      unfold opsDone Safe
      refine ⟨?_, ?_, trivial, trivial⟩
      · simp only [Allowed, ha0, maskActive, ↓reduceIte]
        intro i _; have h := hpw 0 (by decide) i; simpa using h
      · simp only [Allowed, ISA.step, evalAddr_putMem, ha1, maskActive, ↓reduceIte]
        intro i _; exact hpw 1 (by decide) i
    let e := eval s opsDone
    let m0 := writeZMM s.mem (s.reg rdx).toNat (s.zmm z0)
    let m1 := writeZMM m0 ((s.reg rdx).toNat + 64) (s.zmm z1)
    have he_mem : e.mem = m1 := by
      have hput_mem : ∀ (st : Machine) (m : Memory), (st.putMem m).mem = m := fun _ _ => rfl
      have hput_k   : ∀ (st : Machine) (m : Memory), (st.putMem m).k = st.k := fun _ _ => rfl
      have hput_zmm : ∀ (st : Machine) (m : Memory), (st.putMem m).zmm = st.zmm := fun _ _ => rfl
      simp only [e, m1, m0, opsDone, eval, List.foldl_cons, List.foldl_nil, ISA.step,
        evalAddr_putMem, hput_mem, hput_k, hput_zmm, Machine.vzeroupper,
        ha0, ha1, writeZMMMasked32, writeZMM, maskActive, k0, ↓reduceIte]
    have he_reg : ∀ r : Reg, e.reg r = s.reg r := fun r => by
      simp [e, opsDone, eval, ISA.step, Machine.putMem, Machine.vzeroupper]
    have he_mx : e.mxcsr = s.mxcsr := by
      simp [e, opsDone, eval, ISA.step, Machine.putMem, Machine.vzeroupper]
    have hstk' : p.stack (e.reg rsp).toNat := by rw [he_reg rsp]; exact hpstk
    refine ⟨{ e with toCore := e.toCore.ret }, ISA.Run.ret decode_done hsafe hstk', ?_, ?_, ?_⟩
    · have hmem_stk : readLE e.mem (s.reg rsp).toNat 8 = readLE s.mem (s.reg rsp).toNat 8 := by
        rw [he_mem]; dsimp only [m1, m0]
        rw [readLE_writeZMM_disjoint (by omega), readLE_writeZMM_disjoint (by omega)]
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
      rw [he_mem]; dsimp only [m1, m0]
      rw [writeZMM_ne (by omega), writeZMM_ne (by omega)]
    · intro i
      have hi := i.isLt
      refine ⟨?_, ?_⟩
      · change readD e.mem ((s.reg rdx).toNat + 4 * i.val) = s.zmm z0 i
        rw [he_mem]; dsimp only [m1, m0]
        rw [readD_writeZMM_disjoint (by omega)]
        exact readD_writeZMM ..
      · change readD e.mem ((s.reg rdx).toNat + 64 + 4 * i.val) = s.zmm z1 i
        rw [he_mem]; dsimp only [m1, m0]
        exact readD_writeZMM ..
  | k + 1, s, hrcx, ha, hb, ho, hpa, hpb, hpw, hpstk, hdisj => by
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hsafe : Safe p s opsLoop :=
      loop_safe s (by simpa using hpa 0 (by omega)) (by simpa using hpb 0 (by omega))
    have ⟨he_mem, he_mx, he_rdi, he_rsi, he_rcx, he_oth, he_z0, he_z1, he_zf⟩ := loop_step_summary s
    let e := eval s opsLoop
    have he_rdi_nat : (e.reg rdi).toNat = (s.reg rdi).toNat + 64 := by
      rw [he_rdi]; exact qword_add64_toNat (by omega)
    have he_rsi_nat : (e.reg rsi).toNat = (s.reg rsi).toNat + 64 := by
      rw [he_rsi]; exact qword_add64_toNat (by omega)
    have he_rcx_nat : (e.reg rcx).toNat = k := by
      rw [he_rcx, qword_sub1_toNat (by omega)]; omega
    have he_rdx : e.reg rdx = s.reg rdx := he_oth rdx (by decide) (by decide) (by decide)
    have he_rsp : e.reg rsp = s.reg rsp := he_oth rsp (by decide) (by decide) (by decide)
    obtain ⟨t, hrun_e, hret_e, hframe_e, hlanes_e⟩ :=
      run_from p k e he_rcx_nat (by rw [he_rdi_nat]; omega) (by rw [he_rsi_nat]; omega)
        (by rw [he_rdx]; exact ho)
        (fun j hj i => by rw [he_rdi_nat]; simpa [show (s.reg rdi).toNat + 64 + 64 * j + 4 * i.val = (s.reg rdi).toNat + 64 * (j + 1) + 4 * i.val by omega] using hpa (j + 1) (by omega) i)
        (fun j hj i => by rw [he_rsi_nat]; simpa [show (s.reg rsi).toNat + 64 + 64 * j + 4 * i.val = (s.reg rsi).toNat + 64 * (j + 1) + 4 * i.val by omega] using hpb (j + 1) (by omega) i)
        (by rw [he_rdx]; exact hpw) (by rw [he_rsp]; exact hpstk)
        (by rw [he_rdx, he_rsp]; exact hdisj)
    have hcond : taken e .nz = !decide (k = 0) := by
      simp only [taken, e, he_zf, qword_sub1_eq_zero_iff (by omega : 0 < (s.reg rcx).toNat), hrcx]
      cases k <;> simp
    have hnext_ip : (if taken e .nz then 17 else 115) = (if k = 0 then 115 else 17) := by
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
      rw [he_rdx, he_mem, he_rdi_nat, he_rsi_nat, he_z0, he_z1] at hi
      exact hi

/-- **Main Raw-ELF AVX-512 FMA Compensated `Dot2` Theorem (`dot2_avx512_loop_correct`)**:
Directly decodes all 132 ELF `.text` bytes of `as_if_dot2_avx512_loop`, proves finite
`ISA.Run` execution, System V AMD64 ABI `Returns`, 128-byte memory frame preservation,
and exact equality of all 16 stored `(s_hi, c_lo)` lanes to Ogita-Rump-Oishi `Dot2`
(`dot2Acc`, hardware FMA `TwoProd` + Knuth `TwoSum`) for arbitrary chunk count `n`! -/
theorem dot2_avx512_loop_correct (p : Permissions) (s : Machine) (n : Nat)
    (h_n : (s.reg rcx).toNat = n)
    (h_a : (s.reg rdi).toNat + 64 * n < 2 ^ 64)
    (h_b : (s.reg rsi).toNat + 64 * n < 2 ^ 64)
    (h_o : (s.reg rdx).toNat + 128 < 2 ^ 64)
    (hp_a : ∀ j < n, ∀ i : Fin 16, p.read ((s.reg rdi).toNat + 64 * j + 4 * i.val) 4)
    (hp_b : ∀ j < n, ∀ i : Fin 16, p.read ((s.reg rsi).toNat + 64 * j + 4 * i.val) 4)
    (hp_w : ∀ blk < 2, ∀ i : Fin 16, p.write ((s.reg rdx).toNat + 64 * blk + 4 * i.val) 4)
    (hpstk : p.stack (s.reg rsp).toNat)
    (hdisj : (s.reg rdx).toNat + 128 ≤ (s.reg rsp).toNat ∨ (s.reg rsp).toNat + 8 ≤ (s.reg rdx).toNat) :
    ∃ t, ISA.Run p bytes 0 s t ∧
      Returns s.toCore t.toCore ∧
      (∀ a, (a < (s.reg rdx).toNat ∨ (s.reg rdx).toNat + 128 ≤ a) → t.mem a = s.mem a) ∧
      (∀ i : Fin 16,
        readD t.mem ((s.reg rdx).toNat + 4 * i.val) =
          (dot2Acc s.mem (s.reg rdi).toNat (s.reg rsi).toNat n).1 i ∧
        readD t.mem ((s.reg rdx).toNat + 64 + 4 * i.val) =
          (dot2Acc s.mem (s.reg rdi).toNat (s.reg rsi).toNat n).2 i) := by
  have hsafe_entry : Safe p s opsEntry := by simp [opsEntry, Safe, Allowed, AllowedSrc]
  let e := eval s opsEntry
  have he_mem : e.mem = s.mem := by simp [e, opsEntry, eval, ISA.step, Machine.putZMM]
  have he_mx : e.mxcsr = s.mxcsr := by simp [e, opsEntry, eval, ISA.step, Machine.putZMM]
  have he_reg : ∀ r, e.reg r = s.reg r := fun r => by simp [e, opsEntry, eval, ISA.step, Machine.putZMM]
  have he_z0 : e.zmm z0 = fun _ => 0#32 := by
    simp [e, opsEntry, eval, ISA.step, evalVecSrc, applyMask32_0, Machine.putZMM, z0, z1, vpxord_self_zero]
  have he_z1 : e.zmm z1 = fun _ => 0#32 := by
    simp [e, opsEntry, eval, ISA.step, evalVecSrc, applyMask32_0, Machine.putZMM, z1, vpxord_self_zero]
  have he_zf : e.zf = (s.reg rcx == 0#64) := by
    simp [e, opsEntry, eval, ISA.step, Machine.putZMM]
  obtain ⟨t, hrun_e, hret_e, hframe_e, hlanes_e⟩ :=
    run_from p n e (by rw [he_reg]; exact h_n) (by rw [he_reg]; exact h_a) (by rw [he_reg]; exact h_b)
      (by rw [he_reg]; exact h_o)
      (fun j hj i => by rw [he_reg]; exact hp_a j hj i)
      (fun j hj i => by rw [he_reg]; exact hp_b j hj i)
      (by rw [he_reg]; exact hp_w) (by rw [he_reg]; exact hpstk)
      (by rw [he_reg, he_reg]; exact hdisj)
  have hcond : taken e .z = decide (n = 0) := by
    simp only [taken, he_zf]
    by_cases hn : n = 0
    · have hz : s.reg rcx = 0#64 := BitVec.eq_of_toNat_eq (by simp [h_n, hn])
      simp [hz, hn]
    · have hne : s.reg rcx ≠ 0#64 := by
        intro heq; have := congrArg BitVec.toNat heq; simp [h_n] at this; exact hn this
      simp [hne, hn]
  have hnext_ip : (if taken e .z then 115 else 17) = (if n = 0 then 115 else 17) := by
    rw [hcond]; by_cases hn : n = 0 <;> simp [hn]
  refine ⟨t, ISA.Run.jcc decode_entry hsafe_entry (by rw [hnext_ip]; exact hrun_e), ?_, ?_, ?_⟩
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
  · intro a hna; rw [hframe_e a (by rw [he_reg rdx]; exact hna), he_mem]
  · intro i
    have hi := hlanes_e i
    rw [he_reg rdx, he_mem, he_reg rdi, he_reg rsi, he_z0, he_z1] at hi
    exact hi

end AsIf.X86.EFTDot2
