import AsIf.AArch64.EFTDot2NEON
import AsIf.X86.LayerNorm

/-!
End-to-end **Raw-Binary ARM64 NEON LayerNorm Pass-1 (Sum) & Pass-2 (Centered Variance)**
Verification (`AsIf.AArch64.LayerNormNEON`) + **Cross-ISA Equivalence to Zen 5 AVX-512F**.

1. Decodes all 32 raw ARM64 ELF/Mach-O `.text` bytes of `as_if_layernorm_sum_neon_loop`
   (`kernels/aarch64/layernorm_neon.S`, SHA-256 `f5856d10597fa4ed...`) and all 40 raw
   bytes of `as_if_layernorm_var_neon_loop` (SHA-256 `f21a8f825aaa79b8...`) via
   `AsIf.AArch64.ISA.decodeAt`.
2. Proves arbitrary-`n` `ISA.Run` termination, AAPCS64 callee-saved register preservation,
   full memory frame isolation outside `[acc, acc + 16)`, and exact lane-wise
   `layernorm_sum_neon_loop_correct` and `layernorm_var_neon_loop_correct`.
3. Proves **`neon_layernorm_sum_eq_avx512`** and **`neon_layernorm_var_eq_avx512`**:
   bit-for-bit identical per-lane semantics to the 61-byte and 91-byte Zen 5 AVX-512F
   binaries (`AsIf.X86.LayerNorm.{sumStep16, varStep16}`) across all finite binary32 inputs!
-/

namespace AsIf.AArch64.LayerNormNEON

open AsIf AsIf.AArch64.ISA

/-- Exact 32-byte `.text` of `as_if_layernorm_sum_neon_loop` (`kernels/aarch64/layernorm_neon.S`). -/
def bytesSum : List Byte :=
  [ 0xe2, 0x00, 0x00, 0xb4, 0x00, 0x00, 0xc0, 0x3d,
    0x21, 0x04, 0xc1, 0x3c, 0x00, 0xd4, 0x21, 0x4e,
    0x42, 0x04, 0x00, 0xf1, 0xa1, 0xff, 0xff, 0x54,
    0x00, 0x00, 0x80, 0x3d, 0xc0, 0x03, 0x5f, 0xd6 ]

/-- Exact 40-byte `.text` of `as_if_layernorm_var_neon_loop` (`kernels/aarch64/layernorm_neon.S`). -/
def bytesVar : List Byte :=
  [ 0x22, 0x01, 0x00, 0xb4, 0x03, 0x04, 0x04, 0x4e,
    0x00, 0x00, 0xc0, 0x3d, 0x21, 0x04, 0xc1, 0x3c,
    0x21, 0xd4, 0xa3, 0x4e, 0x20, 0xcc, 0x21, 0x4e,
    0x42, 0x04, 0x00, 0xf1, 0x81, 0xff, 0xff, 0x54,
    0x00, 0x00, 0x80, 0x3d, 0xc0, 0x03, 0x5f, 0xd6 ]

private abbrev x0 : XReg := ⟨0, by decide⟩
private abbrev x1 : XReg := ⟨1, by decide⟩
private abbrev x2 : XReg := ⟨2, by decide⟩
private abbrev v0 : VReg := ⟨0, by decide⟩
private abbrev v1 : VReg := ⟨1, by decide⟩
private abbrev v3 : VReg := ⟨3, by decide⟩

/-! ### Shared memory & arithmetic helpers -/

private theorem writeD_outside (m : Memory) (base p : Nat) (v : DWord)
    (hp : p < base ∨ base + 4 ≤ p) : writeD m base v p = m p := by
  simp only [writeD]
  have h0 : p ≠ base := by omega
  have h1 : p ≠ base + 1 := by omega
  have h2 : p ≠ base + 2 := by omega
  have h3 : p ≠ base + 3 := by omega
  simp [h0, h1, h2, h3]

private theorem storeVec4_outside (m : Memory) (base p : Nat) (v : Vec4)
    (hp : p < base ∨ base + 16 ≤ p) : storeVec4 m base v p = m p := by
  simp only [storeVec4]
  rw [writeD_outside _ _ _ _ (by omega), writeD_outside _ _ _ _ (by omega),
      writeD_outside _ _ _ _ (by omega), writeD_outside _ _ _ _ (by omega)]

private theorem add16_toNat (a : QWord) (h : a.toNat + 16 < 2 ^ 64) :
    (a + BitVec.ofNat 64 16).toNat = a.toNat + 16 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem sub1_toNat (k : Nat) (_hk : k + 1 < 2 ^ 64) :
    BitVec.ofNat 64 (k + 1) - BitVec.ofNat 64 1 = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-! ### 1. Pass-1 Sum (`as_if_layernorm_sum_neon_loop`, 32 B) -/

private def sumOpsLoop : List Instr :=
  [ .ldrQPost16 v1 x1,
    .fadd4s v0 v0 v1,
    .subsX1 x2 x2 ]

private def sumOpsEntryBody : List Instr :=
  .ldrQ v0 x0 :: sumOpsLoop

private def sumOpsStore : List Instr :=
  [ .strQ v0 x0 ]

theorem decode_sum_0  : decodeAt bytesSum 0  = some ([],              .cbz x2 28 4) := by decide +kernel
theorem decode_sum_4  : decodeAt bytesSum 4  = some (sumOpsEntryBody, .bne 8 24)    := by decide +kernel
theorem decode_sum_8  : decodeAt bytesSum 8  = some (sumOpsLoop,      .bne 8 24)    := by decide +kernel
theorem decode_sum_24 : decodeAt bytesSum 24 = some (sumOpsStore,     .ret)         := by decide +kernel
theorem decode_sum_28 : decodeAt bytesSum 28 = some ([],              .ret)         := by decide +kernel

/-- Exact NEON LayerNorm Pass-1 lane addition step `fadd32 acc x`. -/
def sumLaneNeon (acc x : DWord) : DWord := fadd32 acc x

def sumStep4Neon (acc x : Vec4) : Vec4 := fun i => sumLaneNeon (acc i) (x i)

/-- Multi-block 4-lane canonical sum fold over `k` blocks at `base` with stride 16 B. -/
def sumFold4Neon (mem : Memory) (base : Nat) : Nat → Vec4 → Vec4
  | 0, acc => acc
  | k + 1, acc => sumFold4Neon mem (base + 16) k (sumStep4Neon acc (loadVec4 mem base))

private theorem sum_step_summary (s : State) :
    let e := eval s sumOpsLoop
    e.x x1 = s.x x1 + BitVec.ofNat 64 16 ∧
    e.x x2 = s.x x2 - BitVec.ofNat 64 1 ∧
    (∀ r : XReg, r ≠ x1 → r ≠ x2 → e.x r = s.x r) ∧
    e.v v0 = sumStep4Neon (s.v v0) (loadVec4 s.mem (s.x x1).toNat) ∧
    e.mem = s.mem ∧
    e.zf = (s.x x2 - BitVec.ofNat 64 1 == 0#64) := by
  dsimp only
  simp only [sumOpsLoop, eval, List.foldl_cons, List.foldl_nil, step, State.setV, State.setX]
  refine ⟨?_, ?_, ?_, ?_, trivial, ?_⟩
  · simp [x1, x2]
  · simp [x1, x2]
  · intro r hr1 hr2
    have h1 : r ≠ 1 := hr1
    simp [h1, hr2]
  · funext i; simp [v0, v1, sumStep4Neon, sumLaneNeon]
  · simp [x1, x2]

private theorem sum_loop_run :
    ∀ (k : Nat) (s : State),
      k < 2 ^ 64 →
      s.x x2 = BitVec.ofNat 64 k →
      (s.x x1).toNat + 16 * k < 2 ^ 64 →
      ∃ sFinal,
        Run bytesSum (if k = 0 then 24 else 8) s sFinal ∧
        (∀ r : XReg, r ≠ x1 → r ≠ x2 → sFinal.x r = s.x r) ∧
        sFinal.mem = storeVec4 s.mem (s.x x0).toNat (sumFold4Neon s.mem (s.x x1).toNat k (s.v v0))
  | 0, s, _, _, _ => by
    simp only [↓reduceIte, sumFold4Neon]
    refine ⟨eval s sumOpsStore, Run.ret decode_sum_24, ?_, ?_⟩
    · intro r _ _; rfl
    · simp [sumOpsStore, eval, step]
  | k + 1, s, hlt, hx2, hx1 => by
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have ⟨he_x1, he_x2, he_reg, he_v0, he_mem, he_zf⟩ := sum_step_summary s
    let e := eval s sumOpsLoop
    have hsub : s.x x2 - BitVec.ofNat 64 1 = BitVec.ofNat 64 k := by
      rw [hx2]; exact sub1_toNat k hlt
    have hx1_16 : (e.x x1).toNat = (s.x x1).toNat + 16 := by
      rw [he_x1]; exact add16_toNat (s.x x1) (by omega)
    have he_x0 : e.x x0 = s.x x0 := he_reg x0 (by decide) (by decide)
    have hih := sum_loop_run k e (by omega) (by rw [he_x2, hsub]) (by rw [hx1_16]; omega)
    rcases hih with ⟨sFinal, hrun_ih, hreg_ih, hmem_ih⟩
    have hcond : e.zf = decide (k = 0) := by
      rw [he_zf, hsub]
      cases k with
      | zero => decide
      | succ m =>
        have hne : BitVec.ofNat 64 (m + 1) ≠ 0#64 := by
          intro h0; have htn := congrArg BitVec.toNat h0; simp only [BitVec.toNat_ofNat] at htn; omega
        simp [hne]
    have hnext : (if !e.zf then 8 else 24) = (if k = 0 then 24 else 8) := by
      rw [hcond]; cases k <;> rfl
    refine ⟨sFinal, Run.bne decode_sum_8 (by rw [hnext]; exact hrun_ih), ?_, ?_⟩
    · intro r hr1 hr2; rw [hreg_ih r hr1 hr2, he_reg r hr1 hr2]
    · rw [hmem_ih, he_x0, he_mem, hx1_16, he_v0]; rfl

/-- End-to-end **Raw-Binary ARM64 NEON LayerNorm Pass-1 Sum Theorem** (32 B ELF/Mach-O):
For arbitrary `n < 2^64`, executing the exact 32 decoded ARM64 bytes updates
`acc[0..3]` to `sumFold4Neon s.mem x n acc0`, preserves all callee-saved registers,
and leaves every byte outside `[acc, acc + 16)` untouched. -/
theorem layernorm_sum_neon_loop_correct (s : State) (n : Nat)
    (hn : n < 2 ^ 64)
    (hx2 : s.x x2 = BitVec.ofNat 64 n)
    (hx1 : (s.x x1).toNat + 16 * n < 2 ^ 64) :
    ∃ sFinal,
      Run bytesSum 0 s sFinal ∧
      (∀ r : XReg, r ≠ x1 → r ≠ x2 → sFinal.x r = s.x r) ∧
      (∀ i : Fin 4,
        loadVec4 sFinal.mem (s.x x0).toNat i =
        sumFold4Neon s.mem (s.x x1).toNat n (loadVec4 s.mem (s.x x0).toNat) i) ∧
      (∀ p : Nat, (p < (s.x x0).toNat ∨ (s.x x0).toNat + 16 ≤ p) →
        sFinal.mem p = s.mem p) := by
  cases n with
  | zero =>
    refine ⟨s, ?_, fun _ _ _ => rfl, ?_, fun _ _ => rfl⟩
    · apply Run.cbz decode_sum_0
      have hcbz : (s.x x2 == 0#64) = true := by rw [hx2]; decide
      simp only [eval, List.foldl_nil, hcbz, ↓reduceIte]
      exact Run.ret decode_sum_28
    · intro i; rfl
  | succ k =>
    have hcbz : (s.x x2 == 0#64) = false := by
      rw [hx2]
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro h0; have htn := congrArg BitVec.toNat h0; simp only [BitVec.toNat_ofNat] at htn; omega
    let s1 := step s (.ldrQ v0 x0)
    have hs1_x : ∀ r, s1.x r = s.x r := fun _ => rfl
    have hs1_mem : s1.mem = s.mem := rfl
    have hs1_v0 : s1.v v0 = loadVec4 s.mem (s.x x0).toNat := by
      funext i; simp [s1, step, State.setV]
    have ⟨he_x1, he_x2, he_reg, he_v0, he_mem, he_zf⟩ := sum_step_summary s1
    let e := eval s sumOpsEntryBody
    have he_eq : e = eval s1 sumOpsLoop := rfl
    have hsub : s.x x2 - BitVec.ofNat 64 1 = BitVec.ofNat 64 k := by
      rw [hx2]; exact sub1_toNat k hn
    have he_x1_16 : (e.x x1).toNat = (s.x x1).toNat + 16 := by
      rw [he_eq, he_x1, hs1_x]; exact add16_toNat (s.x x1) (by omega)
    have he_x0 : e.x x0 = s.x x0 := by rw [he_eq, he_reg x0 (by decide) (by decide), hs1_x]
    have he_mem' : e.mem = s.mem := by rw [he_eq, he_mem, hs1_mem]
    have he_v0' : e.v v0 = sumStep4Neon (loadVec4 s.mem (s.x x0).toNat) (loadVec4 s.mem (s.x x1).toNat) := by
      rw [he_eq, he_v0, hs1_v0, hs1_mem, hs1_x]
    have hih := sum_loop_run k e (by omega) (by rw [he_eq, he_x2, hs1_x, hsub]) (by rw [he_x1_16]; omega)
    rcases hih with ⟨sFinal, hrun_ih, hreg_ih, hmem_ih⟩
    have hcond : e.zf = decide (k = 0) := by
      rw [he_eq, he_zf, hs1_x, hsub]
      cases k with
      | zero => decide
      | succ m =>
        have hne : BitVec.ofNat 64 (m + 1) ≠ 0#64 := by
          intro h0; have htn := congrArg BitVec.toNat h0; simp only [BitVec.toNat_ofNat] at htn; omega
        simp [hne]
    have hnext : (if !e.zf then 8 else 24) = (if k = 0 then 24 else 8) := by
      rw [hcond]; cases k <;> rfl
    refine ⟨sFinal, ?_, ?_, ?_, ?_⟩
    · apply Run.cbz decode_sum_0
      simp only [eval, List.foldl_nil, hcbz, Bool.false_eq_true, ↓reduceIte]
      exact Run.bne decode_sum_4 (by rw [hnext]; exact hrun_ih)
    · intro r hr1 hr2; rw [hreg_ih r hr1 hr2, he_eq, he_reg r hr1 hr2, hs1_x]
    · intro i
      rw [hmem_ih, he_x0, he_mem', he_x1_16, he_v0', loadVec4_storeVec4_same]
      rfl
    · intro p hp
      rw [hmem_ih, he_x0, he_mem']
      exact storeVec4_outside s.mem (s.x x0).toNat p _ hp

/-! ### 2. Pass-2 Centered Variance (`as_if_layernorm_var_neon_loop`, 40 B) -/

private def varOpsLoop : List Instr :=
  [ .ldrQPost16 v1 x1,
    .fsub4s v1 v1 v3,
    .fmla4s v0 v1 v1,
    .subsX1 x2 x2 ]

private def varOpsEntryBody : List Instr :=
  .dup4s v3 v0 :: .ldrQ v0 x0 :: varOpsLoop

private def varOpsStore : List Instr :=
  [ .strQ v0 x0 ]

theorem decode_var_0  : decodeAt bytesVar 0  = some ([],              .cbz x2 36 4) := by decide +kernel
theorem decode_var_4  : decodeAt bytesVar 4  = some (varOpsEntryBody, .bne 12 32)   := by decide +kernel
theorem decode_var_12 : decodeAt bytesVar 12 = some (varOpsLoop,      .bne 12 32)   := by decide +kernel
theorem decode_var_32 : decodeAt bytesVar 32 = some (varOpsStore,     .ret)         := by decide +kernel
theorem decode_var_36 : decodeAt bytesVar 36 = some ([],              .ret)         := by decide +kernel

/-- Exact NEON LayerNorm Pass-2 lane variance FMA step `fma32 (x - mu) (x - mu) acc`. -/
def varLaneNeon (mu acc x : DWord) : DWord :=
  let d := fsub32 x mu
  fma32 d d acc

def varStep4Neon (mu : DWord) (acc x : Vec4) : Vec4 := fun i => varLaneNeon mu (acc i) (x i)

/-- Multi-block 4-lane canonical centered-variance FMA fold over `k` blocks at `base` with stride 16 B. -/
def varFold4Neon (mu : DWord) (mem : Memory) (base : Nat) : Nat → Vec4 → Vec4
  | 0, acc => acc
  | k + 1, acc => varFold4Neon mu mem (base + 16) k (varStep4Neon mu acc (loadVec4 mem base))

private theorem var_step_summary (s : State) (mu : DWord) (hv3 : s.v v3 = fun _ => mu) :
    let e := eval s varOpsLoop
    e.x x1 = s.x x1 + BitVec.ofNat 64 16 ∧
    e.x x2 = s.x x2 - BitVec.ofNat 64 1 ∧
    (∀ r : XReg, r ≠ x1 → r ≠ x2 → e.x r = s.x r) ∧
    e.v v3 = s.v v3 ∧
    e.v v0 = varStep4Neon mu (s.v v0) (loadVec4 s.mem (s.x x1).toNat) ∧
    e.mem = s.mem ∧
    e.zf = (s.x x2 - BitVec.ofNat 64 1 == 0#64) := by
  dsimp only
  simp only [varOpsLoop, eval, List.foldl_cons, List.foldl_nil, step, State.setV, State.setX]
  refine ⟨?_, ?_, ?_, ?_, ?_, trivial, ?_⟩
  · simp [x1, x2]
  · simp [x1, x2]
  · intro r hr1 hr2
    have h1 : r ≠ 1 := hr1
    simp [h1, hr2]
  · funext i; simp [v0, v1, v3]
  · funext i
    have hv3' : s.v 3 = fun _ => mu := hv3
    simp [v0, v1, v3, hv3', varStep4Neon, varLaneNeon]
  · simp [x1, x2]

private theorem var_loop_run (mu : DWord) :
    ∀ (k : Nat) (s : State),
      k < 2 ^ 64 →
      s.x x2 = BitVec.ofNat 64 k →
      s.v v3 = (fun _ => mu) →
      (s.x x1).toNat + 16 * k < 2 ^ 64 →
      ∃ sFinal,
        Run bytesVar (if k = 0 then 32 else 12) s sFinal ∧
        (∀ r : XReg, r ≠ x1 → r ≠ x2 → sFinal.x r = s.x r) ∧
        sFinal.mem = storeVec4 s.mem (s.x x0).toNat (varFold4Neon mu s.mem (s.x x1).toNat k (s.v v0))
  | 0, s, _, _, _, _ => by
    simp only [↓reduceIte, varFold4Neon]
    refine ⟨eval s varOpsStore, Run.ret decode_var_32, ?_, ?_⟩
    · intro r _ _; rfl
    · simp [varOpsStore, eval, step]
  | k + 1, s, hlt, hx2, hv3, hx1 => by
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have ⟨he_x1, he_x2, he_reg, he_v3, he_v0, he_mem, he_zf⟩ := var_step_summary s mu hv3
    let e := eval s varOpsLoop
    have hsub : s.x x2 - BitVec.ofNat 64 1 = BitVec.ofNat 64 k := by
      rw [hx2]; exact sub1_toNat k hlt
    have hx1_16 : (e.x x1).toNat = (s.x x1).toNat + 16 := by
      rw [he_x1]; exact add16_toNat (s.x x1) (by omega)
    have he_x0 : e.x x0 = s.x x0 := he_reg x0 (by decide) (by decide)
    have hih := var_loop_run mu k e (by omega) (by rw [he_x2, hsub]) (by rw [he_v3, hv3]) (by rw [hx1_16]; omega)
    rcases hih with ⟨sFinal, hrun_ih, hreg_ih, hmem_ih⟩
    have hcond : e.zf = decide (k = 0) := by
      rw [he_zf, hsub]
      cases k with
      | zero => decide
      | succ m =>
        have hne : BitVec.ofNat 64 (m + 1) ≠ 0#64 := by
          intro h0; have htn := congrArg BitVec.toNat h0; simp only [BitVec.toNat_ofNat] at htn; omega
        simp [hne]
    have hnext : (if !e.zf then 12 else 32) = (if k = 0 then 32 else 12) := by
      rw [hcond]; cases k <;> rfl
    refine ⟨sFinal, Run.bne decode_var_12 (by rw [hnext]; exact hrun_ih), ?_, ?_⟩
    · intro r hr1 hr2; rw [hreg_ih r hr1 hr2, he_reg r hr1 hr2]
    · rw [hmem_ih, he_x0, he_mem, hx1_16, he_v0]; rfl

/-- End-to-end **Raw-Binary ARM64 NEON LayerNorm Pass-2 Centered-Variance Theorem** (40 B ELF/Mach-O):
For arbitrary `n < 2^64` and `mu = v0[0]`, executing the exact 40 decoded ARM64 bytes updates
`acc[0..3]` to `varFold4Neon mu s.mem x n acc0`, preserves all callee-saved registers,
and leaves every byte outside `[acc, acc + 16)` untouched. -/
theorem layernorm_var_neon_loop_correct (s : State) (n : Nat)
    (hn : n < 2 ^ 64)
    (hx2 : s.x x2 = BitVec.ofNat 64 n)
    (hx1 : (s.x x1).toNat + 16 * n < 2 ^ 64) :
    let mu := s.v v0 ⟨0, by decide⟩
    ∃ sFinal,
      Run bytesVar 0 s sFinal ∧
      (∀ r : XReg, r ≠ x1 → r ≠ x2 → sFinal.x r = s.x r) ∧
      (∀ i : Fin 4,
        loadVec4 sFinal.mem (s.x x0).toNat i =
        varFold4Neon mu s.mem (s.x x1).toNat n (loadVec4 s.mem (s.x x0).toNat) i) ∧
      (∀ p : Nat, (p < (s.x x0).toNat ∨ (s.x x0).toNat + 16 ≤ p) →
        sFinal.mem p = s.mem p) := by
  dsimp only
  let mu := s.v v0 ⟨0, by decide⟩
  cases n with
  | zero =>
    refine ⟨s, ?_, fun _ _ _ => rfl, ?_, fun _ _ => rfl⟩
    · apply Run.cbz decode_var_0
      have hcbz : (s.x x2 == 0#64) = true := by rw [hx2]; decide
      simp only [eval, List.foldl_nil, hcbz, ↓reduceIte]
      exact Run.ret decode_var_36
    · intro i; rfl
  | succ k =>
    have hcbz : (s.x x2 == 0#64) = false := by
      rw [hx2]
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro h0; have htn := congrArg BitVec.toNat h0; simp only [BitVec.toNat_ofNat] at htn; omega
    let s0a := step s (.dup4s v3 v0)
    let s1 := step s0a (.ldrQ v0 x0)
    have hs1_x : ∀ r, s1.x r = s.x r := fun _ => rfl
    have hs1_mem : s1.mem = s.mem := rfl
    have hs1_v3 : s1.v v3 = (fun _ => mu) := by
      funext i; simp [s1, s0a, step, State.setV, v0, v3, mu]
    have hs1_v0 : s1.v v0 = loadVec4 s.mem (s.x x0).toNat := by
      funext i; simp [s1, s0a, step, State.setV, v0]
    have ⟨he_x1, he_x2, he_reg, he_v3, he_v0, he_mem, he_zf⟩ := var_step_summary s1 mu hs1_v3
    let e := eval s varOpsEntryBody
    have he_eq : e = eval s1 varOpsLoop := rfl
    have hsub : s.x x2 - BitVec.ofNat 64 1 = BitVec.ofNat 64 k := by
      rw [hx2]; exact sub1_toNat k hn
    have he_x1_16 : (e.x x1).toNat = (s.x x1).toNat + 16 := by
      rw [he_eq, he_x1, hs1_x]; exact add16_toNat (s.x x1) (by omega)
    have he_x0 : e.x x0 = s.x x0 := by rw [he_eq, he_reg x0 (by decide) (by decide), hs1_x]
    have he_mem' : e.mem = s.mem := by rw [he_eq, he_mem, hs1_mem]
    have he_v3' : e.v v3 = (fun _ => mu) := by rw [he_eq, he_v3, hs1_v3]
    have he_v0' : e.v v0 = varStep4Neon mu (loadVec4 s.mem (s.x x0).toNat) (loadVec4 s.mem (s.x x1).toNat) := by
      rw [he_eq, he_v0, hs1_v0, hs1_mem, hs1_x]
    have hih := var_loop_run mu k e (by omega) (by rw [he_eq, he_x2, hs1_x, hsub]) he_v3' (by rw [he_x1_16]; omega)
    rcases hih with ⟨sFinal, hrun_ih, hreg_ih, hmem_ih⟩
    have hcond : e.zf = decide (k = 0) := by
      rw [he_eq, he_zf, hs1_x, hsub]
      cases k with
      | zero => decide
      | succ m =>
        have hne : BitVec.ofNat 64 (m + 1) ≠ 0#64 := by
          intro h0; have htn := congrArg BitVec.toNat h0; simp only [BitVec.toNat_ofNat] at htn; omega
        simp [hne]
    have hnext : (if !e.zf then 12 else 32) = (if k = 0 then 32 else 12) := by
      rw [hcond]; cases k <;> rfl
    refine ⟨sFinal, ?_, ?_, ?_, ?_⟩
    · apply Run.cbz decode_var_0
      simp only [eval, List.foldl_nil, hcbz, Bool.false_eq_true, ↓reduceIte]
      exact Run.bne decode_var_4 (by rw [hnext]; exact hrun_ih)
    · intro r hr1 hr2; rw [hreg_ih r hr1 hr2, he_eq, he_reg r hr1 hr2, hs1_x]
    · intro i
      rw [hmem_ih, he_x0, he_mem', he_x1_16, he_v0', loadVec4_storeVec4_same]
      rfl
    · intro p hp
      rw [hmem_ih, he_x0, he_mem']
      exact storeVec4_outside s.mem (s.x x0).toNat p _ hp

/-! ### 3. Cross-ISA Raw-Binary Equivalence (`ARM64 NEON == x86-64 AVX-512F`) -/

private theorem read_finite_is_finite (w : DWord) (h : EFTDot2NEON.isFinite32 w) :
    ∃ v z, AsIf.Fused.read .binary32 w.toNat = .finite v z := by
  unfold AsIf.Fused.read Format.binary32 EFTDot2NEON.isFinite32 at *
  dsimp only
  have h1 : ¬ (0x7f800000 < w.toNat % 0x80000000) := by omega
  have h2 : ¬ (w.toNat % 0x80000000 = 0x7f800000) := by omega
  simp only [h1, h2, ↓reduceIte]
  exact ⟨_, _, rfl⟩

theorem fma32_eq_x86 (a b c : DWord)
    (ha : EFTDot2NEON.isFinite32 a)
    (hb : EFTDot2NEON.isFinite32 b)
    (hc : EFTDot2NEON.isFinite32 c) :
    fma32 a b c = AsIf.X86.ISA.FloatOps.fmadd32 a b c := by
  rcases read_finite_is_finite a ha with ⟨va, za, hra⟩
  rcases read_finite_is_finite b hb with ⟨vb, zb, hrb⟩
  rcases read_finite_is_finite c hc with ⟨vc, zc, hrc⟩
  simp only [fma32, AsIf.X86.ISA.FloatOps.fmadd32, AsIf.X86.ISA.FloatOps.fma,
    AsIf.Fused.fma, hra, hrb, hrc, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- **Cross-ISA Raw-Binary `LayerNorm` Pass-1 Sum Equivalence (`ARM64 NEON 32 B == x86-64 AVX-512F 61 B`)**. -/
theorem neon_layernorm_sum_eq_avx512 (acc x : DWord)
    (hacc : EFTDot2NEON.isFinite32 acc) (hx : EFTDot2NEON.isFinite32 x) :
    sumLaneNeon acc x = AsIf.X86.ISA.FloatOps.add32 acc x :=
  EFTDot2NEON.fadd32_eq_x86 acc x hacc hx

/-- **Cross-ISA Raw-Binary `LayerNorm` Pass-2 Variance Equivalence (`ARM64 NEON 40 B == x86-64 AVX-512F 91 B`)**. -/
theorem neon_layernorm_var_eq_avx512 (mu acc x : DWord)
    (hmu : EFTDot2NEON.isFinite32 mu)
    (hacc : EFTDot2NEON.isFinite32 acc)
    (hx : EFTDot2NEON.isFinite32 x)
    (hd : EFTDot2NEON.isFinite32 (fsub32 x mu)) :
    varLaneNeon mu acc x =
      AsIf.X86.ISA.FloatOps.fmadd32
        (AsIf.X86.ISA.FloatOps.sub32 x mu)
        (AsIf.X86.ISA.FloatOps.sub32 x mu)
        acc := by
  unfold varLaneNeon
  have hsub : fsub32 x mu = AsIf.X86.ISA.FloatOps.sub32 x mu :=
    EFTDot2NEON.fsub32_eq_x86 x mu hx hmu
  have hfma := fma32_eq_x86 (fsub32 x mu) (fsub32 x mu) acc hd hd hacc
  rw [hfma, hsub]

end AsIf.AArch64.LayerNormNEON
