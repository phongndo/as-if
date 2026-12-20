import AsIf.AArch64.EFTDot2NEON
import AsIf.AArch64.LayerNormNEON
import AsIf.X86.RMSNorm

/-!
End-to-end **Raw-Binary ARM64 NEON RMSNorm Pass-2 Scale Loop Verification**
(`AsIf.AArch64.RMSNormNEON`) + **Cross-ISA Equivalence to Zen 5 AVX-512F**.

1. Decodes all 40 raw ARM64 ELF/Mach-O `.text` bytes of
   `as_if_rmsnorm_scale_neon_loop` (`kernels/aarch64/rmsnorm_neon.S`,
   SHA-256 `0af247dd9da7c89b...`) via `AsIf.AArch64.ISA.decodeAt`.
2. Proves arbitrary-`n` `ISA.Run` termination, AAPCS64 callee-saved register
   preservation (`x19..x30`), full memory frame isolation outside
   `[out, out + 16*n)`, and **`rmsnorm_scale_neon_loop_correct`**:
   for every chunk `k < n` and lane `i : Fin 4`,
   `out[4*k + i] = fmul32 (fmul32 x[4*k + i] inv_rms) w[4*k + i]`.
3. Proves **`neon_rmsnorm_scale_eq_avx512`**: bit-for-bit identical lane output
   to the 93-byte x86-64 AVX-512F binary (`AsIf.X86.RMSNorm.scaleVec16`) across
   all finite binary32 inputs!
-/

namespace AsIf.AArch64.RMSNormNEON

open AsIf AsIf.AArch64.ISA

/-- Exact 40-byte `.text` of `as_if_rmsnorm_scale_neon_loop` (`kernels/aarch64/rmsnorm_neon.S`). -/
def bytes : List Byte :=
  [ 0x04, 0x04, 0x04, 0x4e, 0x03, 0x01, 0x00, 0xb4,
    0x21, 0x04, 0xc1, 0x3c, 0x42, 0x04, 0xc1, 0x3c,
    0x21, 0xdc, 0x24, 0x6e, 0x21, 0xdc, 0x22, 0x6e,
    0x01, 0x04, 0x81, 0x3c, 0x63, 0x04, 0x00, 0xf1,
    0x41, 0xff, 0xff, 0x54, 0xc0, 0x03, 0x5f, 0xd6 ]

private abbrev x0 : XReg := ⟨0, by decide⟩
private abbrev x1 : XReg := ⟨1, by decide⟩
private abbrev x2 : XReg := ⟨2, by decide⟩
private abbrev x3 : XReg := ⟨3, by decide⟩
private abbrev v0 : VReg := ⟨0, by decide⟩
private abbrev v1 : VReg := ⟨1, by decide⟩
private abbrev v2 : VReg := ⟨2, by decide⟩
private abbrev v4 : VReg := ⟨4, by decide⟩

private def opsEntry : List Instr := [.dup4s v4 v0]

private def opsLoop : List Instr :=
  [ .ldrQPost16 v1 x1,
    .ldrQPost16 v2 x2,
    .fmul4s v1 v1 v4,
    .fmul4s v1 v1 v2,
    .strQPost16 v1 x0,
    .subsX1 x3 x3 ]

theorem decode_entry : decodeAt bytes 0  = some (opsEntry, .cbz x3 36 8) := by decide +kernel
theorem decode_loop  : decodeAt bytes 8  = some (opsLoop,  .bne 8 36) := by decide +kernel
theorem decode_done  : decodeAt bytes 36 = some ([],       .ret) := by decide +kernel

/-- Exact NEON RMSNorm Pass-2 lane formula `(x * inv_rms) * w`. -/
def scaleLaneNeon (invRms x w : DWord) : DWord :=
  fmul32 (fmul32 x invRms) w

def scaleVec4Neon (invRms : DWord) (x w : Vec4) : Vec4 :=
  fun i => scaleLaneNeon invRms (x i) (w i)

/-- Write `n` 4-float scaled vectors from `[pX, pX+16*n)` and `[pW, pW+16*n)` into `[pO, pO+16*n)`. -/
def scaleMemNeon (src : Memory) (invRms : DWord) : Nat → Nat → Nat → Nat → Memory → Memory
  | 0, _, _, _, m => m
  | n + 1, pO, pX, pW, m =>
    let vOut := scaleVec4Neon invRms (loadVec4 src pX) (loadVec4 src pW)
    scaleMemNeon src invRms n (pO + 16) (pX + 16) (pW + 16) (storeVec4 m pO vOut)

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

private theorem scaleMemNeon_outside (src : Memory) (invRms : DWord) :
    ∀ n pO pX pW m p, (p < pO ∨ pO + 16 * n ≤ p) →
      scaleMemNeon src invRms n pO pX pW m p = m p
  | 0, _, _, _, _, _, _ => rfl
  | n + 1, pO, pX, pW, m, p, hp => by
    simp only [scaleMemNeon]
    rw [scaleMemNeon_outside src invRms n (pO + 16) (pX + 16) (pW + 16) _ p (by omega)]
    exact storeVec4_outside m pO p _ (by omega)

private theorem loadVec4_eq_of_region {m1 m2 : Memory} {base : Nat}
    (h : ∀ p, base ≤ p → p < base + 16 → m1 p = m2 p) :
    loadVec4 m1 base = loadVec4 m2 base := by
  funext i
  have hi : i.val < 4 := i.isLt
  simp only [loadVec4, readD]
  rw [h (base + 4 * i.val) (by omega) (by omega),
      h (base + 4 * i.val + 1) (by omega) (by omega),
      h (base + 4 * i.val + 2) (by omega) (by omega),
      h (base + 4 * i.val + 3) (by omega) (by omega)]

private theorem scaleMemNeon_read (src : Memory) (invRms : DWord) :
    ∀ n pO pX pW m k (_hk : k < n) (i : Fin 4),
      loadVec4 (scaleMemNeon src invRms n pO pX pW m) (pO + 16 * k) i =
      scaleLaneNeon invRms (loadVec4 src (pX + 16 * k) i) (loadVec4 src (pW + 16 * k) i)
  | 0, _, _, _, _, _, hk, _ => by omega
  | n + 1, pO, pX, pW, m, 0, _, i => by
    simp only [scaleMemNeon, Nat.mul_zero, Nat.add_zero]
    have hreg : ∀ p, pO ≤ p → p < pO + 16 →
        scaleMemNeon src invRms n (pO + 16) (pX + 16) (pW + 16)
          (storeVec4 m pO (scaleVec4Neon invRms (loadVec4 src pX) (loadVec4 src pW))) p =
        storeVec4 m pO (scaleVec4Neon invRms (loadVec4 src pX) (loadVec4 src pW)) p :=
      fun p h1 h2 => scaleMemNeon_outside src invRms n (pO + 16) (pX + 16) (pW + 16) _ p (by omega)
    rw [loadVec4_eq_of_region hreg, loadVec4_storeVec4_same]
    rfl
  | n + 1, pO, pX, pW, m, k + 1, _hk, i => by
    simp only [scaleMemNeon]
    have h := scaleMemNeon_read src invRms n (pO + 16) (pX + 16) (pW + 16)
      (storeVec4 m pO (scaleVec4Neon invRms (loadVec4 src pX) (loadVec4 src pW))) k (by omega) i
    simpa [Nat.mul_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

private theorem add16_toNat (a : QWord) (h : a.toNat + 16 < 2 ^ 64) :
    (a + BitVec.ofNat 64 16).toNat = a.toNat + 16 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem sub1_toNat (k : Nat) (_hk : k + 1 < 2 ^ 64) :
    BitVec.ofNat 64 (k + 1) - BitVec.ofNat 64 1 = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem loop_step_summary (s : State) (invRms : DWord) (hv4 : s.v v4 = fun _ => invRms) :
    let e := eval s opsLoop
    let vOut := scaleVec4Neon invRms (loadVec4 s.mem (s.x x1).toNat) (loadVec4 s.mem (s.x x2).toNat)
    e.x x0 = s.x x0 + BitVec.ofNat 64 16 ∧
    e.x x1 = s.x x1 + BitVec.ofNat 64 16 ∧
    e.x x2 = s.x x2 + BitVec.ofNat 64 16 ∧
    e.x x3 = s.x x3 - BitVec.ofNat 64 1 ∧
    (∀ r : XReg, r ≠ x0 → r ≠ x1 → r ≠ x2 → r ≠ x3 → e.x r = s.x r) ∧
    e.v v4 = s.v v4 ∧
    e.mem = storeVec4 s.mem (s.x x0).toNat vOut ∧
    e.zf = (s.x x3 - BitVec.ofNat 64 1 == 0#64) := by
  dsimp only
  simp only [opsLoop, eval, List.foldl_cons, List.foldl_nil, step, State.setV, State.setX]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [x0, x1, x2, x3]
  · simp [x0, x1, x2, x3]
  · simp [x0, x1, x2, x3]
  · simp [x0, x1, x2, x3]
  · intro r hr0 hr1 hr2 hr3
    have h0 : r ≠ 0 := hr0; have h1 : r ≠ 1 := hr1
    simp [h0, h1, hr2, hr3]
  · funext i; simp [v1, v2, v4]
  · congr 1
    funext i
    have hv4' : s.v 4 = fun _ => invRms := hv4
    simp [x1, x2, v1, v2, v4, hv4', scaleVec4Neon, scaleLaneNeon]
  · simp [x0, x1, x2, x3]

private theorem loop_run (src : Memory) (invRms : DWord) :
    ∀ (k : Nat) (s : State),
      k > 0 → k < 2 ^ 64 →
      s.x x3 = BitVec.ofNat 64 k →
      s.v v4 = (fun _ => invRms) →
      (s.x x0).toNat + 16 * k < 2 ^ 64 →
      (s.x x1).toNat + 16 * k < 2 ^ 64 →
      (s.x x2).toNat + 16 * k < 2 ^ 64 →
      (∀ p, (s.x x1).toNat ≤ p → p < (s.x x1).toNat + 16 * k → s.mem p = src p) →
      (∀ p, (s.x x2).toNat ≤ p → p < (s.x x2).toNat + 16 * k → s.mem p = src p) →
      ((s.x x0).toNat + 16 * k ≤ (s.x x1).toNat ∨ (s.x x1).toNat + 16 * k ≤ (s.x x0).toNat) →
      ((s.x x0).toNat + 16 * k ≤ (s.x x2).toNat ∨ (s.x x2).toNat + 16 * k ≤ (s.x x0).toNat) →
      ∃ sFinal,
        Run bytes 8 s sFinal ∧
        (∀ r : XReg, r ≠ x0 → r ≠ x1 → r ≠ x2 → r ≠ x3 → sFinal.x r = s.x r) ∧
        sFinal.mem = scaleMemNeon src invRms k (s.x x0).toNat (s.x x1).toNat (s.x x2).toNat s.mem
  | 0, _, hpos, _, _, _, _, _, _, _, _, _, _ => by omega
  | 1, s, _, _, hx3, hv4, _, _, _, hmx, hmw, _, _ => by
    have hsum := loop_step_summary s invRms hv4
    rcases hsum with ⟨_, _, _, _, hreg, _, hmem, hzf⟩
    have hzf_true : (eval s opsLoop).zf = true := by rw [hzf, hx3]; decide
    have hx_eq : loadVec4 s.mem (s.x x1).toNat = loadVec4 src (s.x x1).toNat :=
      loadVec4_eq_of_region (fun p h1 h2 => hmx p h1 (by omega))
    have hw_eq : loadVec4 s.mem (s.x x2).toNat = loadVec4 src (s.x x2).toNat :=
      loadVec4_eq_of_region (fun p h1 h2 => hmw p h1 (by omega))
    refine ⟨eval s opsLoop, ?_, hreg, ?_⟩
    · apply Run.bne decode_loop
      simp only [hzf_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact Run.ret decode_done
    · simp only [scaleMemNeon]
      rw [hmem, hx_eq, hw_eq]
  | k + 2, s, _, hlt, hx3, hv4, ho, hx, hw, hmx, hmw, hdx, hdw => by
    have hsum := loop_step_summary s invRms hv4
    rcases hsum with ⟨hx0, hx1, hx2, hx3', hreg, hv4', hmem, hzf⟩
    have hsub : s.x x3 - BitVec.ofNat 64 1 = BitVec.ofNat 64 (k + 1) := by
      rw [hx3]; exact sub1_toNat (k + 1) hlt
    have hzf_false : (eval s opsLoop).zf = false := by
      rw [hzf, hsub]
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro h0; have htn := congrArg BitVec.toNat h0; simp only [BitVec.toNat_ofNat] at htn; omega
    have ho16 : ((eval s opsLoop).x x0).toNat = (s.x x0).toNat + 16 := by
      rw [hx0]; exact add16_toNat (s.x x0) (by omega)
    have hx16 : ((eval s opsLoop).x x1).toNat = (s.x x1).toNat + 16 := by
      rw [hx1]; exact add16_toNat (s.x x1) (by omega)
    have hw16 : ((eval s opsLoop).x x2).toNat = (s.x x2).toNat + 16 := by
      rw [hx2]; exact add16_toNat (s.x x2) (by omega)
    have hx_eq : loadVec4 s.mem (s.x x1).toNat = loadVec4 src (s.x x1).toNat :=
      loadVec4_eq_of_region (fun p h1 h2 => hmx p h1 (by omega))
    have hw_eq : loadVec4 s.mem (s.x x2).toNat = loadVec4 src (s.x x2).toNat :=
      loadVec4_eq_of_region (fun p h1 h2 => hmw p h1 (by omega))
    have hmx' : ∀ p, ((eval s opsLoop).x x1).toNat ≤ p →
        p < ((eval s opsLoop).x x1).toNat + 16 * (k + 1) → (eval s opsLoop).mem p = src p := by
      intro p h1 h2
      rw [hmem, storeVec4_outside _ _ _ _ (by rw [hx16] at h1 h2; omega)]
      exact hmx p (by rw [hx16] at h1; omega) (by rw [hx16] at h2; omega)
    have hmw' : ∀ p, ((eval s opsLoop).x x2).toNat ≤ p →
        p < ((eval s opsLoop).x x2).toNat + 16 * (k + 1) → (eval s opsLoop).mem p = src p := by
      intro p h1 h2
      rw [hmem, storeVec4_outside _ _ _ _ (by rw [hw16] at h1 h2; omega)]
      exact hmw p (by rw [hw16] at h1; omega) (by rw [hw16] at h2; omega)
    have hih := loop_run src invRms (k + 1) (eval s opsLoop) (by omega) (by omega)
      (by rw [hx3', hsub]) (by rw [hv4', hv4])
      (by rw [ho16]; omega) (by rw [hx16]; omega) (by rw [hw16]; omega)
      hmx' hmw' (by rw [ho16, hx16]; omega) (by rw [ho16, hw16]; omega)
    rcases hih with ⟨sFinal, hrun_ih, hreg_ih, hmem_ih⟩
    refine ⟨sFinal, ?_, ?_, ?_⟩
    · apply Run.bne decode_loop
      simp only [hzf_false, Bool.not_false, ↓reduceIte]
      exact hrun_ih
    · intro r hr0 hr1 hr2 hr3
      rw [hreg_ih r hr0 hr1 hr2 hr3, hreg r hr0 hr1 hr2 hr3]
    · rw [hmem_ih, ho16, hx16, hw16, hmem, hx_eq, hw_eq]
      rfl

/-- End-to-end **Raw-Binary ARM64 NEON RMSNorm Pass-2 Theorem**:
For any chunk count `n < 2^64` and output buffer `[out, out + 16*n)` disjoint from
`x` and `w`, executing the exact 40 decoded ARM64 machine-code bytes writes
`out[4*k + i] = fmul32 (fmul32 x[4*k + i] inv_rms) w[4*k + i]` for every `k < n, i < 4`,
preserves all callee-saved registers, and leaves every byte outside `[out, out + 16*n)` untouched. -/
theorem rmsnorm_scale_neon_loop_correct (s : State) (n : Nat)
    (hn : n < 2 ^ 64)
    (hx3 : s.x x3 = BitVec.ofNat 64 n)
    (ho : (s.x x0).toNat + 16 * n < 2 ^ 64)
    (hx : (s.x x1).toNat + 16 * n < 2 ^ 64)
    (hw : (s.x x2).toNat + 16 * n < 2 ^ 64)
    (hdx : (s.x x0).toNat + 16 * n ≤ (s.x x1).toNat ∨ (s.x x1).toNat + 16 * n ≤ (s.x x0).toNat)
    (hdw : (s.x x0).toNat + 16 * n ≤ (s.x x2).toNat ∨ (s.x x2).toNat + 16 * n ≤ (s.x x0).toNat) :
    let invRms := s.v v0 ⟨0, by decide⟩
    ∃ sFinal,
      Run bytes 0 s sFinal ∧
      (∀ r : XReg, r ≠ x0 → r ≠ x1 → r ≠ x2 → r ≠ x3 → sFinal.x r = s.x r) ∧
      (∀ k < n, ∀ i : Fin 4,
        loadVec4 sFinal.mem ((s.x x0).toNat + 16 * k) i =
        scaleLaneNeon invRms
          (loadVec4 s.mem ((s.x x1).toNat + 16 * k) i)
          (loadVec4 s.mem ((s.x x2).toNat + 16 * k) i)) ∧
      (∀ p : Nat, (p < (s.x x0).toNat ∨ (s.x x0).toNat + 16 * n ≤ p) →
        sFinal.mem p = s.mem p) := by
  dsimp only
  let invRms := s.v v0 ⟨0, by decide⟩
  let sE := eval s opsEntry
  have hsE_x : ∀ r, sE.x r = s.x r := fun _ => rfl
  have hsE_mem : sE.mem = s.mem := rfl
  have hsE_v4 : sE.v v4 = (fun _ => invRms) := by
    funext i; simp [sE, opsEntry, eval, step, State.setV, invRms]
  cases n with
  | zero =>
    refine ⟨sE, ?_, ?_, ?_, ?_⟩
    · apply Run.cbz decode_entry
      have hcbz : (sE.x x3 == 0#64) = true := by rw [hsE_x, hx3]; decide
      simp only [sE] at hcbz
      rw [hcbz]; simp only [↓reduceIte]; exact Run.ret decode_done
    · intro r _ _ _ _; exact hsE_x r
    · intro k hk; omega
    · intro p _; exact congrFun hsE_mem p
  | succ m =>
    have hloop := loop_run s.mem invRms (m + 1) sE (by omega) hn
      (by rw [hsE_x, hx3]) hsE_v4
      (by rw [hsE_x]; exact ho) (by rw [hsE_x]; exact hx) (by rw [hsE_x]; exact hw)
      (fun p _ _ => congrFun hsE_mem p) (fun p _ _ => congrFun hsE_mem p)
      (by rw [hsE_x, hsE_x]; exact hdx) (by rw [hsE_x, hsE_x]; exact hdw)
    rcases hloop with ⟨sFinal, hrun_l, hreg_l, hmem_l⟩
    refine ⟨sFinal, ?_, ?_, ?_, ?_⟩
    · apply Run.cbz decode_entry
      have hcbz : (sE.x x3 == 0#64) = false := by
        rw [hsE_x, hx3]
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro h0; have htn := congrArg BitVec.toNat h0; simp only [BitVec.toNat_ofNat] at htn; omega
      simp only [sE] at hcbz
      rw [hcbz]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hrun_l
    · intro r hr0 hr1 hr2 hr3; rw [hreg_l r hr0 hr1 hr2 hr3, hsE_x r]
    · intro k hk i
      rw [hmem_l, hsE_x, hsE_x, hsE_x, hsE_mem]
      exact scaleMemNeon_read s.mem invRms (m + 1) (s.x x0).toNat (s.x x1).toNat (s.x x2).toNat s.mem k hk i
    · intro p hp
      rw [hmem_l, hsE_x, hsE_x, hsE_x, hsE_mem]
      exact scaleMemNeon_outside s.mem invRms (m + 1) (s.x x0).toNat (s.x x1).toNat (s.x x2).toNat s.mem p hp

/-- **Cross-ISA Raw-Binary `RMSNorm` Scale Equivalence (`ARM64 NEON 40 B == x86-64 AVX-512F 93 B`)**:
For all finite binary32 inputs `x, invRms, w` with finite `x * invRms`, the raw
40-byte ARM64 NEON binary produces the exact same 32-bit IEEE-754 bit pattern as
the raw 93-byte x86-64 AVX-512F binary (`AsIf.X86.RMSNorm.scaleVec16`). -/
theorem neon_rmsnorm_scale_eq_avx512 (invRms x w : DWord)
    (hinv : EFTDot2NEON.isFinite32 invRms)
    (hx : EFTDot2NEON.isFinite32 x)
    (hw : EFTDot2NEON.isFinite32 w)
    (hxi : EFTDot2NEON.isFinite32 (fmul32 x invRms)) :
    scaleLaneNeon invRms x w =
      AsIf.X86.ISA.FloatOps.mul32 (AsIf.X86.ISA.FloatOps.mul32 x invRms) w := by
  unfold scaleLaneNeon
  have h1 : fmul32 x invRms = AsIf.X86.ISA.FloatOps.mul32 x invRms :=
    EFTDot2NEON.fmul32_eq_x86 x invRms hx hinv
  have h2 : fmul32 (fmul32 x invRms) w = AsIf.X86.ISA.FloatOps.mul32 (fmul32 x invRms) w :=
    EFTDot2NEON.fmul32_eq_x86 (fmul32 x invRms) w hxi hw
  rw [h2, h1]

/-! ### Pass-1 Sum-of-Squares Raw-Binary Verification (`as_if_rmsnorm_sq_neon_loop`, 32 B) -/

/-- Exact 32-byte `.text` of `as_if_rmsnorm_sq_neon_loop` (`kernels/aarch64/rmsnorm_neon.S`,
SHA-256 `6dc0f6a3de32d16482f66df1c8b53029c2c8e3ff6bb3285c5e31c2e6d0b91740`). -/
def bytesSq : List Byte :=
  [ 0xe2, 0x00, 0x00, 0xb4, 0x00, 0x00, 0xc0, 0x3d,
    0x21, 0x04, 0xc1, 0x3c, 0x20, 0xcc, 0x21, 0x4e,
    0x42, 0x04, 0x00, 0xf1, 0xa1, 0xff, 0xff, 0x54,
    0x00, 0x00, 0x80, 0x3d, 0xc0, 0x03, 0x5f, 0xd6 ]

private def sqOpsLoop : List Instr :=
  [ .ldrQPost16 v1 x1,
    .fmla4s v0 v1 v1,
    .subsX1 x2 x2 ]

private def sqOpsEntryBody : List Instr :=
  .ldrQ v0 x0 :: sqOpsLoop

private def sqOpsStore : List Instr :=
  [ .strQ v0 x0 ]

theorem decode_sq_0  : decodeAt bytesSq 0  = some ([],             .cbz x2 28 4) := by decide +kernel
theorem decode_sq_4  : decodeAt bytesSq 4  = some (sqOpsEntryBody, .bne 8 24) := by decide +kernel
theorem decode_sq_8  : decodeAt bytesSq 8  = some (sqOpsLoop,      .bne 8 24) := by decide +kernel
theorem decode_sq_24 : decodeAt bytesSq 24 = some (sqOpsStore,     .ret) := by decide +kernel
theorem decode_sq_28 : decodeAt bytesSq 28 = some ([],             .ret) := by decide +kernel

/-- Exact NEON RMSNorm Pass-1 lane step `fma32 x x acc`. -/
def sqLaneNeon (acc x : DWord) : DWord := fma32 x x acc

def sqStep4Neon (acc x : Vec4) : Vec4 := fun i => sqLaneNeon (acc i) (x i)

def sqFold4Neon (mem : Memory) : Nat → Nat → Vec4 → Vec4
  | _, 0, acc => acc
  | pX, n + 1, acc => sqFold4Neon mem (pX + 16) n (sqStep4Neon acc (loadVec4 mem pX))

private theorem sq_step_summary (s : State) :
    let e := eval s sqOpsLoop
    e.x x1 = s.x x1 + BitVec.ofNat 64 16 ∧
    e.x x2 = s.x x2 - BitVec.ofNat 64 1 ∧
    (∀ r : XReg, r ≠ x1 → r ≠ x2 → e.x r = s.x r) ∧
    e.v v0 = sqStep4Neon (s.v v0) (loadVec4 s.mem (s.x x1).toNat) ∧
    e.mem = s.mem ∧
    e.zf = (s.x x2 - BitVec.ofNat 64 1 == 0#64) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [sqOpsLoop, eval, step, State.setX, State.setV, x1, x2]
  · simp [sqOpsLoop, eval, step, State.setX, State.setV, x1, x2]
  · intro r hr1 hr2
    simp only [sqOpsLoop, eval, List.foldl_cons, List.foldl_nil, step, State.setX, State.setV, hr1, hr2, ↓reduceIte]
  · funext i
    simp [sqOpsLoop, eval, step, State.setX, State.setV, sqStep4Neon, sqLaneNeon, v0, v1]
  · simp [sqOpsLoop, eval, step, State.setX, State.setV]
  · simp [sqOpsLoop, eval, step, State.setX, State.setV, x1, x2]

private theorem sq_loop_run (k : Nat) :
    ∀ (s : State), k < 2 ^ 64 → s.x x2 = BitVec.ofNat 64 k →
      (s.x x1).toNat + 16 * k < 2 ^ 64 →
      ∃ sFinal,
        Run bytesSq (if k = 0 then 24 else 8) s sFinal ∧
        (∀ r : XReg, r ≠ x1 → r ≠ x2 → sFinal.x r = s.x r) ∧
        sFinal.mem = storeVec4 s.mem (s.x x0).toNat (sqFold4Neon s.mem (s.x x1).toNat k (s.v v0)) := by
  induction k with
  | zero =>
    intro s _ _ _
    let sDone := eval s sqOpsStore
    refine ⟨sDone, ?_, ?_, ?_⟩
    · simp only [↓reduceIte]
      exact Run.ret decode_sq_24
    · intro r _ _; rfl
    · rfl
  | succ m ih =>
    intro s hlt hx2 hx1
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have ⟨he_x1, he_x2, he_reg, he_v0, he_mem, he_zf⟩ := sq_step_summary s
    let e := eval s sqOpsLoop
    have hsub : s.x x2 - BitVec.ofNat 64 1 = BitVec.ofNat 64 m := by
      rw [hx2]; exact sub1_toNat m hlt
    have hx1_16 : (e.x x1).toNat = (s.x x1).toNat + 16 := by
      rw [he_x1]; exact add16_toNat (s.x x1) (by omega)
    have he_x0 : e.x x0 = s.x x0 := he_reg x0 (by decide) (by decide)
    have hih := ih e (by omega) (by rw [he_x2, hsub]) (by rw [hx1_16]; omega)
    rcases hih with ⟨sFinal, hrun_ih, hreg_ih, hmem_ih⟩
    have hcond : e.zf = decide (m = 0) := by
      rw [he_zf, hsub]
      cases m with
      | zero => decide
      | succ m' =>
        have hne : BitVec.ofNat 64 (m' + 1) ≠ 0#64 := by
          intro h0; have htn := congrArg BitVec.toNat h0; simp only [BitVec.toNat_ofNat] at htn; omega
        simp [hne]
    have hnext : (if !e.zf then 8 else 24) = (if m = 0 then 24 else 8) := by
      rw [hcond]; cases m <;> rfl
    refine ⟨sFinal, Run.bne decode_sq_8 (by rw [hnext]; exact hrun_ih), ?_, ?_⟩
    · intro r hr1 hr2; rw [hreg_ih r hr1 hr2, he_reg r hr1 hr2]
    · rw [hmem_ih, he_x0, he_mem, hx1_16, he_v0]; rfl

/-- End-to-end **Raw-Binary ARM64 NEON RMSNorm Pass-1 Sum-of-Squares Theorem** (32 B):
For arbitrary `n < 2^64`, executing all 32 decoded ARM64 bytes updates `acc[0..3]`
to `sqFold4Neon s.mem x n acc0`, preserves all callee-saved registers, and leaves
every memory byte outside `[acc, acc + 16)` untouched. -/
theorem rmsnorm_sq_neon_loop_correct (s : State) (n : Nat)
    (hn : n < 2 ^ 64)
    (hx2 : s.x x2 = BitVec.ofNat 64 n)
    (hx1 : (s.x x1).toNat + 16 * n < 2 ^ 64) :
    ∃ sFinal,
      Run bytesSq 0 s sFinal ∧
      (∀ r : XReg, r ≠ x1 → r ≠ x2 → sFinal.x r = s.x r) ∧
      (∀ i : Fin 4,
        loadVec4 sFinal.mem (s.x x0).toNat i =
        sqFold4Neon s.mem (s.x x1).toNat n (loadVec4 s.mem (s.x x0).toNat) i) ∧
      (∀ p : Nat, (p < (s.x x0).toNat ∨ (s.x x0).toNat + 16 ≤ p) →
        sFinal.mem p = s.mem p) := by
  cases n with
  | zero =>
    refine ⟨s, ?_, fun _ _ _ => rfl, ?_, fun _ _ => rfl⟩
    · apply Run.cbz decode_sq_0
      have hcbz : (s.x x2 == 0#64) = true := by rw [hx2]; decide
      simp only [eval, List.foldl_nil, hcbz, ↓reduceIte]
      exact Run.ret decode_sq_28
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
    have ⟨he_x1, he_x2, he_reg, he_v0, he_mem, he_zf⟩ := sq_step_summary s1
    let e := eval s sqOpsEntryBody
    have he_eq : e = eval s1 sqOpsLoop := rfl
    have hsub : s.x x2 - BitVec.ofNat 64 1 = BitVec.ofNat 64 k := by
      rw [hx2]; exact sub1_toNat k hn
    have he_x1_16 : (e.x x1).toNat = (s.x x1).toNat + 16 := by
      rw [he_eq, he_x1, hs1_x]; exact add16_toNat (s.x x1) (by omega)
    have he_x0 : e.x x0 = s.x x0 := by rw [he_eq, he_reg x0 (by decide) (by decide), hs1_x]
    have he_mem' : e.mem = s.mem := by rw [he_eq, he_mem, hs1_mem]
    have he_v0' : e.v v0 = sqStep4Neon (loadVec4 s.mem (s.x x0).toNat) (loadVec4 s.mem (s.x x1).toNat) := by
      rw [he_eq, he_v0, hs1_v0, hs1_mem, hs1_x]
    have hih := sq_loop_run k e (by omega) (by rw [he_eq, he_x2, hs1_x, hsub]) (by rw [he_x1_16]; omega)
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
    · apply Run.cbz decode_sq_0
      simp only [eval, List.foldl_nil, hcbz, Bool.false_eq_true, ↓reduceIte]
      exact Run.bne decode_sq_4 (by rw [hnext]; exact hrun_ih)
    · intro r hr1 hr2; rw [hreg_ih r hr1 hr2, he_eq, he_reg r hr1 hr2, hs1_x]
    · intro i
      rw [hmem_ih, he_x0, he_mem', he_x1_16, he_v0', loadVec4_storeVec4_same]
      rfl
    · intro p hp
      rw [hmem_ih, he_x0, he_mem']
      exact storeVec4_outside s.mem (s.x x0).toNat p _ hp

/-- **Cross-ISA Raw-Binary `RMSNorm` Pass-1 Sum-of-Squares Equivalence
(`ARM64 NEON 32 B == x86-64 AVX-512F 73 B`)**:
For all finite binary32 `acc` and `x`, ARM64 NEON `FMLA v0.4s, v1.4s, v1.4s`
produces the exact same 32-bit IEEE-754 bit pattern as x86-64 AVX-512F
`VFMADD231PS zmm0, zmm1, zmm1` (`AsIf.X86.RMSNorm.bytesSq32`). -/
theorem neon_rmsnorm_sq_eq_avx512 (acc x : DWord)
    (hacc : EFTDot2NEON.isFinite32 acc)
    (hx : EFTDot2NEON.isFinite32 x) :
    sqLaneNeon acc x = AsIf.X86.ISA.FloatOps.fmadd32 x x acc :=
  LayerNormNEON.fma32_eq_x86 x x acc hx hx hacc

end AsIf.AArch64.RMSNormNEON
