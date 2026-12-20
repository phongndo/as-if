import AsIf.AArch64.EFTDot2NEON
import AsIf.X86.RoPE

/-!
End-to-end **Raw-Binary ARM64 NEON Non-Contracted RoPE Loop Verification**
(`AsIf.AArch64.RoPENEON`) + **Cross-ISA Equivalence to Zen 5 AVX-512F**.

1. Decodes all 64 raw ARM64 ELF/Mach-O `.text` bytes of
   `as_if_rope_neon_loop` (`kernels/aarch64/rope_neon.S`,
   SHA-256 `6d1f0c0a7dabd21a...`) via `AsIf.AArch64.ISA.decodeAt`.
2. Proves arbitrary-`n` `ISA.Run` termination, AAPCS64 callee-saved register
   preservation (`x19..x30`), full memory frame isolation outside
   `[x0, x0 + 16*n) ∪ [x1, x1 + 16*n)`, and **`rope_neon_loop_correct`**:
   for every chunk `k < n` and lane `i : Fin 4`,
   - `x0'[4*k + i] = fsub32 (fmul32 x0[4*k + i] c[4*k + i]) (fmul32 x1[4*k + i] s[4*k + i])`
   - `x1'[4*k + i] = fadd32 (fmul32 x0[4*k + i] s[4*k + i]) (fmul32 x1[4*k + i] c[4*k + i])`
3. Proves **`neon_rope_eq_avx512`**: bit-for-bit identical lane output to the
   76-byte x86-64 AVX-512F binary (`AsIf.X86.RoPE.ropePairX86`) across all finite
   non-overflowing binary32 inputs!
-/

namespace AsIf.AArch64.RoPENEON

open AsIf AsIf.AArch64.ISA

/-- Exact 64-byte `.text` of `as_if_rope_neon_loop` (`kernels/aarch64/rope_neon.S`,
SHA-256 `6d1f0c0a7dabd21a66d35017d577361be227e16f2bc02706a196663817091f78`). -/
def bytes : List Byte :=
  [ 0xe4, 0x01, 0x00, 0xb4, 0x00, 0x00, 0xc0, 0x3d,
    0x21, 0x00, 0xc0, 0x3d, 0x42, 0x04, 0xc1, 0x3c,
    0x63, 0x04, 0xc1, 0x3c, 0x04, 0xdc, 0x22, 0x6e,
    0x25, 0xdc, 0x23, 0x6e, 0x84, 0xd4, 0xa5, 0x4e,
    0x05, 0xdc, 0x23, 0x6e, 0x26, 0xdc, 0x22, 0x6e,
    0xa5, 0xd4, 0x26, 0x4e, 0x04, 0x04, 0x81, 0x3c,
    0x25, 0x04, 0x81, 0x3c, 0x84, 0x04, 0x00, 0xf1,
    0x61, 0xfe, 0xff, 0x54, 0xc0, 0x03, 0x5f, 0xd6 ]

private abbrev x0 : XReg := ⟨0, by decide⟩
private abbrev x1 : XReg := ⟨1, by decide⟩
private abbrev x2 : XReg := ⟨2, by decide⟩
private abbrev x3 : XReg := ⟨3, by decide⟩
private abbrev x4 : XReg := ⟨4, by decide⟩
private abbrev v0 : VReg := ⟨0, by decide⟩
private abbrev v1 : VReg := ⟨1, by decide⟩
private abbrev v2 : VReg := ⟨2, by decide⟩
private abbrev v3 : VReg := ⟨3, by decide⟩
private abbrev v4 : VReg := ⟨4, by decide⟩
private abbrev v5 : VReg := ⟨5, by decide⟩
private abbrev v6 : VReg := ⟨6, by decide⟩

private def opsLoop : List Instr :=
  [ .ldrQ v0 x0,
    .ldrQ v1 x1,
    .ldrQPost16 v2 x2,
    .ldrQPost16 v3 x3,
    .fmul4s v4 v0 v2,
    .fmul4s v5 v1 v3,
    .fsub4s v4 v4 v5,
    .fmul4s v5 v0 v3,
    .fmul4s v6 v1 v2,
    .fadd4s v5 v5 v6,
    .strQPost16 v4 x0,
    .strQPost16 v5 x1,
    .subsX1 x4 x4 ]

theorem decode_entry : decodeAt bytes 0  = some ([],      .cbz x4 60 4) := by decide +kernel
theorem decode_loop  : decodeAt bytes 4  = some (opsLoop, .bne 4 60) := by decide +kernel
theorem decode_done  : decodeAt bytes 60 = some ([],      .ret) := by decide +kernel

/-- Strictly unfused ARM64 NEON RoPE lane pair. -/
def ropePairNeon (a0 a1 c s : DWord) : DWord × DWord :=
  (fsub32 (fmul32 a0 c) (fmul32 a1 s),
   fadd32 (fmul32 a0 s) (fmul32 a1 c))

def ropeVec4Neon (v0 v1 vc vs : Vec4) : Vec4 × Vec4 :=
  (fun i => (ropePairNeon (v0 i) (v1 i) (vc i) (vs i)).1,
   fun i => (ropePairNeon (v0 i) (v1 i) (vc i) (vs i)).2)

/-- Pure functional memory transformation for `n` in-place 4-float RoPE pairs. -/
def ropeMemNeon (src : Memory) : Nat → Nat → Nat → Nat → Nat → Memory → Memory
  | 0, _, _, _, _, m => m
  | n + 1, p0, p1, pc, ps, m =>
    let res := ropeVec4Neon (loadVec4 src p0) (loadVec4 src p1) (loadVec4 src pc) (loadVec4 src ps)
    let m1 := storeVec4 (storeVec4 m p0 res.1) p1 res.2
    ropeMemNeon src n (p0 + 16) (p1 + 16) (pc + 16) (ps + 16) m1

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

private theorem ropeMemNeon_outside (src : Memory) :
    ∀ n p0 p1 pc ps m p,
      (p < p0 ∨ p0 + 16 * n ≤ p) →
      (p < p1 ∨ p1 + 16 * n ≤ p) →
      ropeMemNeon src n p0 p1 pc ps m p = m p
  | 0, _, _, _, _, _, _, _, _ => rfl
  | n + 1, p0, p1, pc, ps, m, p, hp0, hp1 => by
    simp only [ropeMemNeon]
    rw [ropeMemNeon_outside src n (p0 + 16) (p1 + 16) (pc + 16) (ps + 16) _ p (by omega) (by omega)]
    rw [storeVec4_outside _ p1 p _ (by omega), storeVec4_outside _ p0 p _ (by omega)]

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

private theorem ropeMemNeon_read (src : Memory) :
    ∀ n p0 p1 pc ps m,
      (p0 + 16 * n ≤ p1 ∨ p1 + 16 * n ≤ p0) →
      ∀ k < n, ∀ i : Fin 4,
        let pair := ropePairNeon
          (loadVec4 src (p0 + 16 * k) i)
          (loadVec4 src (p1 + 16 * k) i)
          (loadVec4 src (pc + 16 * k) i)
          (loadVec4 src (ps + 16 * k) i)
        loadVec4 (ropeMemNeon src n p0 p1 pc ps m) (p0 + 16 * k) i = pair.1 ∧
        loadVec4 (ropeMemNeon src n p0 p1 pc ps m) (p1 + 16 * k) i = pair.2
  | 0, _, _, _, _, _, _, _, hk, _ => by omega
  | n + 1, p0, p1, pc, ps, m, hdisj, 0, _, i => by
    simp only [ropeMemNeon, Nat.mul_zero, Nat.add_zero]
    have hreg0 : ∀ p, p0 ≤ p → p < p0 + 16 →
        ropeMemNeon src n (p0 + 16) (p1 + 16) (pc + 16) (ps + 16)
          (storeVec4 (storeVec4 m p0 (ropeVec4Neon (loadVec4 src p0) (loadVec4 src p1) (loadVec4 src pc) (loadVec4 src ps)).1)
            p1 (ropeVec4Neon (loadVec4 src p0) (loadVec4 src p1) (loadVec4 src pc) (loadVec4 src ps)).2) p =
        storeVec4 (storeVec4 m p0 (ropeVec4Neon (loadVec4 src p0) (loadVec4 src p1) (loadVec4 src pc) (loadVec4 src ps)).1)
          p1 (ropeVec4Neon (loadVec4 src p0) (loadVec4 src p1) (loadVec4 src pc) (loadVec4 src ps)).2 p :=
      fun p h1 h2 => ropeMemNeon_outside src n (p0 + 16) (p1 + 16) (pc + 16) (ps + 16) _ p (by omega) (by omega)
    have hreg1 : ∀ p, p1 ≤ p → p < p1 + 16 →
        ropeMemNeon src n (p0 + 16) (p1 + 16) (pc + 16) (ps + 16)
          (storeVec4 (storeVec4 m p0 (ropeVec4Neon (loadVec4 src p0) (loadVec4 src p1) (loadVec4 src pc) (loadVec4 src ps)).1)
            p1 (ropeVec4Neon (loadVec4 src p0) (loadVec4 src p1) (loadVec4 src pc) (loadVec4 src ps)).2) p =
        storeVec4 (storeVec4 m p0 (ropeVec4Neon (loadVec4 src p0) (loadVec4 src p1) (loadVec4 src pc) (loadVec4 src ps)).1)
          p1 (ropeVec4Neon (loadVec4 src p0) (loadVec4 src p1) (loadVec4 src pc) (loadVec4 src ps)).2 p :=
      fun p h1 h2 => ropeMemNeon_outside src n (p0 + 16) (p1 + 16) (pc + 16) (ps + 16) _ p (by omega) (by omega)
    refine ⟨?_, ?_⟩
    · rw [loadVec4_eq_of_region hreg0, loadVec4_storeVec4_disjoint _ _ (by omega), loadVec4_storeVec4_same]
      rfl
    · rw [loadVec4_eq_of_region hreg1, loadVec4_storeVec4_same]
      rfl
  | n + 1, p0, p1, pc, ps, m, hdisj, k + 1, _hk, i => by
    simp only [ropeMemNeon]
    have h := ropeMemNeon_read src n (p0 + 16) (p1 + 16) (pc + 16) (ps + 16)
      (storeVec4 (storeVec4 m p0 (ropeVec4Neon (loadVec4 src p0) (loadVec4 src p1) (loadVec4 src pc) (loadVec4 src ps)).1)
        p1 (ropeVec4Neon (loadVec4 src p0) (loadVec4 src p1) (loadVec4 src pc) (loadVec4 src ps)).2)
      (by omega) k (by omega) i
    simpa [Nat.mul_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

private theorem add16_toNat (a : QWord) (h : a.toNat + 16 < 2 ^ 64) :
    (a + BitVec.ofNat 64 16).toNat = a.toNat + 16 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem sub1_toNat (k : Nat) (_hk : k + 1 < 2 ^ 64) :
    BitVec.ofNat 64 (k + 1) - BitVec.ofNat 64 1 = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem loop_step_summary (s : State) :
    let e := eval s opsLoop
    let res := ropeVec4Neon (loadVec4 s.mem (s.x x0).toNat) (loadVec4 s.mem (s.x x1).toNat)
                            (loadVec4 s.mem (s.x x2).toNat) (loadVec4 s.mem (s.x x3).toNat)
    e.x x0 = s.x x0 + BitVec.ofNat 64 16 ∧
    e.x x1 = s.x x1 + BitVec.ofNat 64 16 ∧
    e.x x2 = s.x x2 + BitVec.ofNat 64 16 ∧
    e.x x3 = s.x x3 + BitVec.ofNat 64 16 ∧
    e.x x4 = s.x x4 - BitVec.ofNat 64 1 ∧
    (∀ r : XReg, r ≠ x0 → r ≠ x1 → r ≠ x2 → r ≠ x3 → r ≠ x4 → e.x r = s.x r) ∧
    e.mem = storeVec4 (storeVec4 s.mem (s.x x0).toNat res.1) (s.x x1).toNat res.2 ∧
    e.zf = (s.x x4 - BitVec.ofNat 64 1 == 0#64) := by
  dsimp only
  simp only [opsLoop, eval, List.foldl_cons, List.foldl_nil, step, State.setV, State.setX]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [x0, x1, x2, x3, x4]
  · simp [x0, x1, x2, x3, x4]
  · simp [x0, x1, x2, x3, x4]
  · simp [x0, x1, x2, x3, x4]
  · simp [x0, x1, x2, x3, x4]
  · intro r hr0 hr1 hr2 hr3 hr4
    have h0 : r ≠ 0 := hr0; have h1 : r ≠ 1 := hr1
    simp [h0, h1, hr2, hr3, hr4]
  · simp [x0, x1, x2, x3, v0, v1, v2, v3, v4, v5, v6, ropeVec4Neon, ropePairNeon]
  · simp [x0, x1, x2, x3, x4]

private theorem loop_run (src : Memory) :
    ∀ (k : Nat) (s : State),
      k > 0 → k < 2 ^ 64 →
      s.x x4 = BitVec.ofNat 64 k →
      (s.x x0).toNat + 16 * k < 2 ^ 64 →
      (s.x x1).toNat + 16 * k < 2 ^ 64 →
      (s.x x2).toNat + 16 * k < 2 ^ 64 →
      (s.x x3).toNat + 16 * k < 2 ^ 64 →
      (∀ p, (s.x x0).toNat ≤ p → p < (s.x x0).toNat + 16 * k → s.mem p = src p) →
      (∀ p, (s.x x1).toNat ≤ p → p < (s.x x1).toNat + 16 * k → s.mem p = src p) →
      (∀ p, (s.x x2).toNat ≤ p → p < (s.x x2).toNat + 16 * k → s.mem p = src p) →
      (∀ p, (s.x x3).toNat ≤ p → p < (s.x x3).toNat + 16 * k → s.mem p = src p) →
      ((s.x x0).toNat + 16 * k ≤ (s.x x1).toNat ∨ (s.x x1).toNat + 16 * k ≤ (s.x x0).toNat) →
      ((s.x x0).toNat + 16 * k ≤ (s.x x2).toNat ∨ (s.x x2).toNat + 16 * k ≤ (s.x x0).toNat) →
      ((s.x x0).toNat + 16 * k ≤ (s.x x3).toNat ∨ (s.x x3).toNat + 16 * k ≤ (s.x x0).toNat) →
      ((s.x x1).toNat + 16 * k ≤ (s.x x2).toNat ∨ (s.x x2).toNat + 16 * k ≤ (s.x x1).toNat) →
      ((s.x x1).toNat + 16 * k ≤ (s.x x3).toNat ∨ (s.x x3).toNat + 16 * k ≤ (s.x x1).toNat) →
      ∃ sFinal,
        Run bytes 4 s sFinal ∧
        (∀ r : XReg, r ≠ x0 → r ≠ x1 → r ≠ x2 → r ≠ x3 → r ≠ x4 → sFinal.x r = s.x r) ∧
        sFinal.mem = ropeMemNeon src k (s.x x0).toNat (s.x x1).toNat (s.x x2).toNat (s.x x3).toNat s.mem
  | 0, _, hpos, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by omega
  | 1, s, _, _, hx4, _, _, _, _, hm0, hm1, hmc, hms, _, _, _, _, _ => by
    have ⟨_, _, _, _, _, hreg, hmem, hzf⟩ := loop_step_summary s
    have hzf_true : (eval s opsLoop).zf = true := by rw [hzf, hx4]; decide
    have h0_eq : loadVec4 s.mem (s.x x0).toNat = loadVec4 src (s.x x0).toNat :=
      loadVec4_eq_of_region (fun p h1 h2 => hm0 p h1 (by omega))
    have h1_eq : loadVec4 s.mem (s.x x1).toNat = loadVec4 src (s.x x1).toNat :=
      loadVec4_eq_of_region (fun p h1 h2 => hm1 p h1 (by omega))
    have hc_eq : loadVec4 s.mem (s.x x2).toNat = loadVec4 src (s.x x2).toNat :=
      loadVec4_eq_of_region (fun p h1 h2 => hmc p h1 (by omega))
    have hs_eq : loadVec4 s.mem (s.x x3).toNat = loadVec4 src (s.x x3).toNat :=
      loadVec4_eq_of_region (fun p h1 h2 => hms p h1 (by omega))
    refine ⟨eval s opsLoop, ?_, hreg, ?_⟩
    · apply Run.bne decode_loop
      simp only [hzf_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact Run.ret decode_done
    · simp only [ropeMemNeon]
      rw [hmem, h0_eq, h1_eq, hc_eq, hs_eq]
  | k + 2, s, _, hlt, hx4, h0b, h1b, hcb, hsb, hm0, hm1, hmc, hms, hd01, hd0c, hd0s, hd1c, hd1s => by
    have ⟨hx0, hx1, hx2, hx3, hx4', hreg, hmem, hzf⟩ := loop_step_summary s
    have hsub : s.x x4 - BitVec.ofNat 64 1 = BitVec.ofNat 64 (k + 1) := by
      rw [hx4]; exact sub1_toNat (k + 1) hlt
    have hzf_false : (eval s opsLoop).zf = false := by
      rw [hzf, hsub]
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro h0; have htn := congrArg BitVec.toNat h0; simp only [BitVec.toNat_ofNat] at htn; omega
    have h0_16 : ((eval s opsLoop).x x0).toNat = (s.x x0).toNat + 16 := by
      rw [hx0]; exact add16_toNat (s.x x0) (by omega)
    have h1_16 : ((eval s opsLoop).x x1).toNat = (s.x x1).toNat + 16 := by
      rw [hx1]; exact add16_toNat (s.x x1) (by omega)
    have hc_16 : ((eval s opsLoop).x x2).toNat = (s.x x2).toNat + 16 := by
      rw [hx2]; exact add16_toNat (s.x x2) (by omega)
    have hs_16 : ((eval s opsLoop).x x3).toNat = (s.x x3).toNat + 16 := by
      rw [hx3]; exact add16_toNat (s.x x3) (by omega)
    have h0_eq : loadVec4 s.mem (s.x x0).toNat = loadVec4 src (s.x x0).toNat :=
      loadVec4_eq_of_region (fun p h1 h2 => hm0 p h1 (by omega))
    have h1_eq : loadVec4 s.mem (s.x x1).toNat = loadVec4 src (s.x x1).toNat :=
      loadVec4_eq_of_region (fun p h1 h2 => hm1 p h1 (by omega))
    have hc_eq : loadVec4 s.mem (s.x x2).toNat = loadVec4 src (s.x x2).toNat :=
      loadVec4_eq_of_region (fun p h1 h2 => hmc p h1 (by omega))
    have hs_eq : loadVec4 s.mem (s.x x3).toNat = loadVec4 src (s.x x3).toNat :=
      loadVec4_eq_of_region (fun p h1 h2 => hms p h1 (by omega))
    have hm0' : ∀ p, ((eval s opsLoop).x x0).toNat ≤ p →
        p < ((eval s opsLoop).x x0).toNat + 16 * (k + 1) → (eval s opsLoop).mem p = src p := by
      intro p h1 h2
      rw [hmem, storeVec4_outside _ _ _ _ (by rw [h0_16] at h1 h2; omega),
                storeVec4_outside _ _ _ _ (by rw [h0_16] at h1 h2; omega)]
      exact hm0 p (by rw [h0_16] at h1; omega) (by rw [h0_16] at h2; omega)
    have hm1' : ∀ p, ((eval s opsLoop).x x1).toNat ≤ p →
        p < ((eval s opsLoop).x x1).toNat + 16 * (k + 1) → (eval s opsLoop).mem p = src p := by
      intro p h1 h2
      rw [hmem, storeVec4_outside _ _ _ _ (by rw [h1_16] at h1 h2; omega),
                storeVec4_outside _ _ _ _ (by rw [h1_16] at h1 h2; omega)]
      exact hm1 p (by rw [h1_16] at h1; omega) (by rw [h1_16] at h2; omega)
    have hmc' : ∀ p, ((eval s opsLoop).x x2).toNat ≤ p →
        p < ((eval s opsLoop).x x2).toNat + 16 * (k + 1) → (eval s opsLoop).mem p = src p := by
      intro p h1 h2
      rw [hmem, storeVec4_outside _ _ _ _ (by rw [hc_16] at h1 h2; omega),
                storeVec4_outside _ _ _ _ (by rw [hc_16] at h1 h2; omega)]
      exact hmc p (by rw [hc_16] at h1; omega) (by rw [hc_16] at h2; omega)
    have hms' : ∀ p, ((eval s opsLoop).x x3).toNat ≤ p →
        p < ((eval s opsLoop).x x3).toNat + 16 * (k + 1) → (eval s opsLoop).mem p = src p := by
      intro p h1 h2
      rw [hmem, storeVec4_outside _ _ _ _ (by rw [hs_16] at h1 h2; omega),
                storeVec4_outside _ _ _ _ (by rw [hs_16] at h1 h2; omega)]
      exact hms p (by rw [hs_16] at h1; omega) (by rw [hs_16] at h2; omega)
    have hih := loop_run src (k + 1) (eval s opsLoop) (by omega) (by omega)
      (by rw [hx4', hsub])
      (by rw [h0_16]; omega) (by rw [h1_16]; omega) (by rw [hc_16]; omega) (by rw [hs_16]; omega)
      hm0' hm1' hmc' hms'
      (by rw [h0_16, h1_16]; omega) (by rw [h0_16, hc_16]; omega) (by rw [h0_16, hs_16]; omega)
      (by rw [h1_16, hc_16]; omega) (by rw [h1_16, hs_16]; omega)
    rcases hih with ⟨sFinal, hrun_ih, hreg_ih, hmem_ih⟩
    refine ⟨sFinal, ?_, ?_, ?_⟩
    · apply Run.bne decode_loop
      simp only [hzf_false, Bool.not_false, ↓reduceIte]
      exact hrun_ih
    · intro r hr0 hr1 hr2 hr3 hr4
      rw [hreg_ih r hr0 hr1 hr2 hr3 hr4, hreg r hr0 hr1 hr2 hr3 hr4]
    · rw [hmem_ih, h0_16, h1_16, hc_16, hs_16, hmem, h0_eq, h1_eq, hc_eq, hs_eq]
      rfl

/-- **End-to-End Raw-Binary ARM64 NEON RoPE Theorem** (64 B ELF/Mach-O):
For any chunk count `n < 2^64` and pairwise disjoint buffers `(x0, x1)` (disjoint from
`c` and `s`), executing all 64 decoded ARM64 bytes updates `(x0, x1)` in-place with
exact non-contracted `ropePairNeon`, preserves all callee-saved registers, and leaves
every byte outside `[x0, x0 + 16*n) ∪ [x1, x1 + 16*n)` untouched. -/
theorem rope_neon_loop_correct (s : State) (n : Nat)
    (hn : n < 2 ^ 64)
    (hx4 : s.x x4 = BitVec.ofNat 64 n)
    (h0b : (s.x x0).toNat + 16 * n < 2 ^ 64)
    (h1b : (s.x x1).toNat + 16 * n < 2 ^ 64)
    (hcb : (s.x x2).toNat + 16 * n < 2 ^ 64)
    (hsb : (s.x x3).toNat + 16 * n < 2 ^ 64)
    (hd01 : (s.x x0).toNat + 16 * n ≤ (s.x x1).toNat ∨ (s.x x1).toNat + 16 * n ≤ (s.x x0).toNat)
    (hd0c : (s.x x0).toNat + 16 * n ≤ (s.x x2).toNat ∨ (s.x x2).toNat + 16 * n ≤ (s.x x0).toNat)
    (hd0s : (s.x x0).toNat + 16 * n ≤ (s.x x3).toNat ∨ (s.x x3).toNat + 16 * n ≤ (s.x x0).toNat)
    (hd1c : (s.x x1).toNat + 16 * n ≤ (s.x x2).toNat ∨ (s.x x2).toNat + 16 * n ≤ (s.x x1).toNat)
    (hd1s : (s.x x1).toNat + 16 * n ≤ (s.x x3).toNat ∨ (s.x x3).toNat + 16 * n ≤ (s.x x1).toNat) :
    ∃ sFinal,
      Run bytes 0 s sFinal ∧
      (∀ r : XReg, r ≠ x0 → r ≠ x1 → r ≠ x2 → r ≠ x3 → r ≠ x4 → sFinal.x r = s.x r) ∧
      (∀ k < n, ∀ i : Fin 4,
        let pair := ropePairNeon
          (loadVec4 s.mem ((s.x x0).toNat + 16 * k) i)
          (loadVec4 s.mem ((s.x x1).toNat + 16 * k) i)
          (loadVec4 s.mem ((s.x x2).toNat + 16 * k) i)
          (loadVec4 s.mem ((s.x x3).toNat + 16 * k) i)
        loadVec4 sFinal.mem ((s.x x0).toNat + 16 * k) i = pair.1 ∧
        loadVec4 sFinal.mem ((s.x x1).toNat + 16 * k) i = pair.2) ∧
      (∀ p : Nat,
        (p < (s.x x0).toNat ∨ (s.x x0).toNat + 16 * n ≤ p) →
        (p < (s.x x1).toNat ∨ (s.x x1).toNat + 16 * n ≤ p) →
        sFinal.mem p = s.mem p) := by
  cases n with
  | zero =>
    refine ⟨s, ?_, fun _ _ _ _ _ _ => rfl, ?_, fun _ _ _ => rfl⟩
    · apply Run.cbz decode_entry
      have hcbz : (s.x x4 == 0#64) = true := by rw [hx4]; decide
      simp only [eval, List.foldl_nil, hcbz, ↓reduceIte]
      exact Run.ret decode_done
    · intro k hk; omega
  | succ m =>
    have hloop := loop_run s.mem (m + 1) s (by omega) hn hx4
      h0b h1b hcb hsb
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      hd01 hd0c hd0s hd1c hd1s
    rcases hloop with ⟨sFinal, hrun_l, hreg_l, hmem_l⟩
    refine ⟨sFinal, ?_, hreg_l, ?_, ?_⟩
    · apply Run.cbz decode_entry
      have hcbz : (s.x x4 == 0#64) = false := by
        rw [hx4]
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro h0; have htn := congrArg BitVec.toNat h0; simp only [BitVec.toNat_ofNat] at htn; omega
      simp only [eval, List.foldl_nil, hcbz, Bool.false_eq_true, ↓reduceIte]
      exact hrun_l
    · intro k hk i
      rw [hmem_l]
      exact ropeMemNeon_read s.mem (m + 1) (s.x x0).toNat (s.x x1).toNat (s.x x2).toNat (s.x x3).toNat
        s.mem hd01 k hk i
    · intro p hp0 hp1
      rw [hmem_l]
      exact ropeMemNeon_outside s.mem (m + 1) (s.x x0).toNat (s.x x1).toNat (s.x x2).toNat (s.x x3).toNat
        s.mem p hp0 hp1

/-- **Cross-ISA Raw-Binary `RoPE` Equivalence (`ARM64 NEON 64 B == x86-64 AVX-512F 76 B`)**:
For all finite non-overflowing binary32 inputs `(a0, a1, c, s)`, the raw 64-byte ARM64 NEON
binary produces the exact same 32-bit IEEE-754 output pair as the raw 76-byte x86-64 AVX-512F
binary (`AsIf.X86.RoPE.ropePairX86`)! -/
theorem neon_rope_eq_avx512 (a0 a1 c s : DWord)
    (h0 : EFTDot2NEON.isFinite32 a0)
    (h1 : EFTDot2NEON.isFinite32 a1)
    (hc : EFTDot2NEON.isFinite32 c)
    (hs : EFTDot2NEON.isFinite32 s)
    (hm0c : EFTDot2NEON.isFinite32 (fmul32 a0 c))
    (hm1s : EFTDot2NEON.isFinite32 (fmul32 a1 s))
    (hm0s : EFTDot2NEON.isFinite32 (fmul32 a0 s))
    (hm1c : EFTDot2NEON.isFinite32 (fmul32 a1 c)) :
    ropePairNeon a0 a1 c s = AsIf.X86.RoPE.ropePairX86 a0 a1 c s := by
  unfold ropePairNeon AsIf.X86.RoPE.ropePairX86
  have h0c := EFTDot2NEON.fmul32_eq_x86 a0 c h0 hc
  have h1s := EFTDot2NEON.fmul32_eq_x86 a1 s h1 hs
  have h0s := EFTDot2NEON.fmul32_eq_x86 a0 s h0 hs
  have h1c := EFTDot2NEON.fmul32_eq_x86 a1 c h1 hc
  have hsub := EFTDot2NEON.fsub32_eq_x86 (fmul32 a0 c) (fmul32 a1 s) hm0c hm1s
  have hadd := EFTDot2NEON.fadd32_eq_x86 (fmul32 a0 s) (fmul32 a1 c) hm0s hm1c
  simp only [AsIf.X86.ISA.fpBin32] at h0c h1s h0s h1c hsub hadd
  rw [hsub, hadd, h0c, h1s, h0s, h1c]

end AsIf.AArch64.RoPENEON
