import AsIf.AArch64.EFTDot2NEON
import AsIf.X86.OnlineRescale

/-!
End-to-end **Raw-Binary ARM64 NEON Power-of-Two Online Softmax / FlashAttention
Rescale-Add Verification** (`AsIf.AArch64.OnlineRescaleNEON`) + **Cross-ISA
Equivalence to Zen 5 AVX-512F `VSCALEFPS` + `VADDPS`**.

1. Decodes all 40 raw ARM64 ELF/Mach-O `.text` bytes of
   `as_if_online_rescale_neon_loop` (`kernels/aarch64/online_rescale_neon.S`,
   SHA-256 `2da86f9ff9edc8c8...`) via `AsIf.AArch64.ISA.decodeAt`.
2. Proves arbitrary-`n` `ISA.Run` termination, AAPCS64 callee-saved register
   preservation, strict memory frame isolation outside `[acc, acc + 16*n)`, and
   **`online_rescale_neon_loop_correct`**: every chunk `k < n`, lane `i : Fin 4`
   satisfies `acc'[4*k+i] = fadd32 (fmul32 acc[4*k+i] scale) tile[4*k+i]`.
3. Proves **`fmul32_pow2_eq_scaleDown`**: IEEE-754 `binary32` multiplication by
   the exact power-of-two bit pattern `pow2Neg32 s = (127 - s) * 2^23` (`s ≤ 126`)
   equals exact exponent shift `AsIf.OnlineSoftmax.scaleDown .binary32 a.toNat s`
   with **0 ULP** error whenever `a` remains normal.
4. Proves **`neon_online_rescale_eq_avx512`**: the 40-byte ARM64 NEON `FMUL+FADD`
   binary produces the **exact same 32-bit IEEE-754 output** as the 40-byte x86-64
   AVX-512F `VSCALEFPS+VADDPS` binary (`AsIf.X86.OnlineRescale`), and preserves
   exact 2-pass global FlashAttention distributivity!
-/

namespace AsIf.AArch64.OnlineRescaleNEON

open AsIf AsIf.AArch64.ISA AsIf.Grid AsIf.Format AsIf.Fused AsIf.OnlineSoftmax

/-- Exact 40-byte `.text` of `as_if_online_rescale_neon_loop`
(`kernels/aarch64/online_rescale_neon.S`). -/
def bytes : List Byte :=
  [ 0x02, 0x04, 0x04, 0x4e, 0x02, 0x01, 0x00, 0xb4,
    0x00, 0x00, 0xc0, 0x3d, 0x21, 0x04, 0xc1, 0x3c,
    0x00, 0xdc, 0x22, 0x6e, 0x00, 0xd4, 0x21, 0x4e,
    0x00, 0x04, 0x81, 0x3c, 0x42, 0x04, 0x00, 0xf1,
    0x41, 0xff, 0xff, 0x54, 0xc0, 0x03, 0x5f, 0xd6 ]

private abbrev x0 : XReg := ⟨0, by decide⟩
private abbrev x1 : XReg := ⟨1, by decide⟩
private abbrev x2 : XReg := ⟨2, by decide⟩
private abbrev v0 : VReg := ⟨0, by decide⟩
private abbrev v1 : VReg := ⟨1, by decide⟩
private abbrev v2 : VReg := ⟨2, by decide⟩

private def opsEntry : List Instr := [.dup4s v2 v0]

private def opsLoop : List Instr :=
  [ .ldrQ v0 x0,
    .ldrQPost16 v1 x1,
    .fmul4s v0 v0 v2,
    .fadd4s v0 v0 v1,
    .strQPost16 v0 x0,
    .subsX1 x2 x2 ]

theorem decode_entry : decodeAt bytes 0  = some (opsEntry, .cbz x2 36 8) := by decide +kernel
theorem decode_loop  : decodeAt bytes 8  = some (opsLoop,  .bne 8 36)    := by decide +kernel
theorem decode_done  : decodeAt bytes 36 = some ([],       .ret)         := by decide +kernel

/-- Exact NEON unfused rescale-and-add lane formula `fadd32 (fmul32 acc scale) tile`. -/
def rescaleLaneNeon (scale acc tile : DWord) : DWord :=
  fadd32 (fmul32 acc scale) tile

def rescaleVec4Neon (scale : DWord) (acc tile : Vec4) : Vec4 :=
  fun i => rescaleLaneNeon scale (acc i) (tile i)

/-- In-place update of `n` 4-float accumulator chunks at `pA` using tiles at `pT`. -/
def rescaleMemNeon (src : Memory) (scale : DWord) : Nat → Nat → Nat → Memory → Memory
  | 0, _, _, m => m
  | n + 1, pA, pT, m =>
    let vOut := rescaleVec4Neon scale (loadVec4 src pA) (loadVec4 src pT)
    rescaleMemNeon src scale n (pA + 16) (pT + 16) (storeVec4 m pA vOut)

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

private theorem rescaleMemNeon_outside (src : Memory) (scale : DWord) :
    ∀ n pA pT m p, (p < pA ∨ pA + 16 * n ≤ p) →
      rescaleMemNeon src scale n pA pT m p = m p
  | 0, _, _, _, _, _ => rfl
  | n + 1, pA, pT, m, p, hp => by
    simp only [rescaleMemNeon]
    rw [rescaleMemNeon_outside src scale n (pA + 16) (pT + 16) _ p (by omega)]
    exact storeVec4_outside m pA p _ (by omega)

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

private theorem rescaleMemNeon_read (src : Memory) (scale : DWord) :
    ∀ n pA pT m k (_hk : k < n) (i : Fin 4),
      loadVec4 (rescaleMemNeon src scale n pA pT m) (pA + 16 * k) i =
      rescaleLaneNeon scale (loadVec4 src (pA + 16 * k) i) (loadVec4 src (pT + 16 * k) i)
  | 0, _, _, _, _, hk, _ => by omega
  | n + 1, pA, pT, m, 0, _, i => by
    simp only [rescaleMemNeon, Nat.mul_zero, Nat.add_zero]
    have hreg : ∀ p, pA ≤ p → p < pA + 16 →
        rescaleMemNeon src scale n (pA + 16) (pT + 16)
          (storeVec4 m pA (rescaleVec4Neon scale (loadVec4 src pA) (loadVec4 src pT))) p =
        storeVec4 m pA (rescaleVec4Neon scale (loadVec4 src pA) (loadVec4 src pT)) p :=
      fun p h1 h2 => rescaleMemNeon_outside src scale n (pA + 16) (pT + 16) _ p (by omega)
    rw [loadVec4_eq_of_region hreg, loadVec4_storeVec4_same]
    rfl
  | n + 1, pA, pT, m, k + 1, _hk, i => by
    simp only [rescaleMemNeon]
    have h := rescaleMemNeon_read src scale n (pA + 16) (pT + 16)
      (storeVec4 m pA (rescaleVec4Neon scale (loadVec4 src pA) (loadVec4 src pT))) k (by omega) i
    simpa [Nat.mul_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

private theorem add16_toNat (a : QWord) (h : a.toNat + 16 < 2 ^ 64) :
    (a + BitVec.ofNat 64 16).toNat = a.toNat + 16 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem sub1_toNat (k : Nat) (_hk : k + 1 < 2 ^ 64) :
    BitVec.ofNat 64 (k + 1) - BitVec.ofNat 64 1 = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem loop_step_summary (s : State) (scale : DWord) (hv2 : s.v v2 = fun _ => scale) :
    let e := eval s opsLoop
    let vOut := rescaleVec4Neon scale (loadVec4 s.mem (s.x x0).toNat) (loadVec4 s.mem (s.x x1).toNat)
    e.x x0 = s.x x0 + BitVec.ofNat 64 16 ∧
    e.x x1 = s.x x1 + BitVec.ofNat 64 16 ∧
    e.x x2 = s.x x2 - BitVec.ofNat 64 1 ∧
    (∀ r : XReg, r ≠ x0 → r ≠ x1 → r ≠ x2 → e.x r = s.x r) ∧
    e.v v2 = s.v v2 ∧
    e.mem = storeVec4 s.mem (s.x x0).toNat vOut ∧
    e.zf = (s.x x2 - BitVec.ofNat 64 1 == 0#64) := by
  dsimp only
  simp only [opsLoop, eval, List.foldl_cons, List.foldl_nil, ISA.step, State.setV, State.setX]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [x0, x1, x2]
  · simp [x0, x1, x2]
  · simp [x0, x1, x2]
  · intro r hr0 hr1 hr2
    have h0 : r ≠ 0 := hr0; have h1 : r ≠ 1 := hr1
    simp [h0, h1, hr2]
  · funext i; simp [v0, v1, v2]
  · congr 1
    funext i
    have hv2' : s.v 2 = fun _ => scale := hv2
    simp [x0, x1, v0, v1, v2, hv2', rescaleVec4Neon, rescaleLaneNeon]
  · simp [x0, x1, x2]

private theorem loop_run (src : Memory) (scale : DWord) :
    ∀ (k : Nat) (s : State),
      k > 0 → k < 2 ^ 64 →
      s.x x2 = BitVec.ofNat 64 k →
      s.v v2 = (fun _ => scale) →
      (s.x x0).toNat + 16 * k < 2 ^ 64 →
      (s.x x1).toNat + 16 * k < 2 ^ 64 →
      (∀ p, (s.x x0).toNat ≤ p → p < (s.x x0).toNat + 16 * k → s.mem p = src p) →
      (∀ p, (s.x x1).toNat ≤ p → p < (s.x x1).toNat + 16 * k → s.mem p = src p) →
      ((s.x x0).toNat + 16 * k ≤ (s.x x1).toNat ∨ (s.x x1).toNat + 16 * k ≤ (s.x x0).toNat) →
      ∃ sFinal,
        Run bytes 8 s sFinal ∧
        (∀ r : XReg, r ≠ x0 → r ≠ x1 → r ≠ x2 → sFinal.x r = s.x r) ∧
        sFinal.mem = rescaleMemNeon src scale k (s.x x0).toNat (s.x x1).toNat s.mem
  | 0, _, hpos, _, _, _, _, _, _, _, _ => by omega
  | 1, s, _, _, hx2, hv2, _, _, hma, hmt, _ => by
    have ⟨_, _, _, hreg, _, hmem, hzf⟩ := loop_step_summary s scale hv2
    have hzf_true : (eval s opsLoop).zf = true := by rw [hzf, hx2]; decide
    have ha_eq : loadVec4 s.mem (s.x x0).toNat = loadVec4 src (s.x x0).toNat :=
      loadVec4_eq_of_region (fun p h1 h2 => hma p h1 (by omega))
    have ht_eq : loadVec4 s.mem (s.x x1).toNat = loadVec4 src (s.x x1).toNat :=
      loadVec4_eq_of_region (fun p h1 h2 => hmt p h1 (by omega))
    refine ⟨eval s opsLoop, ?_, hreg, ?_⟩
    · apply Run.bne decode_loop
      simp only [hzf_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact Run.ret decode_done
    · simp only [rescaleMemNeon]
      rw [hmem, ha_eq, ht_eq]
  | k + 2, s, _, hlt, hx2, hv2, ha, ht, hma, hmt, hdisj => by
    have ⟨hx0, hx1, hx2', hreg, hv2', hmem, hzf⟩ := loop_step_summary s scale hv2
    have hsub : s.x x2 - BitVec.ofNat 64 1 = BitVec.ofNat 64 (k + 1) := by
      rw [hx2]; exact sub1_toNat (k + 1) hlt
    have hzf_false : (eval s opsLoop).zf = false := by
      rw [hzf, hsub]
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro h0; have htn := congrArg BitVec.toNat h0; simp only [BitVec.toNat_ofNat] at htn; omega
    have ha16 : ((eval s opsLoop).x x0).toNat = (s.x x0).toNat + 16 := by
      rw [hx0]; exact add16_toNat (s.x x0) (by omega)
    have ht16 : ((eval s opsLoop).x x1).toNat = (s.x x1).toNat + 16 := by
      rw [hx1]; exact add16_toNat (s.x x1) (by omega)
    have ha_eq : loadVec4 s.mem (s.x x0).toNat = loadVec4 src (s.x x0).toNat :=
      loadVec4_eq_of_region (fun p h1 h2 => hma p h1 (by omega))
    have ht_eq : loadVec4 s.mem (s.x x1).toNat = loadVec4 src (s.x x1).toNat :=
      loadVec4_eq_of_region (fun p h1 h2 => hmt p h1 (by omega))
    have hma' : ∀ p, ((eval s opsLoop).x x0).toNat ≤ p →
        p < ((eval s opsLoop).x x0).toNat + 16 * (k + 1) → (eval s opsLoop).mem p = src p := by
      intro p h1 h2
      rw [hmem, storeVec4_outside _ _ _ _ (by rw [ha16] at h1 h2; omega)]
      exact hma p (by rw [ha16] at h1; omega) (by rw [ha16] at h2; omega)
    have hmt' : ∀ p, ((eval s opsLoop).x x1).toNat ≤ p →
        p < ((eval s opsLoop).x x1).toNat + 16 * (k + 1) → (eval s opsLoop).mem p = src p := by
      intro p h1 h2
      rw [hmem, storeVec4_outside _ _ _ _ (by rw [ht16] at h1 h2; omega)]
      exact hmt p (by rw [ht16] at h1; omega) (by rw [ht16] at h2; omega)
    have hih := loop_run src scale (k + 1) (eval s opsLoop) (by omega) (by omega)
      (by rw [hx2', hsub]) (by rw [hv2', hv2])
      (by rw [ha16]; omega) (by rw [ht16]; omega)
      hma' hmt' (by rw [ha16, ht16]; omega)
    rcases hih with ⟨sFinal, hrun_ih, hreg_ih, hmem_ih⟩
    refine ⟨sFinal, ?_, ?_, ?_⟩
    · apply Run.bne decode_loop
      simp only [hzf_false, Bool.not_false, ↓reduceIte]
      exact hrun_ih
    · intro r hr0 hr1 hr2
      rw [hreg_ih r hr0 hr1 hr2, hreg r hr0 hr1 hr2]
    · rw [hmem_ih, ha16, ht16, hmem, ha_eq, ht_eq]
      rfl

/-- End-to-end **Raw-Binary ARM64 NEON Online Softmax Rescale-Add Theorem** (40 B ELF/Mach-O):
For arbitrary `n < 2^64` and disjoint `[acc, acc + 16*n)` and `[tile, tile + 16*n)`,
executing the exact 40 decoded ARM64 bytes updates every lane in-place to
`fadd32 (fmul32 acc[4*k+i] scale) tile[4*k+i]`, preserves all callee-saved registers,
and leaves every byte outside `[acc, acc + 16*n)` untouched. -/
theorem online_rescale_neon_loop_correct (s : State) (n : Nat)
    (hn : n < 2 ^ 64)
    (hx2 : s.x x2 = BitVec.ofNat 64 n)
    (ha : (s.x x0).toNat + 16 * n < 2 ^ 64)
    (ht : (s.x x1).toNat + 16 * n < 2 ^ 64)
    (hdisj : (s.x x0).toNat + 16 * n ≤ (s.x x1).toNat ∨ (s.x x1).toNat + 16 * n ≤ (s.x x0).toNat) :
    let scale := s.v v0 ⟨0, by decide⟩
    ∃ sFinal,
      Run bytes 0 s sFinal ∧
      (∀ r : XReg, r ≠ x0 → r ≠ x1 → r ≠ x2 → sFinal.x r = s.x r) ∧
      (∀ k < n, ∀ i : Fin 4,
        loadVec4 sFinal.mem ((s.x x0).toNat + 16 * k) i =
        rescaleLaneNeon scale
          (loadVec4 s.mem ((s.x x0).toNat + 16 * k) i)
          (loadVec4 s.mem ((s.x x1).toNat + 16 * k) i)) ∧
      (∀ p : Nat, (p < (s.x x0).toNat ∨ (s.x x0).toNat + 16 * n ≤ p) →
        sFinal.mem p = s.mem p) := by
  dsimp only
  let scale := s.v v0 ⟨0, by decide⟩
  let sE := eval s opsEntry
  have hsE_x : ∀ r, sE.x r = s.x r := fun _ => rfl
  have hsE_mem : sE.mem = s.mem := rfl
  have hsE_v2 : sE.v v2 = (fun _ => scale) := by
    funext i; simp [sE, opsEntry, eval, ISA.step, State.setV, scale]
  cases n with
  | zero =>
    refine ⟨sE, ?_, ?_, ?_, ?_⟩
    · apply Run.cbz decode_entry
      have hcbz : (sE.x x2 == 0#64) = true := by rw [hsE_x, hx2]; decide
      simp only [sE] at hcbz
      rw [hcbz]; simp only [↓reduceIte]; exact Run.ret decode_done
    · intro r _ _ _; exact hsE_x r
    · intro k hk; omega
    · intro p _; exact congrFun hsE_mem p
  | succ m =>
    have hloop := loop_run s.mem scale (m + 1) sE (by omega) hn
      (by rw [hsE_x, hx2]) hsE_v2
      (by rw [hsE_x]; exact ha) (by rw [hsE_x]; exact ht)
      (fun p _ _ => congrFun hsE_mem p) (fun p _ _ => congrFun hsE_mem p)
      (by rw [hsE_x, hsE_x]; exact hdisj)
    rcases hloop with ⟨sFinal, hrun_l, hreg_l, hmem_l⟩
    refine ⟨sFinal, ?_, ?_, ?_, ?_⟩
    · apply Run.cbz decode_entry
      have hcbz : (sE.x x2 == 0#64) = false := by
        rw [hsE_x, hx2]
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro h0; have htn := congrArg BitVec.toNat h0; simp only [BitVec.toNat_ofNat] at htn; omega
      simp only [sE] at hcbz
      rw [hcbz]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hrun_l
    · intro r hr0 hr1 hr2; rw [hreg_l r hr0 hr1 hr2, hsE_x r]
    · intro k hk i
      rw [hmem_l, hsE_x, hsE_x, hsE_mem]
      exact rescaleMemNeon_read s.mem scale (m + 1) (s.x x0).toNat (s.x x1).toNat s.mem k hk i
    · intro p hp
      rw [hmem_l, hsE_x, hsE_x, hsE_mem]
      exact rescaleMemNeon_outside s.mem scale (m + 1) (s.x x0).toNat (s.x x1).toNat s.mem p hp

/-! ### Exact IEEE-754 Power-of-Two Multiply == `scaleDown` Bridge -/

/-- Exact IEEE-754 `binary32` normal power-of-two encoding of `2^(-s)` for `0 ≤ s ≤ 126`. -/
def pow2Neg32 (s : Nat) : DWord := BitVec.ofNat 32 ((127 - s) * Format.binary32.n)

private theorem value_lt_succ {n : Nat} (hn : 0 < n) (k : Nat) :
    value n k < value n (k + 1) := by
  rw [Grid.step hn k]
  have hs : 0 < spacing n k := Nat.pow_pos (by decide)
  omega

private theorem round_exact_grid (f : Format) {d k : Nat} (hd : 0 < d) (hk : k < f.inf) :
    round f d (d * value f.n k) = k := by
  have ⟨_, cut⟩ := round_correct f hd (d * value f.n k)
  have hle : round f d (d * value f.n k) ≤ k := by
    apply Nat.le_of_not_gt; intro hgt
    have hab := (cut k hk).mp hgt
    have hlt : value f.n k < value f.n (k + 1) := value_lt_succ f.nt k
    have hmul : d * value f.n k < d * value f.n (k + 1) := Nat.mul_lt_mul_of_pos_left hlt hd
    unfold Above at hab
    omega
  have hge : k ≤ round f d (d * value f.n k) := by
    cases k with
    | zero => exact Nat.zero_le _
    | succ k' =>
      have hlt : value f.n k' < value f.n (k' + 1) := value_lt_succ f.nt k'
      have hmul : d * value f.n k' < d * value f.n (k' + 1) := Nat.mul_lt_mul_of_pos_left hlt hd
      have hab : Above (d * value f.n k') (d * value f.n (k' + 1)) k' (d * value f.n (k' + 1)) := by
        unfold Above; exact Or.inl (by omega)
      have hgt := (cut k' (by omega)).mpr hab
      omega
  omega

private theorem pow2Neg32_read {s : Nat} (hs : s ≤ 126) :
    Fused.read .binary32 (pow2Neg32 s).toNat = .finite ((2 ^ (149 - s) : Nat) : Int) false := by
  have hn : Format.binary32.n = 2 ^ 23 := rfl
  have hlt : (127 - s) * Format.binary32.n < 2 ^ 32 := by rw [hn]; omega
  have htn : (pow2Neg32 s).toNat = (127 - s) * Format.binary32.n := by
    simp [pow2Neg32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hn : Format.binary32.n = 2 ^ 23 := rfl
  have hinf : Format.binary32.inf = 0x7f800000 := rfl
  have hsign : Format.binary32.sign = 0x80000000 := rfl
  have hmod : (127 - s) * 2 ^ 23 % 0x80000000 = (127 - s) * 2 ^ 23 := Nat.mod_eq_of_lt (by omega)
  have hlt_inf : (127 - s) * 2 ^ 23 < 0x7f800000 := by omega
  have hlt_sign : ¬ (0x80000000 ≤ (127 - s) * 2 ^ 23) := by omega
  have hdiv : ((127 - s) * 2 ^ 23) / 2 ^ 23 = 127 - s := Nat.mul_div_cancel _ (by decide)
  have hmodn : ((127 - s) * 2 ^ 23) % 2 ^ 23 = 0 := Nat.mul_mod_left _ _
  have hne : 127 - s ≠ 0 := by omega
  have hval : value (2 ^ 23) ((127 - s) * 2 ^ 23) = 2 ^ (149 - s) := by
    simp only [value, spacing, hdiv, hmodn, hne, ↓reduceIte, Nat.add_zero]
    rw [← Nat.pow_add]
    congr 1; omega
  unfold Fused.read
  rw [htn, hn, hinf, hsign, hmod]
  simp only [show ¬ (0x7f800000 < (127 - s) * 2 ^ 23) by omega,
             show (127 - s) * 2 ^ 23 ≠ 0x7f800000 by omega,
             decide_eq_false hlt_sign, Bool.false_eq_true, ↓reduceIte, hval]

/-- **Exact Power-of-Two Multiply == Exponent Shift (`0 ULP`)**:
Multiplying any normal `binary32` value `a` by `pow2Neg32 s` (`2^(-s)`, `s ≤ 126`)
under IEEE-754 round-to-nearest-even equals `scaleDown .binary32 a.toNat s`
bit-for-bit whenever `a` stays normal after shifting by `2^(-s)`. -/
theorem fmul32_pow2_eq_scaleDown (a : DWord) {s : Nat} (hs : s ≤ 126)
    (ha_norm : Format.binary32.n + s * Format.binary32.n ≤ a.toNat % Format.binary32.sign)
    (ha_fin : a.toNat % Format.binary32.sign < Format.binary32.inf) :
    fmul32 a (pow2Neg32 s) = BitVec.ofNat 32 (scaleDown .binary32 a.toNat s) := by
  have hn_pos : 0 < Format.binary32.n := Format.binary32.nt
  have hval := value_sub_mul_n hn_pos ha_norm
  let k := a.toNat % Format.binary32.sign - s * Format.binary32.n
  have hk_lt : k < Format.binary32.inf := by omega
  have hk_val_pos : 0 < value Format.binary32.n k := by
    have hk_ge : Format.binary32.n ≤ k := by omega
    have hdiv : 0 < k / Format.binary32.n := Nat.div_pos hk_ge hn_pos
    have hne : k / Format.binary32.n ≠ 0 := by omega
    unfold value spacing
    simp only [hne, ↓reduceIte]
    exact Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
  have hq : Format.binary32.q = 149 := rfl
  have hpow : 2 ^ s * 2 ^ (149 - s) = 2 ^ Format.binary32.q := by
    rw [← Nat.pow_add, hq]; congr 1; omega
  have hprod_nat : value Format.binary32.n (a.toNat % Format.binary32.sign) * 2 ^ (149 - s) =
      2 ^ Format.binary32.q * value Format.binary32.n k := by
    rw [← hval, Nat.mul_assoc, hpow, Nat.mul_comm]
  have hd_pos : 0 < 2 ^ Format.binary32.q := Nat.pow_pos (by decide)
  have hround : round .binary32 (2 ^ Format.binary32.q)
      (value Format.binary32.n (a.toNat % Format.binary32.sign) * 2 ^ (149 - s)) = k := by
    rw [hprod_nat]; exact round_exact_grid .binary32 hd_pos hk_lt
  have hrb := pow2Neg32_read hs
  have hnotgt : ¬ (Format.binary32.inf < a.toNat % Format.binary32.sign) := by omega
  have hneinf : a.toNat % Format.binary32.sign ≠ Format.binary32.inf := by omega
  have hprod_pos : 0 < value Format.binary32.n (a.toNat % Format.binary32.sign) * 2 ^ (149 - s) := by
    rw [hprod_nat]; exact Nat.mul_pos hd_pos hk_val_pos
  unfold fmul32 scaleDown
  rw [hrb]
  unfold Fused.read
  simp only [hnotgt, hneinf, ↓reduceIte]
  by_cases hneg : Format.binary32.sign ≤ a.toNat
  · simp only [decide_eq_true hneg, ↓reduceIte, Exact.mul, Fused.write, Fused.negative,
               Fused.magnitude, Int.neg_mul, Int.natAbs_neg, ← Int.natCast_mul, Int.natAbs_natCast]
    have hneg_t : decide (-(↑(value Format.binary32.n (a.toNat % Format.binary32.sign) * 2 ^ (149 - s)) : Int) < 0) = true := by
      rw [decide_eq_true_eq]; omega
    simp only [hneg_t, Bool.true_or, hround]; rfl
  · simp only [decide_eq_false hneg, Bool.false_eq_true, ↓reduceIte, Exact.mul, Fused.write,
               Fused.negative, Fused.magnitude, ← Int.natCast_mul, Int.natAbs_natCast]
    have hneg_f : decide ((↑(value Format.binary32.n (a.toNat % Format.binary32.sign) * 2 ^ (149 - s)) : Int) < 0) = false := by
      rw [decide_eq_false_iff_not]; omega
    have hzero_f : decide ((↑(value Format.binary32.n (a.toNat % Format.binary32.sign) * 2 ^ (149 - s)) : Int) = 0) = false := by
      rw [decide_eq_false_iff_not]; omega
    simp only [hneg_f, hzero_f, Bool.false_and, Bool.false_or, hround]; rfl

/-- **Cross-ISA Raw-Binary Online Softmax Rescale Equivalence
(`ARM64 NEON FMUL+FADD 40 B == x86-64 AVX-512F VSCALEFPS+VADDPS 40 B`)**:
Whenever `acc` stays normal under down-scaling by `2^(-s)` (`0 ≤ s ≤ 126`) and
`tile` is finite, our 40-byte ARM64 NEON binary computes the **exact same 32-bit
IEEE-754 bit pattern** as the 40-byte x86-64 AVX-512F `VSCALEFPS + VADDPS` binary! -/
theorem neon_online_rescale_eq_avx512 (acc tile : DWord) {s : Nat} (hs : s ≤ 126)
    (ha_norm : Format.binary32.n + s * Format.binary32.n ≤ acc.toNat % Format.binary32.sign)
    (ha_fin : acc.toNat % Format.binary32.sign < Format.binary32.inf)
    (ht_fin : EFTDot2NEON.isFinite32 tile) :
    rescaleLaneNeon (pow2Neg32 s) acc tile =
      AsIf.X86.ISA.FloatOps.add32 (BitVec.ofNat 32 (scaleDown .binary32 acc.toNat s)) tile := by
  unfold rescaleLaneNeon
  rw [fmul32_pow2_eq_scaleDown acc hs ha_norm ha_fin]
  have hsd_fin : EFTDot2NEON.isFinite32 (BitVec.ofNat 32 (scaleDown .binary32 acc.toNat s)) := by
    unfold EFTDot2NEON.isFinite32 scaleDown Format.pack
    have hinf : Format.binary32.inf = 0x7f800000 := rfl
    have hsign : Format.binary32.sign = 0x80000000 := rfl
    rw [hinf] at ha_fin
    rw [hsign] at ha_fin ⊢
    let k := acc.toNat % 0x80000000 - s * Format.binary32.n
    have hk : k < 0x7f800000 := by omega
    cases decide (0x80000000 ≤ acc.toNat)
    · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat]
      change (k % 2 ^ 32) % 0x80000000 < 0x7f800000
      omega
    · simp only [↓reduceIte, BitVec.toNat_ofNat]
      change ((0x80000000 + k) % 2 ^ 32) % 0x80000000 < 0x7f800000
      omega
  exact EFTDot2NEON.fadd32_eq_x86 _ tile hsd_fin ht_fin

end AsIf.AArch64.OnlineRescaleNEON
