import AsIf.AArch64.EFTDot2NEON
import AsIf.X86.FlashBwdDS

/-!
Score gradient `p * (dp - di)` of the softmax backward pass, a loop over
four-lane vectors: the 40 bytes of `as_if_flash_bwd_ds_neon_loop`
(`kernels/aarch64/flash_bwd_ds_neon.S`).

`neon_flash_bwd_ds_correct` assumes nonwrapping buffers and the listed
aliasing conditions, and covers any vector count below 2^64: termination,
preserved registers, memory outside the outputs and every stored lane.

`neon_flash_bwd_ds_eq_avx512` equates the lane arithmetic with the x86 model
when the listed inputs and intermediate results are finite.
-/

namespace AsIf.AArch64.FlashBwdDSNEON

open AsIf AsIf.AArch64.ISA

/-- Exact 40-byte `.text` of `as_if_flash_bwd_ds_neon_loop`
(`kernels/aarch64/flash_bwd_ds_neon.S`,
SHA-256 `bbf309224798fbf14d6b1fe5f390185274f1abb8e9845bfa6ecf846ab893e6ee`). -/
def bytes : List Byte :=
  [ 0x23, 0x01, 0x00, 0xb4, 0x02, 0x04, 0x04, 0x4e, 0x20, 0x04, 0xc1, 0x3c,
    0x41, 0x04, 0xc1, 0x3c, 0x21, 0xd4, 0xa2, 0x4e, 0x00, 0xdc, 0x21, 0x6e,
    0x00, 0x04, 0x81, 0x3c, 0x63, 0x04, 0x00, 0xf1, 0x41, 0xff, 0xff, 0x54,
    0xc0, 0x03, 0x5f, 0xd6 ]

private abbrev x0 : XReg := ⟨0, by decide⟩
private abbrev x1 : XReg := ⟨1, by decide⟩
private abbrev x2 : XReg := ⟨2, by decide⟩
private abbrev x3 : XReg := ⟨3, by decide⟩
private abbrev v0 : VReg := ⟨0, by decide⟩
private abbrev v1 : VReg := ⟨1, by decide⟩
private abbrev v2 : VReg := ⟨2, by decide⟩

private def opsLoop : List Instr :=
  [ .ldrQPost16 v0 x1,
    .ldrQPost16 v1 x2,
    .fsub4s v1 v1 v2,
    .fmul4s v0 v0 v1,
    .strQPost16 v0 x0,
    .subsX1 x3 x3 ]

private def opsEntry : List Instr :=
  .dup4s v2 v0 :: opsLoop

theorem decode_entry : decodeAt bytes 0  = some ([],       .cbz x3 36 4) := by decide +kernel
theorem decode_prol  : decodeAt bytes 4  = some (opsEntry, .bne 8 36)    := by decide +kernel
theorem decode_loop  : decodeAt bytes 8  = some (opsLoop,  .bne 8 36)    := by decide +kernel
theorem decode_done  : decodeAt bytes 36 = some ([],       .ret)         := by decide +kernel

/-- Lane function of the NEON leaf. Every operation is rounded separately. -/
def flashBwdDSNeon (di p dp : DWord) : DWord :=
  fmul32 p (fsub32 dp di)

def flashBwdDSVec4 (di : DWord) (vp vdp : Vec4) : Vec4 :=
  fun i => flashBwdDSNeon di (vp i) (vdp i)

def flashBwdDSMemNeon (di : DWord) (src : Memory) : Nat → Nat → Nat → Nat → Memory → Memory
  | 0, _, _, _, mem => mem
  | n + 1, pds, pp, pdp, mem =>
    let v := flashBwdDSVec4 di (loadVec4 src pp) (loadVec4 src pdp)
    flashBwdDSMemNeon di src n (pds + 16) (pp + 16) (pdp + 16) (storeVec4 mem pds v)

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

private theorem flashBwdDSMemNeon_outside (di : DWord) (src : Memory) :
    ∀ n pds pp pdp m p,
      (p < pds ∨ pds + 16 * n ≤ p) →
      flashBwdDSMemNeon di src n pds pp pdp m p = m p
  | 0, _, _, _, _, _, _ => rfl
  | n + 1, pds, pp, pdp, m, p, hp => by
    simp only [flashBwdDSMemNeon]
    rw [flashBwdDSMemNeon_outside di src n (pds + 16) (pp + 16) (pdp + 16) _ p (by omega)]
    rw [storeVec4_outside _ pds p _ (by omega)]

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

private theorem flashBwdDSMemNeon_read (di : DWord) (src : Memory) :
    ∀ n pds pp pdp m,
      ∀ k < n, ∀ i : Fin 4,
        loadVec4 (flashBwdDSMemNeon di src n pds pp pdp m) (pds + 16 * k) i =
          flashBwdDSNeon di (loadVec4 src (pp + 16 * k) i) (loadVec4 src (pdp + 16 * k) i)
  | 0, _, _, _, _, _, hk, _ => by omega
  | n + 1, pds, pp, pdp, m, 0, _, i => by
    simp only [flashBwdDSMemNeon, Nat.mul_zero, Nat.add_zero]
    have hreg : ∀ p, pds ≤ p → p < pds + 16 →
        flashBwdDSMemNeon di src n (pds + 16) (pp + 16) (pdp + 16)
          (storeVec4 m pds (flashBwdDSVec4 di (loadVec4 src pp) (loadVec4 src pdp))) p =
        storeVec4 m pds (flashBwdDSVec4 di (loadVec4 src pp) (loadVec4 src pdp)) p :=
      fun p h1 h2 => flashBwdDSMemNeon_outside di src n _ _ _ _ p (by omega)
    rw [loadVec4_eq_of_region hreg, loadVec4_storeVec4_same]
    rfl
  | n + 1, pds, pp, pdp, m, k + 1, hk, i => by
    simp only [flashBwdDSMemNeon]
    have h0 : pds + 16 * (k + 1) = (pds + 16) + 16 * k := by omega
    have h1 : pp  + 16 * (k + 1) = (pp  + 16) + 16 * k := by omega
    have h2 : pdp + 16 * (k + 1) = (pdp + 16) + 16 * k := by omega
    rw [h0, h1, h2]
    exact flashBwdDSMemNeon_read di src n (pds + 16) (pp + 16) (pdp + 16) _ k (by omega) i

private theorem add16_toNat (a : QWord) (h : a.toNat + 16 < 2 ^ 64) :
    (a + BitVec.ofNat 64 16).toNat = a.toNat + 16 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem sub1_toNat (k : Nat) (_hk : k + 1 < 2 ^ 64) :
    BitVec.ofNat 64 (k + 1) - BitVec.ofNat 64 1 = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem loop_step_summary (s : State) (di : DWord)
    (hv2 : s.v v2 = fun _ => di) :
    let e := eval s opsLoop
    let v := flashBwdDSVec4 di (loadVec4 s.mem (s.x x1).toNat) (loadVec4 s.mem (s.x x2).toNat)
    e.x x0 = s.x x0 + BitVec.ofNat 64 16 ∧
    e.x x1 = s.x x1 + BitVec.ofNat 64 16 ∧
    e.x x2 = s.x x2 + BitVec.ofNat 64 16 ∧
    e.x x3 = s.x x3 - BitVec.ofNat 64 1 ∧
    (∀ r : XReg, r ≠ x0 → r ≠ x1 → r ≠ x2 → r ≠ x3 → e.x r = s.x r) ∧
    e.v v2 = (fun _ => di) ∧
    e.mem = storeVec4 s.mem (s.x x0).toNat v ∧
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
  · simp [v0, v1, v2]; exact hv2
  · simp [x0, x1, x2, v0, v1, v2]
    have h2 : ∀ i, s.v 2 i = di := fun i => congrFun hv2 i
    congr 1; funext i; simp only [flashBwdDSVec4, flashBwdDSNeon, h2]
  · simp [x0, x1, x2, x3]

private theorem loop_run (di : DWord) (src : Memory) :
    ∀ k (s : State),
      k > 0 → k < 2 ^ 64 →
      s.x x3 = BitVec.ofNat 64 k →
      s.v v2 = (fun _ => di) →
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
        sFinal.mem = flashBwdDSMemNeon di src k (s.x x0).toNat (s.x x1).toNat (s.x x2).toNat s.mem
  | 0, _, hk, _, _, _, _, _, _, _, _, _, _ => by omega
  | 1, s, _, _, hx3, hv2, _, _, _, hmp, hmdp, _, _ => by
    have hsum := loop_step_summary s di hv2
    generalize he : eval s opsLoop = e at hsum
    obtain ⟨_, _, _, _, hrx, _, hmem, hzf⟩ := hsum
    have hzfT : e.zf = true := by rw [hzf, hx3]; decide
    have hvp : loadVec4 s.mem (s.x x1).toNat = loadVec4 src (s.x x1).toNat :=
      loadVec4_eq_of_region (fun p h1 h2 => hmp p h1 (by omega))
    have hvdp : loadVec4 s.mem (s.x x2).toNat = loadVec4 src (s.x x2).toNat :=
      loadVec4_eq_of_region (fun p h1 h2 => hmdp p h1 (by omega))
    refine ⟨e, ?_, hrx, ?_⟩
    · apply Run.bne decode_loop
      rw [he]; simp only [hzfT, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact Run.ret decode_done
    · rw [hmem, hvp, hvdp]; rfl
  | m + 2, s, _, hk, hx3, hv2, hb0, hb1, hb2, hmp, hmdp, hd01, hd02 => by
    have hsum := loop_step_summary s di hv2
    generalize he : eval s opsLoop = e at hsum
    obtain ⟨he0, he1, he2, he3, hrx, he_v2, hmem, hzf⟩ := hsum
    have hsub : s.x x3 - BitVec.ofNat 64 1 = BitVec.ofNat 64 (m + 1) := by
      rw [hx3]; exact sub1_toNat (m + 1) hk
    have hzfF : e.zf = false := by
      rw [hzf, hsub]; simp only [beq_eq_false_iff_ne, ne_eq]
      intro h0; have htn := congrArg BitVec.toNat h0; simp only [BitVec.toNat_ofNat] at htn; omega
    have hn0 : (e.x x0).toNat = (s.x x0).toNat + 16 := by rw [he0]; exact add16_toNat _ (by omega)
    have hn1 : (e.x x1).toNat = (s.x x1).toNat + 16 := by rw [he1]; exact add16_toNat _ (by omega)
    have hn2 : (e.x x2).toNat = (s.x x2).toNat + 16 := by rw [he2]; exact add16_toNat _ (by omega)
    have hmp' : ∀ p, (e.x x1).toNat ≤ p → p < (e.x x1).toNat + 16 * (m + 1) → e.mem p = src p := by
      intro p h1 h2
      rw [hmem, storeVec4_outside _ _ p _ (by rw [hn1] at h1 h2; omega)]
      exact hmp p (by rw [hn1] at h1; omega) (by rw [hn1] at h2; omega)
    have hmdp' : ∀ p, (e.x x2).toNat ≤ p → p < (e.x x2).toNat + 16 * (m + 1) → e.mem p = src p := by
      intro p h1 h2
      rw [hmem, storeVec4_outside _ _ p _ (by rw [hn2] at h1 h2; omega)]
      exact hmdp p (by rw [hn2] at h1; omega) (by rw [hn2] at h2; omega)
    have hvp : loadVec4 s.mem (s.x x1).toNat = loadVec4 src (s.x x1).toNat :=
      loadVec4_eq_of_region (fun p h1 h2 => hmp p h1 (by omega))
    have hvdp : loadVec4 s.mem (s.x x2).toNat = loadVec4 src (s.x x2).toNat :=
      loadVec4_eq_of_region (fun p h1 h2 => hmdp p h1 (by omega))
    obtain ⟨sFinal, hrun, hrx', hmem'⟩ :=
      loop_run di src (m + 1) e (by omega) (by omega) (by rw [he3, hsub])
        he_v2 (by rw [hn0]; omega) (by rw [hn1]; omega) (by rw [hn2]; omega)
        hmp' hmdp' (by rw [hn0, hn1]; omega) (by rw [hn0, hn2]; omega)
    refine ⟨sFinal, ?_, fun r h0 h1 h2 h3 => by rw [hrx' r h0 h1 h2 h3, hrx r h0 h1 h2 h3], ?_⟩
    · apply Run.bne decode_loop
      rw [he]; simp only [hzfF, Bool.not_false, ↓reduceIte]
      exact hrun
    · rw [hmem', hn0, hn1, hn2, hmem, hvp, hvdp]; rfl

/-- Modeled execution of the 40 bytes of `as_if_flash_bwd_ds_neon_loop`:
termination, preserved registers, memory frame and every stored lane. -/
theorem neon_flash_bwd_ds_correct (s : State) (n : Nat)
    (hn : n < 2 ^ 64)
    (hx3 : s.x x3 = BitVec.ofNat 64 n)
    (hb0 : (s.x x0).toNat + 16 * n < 2 ^ 64)
    (hb1 : (s.x x1).toNat + 16 * n < 2 ^ 64)
    (hb2 : (s.x x2).toNat + 16 * n < 2 ^ 64)
    (hd01 : (s.x x0).toNat + 16 * n ≤ (s.x x1).toNat ∨ (s.x x1).toNat + 16 * n ≤ (s.x x0).toNat)
    (hd02 : (s.x x0).toNat + 16 * n ≤ (s.x x2).toNat ∨ (s.x x2).toNat + 16 * n ≤ (s.x x0).toNat) :
    let di := s.v v0 ⟨0, by decide⟩
    ∃ sFinal,
      Run bytes 0 s sFinal ∧
      (∀ r : XReg, r ≠ x0 → r ≠ x1 → r ≠ x2 → r ≠ x3 → sFinal.x r = s.x r) ∧
      (∀ k < n, ∀ i : Fin 4,
        loadVec4 sFinal.mem ((s.x x0).toNat + 16 * k) i =
          flashBwdDSNeon di
            (loadVec4 s.mem ((s.x x1).toNat + 16 * k) i)
            (loadVec4 s.mem ((s.x x2).toNat + 16 * k) i)) ∧
      (∀ p, (p < (s.x x0).toNat ∨ (s.x x0).toNat + 16 * n ≤ p) →
            sFinal.mem p = s.mem p) := by
  dsimp only
  let di := s.v v0 ⟨0, by decide⟩
  cases n with
  | zero =>
    have hcbz : (s.x x3 == 0#64) = true := by rw [hx3]; decide
    refine ⟨s, ?_, fun _ _ _ _ _ => rfl, fun k hk => by omega, fun _ _ => rfl⟩
    apply Run.cbz decode_entry
    simp only [eval, List.foldl_nil, hcbz, ↓reduceIte]
    exact Run.ret decode_done
  | succ m =>
    have hcbz : (s.x x3 == 0#64) = false := by
      rw [hx3]; simp only [beq_eq_false_iff_ne, ne_eq]
      intro h0; have htn := congrArg BitVec.toNat h0; simp only [BitVec.toNat_ofNat] at htn; omega
    let sProl := step s (.dup4s v2 v0)
    have hsp_v2 : sProl.v v2 = (fun _ => di) := by simp [sProl, step, State.setV, v2, di]
    have hsp_x : ∀ r, sProl.x r = s.x r := fun _ => rfl
    have hsp_mem : sProl.mem = s.mem := rfl
    have hsProl_eq : eval s opsEntry = eval sProl opsLoop := rfl
    have hsum := loop_step_summary sProl di hsp_v2
    generalize he : eval sProl opsLoop = e at hsum
    obtain ⟨he0, he1, he2, he3, hrx, he_v2, hmem, hzf⟩ := hsum
    cases m with
    | zero =>
      have hzfT : e.zf = true := by rw [hzf, hsp_x x3, hx3]; decide
      refine ⟨e, ?_, ?_, ?_, ?_⟩
      · apply Run.cbz decode_entry
        simp only [eval, List.foldl_nil, hcbz, Bool.false_eq_true, ↓reduceIte]
        apply Run.bne decode_prol
        rw [hsProl_eq, he]; simp only [hzfT, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact Run.ret decode_done
      · intro r h0 h1 h2 h3; rw [hrx r h0 h1 h2 h3, hsp_x r]
      · intro k hk i
        have hk0 : k = 0 := by omega
        subst hk0
        simp only [hmem, hsp_x, hsp_mem, Nat.mul_zero, Nat.add_zero]
        rw [loadVec4_storeVec4_same]; rfl
      · intro p hp
        simp only [hmem, hsp_x, hsp_mem]
        exact storeVec4_outside _ _ p _ (by omega)
    | succ m' =>
      have hsub : sProl.x x3 - BitVec.ofNat 64 1 = BitVec.ofNat 64 (m' + 1) := by
        rw [hsp_x x3, hx3]; exact sub1_toNat (m' + 1) hn
      have hzfF : e.zf = false := by
        rw [hzf, hsub]; simp only [beq_eq_false_iff_ne, ne_eq]
        intro h0; have htn := congrArg BitVec.toNat h0; simp only [BitVec.toNat_ofNat] at htn; omega
      have hn0 : (e.x x0).toNat = (s.x x0).toNat + 16 := by rw [he0, hsp_x]; exact add16_toNat _ (by omega)
      have hn1 : (e.x x1).toNat = (s.x x1).toNat + 16 := by rw [he1, hsp_x]; exact add16_toNat _ (by omega)
      have hn2 : (e.x x2).toNat = (s.x x2).toNat + 16 := by rw [he2, hsp_x]; exact add16_toNat _ (by omega)
      have hmp' : ∀ p, (e.x x1).toNat ≤ p → p < (e.x x1).toNat + 16 * (m' + 1) → e.mem p = s.mem p := by
        intro p h1 h2; simp only [hmem, hsp_x, hsp_mem]
        exact storeVec4_outside _ _ p _ (by rw [hn1] at h1 h2; omega)
      have hmdp' : ∀ p, (e.x x2).toNat ≤ p → p < (e.x x2).toNat + 16 * (m' + 1) → e.mem p = s.mem p := by
        intro p h1 h2; simp only [hmem, hsp_x, hsp_mem]
        exact storeVec4_outside _ _ p _ (by rw [hn2] at h1 h2; omega)
      obtain ⟨sFinal, hrun8, hrx', hmem'⟩ :=
        loop_run di s.mem (m' + 1) e (by omega) (by omega) (by rw [he3, hsub])
          he_v2 (by rw [hn0]; omega) (by rw [hn1]; omega) (by rw [hn2]; omega)
          hmp' hmdp' (by rw [hn0, hn1]; omega) (by rw [hn0, hn2]; omega)
      have hmem_full : sFinal.mem = flashBwdDSMemNeon di s.mem (m' + 2)
          (s.x x0).toNat (s.x x1).toNat (s.x x2).toNat s.mem := by
        rw [hmem', hn0, hn1, hn2, hmem, hsp_x, hsp_mem]; rfl
      refine ⟨sFinal, ?_, ?_, ?_, ?_⟩
      · apply Run.cbz decode_entry
        simp only [eval, List.foldl_nil, hcbz, Bool.false_eq_true, ↓reduceIte]
        apply Run.bne decode_prol
        rw [hsProl_eq, he]; simp only [hzfF, Bool.not_false, ↓reduceIte]
        exact hrun8
      · intro r h0 h1 h2 h3; rw [hrx' r h0 h1 h2 h3, hrx r h0 h1 h2 h3, hsp_x r]
      · intro k hk i; rw [hmem_full]; exact flashBwdDSMemNeon_read di s.mem (m' + 2) _ _ _ s.mem k hk i
      · intro p hp; rw [hmem_full]; exact flashBwdDSMemNeon_outside di s.mem (m' + 2) _ _ _ s.mem p hp

/-- The NEON and x86 lane functions agree under the listed finiteness
hypotheses. -/
theorem neon_flash_bwd_ds_eq_avx512 (di p dp : DWord)
    (hdi   : EFTDot2NEON.isFinite32 di)
    (hp    : EFTDot2NEON.isFinite32 p)
    (hdp   : EFTDot2NEON.isFinite32 dp)
    (hdiff : EFTDot2NEON.isFinite32 (fsub32 dp di)) :
    flashBwdDSNeon di p dp = AsIf.X86.FlashBwdDS.flashBwdDSX86 di p dp := by
  unfold flashBwdDSNeon AsIf.X86.FlashBwdDS.flashBwdDSX86
  have hs := EFTDot2NEON.fsub32_eq_x86 dp di hdp hdi
  have hm := EFTDot2NEON.fmul32_eq_x86 p (fsub32 dp di) hp hdiff
  simp only [AsIf.X86.ISA.fpBin32] at hs hm
  rw [← hs, ← hm]

end AsIf.AArch64.FlashBwdDSNEON
