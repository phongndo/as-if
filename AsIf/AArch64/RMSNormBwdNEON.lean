import AsIf.AArch64.EFTDot2NEON
import AsIf.X86.RMSNormBwd

/-!
RMSNorm backward step `(dy * g - x * c) * inv_rms`, a loop over four-lane
vectors: the 56 bytes of `as_if_rmsnorm_bwd_neon_loop`
(`kernels/aarch64/rmsnorm_bwd_neon.S`).

`neon_rmsnorm_bwd_correct` assumes nonwrapping buffers and the listed aliasing
conditions, and covers any vector count below 2^64: termination, preserved
registers, memory outside the outputs and every stored lane.

`neon_rmsnorm_bwd_eq_avx512` equates the lane arithmetic with the x86 model
when the listed inputs and intermediate results are finite.
-/

namespace AsIf.AArch64.RMSNormBwdNEON

open AsIf AsIf.AArch64.ISA

/-- Exact 56-byte `.text` of `as_if_rmsnorm_bwd_neon_loop`
(`kernels/aarch64/rmsnorm_bwd_neon.S`,
SHA-256 `56b14cb1584eca40b47dde4d8c1415fc64f7b9f1131a183cc0ecb0fc65f110a4`). -/
def bytes : List Byte :=
  [ 0xa4, 0x01, 0x00, 0xb4, 0x04, 0x04, 0x04, 0x4e, 0x25, 0x04, 0x04, 0x4e,
    0x20, 0x04, 0xc1, 0x3c, 0x41, 0x04, 0xc1, 0x3c, 0x62, 0x04, 0xc1, 0x3c,
    0x00, 0xdc, 0x21, 0x6e, 0x42, 0xdc, 0x24, 0x6e, 0x00, 0xd4, 0xa2, 0x4e,
    0x00, 0xdc, 0x25, 0x6e, 0x00, 0x04, 0x81, 0x3c, 0x84, 0x04, 0x00, 0xf1,
    0xe1, 0xfe, 0xff, 0x54, 0xc0, 0x03, 0x5f, 0xd6 ]

private abbrev x0 : XReg := ⟨0, by decide⟩
private abbrev x1 : XReg := ⟨1, by decide⟩
private abbrev x2 : XReg := ⟨2, by decide⟩
private abbrev x3 : XReg := ⟨3, by decide⟩
private abbrev x4 : XReg := ⟨4, by decide⟩
private abbrev v0 : VReg := ⟨0, by decide⟩
private abbrev v1 : VReg := ⟨1, by decide⟩
private abbrev v2 : VReg := ⟨2, by decide⟩
private abbrev v4 : VReg := ⟨4, by decide⟩
private abbrev v5 : VReg := ⟨5, by decide⟩

private def opsLoop : List Instr :=
  [ .ldrQPost16 v0 x1,
    .ldrQPost16 v1 x2,
    .ldrQPost16 v2 x3,
    .fmul4s v0 v0 v1,
    .fmul4s v2 v2 v4,
    .fsub4s v0 v0 v2,
    .fmul4s v0 v0 v5,
    .strQPost16 v0 x0,
    .subsX1 x4 x4 ]

private def opsEntry : List Instr :=
  .dup4s v4 v0 :: .dup4s v5 v1 :: opsLoop

theorem decode_entry : decodeAt bytes 0  = some ([],       .cbz x4 52 4) := by decide +kernel
theorem decode_prol  : decodeAt bytes 4  = some (opsEntry, .bne 12 52)   := by decide +kernel
theorem decode_loop  : decodeAt bytes 12 = some (opsLoop,  .bne 12 52)   := by decide +kernel
theorem decode_done  : decodeAt bytes 52 = some ([],       .ret)         := by decide +kernel

/-- Lane function of the NEON leaf. Every operation is rounded separately. -/
def rmsNormBwdNeon (c invRms dy g x : DWord) : DWord :=
  fmul32 (fsub32 (fmul32 dy g) (fmul32 x c)) invRms

def rmsNormBwdVec4 (c invRms : DWord) (vdy vg vx : Vec4) : Vec4 :=
  fun i => rmsNormBwdNeon c invRms (vdy i) (vg i) (vx i)

def rmsNormBwdMemNeon (c invRms : DWord) (src : Memory) :
    Nat → Nat → Nat → Nat → Nat → Memory → Memory
  | 0, _, _, _, _, mem => mem
  | n + 1, pdx, pdy, pg, px, mem =>
    let out := rmsNormBwdVec4 c invRms (loadVec4 src pdy) (loadVec4 src pg) (loadVec4 src px)
    rmsNormBwdMemNeon c invRms src n (pdx + 16) (pdy + 16) (pg + 16) (px + 16) (storeVec4 mem pdx out)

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

private theorem rmsNormBwdMemNeon_outside (c invRms : DWord) (src : Memory) :
    ∀ n pdx pdy pg px m p,
      (p < pdx ∨ pdx + 16 * n ≤ p) →
      rmsNormBwdMemNeon c invRms src n pdx pdy pg px m p = m p
  | 0, _, _, _, _, _, _, _ => rfl
  | n + 1, pdx, pdy, pg, px, m, p, hp => by
    simp only [rmsNormBwdMemNeon]
    rw [rmsNormBwdMemNeon_outside c invRms src n (pdx + 16) (pdy + 16) (pg + 16) (px + 16) _ p (by omega)]
    rw [storeVec4_outside _ pdx p _ (by omega)]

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

private theorem rmsNormBwdMemNeon_read (c invRms : DWord) (src : Memory) :
    ∀ n pdx pdy pg px m,
      ∀ k < n, ∀ i : Fin 4,
        loadVec4 (rmsNormBwdMemNeon c invRms src n pdx pdy pg px m) (pdx + 16 * k) i =
          rmsNormBwdNeon c invRms
            (loadVec4 src (pdy + 16 * k) i)
            (loadVec4 src (pg  + 16 * k) i)
            (loadVec4 src (px  + 16 * k) i)
  | 0, _, _, _, _, _, _, hk, _ => by omega
  | n + 1, pdx, pdy, pg, px, m, 0, _, i => by
    simp only [rmsNormBwdMemNeon, Nat.mul_zero, Nat.add_zero]
    have hreg : ∀ p, pdx ≤ p → p < pdx + 16 →
        rmsNormBwdMemNeon c invRms src n (pdx + 16) (pdy + 16) (pg + 16) (px + 16)
          (storeVec4 m pdx (rmsNormBwdVec4 c invRms (loadVec4 src pdy) (loadVec4 src pg) (loadVec4 src px))) p =
        storeVec4 m pdx (rmsNormBwdVec4 c invRms (loadVec4 src pdy) (loadVec4 src pg) (loadVec4 src px)) p :=
      fun p h1 h2 => rmsNormBwdMemNeon_outside c invRms src n _ _ _ _ _ p (by omega)
    rw [loadVec4_eq_of_region hreg, loadVec4_storeVec4_same]; rfl
  | n + 1, pdx, pdy, pg, px, m, k + 1, hk, i => by
    simp only [rmsNormBwdMemNeon]
    have h0 : pdx + 16 * (k + 1) = (pdx + 16) + 16 * k := by omega
    have h1 : pdy + 16 * (k + 1) = (pdy + 16) + 16 * k := by omega
    have h2 : pg  + 16 * (k + 1) = (pg  + 16) + 16 * k := by omega
    have h3 : px  + 16 * (k + 1) = (px  + 16) + 16 * k := by omega
    rw [h0, h1, h2, h3]
    exact rmsNormBwdMemNeon_read c invRms src n (pdx + 16) (pdy + 16) (pg + 16) (px + 16) _ k (by omega) i

private theorem add16_toNat (a : QWord) (h : a.toNat + 16 < 2 ^ 64) :
    (a + BitVec.ofNat 64 16).toNat = a.toNat + 16 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem sub1_toNat (k : Nat) (_hk : k + 1 < 2 ^ 64) :
    BitVec.ofNat 64 (k + 1) - BitVec.ofNat 64 1 = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem loop_step_summary (s : State) (c invRms : DWord)
    (hv4 : s.v v4 = fun _ => c) (hv5 : s.v v5 = fun _ => invRms) :
    let e := eval s opsLoop
    let out := rmsNormBwdVec4 c invRms
      (loadVec4 s.mem (s.x x1).toNat) (loadVec4 s.mem (s.x x2).toNat) (loadVec4 s.mem (s.x x3).toNat)
    e.x x0 = s.x x0 + BitVec.ofNat 64 16 ∧
    e.x x1 = s.x x1 + BitVec.ofNat 64 16 ∧
    e.x x2 = s.x x2 + BitVec.ofNat 64 16 ∧
    e.x x3 = s.x x3 + BitVec.ofNat 64 16 ∧
    e.x x4 = s.x x4 - BitVec.ofNat 64 1 ∧
    (∀ r : XReg, r ≠ x0 → r ≠ x1 → r ≠ x2 → r ≠ x3 → r ≠ x4 → e.x r = s.x r) ∧
    e.v v4 = (fun _ => c) ∧
    e.v v5 = (fun _ => invRms) ∧
    e.mem = storeVec4 s.mem (s.x x0).toNat out ∧
    e.zf = (s.x x4 - BitVec.ofNat 64 1 == 0#64) := by
  dsimp only
  simp only [opsLoop, eval, List.foldl_cons, List.foldl_nil, step, State.setV, State.setX]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [x0, x1, x2, x3, x4]
  · simp [x0, x1, x2, x3, x4]
  · simp [x0, x1, x2, x3, x4]
  · simp [x0, x1, x2, x3, x4]
  · simp [x0, x1, x2, x3, x4]
  · intro r hr0 hr1 hr2 hr3 hr4
    have h0 : r ≠ 0 := hr0; have h1 : r ≠ 1 := hr1
    simp [h0, h1, hr2, hr3, hr4]
  · simp [v0, v1, v2, v4]; exact hv4
  · simp [v0, v1, v2, v5]; exact hv5
  · simp [x0, x1, x2, x3, v0, v1, v2, v4, v5]
    have h4 : ∀ i, s.v 4 i = c := fun i => congrFun hv4 i
    have h5 : ∀ i, s.v 5 i = invRms := fun i => congrFun hv5 i
    congr 1; funext i; simp only [rmsNormBwdVec4, rmsNormBwdNeon, h4, h5]
  · simp [x0, x1, x2, x3, x4]

private theorem loop_run (c invRms : DWord) (src : Memory) :
    ∀ k (s : State),
      k > 0 → k < 2 ^ 64 →
      s.x x4 = BitVec.ofNat 64 k →
      s.v v4 = (fun _ => c) →
      s.v v5 = (fun _ => invRms) →
      (s.x x0).toNat + 16 * k < 2 ^ 64 →
      (s.x x1).toNat + 16 * k < 2 ^ 64 →
      (s.x x2).toNat + 16 * k < 2 ^ 64 →
      (s.x x3).toNat + 16 * k < 2 ^ 64 →
      (∀ p, (s.x x1).toNat ≤ p → p < (s.x x1).toNat + 16 * k → s.mem p = src p) →
      (∀ p, (s.x x2).toNat ≤ p → p < (s.x x2).toNat + 16 * k → s.mem p = src p) →
      (∀ p, (s.x x3).toNat ≤ p → p < (s.x x3).toNat + 16 * k → s.mem p = src p) →
      ((s.x x0).toNat + 16 * k ≤ (s.x x1).toNat ∨ (s.x x1).toNat + 16 * k ≤ (s.x x0).toNat) →
      ((s.x x0).toNat + 16 * k ≤ (s.x x2).toNat ∨ (s.x x2).toNat + 16 * k ≤ (s.x x0).toNat) →
      ((s.x x0).toNat + 16 * k ≤ (s.x x3).toNat ∨ (s.x x3).toNat + 16 * k ≤ (s.x x0).toNat) →
      ∃ sFinal,
        Run bytes 12 s sFinal ∧
        (∀ r : XReg, r ≠ x0 → r ≠ x1 → r ≠ x2 → r ≠ x3 → r ≠ x4 → sFinal.x r = s.x r) ∧
        sFinal.mem = rmsNormBwdMemNeon c invRms src k (s.x x0).toNat (s.x x1).toNat (s.x x2).toNat (s.x x3).toNat s.mem
  | 0, _, hk, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by omega
  | 1, s, _, _, hx4, hv4, hv5, _, _, _, _, hm1, hm2, hm3, _, _, _ => by
    have hsum := loop_step_summary s c invRms hv4 hv5
    generalize he : eval s opsLoop = e at hsum
    obtain ⟨_, _, _, _, _, hrx, _, _, hmem, hzf⟩ := hsum
    have hzfT : e.zf = true := by rw [hzf, hx4]; decide
    have h1 : loadVec4 s.mem (s.x x1).toNat = loadVec4 src (s.x x1).toNat :=
      loadVec4_eq_of_region (fun p a b => hm1 p a (by omega))
    have h2 : loadVec4 s.mem (s.x x2).toNat = loadVec4 src (s.x x2).toNat :=
      loadVec4_eq_of_region (fun p a b => hm2 p a (by omega))
    have h3 : loadVec4 s.mem (s.x x3).toNat = loadVec4 src (s.x x3).toNat :=
      loadVec4_eq_of_region (fun p a b => hm3 p a (by omega))
    refine ⟨e, ?_, hrx, ?_⟩
    · apply Run.bne decode_loop
      rw [he]; simp only [hzfT, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact Run.ret decode_done
    · rw [hmem, h1, h2, h3]; rfl
  | k + 2, s, _, hk, hx4, hv4, hv5, h0b, h1b, h2b, h3b, hm1, hm2, hm3, hd01, hd02, hd03 => by
    have hsum := loop_step_summary s c invRms hv4 hv5
    generalize he : eval s opsLoop = e at hsum
    obtain ⟨he0, he1, he2, he3, he4, hrx, he_v4, he_v5, hmem, hzf⟩ := hsum
    have hsub : s.x x4 - BitVec.ofNat 64 1 = BitVec.ofNat 64 (k + 1) := by
      rw [hx4]; exact sub1_toNat (k + 1) hk
    have hzfF : e.zf = false := by
      rw [hzf, hsub]; simp only [beq_eq_false_iff_ne, ne_eq]
      intro h0; have htn := congrArg BitVec.toNat h0; simp only [BitVec.toNat_ofNat] at htn; omega
    have hn0 : (e.x x0).toNat = (s.x x0).toNat + 16 := by rw [he0]; exact add16_toNat _ (by omega)
    have hn1 : (e.x x1).toNat = (s.x x1).toNat + 16 := by rw [he1]; exact add16_toNat _ (by omega)
    have hn2 : (e.x x2).toNat = (s.x x2).toNat + 16 := by rw [he2]; exact add16_toNat _ (by omega)
    have hn3 : (e.x x3).toNat = (s.x x3).toNat + 16 := by rw [he3]; exact add16_toNat _ (by omega)
    have h1 : loadVec4 s.mem (s.x x1).toNat = loadVec4 src (s.x x1).toNat :=
      loadVec4_eq_of_region (fun p a b => hm1 p a (by omega))
    have h2 : loadVec4 s.mem (s.x x2).toNat = loadVec4 src (s.x x2).toNat :=
      loadVec4_eq_of_region (fun p a b => hm2 p a (by omega))
    have h3 : loadVec4 s.mem (s.x x3).toNat = loadVec4 src (s.x x3).toNat :=
      loadVec4_eq_of_region (fun p a b => hm3 p a (by omega))
    have hm1' : ∀ p, (e.x x1).toNat ≤ p → p < (e.x x1).toNat + 16 * (k + 1) → e.mem p = src p := by
      intro p a b; rw [hmem, storeVec4_outside _ _ p _ (by rw [hn1] at a b; omega)]
      exact hm1 p (by rw [hn1] at a; omega) (by rw [hn1] at b; omega)
    have hm2' : ∀ p, (e.x x2).toNat ≤ p → p < (e.x x2).toNat + 16 * (k + 1) → e.mem p = src p := by
      intro p a b; rw [hmem, storeVec4_outside _ _ p _ (by rw [hn2] at a b; omega)]
      exact hm2 p (by rw [hn2] at a; omega) (by rw [hn2] at b; omega)
    have hm3' : ∀ p, (e.x x3).toNat ≤ p → p < (e.x x3).toNat + 16 * (k + 1) → e.mem p = src p := by
      intro p a b; rw [hmem, storeVec4_outside _ _ p _ (by rw [hn3] at a b; omega)]
      exact hm3 p (by rw [hn3] at a; omega) (by rw [hn3] at b; omega)
    obtain ⟨sFinal, hrun, hrx', hmem'⟩ :=
      loop_run c invRms src (k + 1) e (by omega) (by omega) (by rw [he4, hsub])
        he_v4 he_v5 (by rw [hn0]; omega) (by rw [hn1]; omega) (by rw [hn2]; omega) (by rw [hn3]; omega)
        hm1' hm2' hm3' (by rw [hn0, hn1]; omega) (by rw [hn0, hn2]; omega) (by rw [hn0, hn3]; omega)
    refine ⟨sFinal, ?_, ?_, ?_⟩
    · apply Run.bne decode_loop
      rw [he]; simp only [hzfF, Bool.not_false, ↓reduceIte]
      exact hrun
    · intro r a0 a1 a2 a3 a4; rw [hrx' r a0 a1 a2 a3 a4, hrx r a0 a1 a2 a3 a4]
    · rw [hmem', hn0, hn1, hn2, hn3, hmem, h1, h2, h3]; rfl

/-- Modeled execution of the 56 bytes of `as_if_rmsnorm_bwd_neon_loop`:
termination, preserved registers, memory frame and every stored lane. -/
theorem neon_rmsnorm_bwd_correct (s : State) (n : Nat)
    (hn   : n < 2 ^ 64)
    (hx4  : s.x x4 = BitVec.ofNat 64 n)
    (h0b  : (s.x x0).toNat + 16 * n < 2 ^ 64)
    (h1b  : (s.x x1).toNat + 16 * n < 2 ^ 64)
    (h2b  : (s.x x2).toNat + 16 * n < 2 ^ 64)
    (h3b  : (s.x x3).toNat + 16 * n < 2 ^ 64)
    (hd01 : (s.x x0).toNat + 16 * n ≤ (s.x x1).toNat ∨ (s.x x1).toNat + 16 * n ≤ (s.x x0).toNat)
    (hd02 : (s.x x0).toNat + 16 * n ≤ (s.x x2).toNat ∨ (s.x x2).toNat + 16 * n ≤ (s.x x0).toNat)
    (hd03 : (s.x x0).toNat + 16 * n ≤ (s.x x3).toNat ∨ (s.x x3).toNat + 16 * n ≤ (s.x x0).toNat) :
    let c      := s.v v0 ⟨0, by decide⟩
    let invRms := s.v v1 ⟨0, by decide⟩
    ∃ sFinal,
      Run bytes 0 s sFinal ∧
      (∀ r : XReg, r ≠ x0 → r ≠ x1 → r ≠ x2 → r ≠ x3 → r ≠ x4 → sFinal.x r = s.x r) ∧
      (∀ k < n, ∀ i : Fin 4,
        loadVec4 sFinal.mem ((s.x x0).toNat + 16 * k) i =
          rmsNormBwdNeon c invRms
            (loadVec4 s.mem ((s.x x1).toNat + 16 * k) i)
            (loadVec4 s.mem ((s.x x2).toNat + 16 * k) i)
            (loadVec4 s.mem ((s.x x3).toNat + 16 * k) i)) ∧
      (∀ p, (p < (s.x x0).toNat ∨ (s.x x0).toNat + 16 * n ≤ p) →
        sFinal.mem p = s.mem p) := by
  dsimp only
  let c      := s.v v0 ⟨0, by decide⟩
  let invRms := s.v v1 ⟨0, by decide⟩
  cases n with
  | zero =>
    refine ⟨s, ?_, fun _ _ _ _ _ _ => rfl, fun _ hk => by omega, fun _ _ => rfl⟩
    apply Run.cbz decode_entry
    have hcbz : (s.x x4 == 0#64) = true := by rw [hx4]; decide
    simp only [eval, List.foldl_nil, hcbz, ↓reduceIte]
    exact Run.ret decode_done
  | succ m =>
    have hcbz : (s.x x4 == 0#64) = false := by
      rw [hx4]; simp only [beq_eq_false_iff_ne, ne_eq]
      intro h0; have htn := congrArg BitVec.toNat h0; simp only [BitVec.toNat_ofNat] at htn; omega
    let sProl : State := eval s [.dup4s v4 v0, .dup4s v5 v1]
    have hsProl_eq : eval s opsEntry = eval sProl opsLoop := by simp [sProl, opsEntry, eval]
    have hsp_v4 : sProl.v v4 = (fun _ => c) := by simp [sProl, eval, step, State.setV, v0, v1, v4, v5, c]
    have hsp_v5 : sProl.v v5 = (fun _ => invRms) := by simp [sProl, eval, step, State.setV, v0, v1, v4, v5, invRms]
    have hsp_x : ∀ r, sProl.x r = s.x r := by intro r; simp [sProl, eval, step, State.setV]
    have hsp_mem : sProl.mem = s.mem := by simp [sProl, eval, step, State.setV]
    have hsum := loop_step_summary sProl c invRms hsp_v4 hsp_v5
    generalize he : eval sProl opsLoop = e at hsum
    obtain ⟨he0, he1, he2, he3, he4, hrx, he_v4, he_v5, hmem, hzf⟩ := hsum
    cases m with
    | zero =>
      have hzfT : e.zf = true := by rw [hzf, hsp_x x4, hx4]; decide
      refine ⟨e, ?_, ?_, ?_, ?_⟩
      · apply Run.cbz decode_entry
        simp only [eval, List.foldl_nil, hcbz, Bool.false_eq_true, ↓reduceIte]
        apply Run.bne decode_prol
        rw [hsProl_eq, he]; simp only [hzfT, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact Run.ret decode_done
      · intro r a0 a1 a2 a3 a4; rw [hrx r a0 a1 a2 a3 a4, hsp_x r]
      · intro k hk i
        have hk0 : k = 0 := by omega
        subst hk0
        simp only [hmem, hsp_x, hsp_mem, Nat.mul_zero, Nat.add_zero]
        rw [loadVec4_storeVec4_same]; rfl
      · intro p hp; simp only [hmem, hsp_x, hsp_mem]; exact storeVec4_outside _ _ p _ (by omega)
    | succ m' =>
      have hsub : sProl.x x4 - BitVec.ofNat 64 1 = BitVec.ofNat 64 (m' + 1) := by
        rw [hsp_x x4, hx4]; exact sub1_toNat (m' + 1) hn
      have hzfF : e.zf = false := by
        rw [hzf, hsub]; simp only [beq_eq_false_iff_ne, ne_eq]
        intro h0; have htn := congrArg BitVec.toNat h0; simp only [BitVec.toNat_ofNat] at htn; omega
      have hn0 : (e.x x0).toNat = (s.x x0).toNat + 16 := by rw [he0, hsp_x]; exact add16_toNat _ (by omega)
      have hn1 : (e.x x1).toNat = (s.x x1).toNat + 16 := by rw [he1, hsp_x]; exact add16_toNat _ (by omega)
      have hn2 : (e.x x2).toNat = (s.x x2).toNat + 16 := by rw [he2, hsp_x]; exact add16_toNat _ (by omega)
      have hn3 : (e.x x3).toNat = (s.x x3).toNat + 16 := by rw [he3, hsp_x]; exact add16_toNat _ (by omega)
      have hm1' : ∀ p, (e.x x1).toNat ≤ p → p < (e.x x1).toNat + 16 * (m' + 1) → e.mem p = s.mem p := by
        intro p a b; simp only [hmem, hsp_x, hsp_mem]
        exact storeVec4_outside _ _ p _ (by rw [hn1] at a b; omega)
      have hm2' : ∀ p, (e.x x2).toNat ≤ p → p < (e.x x2).toNat + 16 * (m' + 1) → e.mem p = s.mem p := by
        intro p a b; simp only [hmem, hsp_x, hsp_mem]
        exact storeVec4_outside _ _ p _ (by rw [hn2] at a b; omega)
      have hm3' : ∀ p, (e.x x3).toNat ≤ p → p < (e.x x3).toNat + 16 * (m' + 1) → e.mem p = s.mem p := by
        intro p a b; simp only [hmem, hsp_x, hsp_mem]
        exact storeVec4_outside _ _ p _ (by rw [hn3] at a b; omega)
      obtain ⟨sFinal, hrun12, hrx', hmem'⟩ :=
        loop_run c invRms s.mem (m' + 1) e (by omega) (by omega) (by rw [he4, hsub])
          he_v4 he_v5 (by rw [hn0]; omega) (by rw [hn1]; omega) (by rw [hn2]; omega) (by rw [hn3]; omega)
          hm1' hm2' hm3' (by rw [hn0, hn1]; omega) (by rw [hn0, hn2]; omega) (by rw [hn0, hn3]; omega)
      have hmem_full : sFinal.mem = rmsNormBwdMemNeon c invRms s.mem (m' + 2)
          (s.x x0).toNat (s.x x1).toNat (s.x x2).toNat (s.x x3).toNat s.mem := by
        rw [hmem', hn0, hn1, hn2, hn3, hmem, hsp_x, hsp_mem]; rfl
      refine ⟨sFinal, ?_, ?_, ?_, ?_⟩
      · apply Run.cbz decode_entry
        simp only [eval, List.foldl_nil, hcbz, Bool.false_eq_true, ↓reduceIte]
        apply Run.bne decode_prol
        rw [hsProl_eq, he]; simp only [hzfF, Bool.not_false, ↓reduceIte]
        exact hrun12
      · intro r a0 a1 a2 a3 a4; rw [hrx' r a0 a1 a2 a3 a4, hrx r a0 a1 a2 a3 a4, hsp_x r]
      · intro k hk i; rw [hmem_full]; exact rmsNormBwdMemNeon_read c invRms s.mem (m' + 2) _ _ _ _ s.mem k hk i
      · intro p hp; rw [hmem_full]; exact rmsNormBwdMemNeon_outside c invRms s.mem (m' + 2) _ _ _ _ s.mem p hp

/-- The NEON and x86 lane functions agree under the listed finiteness
hypotheses. -/
theorem neon_rmsnorm_bwd_eq_avx512 (c invRms dy g x : DWord)
    (hc   : EFTDot2NEON.isFinite32 c)
    (hinv : EFTDot2NEON.isFinite32 invRms)
    (hdy  : EFTDot2NEON.isFinite32 dy)
    (hg   : EFTDot2NEON.isFinite32 g)
    (hx   : EFTDot2NEON.isFinite32 x)
    (hp1  : EFTDot2NEON.isFinite32 (fmul32 dy g))
    (hp2  : EFTDot2NEON.isFinite32 (fmul32 x c))
    (hd   : EFTDot2NEON.isFinite32 (fsub32 (fmul32 dy g) (fmul32 x c))) :
    rmsNormBwdNeon c invRms dy g x = AsIf.X86.RMSNormBwd.rmsNormBwdX86 c invRms dy g x := by
  unfold rmsNormBwdNeon AsIf.X86.RMSNormBwd.rmsNormBwdX86
  have m1 := EFTDot2NEON.fmul32_eq_x86 dy g hdy hg
  have m2 := EFTDot2NEON.fmul32_eq_x86 x c hx hc
  have s0 := EFTDot2NEON.fsub32_eq_x86 (fmul32 dy g) (fmul32 x c) hp1 hp2
  have m3 := EFTDot2NEON.fmul32_eq_x86 (fsub32 (fmul32 dy g) (fmul32 x c)) invRms hd hinv
  simp only [AsIf.X86.ISA.fpBin32] at m1 m2 s0 m3
  rw [← m1, ← m2, ← s0, ← m3]

end AsIf.AArch64.RMSNormBwdNEON
