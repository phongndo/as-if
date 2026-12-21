import AsIf.AArch64.EFTDot2NEON
import AsIf.X86.LayerNormBwd

/-!
LayerNorm backward step `((g - c1) - xhat * c2) * inv_std`, a loop over
four-lane vectors: the 56 bytes of `as_if_layernorm_bwd_neon_loop`
(`kernels/aarch64/layernorm_bwd_neon.S`).

`neon_layernorm_bwd_correct` assumes nonwrapping buffers and the listed
aliasing conditions, and covers any vector count below 2^64: termination,
preserved registers, memory outside the outputs and every stored lane.

`neon_layernorm_bwd_eq_avx512` equates the lane arithmetic with the x86 model
when the listed inputs and intermediate results are finite.
-/

namespace AsIf.AArch64.LayerNormBwdNEON

open AsIf AsIf.AArch64.ISA

/-- Exact 56-byte `.text` of `as_if_layernorm_bwd_neon_loop`
(`kernels/aarch64/layernorm_bwd_neon.S`,
SHA-256 `92173e20a1c98b2e759ede3339df17dd3a1e36945dbdd53e82cfffed49fd6332`). -/
def bytes : List Byte :=
  [ 0xa3, 0x01, 0x00, 0xb4, 0x03, 0x04, 0x04, 0x4e, 0x24, 0x04, 0x04, 0x4e,
    0x45, 0x04, 0x04, 0x4e, 0x20, 0x04, 0xc1, 0x3c, 0x41, 0x04, 0xc1, 0x3c,
    0x00, 0xd4, 0xa3, 0x4e, 0x21, 0xdc, 0x24, 0x6e, 0x00, 0xd4, 0xa1, 0x4e,
    0x00, 0xdc, 0x25, 0x6e, 0x00, 0x04, 0x81, 0x3c, 0x63, 0x04, 0x00, 0xf1,
    0x01, 0xff, 0xff, 0x54, 0xc0, 0x03, 0x5f, 0xd6 ]

private abbrev x0 : XReg := ⟨0, by decide⟩
private abbrev x1 : XReg := ⟨1, by decide⟩
private abbrev x2 : XReg := ⟨2, by decide⟩
private abbrev x3 : XReg := ⟨3, by decide⟩
private abbrev v0 : VReg := ⟨0, by decide⟩
private abbrev v1 : VReg := ⟨1, by decide⟩
private abbrev v2 : VReg := ⟨2, by decide⟩
private abbrev v3 : VReg := ⟨3, by decide⟩
private abbrev v4 : VReg := ⟨4, by decide⟩
private abbrev v5 : VReg := ⟨5, by decide⟩

private def opsLoop : List Instr :=
  [ .ldrQPost16 v0 x1,
    .ldrQPost16 v1 x2,
    .fsub4s v0 v0 v3,
    .fmul4s v1 v1 v4,
    .fsub4s v0 v0 v1,
    .fmul4s v0 v0 v5,
    .strQPost16 v0 x0,
    .subsX1 x3 x3 ]

private def opsEntry : List Instr :=
  .dup4s v3 v0 :: .dup4s v4 v1 :: .dup4s v5 v2 :: opsLoop

theorem decode_entry : decodeAt bytes 0  = some ([],       .cbz x3 52 4) := by decide +kernel
theorem decode_prol  : decodeAt bytes 4  = some (opsEntry, .bne 16 52)   := by decide +kernel
theorem decode_loop  : decodeAt bytes 16 = some (opsLoop,  .bne 16 52)   := by decide +kernel
theorem decode_done  : decodeAt bytes 52 = some ([],       .ret)         := by decide +kernel

/-- Lane function of the NEON leaf. Every operation is rounded separately. -/
def layerNormBwdNeon (c1 c2 invStd g xhat : DWord) : DWord :=
  fmul32 (fsub32 (fsub32 g c1) (fmul32 xhat c2)) invStd

def layerNormBwdVec4 (c1 c2 invStd : DWord) (vg vx : Vec4) : Vec4 :=
  fun i => layerNormBwdNeon c1 c2 invStd (vg i) (vx i)

def layerNormBwdMemNeon (c1 c2 invStd : DWord) (src : Memory) :
    Nat → Nat → Nat → Nat → Memory → Memory
  | 0, _, _, _, mem => mem
  | n + 1, pdx, pg, px, mem =>
    let out := layerNormBwdVec4 c1 c2 invStd (loadVec4 src pg) (loadVec4 src px)
    layerNormBwdMemNeon c1 c2 invStd src n (pdx + 16) (pg + 16) (px + 16) (storeVec4 mem pdx out)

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

private theorem layerNormBwdMemNeon_outside (c1 c2 invStd : DWord) (src : Memory) :
    ∀ n pdx pg px m p,
      (p < pdx ∨ pdx + 16 * n ≤ p) →
      layerNormBwdMemNeon c1 c2 invStd src n pdx pg px m p = m p
  | 0, _, _, _, _, _, _ => rfl
  | n + 1, pdx, pg, px, m, p, hp => by
    simp only [layerNormBwdMemNeon]
    rw [layerNormBwdMemNeon_outside c1 c2 invStd src n (pdx + 16) (pg + 16) (px + 16) _ p (by omega)]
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

private theorem layerNormBwdMemNeon_read (c1 c2 invStd : DWord) (src : Memory) :
    ∀ n pdx pg px m,
      ∀ k < n, ∀ i : Fin 4,
        loadVec4 (layerNormBwdMemNeon c1 c2 invStd src n pdx pg px m) (pdx + 16 * k) i =
          layerNormBwdNeon c1 c2 invStd
            (loadVec4 src (pg + 16 * k) i)
            (loadVec4 src (px + 16 * k) i)
  | 0, _, _, _, _, _, hk, _ => by omega
  | n + 1, pdx, pg, px, m, 0, _, i => by
    simp only [layerNormBwdMemNeon, Nat.mul_zero, Nat.add_zero]
    have hreg : ∀ p, pdx ≤ p → p < pdx + 16 →
        layerNormBwdMemNeon c1 c2 invStd src n (pdx + 16) (pg + 16) (px + 16)
          (storeVec4 m pdx (layerNormBwdVec4 c1 c2 invStd (loadVec4 src pg) (loadVec4 src px))) p =
        storeVec4 m pdx (layerNormBwdVec4 c1 c2 invStd (loadVec4 src pg) (loadVec4 src px)) p :=
      fun p h1 h2 => layerNormBwdMemNeon_outside c1 c2 invStd src n _ _ _ _ p (by omega)
    rw [loadVec4_eq_of_region hreg, loadVec4_storeVec4_same]; rfl
  | n + 1, pdx, pg, px, m, k + 1, hk, i => by
    simp only [layerNormBwdMemNeon]
    have h0 : pdx + 16 * (k + 1) = (pdx + 16) + 16 * k := by omega
    have h1 : pg  + 16 * (k + 1) = (pg  + 16) + 16 * k := by omega
    have h2 : px  + 16 * (k + 1) = (px  + 16) + 16 * k := by omega
    rw [h0, h1, h2]
    exact layerNormBwdMemNeon_read c1 c2 invStd src n (pdx + 16) (pg + 16) (px + 16) _ k (by omega) i

private theorem add16_toNat (a : QWord) (h : a.toNat + 16 < 2 ^ 64) :
    (a + BitVec.ofNat 64 16).toNat = a.toNat + 16 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem sub1_toNat (k : Nat) (_hk : k + 1 < 2 ^ 64) :
    BitVec.ofNat 64 (k + 1) - BitVec.ofNat 64 1 = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem loop_step_summary (s : State) (c1 c2 invStd : DWord)
    (hv3 : s.v v3 = fun _ => c1) (hv4 : s.v v4 = fun _ => c2) (hv5 : s.v v5 = fun _ => invStd) :
    let e := eval s opsLoop
    let out := layerNormBwdVec4 c1 c2 invStd
      (loadVec4 s.mem (s.x x1).toNat) (loadVec4 s.mem (s.x x2).toNat)
    e.x x0 = s.x x0 + BitVec.ofNat 64 16 ∧
    e.x x1 = s.x x1 + BitVec.ofNat 64 16 ∧
    e.x x2 = s.x x2 + BitVec.ofNat 64 16 ∧
    e.x x3 = s.x x3 - BitVec.ofNat 64 1 ∧
    (∀ r : XReg, r ≠ x0 → r ≠ x1 → r ≠ x2 → r ≠ x3 → e.x r = s.x r) ∧
    e.v v3 = (fun _ => c1) ∧
    e.v v4 = (fun _ => c2) ∧
    e.v v5 = (fun _ => invStd) ∧
    e.mem = storeVec4 s.mem (s.x x0).toNat out ∧
    e.zf = (s.x x3 - BitVec.ofNat 64 1 == 0#64) := by
  dsimp only
  simp only [opsLoop, eval, List.foldl_cons, List.foldl_nil, step, State.setV, State.setX]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [x0, x1, x2, x3]
  · simp [x0, x1, x2, x3]
  · simp [x0, x1, x2, x3]
  · simp [x0, x1, x2, x3]
  · intro r hr0 hr1 hr2 hr3
    have h0 : r ≠ 0 := hr0; have h1 : r ≠ 1 := hr1
    simp [h0, h1, hr2, hr3]
  · simp [v0, v1, v3]; exact hv3
  · simp [v0, v1, v4]; exact hv4
  · simp [v0, v1, v5]; exact hv5
  · simp [x0, x1, x2, v0, v1, v3, v4, v5]
    have h3 : ∀ i, s.v 3 i = c1 := fun i => congrFun hv3 i
    have h4 : ∀ i, s.v 4 i = c2 := fun i => congrFun hv4 i
    have h5 : ∀ i, s.v 5 i = invStd := fun i => congrFun hv5 i
    congr 1; funext i; simp only [layerNormBwdVec4, layerNormBwdNeon, h3, h4, h5]
  · simp [x0, x1, x2, x3]

private theorem loop_run (c1 c2 invStd : DWord) (src : Memory) :
    ∀ k (s : State),
      k > 0 → k < 2 ^ 64 →
      s.x x3 = BitVec.ofNat 64 k →
      s.v v3 = (fun _ => c1) →
      s.v v4 = (fun _ => c2) →
      s.v v5 = (fun _ => invStd) →
      (s.x x0).toNat + 16 * k < 2 ^ 64 →
      (s.x x1).toNat + 16 * k < 2 ^ 64 →
      (s.x x2).toNat + 16 * k < 2 ^ 64 →
      (∀ p, (s.x x1).toNat ≤ p → p < (s.x x1).toNat + 16 * k → s.mem p = src p) →
      (∀ p, (s.x x2).toNat ≤ p → p < (s.x x2).toNat + 16 * k → s.mem p = src p) →
      ((s.x x0).toNat + 16 * k ≤ (s.x x1).toNat ∨ (s.x x1).toNat + 16 * k ≤ (s.x x0).toNat) →
      ((s.x x0).toNat + 16 * k ≤ (s.x x2).toNat ∨ (s.x x2).toNat + 16 * k ≤ (s.x x0).toNat) →
      ∃ sFinal,
        Run bytes 16 s sFinal ∧
        (∀ r : XReg, r ≠ x0 → r ≠ x1 → r ≠ x2 → r ≠ x3 → sFinal.x r = s.x r) ∧
        sFinal.mem = layerNormBwdMemNeon c1 c2 invStd src k (s.x x0).toNat (s.x x1).toNat (s.x x2).toNat s.mem
  | 0, _, hk, _, _, _, _, _, _, _, _, _, _, _, _ => by omega
  | 1, s, _, _, hx3, hv3, hv4, hv5, _, _, _, hm1, hm2, _, _ => by
    have hsum := loop_step_summary s c1 c2 invStd hv3 hv4 hv5
    generalize he : eval s opsLoop = e at hsum
    obtain ⟨_, _, _, _, hrx, _, _, _, hmem, hzf⟩ := hsum
    have hzfT : e.zf = true := by rw [hzf, hx3]; decide
    have h1 : loadVec4 s.mem (s.x x1).toNat = loadVec4 src (s.x x1).toNat :=
      loadVec4_eq_of_region (fun p a b => hm1 p a (by omega))
    have h2 : loadVec4 s.mem (s.x x2).toNat = loadVec4 src (s.x x2).toNat :=
      loadVec4_eq_of_region (fun p a b => hm2 p a (by omega))
    refine ⟨e, ?_, hrx, ?_⟩
    · apply Run.bne decode_loop
      rw [he]; simp only [hzfT, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact Run.ret decode_done
    · rw [hmem, h1, h2]; rfl
  | k + 2, s, _, hk, hx3, hv3, hv4, hv5, h0b, h1b, h2b, hm1, hm2, hd01, hd02 => by
    have hsum := loop_step_summary s c1 c2 invStd hv3 hv4 hv5
    generalize he : eval s opsLoop = e at hsum
    obtain ⟨he0, he1, he2, he3, hrx, he_v3, he_v4, he_v5, hmem, hzf⟩ := hsum
    have hsub : s.x x3 - BitVec.ofNat 64 1 = BitVec.ofNat 64 (k + 1) := by
      rw [hx3]; exact sub1_toNat (k + 1) hk
    have hzfF : e.zf = false := by
      rw [hzf, hsub]; simp only [beq_eq_false_iff_ne, ne_eq]
      intro h0; have htn := congrArg BitVec.toNat h0; simp only [BitVec.toNat_ofNat] at htn; omega
    have hn0 : (e.x x0).toNat = (s.x x0).toNat + 16 := by rw [he0]; exact add16_toNat _ (by omega)
    have hn1 : (e.x x1).toNat = (s.x x1).toNat + 16 := by rw [he1]; exact add16_toNat _ (by omega)
    have hn2 : (e.x x2).toNat = (s.x x2).toNat + 16 := by rw [he2]; exact add16_toNat _ (by omega)
    have h1 : loadVec4 s.mem (s.x x1).toNat = loadVec4 src (s.x x1).toNat :=
      loadVec4_eq_of_region (fun p a b => hm1 p a (by omega))
    have h2 : loadVec4 s.mem (s.x x2).toNat = loadVec4 src (s.x x2).toNat :=
      loadVec4_eq_of_region (fun p a b => hm2 p a (by omega))
    have hm1' : ∀ p, (e.x x1).toNat ≤ p → p < (e.x x1).toNat + 16 * (k + 1) → e.mem p = src p := by
      intro p a b; rw [hmem, storeVec4_outside _ _ p _ (by rw [hn1] at a b; omega)]
      exact hm1 p (by rw [hn1] at a; omega) (by rw [hn1] at b; omega)
    have hm2' : ∀ p, (e.x x2).toNat ≤ p → p < (e.x x2).toNat + 16 * (k + 1) → e.mem p = src p := by
      intro p a b; rw [hmem, storeVec4_outside _ _ p _ (by rw [hn2] at a b; omega)]
      exact hm2 p (by rw [hn2] at a; omega) (by rw [hn2] at b; omega)
    obtain ⟨sFinal, hrun, hrx', hmem'⟩ :=
      loop_run c1 c2 invStd src (k + 1) e (by omega) (by omega) (by rw [he3, hsub])
        he_v3 he_v4 he_v5 (by rw [hn0]; omega) (by rw [hn1]; omega) (by rw [hn2]; omega)
        hm1' hm2' (by rw [hn0, hn1]; omega) (by rw [hn0, hn2]; omega)
    refine ⟨sFinal, ?_, ?_, ?_⟩
    · apply Run.bne decode_loop
      rw [he]; simp only [hzfF, Bool.not_false, ↓reduceIte]
      exact hrun
    · intro r a0 a1 a2 a3; rw [hrx' r a0 a1 a2 a3, hrx r a0 a1 a2 a3]
    · rw [hmem', hn0, hn1, hn2, hmem, h1, h2]; rfl

/-- Modeled execution of the 56 bytes of `as_if_layernorm_bwd_neon_loop`:
termination, preserved registers, memory frame and every stored lane. -/
theorem neon_layernorm_bwd_correct (s : State) (n : Nat)
    (hn   : n < 2 ^ 64)
    (hx3  : s.x x3 = BitVec.ofNat 64 n)
    (h0b  : (s.x x0).toNat + 16 * n < 2 ^ 64)
    (h1b  : (s.x x1).toNat + 16 * n < 2 ^ 64)
    (h2b  : (s.x x2).toNat + 16 * n < 2 ^ 64)
    (hd01 : (s.x x0).toNat + 16 * n ≤ (s.x x1).toNat ∨ (s.x x1).toNat + 16 * n ≤ (s.x x0).toNat)
    (hd02 : (s.x x0).toNat + 16 * n ≤ (s.x x2).toNat ∨ (s.x x2).toNat + 16 * n ≤ (s.x x0).toNat) :
    let c1     := s.v v0 ⟨0, by decide⟩
    let c2     := s.v v1 ⟨0, by decide⟩
    let invStd := s.v v2 ⟨0, by decide⟩
    ∃ sFinal,
      Run bytes 0 s sFinal ∧
      (∀ r : XReg, r ≠ x0 → r ≠ x1 → r ≠ x2 → r ≠ x3 → sFinal.x r = s.x r) ∧
      (∀ k < n, ∀ i : Fin 4,
        loadVec4 sFinal.mem ((s.x x0).toNat + 16 * k) i =
          layerNormBwdNeon c1 c2 invStd
            (loadVec4 s.mem ((s.x x1).toNat + 16 * k) i)
            (loadVec4 s.mem ((s.x x2).toNat + 16 * k) i)) ∧
      (∀ p, (p < (s.x x0).toNat ∨ (s.x x0).toNat + 16 * n ≤ p) →
        sFinal.mem p = s.mem p) := by
  dsimp only
  let c1     := s.v v0 ⟨0, by decide⟩
  let c2     := s.v v1 ⟨0, by decide⟩
  let invStd := s.v v2 ⟨0, by decide⟩
  cases n with
  | zero =>
    refine ⟨s, ?_, fun _ _ _ _ _ => rfl, fun _ hk => by omega, fun _ _ => rfl⟩
    apply Run.cbz decode_entry
    have hcbz : (s.x x3 == 0#64) = true := by rw [hx3]; decide
    simp only [eval, List.foldl_nil, hcbz, ↓reduceIte]
    exact Run.ret decode_done
  | succ m =>
    have hcbz : (s.x x3 == 0#64) = false := by
      rw [hx3]; simp only [beq_eq_false_iff_ne, ne_eq]
      intro h0; have htn := congrArg BitVec.toNat h0; simp only [BitVec.toNat_ofNat] at htn; omega
    let sProl : State := eval s [.dup4s v3 v0, .dup4s v4 v1, .dup4s v5 v2]
    have hsProl_eq : eval s opsEntry = eval sProl opsLoop := by simp [sProl, opsEntry, eval]
    have hsp_v3 : sProl.v v3 = (fun _ => c1) := by simp [sProl, eval, step, State.setV, v0, v1, v2, v3, v4, v5, c1]
    have hsp_v4 : sProl.v v4 = (fun _ => c2) := by simp [sProl, eval, step, State.setV, v0, v1, v2, v3, v4, v5, c2]
    have hsp_v5 : sProl.v v5 = (fun _ => invStd) := by simp [sProl, eval, step, State.setV, v0, v1, v2, v3, v4, v5, invStd]
    have hsp_x : ∀ r, sProl.x r = s.x r := by intro r; simp [sProl, eval, step, State.setV]
    have hsp_mem : sProl.mem = s.mem := by simp [sProl, eval, step, State.setV]
    have hsum := loop_step_summary sProl c1 c2 invStd hsp_v3 hsp_v4 hsp_v5
    generalize he : eval sProl opsLoop = e at hsum
    obtain ⟨he0, he1, he2, he3, hrx, he_v3, he_v4, he_v5, hmem, hzf⟩ := hsum
    cases m with
    | zero =>
      have hzfT : e.zf = true := by rw [hzf, hsp_x x3, hx3]; decide
      refine ⟨e, ?_, ?_, ?_, ?_⟩
      · apply Run.cbz decode_entry
        simp only [eval, List.foldl_nil, hcbz, Bool.false_eq_true, ↓reduceIte]
        apply Run.bne decode_prol
        rw [hsProl_eq, he]; simp only [hzfT, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact Run.ret decode_done
      · intro r a0 a1 a2 a3; rw [hrx r a0 a1 a2 a3, hsp_x r]
      · intro k hk i
        have hk0 : k = 0 := by omega
        subst hk0
        simp only [hmem, hsp_x, hsp_mem, Nat.mul_zero, Nat.add_zero]
        rw [loadVec4_storeVec4_same]; rfl
      · intro p hp; simp only [hmem, hsp_x, hsp_mem]; exact storeVec4_outside _ _ p _ (by omega)
    | succ m' =>
      have hsub : sProl.x x3 - BitVec.ofNat 64 1 = BitVec.ofNat 64 (m' + 1) := by
        rw [hsp_x x3, hx3]; exact sub1_toNat (m' + 1) hn
      have hzfF : e.zf = false := by
        rw [hzf, hsub]; simp only [beq_eq_false_iff_ne, ne_eq]
        intro h0; have htn := congrArg BitVec.toNat h0; simp only [BitVec.toNat_ofNat] at htn; omega
      have hn0 : (e.x x0).toNat = (s.x x0).toNat + 16 := by rw [he0, hsp_x]; exact add16_toNat _ (by omega)
      have hn1 : (e.x x1).toNat = (s.x x1).toNat + 16 := by rw [he1, hsp_x]; exact add16_toNat _ (by omega)
      have hn2 : (e.x x2).toNat = (s.x x2).toNat + 16 := by rw [he2, hsp_x]; exact add16_toNat _ (by omega)
      have hm1' : ∀ p, (e.x x1).toNat ≤ p → p < (e.x x1).toNat + 16 * (m' + 1) → e.mem p = s.mem p := by
        intro p a b; simp only [hmem, hsp_x, hsp_mem]
        exact storeVec4_outside _ _ p _ (by rw [hn1] at a b; omega)
      have hm2' : ∀ p, (e.x x2).toNat ≤ p → p < (e.x x2).toNat + 16 * (m' + 1) → e.mem p = s.mem p := by
        intro p a b; simp only [hmem, hsp_x, hsp_mem]
        exact storeVec4_outside _ _ p _ (by rw [hn2] at a b; omega)
      obtain ⟨sFinal, hrun16, hrx', hmem'⟩ :=
        loop_run c1 c2 invStd s.mem (m' + 1) e (by omega) (by omega) (by rw [he3, hsub])
          he_v3 he_v4 he_v5 (by rw [hn0]; omega) (by rw [hn1]; omega) (by rw [hn2]; omega)
          hm1' hm2' (by rw [hn0, hn1]; omega) (by rw [hn0, hn2]; omega)
      have hmem_full : sFinal.mem = layerNormBwdMemNeon c1 c2 invStd s.mem (m' + 2)
          (s.x x0).toNat (s.x x1).toNat (s.x x2).toNat s.mem := by
        rw [hmem', hn0, hn1, hn2, hmem, hsp_x, hsp_mem]; rfl
      refine ⟨sFinal, ?_, ?_, ?_, ?_⟩
      · apply Run.cbz decode_entry
        simp only [eval, List.foldl_nil, hcbz, Bool.false_eq_true, ↓reduceIte]
        apply Run.bne decode_prol
        rw [hsProl_eq, he]; simp only [hzfF, Bool.not_false, ↓reduceIte]
        exact hrun16
      · intro r a0 a1 a2 a3; rw [hrx' r a0 a1 a2 a3, hrx r a0 a1 a2 a3, hsp_x r]
      · intro k hk i; rw [hmem_full]; exact layerNormBwdMemNeon_read c1 c2 invStd s.mem (m' + 2) _ _ _ s.mem k hk i
      · intro p hp; rw [hmem_full]; exact layerNormBwdMemNeon_outside c1 c2 invStd s.mem (m' + 2) _ _ _ s.mem p hp

/-- The NEON and x86 lane functions agree under the listed finiteness
hypotheses. -/
theorem neon_layernorm_bwd_eq_avx512 (c1 c2 invStd g xhat : DWord)
    (hc1  : EFTDot2NEON.isFinite32 c1)
    (hc2  : EFTDot2NEON.isFinite32 c2)
    (hinv : EFTDot2NEON.isFinite32 invStd)
    (hg   : EFTDot2NEON.isFinite32 g)
    (hx   : EFTDot2NEON.isFinite32 xhat)
    (hs1  : EFTDot2NEON.isFinite32 (fsub32 g c1))
    (hp1  : EFTDot2NEON.isFinite32 (fmul32 xhat c2))
    (hs2  : EFTDot2NEON.isFinite32 (fsub32 (fsub32 g c1) (fmul32 xhat c2))) :
    layerNormBwdNeon c1 c2 invStd g xhat = AsIf.X86.LayerNormBwd.layerNormBwdX86 c1 c2 invStd g xhat := by
  unfold layerNormBwdNeon AsIf.X86.LayerNormBwd.layerNormBwdX86
  have d1 := EFTDot2NEON.fsub32_eq_x86 g c1 hg hc1
  have m1 := EFTDot2NEON.fmul32_eq_x86 xhat c2 hx hc2
  have d2 := EFTDot2NEON.fsub32_eq_x86 (fsub32 g c1) (fmul32 xhat c2) hs1 hp1
  have m2 := EFTDot2NEON.fmul32_eq_x86 (fsub32 (fsub32 g c1) (fmul32 xhat c2)) invStd hs2 hinv
  simp only [AsIf.X86.ISA.fpBin32] at d1 m1 d2 m2
  rw [← d1, ← m1, ← d2, ← m2]

end AsIf.AArch64.LayerNormBwdNEON
