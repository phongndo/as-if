import AsIf.AArch64.EFTDot2NEON
import AsIf.X86.CompSGD

/-!
SGD step with a TwoSum compensation term, a loop over four-lane vectors: the
72 bytes of `as_if_comp_sgd_neon_loop` (`kernels/aarch64/comp_sgd_neon.S`).

`comp_sgd_neon_loop_correct` assumes nonwrapping buffers and the listed
aliasing conditions, and covers any vector count below 2^64: termination,
preserved registers, memory outside the outputs and every stored lane.

`neon_comp_sgd_eq_avx512` equates the lane arithmetic with the x86 model when
the listed inputs and intermediate results are finite.
-/

namespace AsIf.AArch64.CompSGDNEON

open AsIf AsIf.AArch64.ISA

/-- Exact 72-byte `.text` of `as_if_comp_sgd_neon_loop`
(`kernels/aarch64/comp_sgd_neon.S`,
SHA-256 `23554b16ceb7847e46022f16d483edaa3425f81be10960f0caf7cddbe70947fd`). -/
def bytes : List Byte :=
  [ 0x23, 0x02, 0x00, 0xb4, 0x07, 0x04, 0x04, 0x4e, 0x00, 0x00, 0xc0, 0x3d,
    0x21, 0x00, 0xc0, 0x3d, 0x42, 0x04, 0xc1, 0x3c, 0xe2, 0xdc, 0x22, 0x6e,
    0x42, 0xd4, 0x21, 0x4e, 0x03, 0xd4, 0x22, 0x4e, 0x64, 0xd4, 0xa0, 0x4e,
    0x65, 0xd4, 0xa4, 0x4e, 0x00, 0xd4, 0xa5, 0x4e, 0x42, 0xd4, 0xa4, 0x4e,
    0x00, 0xd4, 0x22, 0x4e, 0x03, 0x04, 0x81, 0x3c, 0x20, 0x04, 0x81, 0x3c,
    0x63, 0x04, 0x00, 0xf1, 0x41, 0xfe, 0xff, 0x54, 0xc0, 0x03, 0x5f, 0xd6 ]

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
private abbrev v7 : VReg := ⟨7, by decide⟩

private def opsLoop : List Instr :=
  [ .ldrQ v0 x0,
    .ldrQ v1 x1,
    .ldrQPost16 v2 x2,
    .fmul4s v2 v7 v2,
    .fadd4s v2 v2 v1,
    .fadd4s v3 v0 v2,
    .fsub4s v4 v3 v0,
    .fsub4s v5 v3 v4,
    .fsub4s v0 v0 v5,
    .fsub4s v2 v2 v4,
    .fadd4s v0 v0 v2,
    .strQPost16 v3 x0,
    .strQPost16 v0 x1,
    .subsX1 x3 x3 ]

private def opsEntry : List Instr :=
  .dup4s v7 v0 :: opsLoop

theorem decode_entry : decodeAt bytes 0  = some ([],       .cbz x3 68 4) := by decide +kernel
theorem decode_prol  : decodeAt bytes 4  = some (opsEntry, .bne 8 68)    := by decide +kernel
theorem decode_loop  : decodeAt bytes 8  = some (opsLoop,  .bne 8 68)    := by decide +kernel
theorem decode_done  : decodeAt bytes 68 = some ([],       .ret)         := by decide +kernel

/-- Lane function of the NEON leaf. Every operation is rounded separately. -/
def compSgdLaneNeon (negLr w c g : DWord) : DWord × DWord :=
  let delta := fmul32 negLr g
  let y     := fadd32 delta c
  let wNew  := fadd32 w y
  let v     := fsub32 wNew w
  let wEff  := fsub32 wNew v
  let dw    := fsub32 w wEff
  let dy    := fsub32 y v
  let e     := fadd32 dw dy
  (wNew, e)

def compSgdVec4W (negLr : DWord) (vw vc vg : Vec4) : Vec4 :=
  fun i => (compSgdLaneNeon negLr (vw i) (vc i) (vg i)).1

def compSgdVec4C (negLr : DWord) (vw vc vg : Vec4) : Vec4 :=
  fun i => (compSgdLaneNeon negLr (vw i) (vc i) (vg i)).2

def compSgdMemNeon (negLr : DWord) (src : Memory) : Nat → Nat → Nat → Nat → Memory → Memory
  | 0, _, _, _, m => m
  | n + 1, pw, pc, pg, m =>
    let vw := loadVec4 src pw
    let vc := loadVec4 src pc
    let vg := loadVec4 src pg
    let m1 := storeVec4 m  pw (compSgdVec4W negLr vw vc vg)
    let m2 := storeVec4 m1 pc (compSgdVec4C negLr vw vc vg)
    compSgdMemNeon negLr src n (pw + 16) (pc + 16) (pg + 16) m2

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

private theorem compSgdMemNeon_outside (negLr : DWord) (src : Memory) :
    ∀ n pw pc pg m p,
      (p < pw ∨ pw + 16 * n ≤ p) →
      (p < pc ∨ pc + 16 * n ≤ p) →
      compSgdMemNeon negLr src n pw pc pg m p = m p
  | 0, _, _, _, _, _, _, _ => rfl
  | n + 1, pw, pc, pg, m, p, hpw, hpc => by
    simp only [compSgdMemNeon]
    rw [compSgdMemNeon_outside negLr src n (pw + 16) (pc + 16) (pg + 16) _ p (by omega) (by omega)]
    rw [storeVec4_outside _ pc p _ (by omega), storeVec4_outside _ pw p _ (by omega)]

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

private theorem readD_writeD_same (m : Memory) (base : Nat) (v : DWord) :
    readD (writeD m base v) base = v := by
  apply BitVec.eq_of_toNat_eq
  unfold readD writeD
  simp
  have hv : v.toNat < 2 ^ 32 := v.isLt
  omega

private theorem readD_writeD_disjoint (m : Memory) (base p : Nat) (v : DWord)
    (h : p + 4 ≤ base ∨ base + 4 ≤ p) :
    readD (writeD m base v) p = readD m p := by
  unfold readD
  rw [writeD_outside _ _ _ _ (by omega), writeD_outside _ _ _ _ (by omega),
      writeD_outside _ _ _ _ (by omega), writeD_outside _ _ _ _ (by omega)]

private theorem loadVec4_storeVec4_same (m : Memory) (base : Nat) (v : Vec4) :
    loadVec4 (storeVec4 m base v) base = v := by
  funext i
  match i with
  | ⟨0, _⟩ =>
    simp only [loadVec4, storeVec4, Nat.mul_zero, Nat.add_zero]
    rw [readD_writeD_disjoint _ _ _ _ (by omega), readD_writeD_disjoint _ _ _ _ (by omega),
        readD_writeD_disjoint _ _ _ _ (by omega), readD_writeD_same]
  | ⟨1, _⟩ =>
    simp only [loadVec4, storeVec4]
    rw [readD_writeD_disjoint _ _ _ _ (by omega), readD_writeD_disjoint _ _ _ _ (by omega),
        readD_writeD_same]
  | ⟨2, _⟩ =>
    simp only [loadVec4, storeVec4]
    rw [readD_writeD_disjoint _ _ _ _ (by omega), readD_writeD_same]
  | ⟨3, _⟩ =>
    simp only [loadVec4, storeVec4]
    rw [readD_writeD_same]

private theorem compSgdMemNeon_read (negLr : DWord) (src : Memory) :
    ∀ n pw pc pg m,
      (pw + 16 * n ≤ pc ∨ pc + 16 * n ≤ pw) →
      ∀ k < n, ∀ i : Fin 4,
        let r := compSgdLaneNeon negLr
          (loadVec4 src (pw + 16 * k) i)
          (loadVec4 src (pc + 16 * k) i)
          (loadVec4 src (pg + 16 * k) i)
        loadVec4 (compSgdMemNeon negLr src n pw pc pg m) (pw + 16 * k) i = r.1 ∧
        loadVec4 (compSgdMemNeon negLr src n pw pc pg m) (pc + 16 * k) i = r.2
  | 0, _, _, _, _, _, _, hk, _ => by omega
  | n + 1, pw, pc, pg, m, hdw, 0, _, i => by
    simp only [compSgdMemNeon, Nat.mul_zero, Nat.add_zero]
    constructor
    · have hreg : ∀ p, pw ≤ p → p < pw + 16 →
          compSgdMemNeon negLr src n (pw + 16) (pc + 16) (pg + 16)
            (storeVec4 (storeVec4 m pw (compSgdVec4W negLr (loadVec4 src pw) (loadVec4 src pc) (loadVec4 src pg)))
                       pc (compSgdVec4C negLr (loadVec4 src pw) (loadVec4 src pc) (loadVec4 src pg))) p =
          storeVec4 m pw (compSgdVec4W negLr (loadVec4 src pw) (loadVec4 src pc) (loadVec4 src pg)) p := by
        intro p h1 h2
        rw [compSgdMemNeon_outside negLr src n _ _ _ _ p (by omega) (by omega)]
        rw [storeVec4_outside _ pc p _ (by omega)]
      rw [loadVec4_eq_of_region hreg, loadVec4_storeVec4_same]
      rfl
    · have hreg : ∀ p, pc ≤ p → p < pc + 16 →
          compSgdMemNeon negLr src n (pw + 16) (pc + 16) (pg + 16)
            (storeVec4 (storeVec4 m pw (compSgdVec4W negLr (loadVec4 src pw) (loadVec4 src pc) (loadVec4 src pg)))
                       pc (compSgdVec4C negLr (loadVec4 src pw) (loadVec4 src pc) (loadVec4 src pg))) p =
          storeVec4 (storeVec4 m pw (compSgdVec4W negLr (loadVec4 src pw) (loadVec4 src pc) (loadVec4 src pg)))
                    pc (compSgdVec4C negLr (loadVec4 src pw) (loadVec4 src pc) (loadVec4 src pg)) p := by
        intro p h1 h2
        exact compSgdMemNeon_outside negLr src n _ _ _ _ p (by omega) (by omega)
      rw [loadVec4_eq_of_region hreg, loadVec4_storeVec4_same]
      rfl
  | n + 1, pw, pc, pg, m, hdw, k + 1, hk, i => by
    simp only [compSgdMemNeon]
    have h1 : pw + 16 * (k + 1) = (pw + 16) + 16 * k := by omega
    have h2 : pc + 16 * (k + 1) = (pc + 16) + 16 * k := by omega
    have h3 : pg + 16 * (k + 1) = (pg + 16) + 16 * k := by omega
    rw [h1, h2, h3]
    exact compSgdMemNeon_read negLr src n (pw + 16) (pc + 16) (pg + 16) _ (by omega) k (by omega) i

private theorem add16_toNat (a : QWord) (h : a.toNat + 16 < 2 ^ 64) :
    (a + BitVec.ofNat 64 16).toNat = a.toNat + 16 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem sub1_toNat (k : Nat) (_hk : k + 1 < 2 ^ 64) :
    BitVec.ofNat 64 (k + 1) - BitVec.ofNat 64 1 = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem loop_step_summary (s : State) (negLr : DWord)
    (hv7 : s.v v7 = fun _ => negLr) :
    let e := eval s opsLoop
    let vw := loadVec4 s.mem (s.x x0).toNat
    let vc := loadVec4 s.mem (s.x x1).toNat
    let vg := loadVec4 s.mem (s.x x2).toNat
    e.x x0 = s.x x0 + BitVec.ofNat 64 16 ∧
    e.x x1 = s.x x1 + BitVec.ofNat 64 16 ∧
    e.x x2 = s.x x2 + BitVec.ofNat 64 16 ∧
    e.x x3 = s.x x3 - BitVec.ofNat 64 1 ∧
    (∀ r : XReg, r ≠ x0 → r ≠ x1 → r ≠ x2 → r ≠ x3 → e.x r = s.x r) ∧
    e.v v7 = (fun _ => negLr) ∧
    e.mem = storeVec4 (storeVec4 s.mem (s.x x0).toNat (compSgdVec4W negLr vw vc vg))
                      (s.x x1).toNat (compSgdVec4C negLr vw vc vg) ∧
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
  · simp [v0, v1, v2, v3, v4, v5, v7]; exact hv7
  · simp [x0, x1, x2, v0, v1, v2, v3, v4, v5, v7]
    have hv7' : ∀ i, s.v 7 i = negLr := fun i => congrFun hv7 i
    congr 1
    · congr 1; funext i; simp only [compSgdVec4W, compSgdLaneNeon, hv7']
    · funext i; simp only [compSgdVec4C, compSgdLaneNeon, hv7']
  · simp [x0, x1, x2, x3]

private theorem loop_run (negLr : DWord) (src : Memory) :
    ∀ k (s : State),
      k > 0 → k < 2 ^ 64 →
      s.x x3 = BitVec.ofNat 64 k →
      s.v v7 = (fun _ => negLr) →
      (s.x x0).toNat + 16 * k < 2 ^ 64 →
      (s.x x1).toNat + 16 * k < 2 ^ 64 →
      (s.x x2).toNat + 16 * k < 2 ^ 64 →
      (∀ p, (s.x x0).toNat ≤ p → p < (s.x x0).toNat + 16 * k → s.mem p = src p) →
      (∀ p, (s.x x1).toNat ≤ p → p < (s.x x1).toNat + 16 * k → s.mem p = src p) →
      (∀ p, (s.x x2).toNat ≤ p → p < (s.x x2).toNat + 16 * k → s.mem p = src p) →
      ((s.x x0).toNat + 16 * k ≤ (s.x x1).toNat ∨ (s.x x1).toNat + 16 * k ≤ (s.x x0).toNat) →
      ((s.x x0).toNat + 16 * k ≤ (s.x x2).toNat ∨ (s.x x2).toNat + 16 * k ≤ (s.x x0).toNat) →
      ((s.x x1).toNat + 16 * k ≤ (s.x x2).toNat ∨ (s.x x2).toNat + 16 * k ≤ (s.x x1).toNat) →
      ∃ sFinal, Run bytes 8 s sFinal ∧
        (∀ r : XReg, r ≠ x0 → r ≠ x1 → r ≠ x2 → r ≠ x3 → sFinal.x r = s.x r) ∧
        sFinal.mem = compSgdMemNeon negLr src k (s.x x0).toNat (s.x x1).toNat (s.x x2).toNat s.mem
  | 0, _, hk, _, _, _, _, _, _, _, _, _, _, _, _ => by omega
  | 1, s, _, _, hx3, hv7, _, _, _, hmw, hmc, hmg, _, _, _ => by
    have hsum := loop_step_summary s negLr hv7
    generalize he : eval s opsLoop = e at hsum
    obtain ⟨_, _, _, _, hrx, _, hmem, hzf⟩ := hsum
    have hzfT : e.zf = true := by rw [hzf, hx3]; decide
    have hldw : loadVec4 s.mem (s.x x0).toNat = loadVec4 src (s.x x0).toNat :=
      loadVec4_eq_of_region (fun p h1 h2 => hmw p h1 (by omega))
    have hldc : loadVec4 s.mem (s.x x1).toNat = loadVec4 src (s.x x1).toNat :=
      loadVec4_eq_of_region (fun p h1 h2 => hmc p h1 (by omega))
    have hldg : loadVec4 s.mem (s.x x2).toNat = loadVec4 src (s.x x2).toNat :=
      loadVec4_eq_of_region (fun p h1 h2 => hmg p h1 (by omega))
    refine ⟨e, ?_, hrx, ?_⟩
    · apply Run.bne decode_loop
      rw [he]
      simp only [hzfT, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact Run.ret decode_done
    · simp only [compSgdMemNeon]
      rw [hmem, hldw, hldc, hldg]
  | k + 2, s, _, hlt, hx3, hv7, hw, hc, hg, hmw, hmc, hmg, hdw_c, hdw_g, hdc_g => by
    have hsum := loop_step_summary s negLr hv7
    generalize he : eval s opsLoop = e at hsum
    obtain ⟨he0, he1, he2, he3, hrx, hev7, hmem, hzf⟩ := hsum
    have hsub : s.x x3 - BitVec.ofNat 64 1 = BitVec.ofNat 64 (k + 1) := by
      rw [hx3]; exact sub1_toNat (k + 1) hlt
    have hzfF : e.zf = false := by
      rw [hzf, hsub]
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro h0; have htn := congrArg BitVec.toNat h0; simp only [BitVec.toNat_ofNat] at htn; omega
    have hn0 : (e.x x0).toNat = (s.x x0).toNat + 16 := by rw [he0]; exact add16_toNat _ (by omega)
    have hn1 : (e.x x1).toNat = (s.x x1).toNat + 16 := by rw [he1]; exact add16_toNat _ (by omega)
    have hn2 : (e.x x2).toNat = (s.x x2).toNat + 16 := by rw [he2]; exact add16_toNat _ (by omega)
    have hldw : loadVec4 s.mem (s.x x0).toNat = loadVec4 src (s.x x0).toNat :=
      loadVec4_eq_of_region (fun p h1 h2 => hmw p h1 (by omega))
    have hldc : loadVec4 s.mem (s.x x1).toNat = loadVec4 src (s.x x1).toNat :=
      loadVec4_eq_of_region (fun p h1 h2 => hmc p h1 (by omega))
    have hldg : loadVec4 s.mem (s.x x2).toNat = loadVec4 src (s.x x2).toNat :=
      loadVec4_eq_of_region (fun p h1 h2 => hmg p h1 (by omega))
    have hmw' : ∀ p, (e.x x0).toNat ≤ p → p < (e.x x0).toNat + 16 * (k + 1) → e.mem p = src p := by
      intro p h1 h2
      rw [hmem, storeVec4_outside _ _ _ _ (by rw [hn0] at h1 h2; omega),
                storeVec4_outside _ _ _ _ (by rw [hn0] at h1 h2; omega)]
      exact hmw p (by rw [hn0] at h1; omega) (by rw [hn0] at h2; omega)
    have hmc' : ∀ p, (e.x x1).toNat ≤ p → p < (e.x x1).toNat + 16 * (k + 1) → e.mem p = src p := by
      intro p h1 h2
      rw [hmem, storeVec4_outside _ _ _ _ (by rw [hn1] at h1 h2; omega),
                storeVec4_outside _ _ _ _ (by rw [hn1] at h1 h2; omega)]
      exact hmc p (by rw [hn1] at h1; omega) (by rw [hn1] at h2; omega)
    have hmg' : ∀ p, (e.x x2).toNat ≤ p → p < (e.x x2).toNat + 16 * (k + 1) → e.mem p = src p := by
      intro p h1 h2
      rw [hmem, storeVec4_outside _ _ _ _ (by rw [hn2] at h1 h2; omega),
                storeVec4_outside _ _ _ _ (by rw [hn2] at h1 h2; omega)]
      exact hmg p (by rw [hn2] at h1; omega) (by rw [hn2] at h2; omega)
    obtain ⟨sFinal, hrun_ih, hrx_ih, hmem_ih⟩ :=
      loop_run negLr src (k + 1) e (by omega) (by omega) (by rw [he3, hsub])
        hev7 (by rw [hn0]; omega) (by rw [hn1]; omega) (by rw [hn2]; omega)
        hmw' hmc' hmg' (by rw [hn0, hn1]; omega) (by rw [hn0, hn2]; omega) (by rw [hn1, hn2]; omega)
    refine ⟨sFinal, ?_, ?_, ?_⟩
    · apply Run.bne decode_loop
      rw [he]
      simp only [hzfF, Bool.not_false, ↓reduceIte]
      exact hrun_ih
    · intro r h0 h1 h2 h3
      rw [hrx_ih r h0 h1 h2 h3, hrx r h0 h1 h2 h3]
    · rw [hmem_ih, hn0, hn1, hn2, hmem, hldw, hldc, hldg]
      rfl

/-- Modeled execution of the 72 bytes of `as_if_comp_sgd_neon_loop`:
termination, preserved registers, memory frame and every stored lane. -/
theorem comp_sgd_neon_loop_correct (s : State) (n : Nat)
    (hn : n < 2 ^ 64)
    (hx3 : s.x x3 = BitVec.ofNat 64 n)
    (hw : (s.x x0).toNat + 16 * n < 2 ^ 64)
    (hc : (s.x x1).toNat + 16 * n < 2 ^ 64)
    (hg : (s.x x2).toNat + 16 * n < 2 ^ 64)
    (hdwc : (s.x x0).toNat + 16 * n ≤ (s.x x1).toNat ∨ (s.x x1).toNat + 16 * n ≤ (s.x x0).toNat)
    (hdwg : (s.x x0).toNat + 16 * n ≤ (s.x x2).toNat ∨ (s.x x2).toNat + 16 * n ≤ (s.x x0).toNat)
    (hdcg : (s.x x1).toNat + 16 * n ≤ (s.x x2).toNat ∨ (s.x x2).toNat + 16 * n ≤ (s.x x1).toNat) :
    let nl := s.v v0 ⟨0, by decide⟩
    ∃ sFinal, Run bytes 0 s sFinal ∧
      (∀ r : XReg, r ≠ x0 → r ≠ x1 → r ≠ x2 → r ≠ x3 → sFinal.x r = s.x r) ∧
      (∀ k < n, ∀ i : Fin 4,
        let r := compSgdLaneNeon nl
          (loadVec4 s.mem ((s.x x0).toNat + 16 * k) i)
          (loadVec4 s.mem ((s.x x1).toNat + 16 * k) i)
          (loadVec4 s.mem ((s.x x2).toNat + 16 * k) i)
        loadVec4 sFinal.mem ((s.x x0).toNat + 16 * k) i = r.1 ∧
        loadVec4 sFinal.mem ((s.x x1).toNat + 16 * k) i = r.2) ∧
      (∀ p : Nat,
        (p < (s.x x0).toNat ∨ (s.x x0).toNat + 16 * n ≤ p) →
        (p < (s.x x1).toNat ∨ (s.x x1).toNat + 16 * n ≤ p) →
        sFinal.mem p = s.mem p) := by
  dsimp only
  let nl := s.v v0 ⟨0, by decide⟩
  cases n with
  | zero =>
    refine ⟨s, ?_, fun _ _ _ _ _ => rfl, fun _ hk => by omega, fun _ _ _ => rfl⟩
    apply Run.cbz decode_entry
    have hcbz : (s.x x3 == 0#64) = true := by rw [hx3]; decide
    simp only [eval, List.foldl_nil, hcbz, ↓reduceIte]
    exact Run.ret decode_done
  | succ m =>
    have hcbz : (s.x x3 == 0#64) = false := by
      rw [hx3]
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro h0; have htn := congrArg BitVec.toNat h0; simp only [BitVec.toNat_ofNat] at htn; omega
    let sProl : State := eval s [.dup4s v7 v0]
    have hsProl_eq : eval s opsEntry = eval sProl opsLoop := by
      simp [sProl, opsEntry, eval]
    have hsp_v7 : sProl.v v7 = (fun _ => nl) := by
      simp [sProl, eval, step, State.setV, v7, v0, nl]
    have hsp_x : ∀ r, sProl.x r = s.x r := by
      intro r; simp [sProl, eval, step, State.setV]
    have hsp_mem : sProl.mem = s.mem := by
      simp [sProl, eval, step, State.setV]
    have hsum := loop_step_summary sProl nl hsp_v7
    generalize he : eval sProl opsLoop = e at hsum
    obtain ⟨he0, he1, he2, he3, hrx, hev7, hmem, hzf⟩ := hsum
    cases m with
    | zero =>
      have hzfT : e.zf = true := by rw [hzf, hsp_x x3, hx3]; decide
      refine ⟨e, ?_, ?_, ?_, ?_⟩
      · apply Run.cbz decode_entry
        simp only [eval, List.foldl_nil, hcbz, Bool.false_eq_true, ↓reduceIte]
        apply Run.bne decode_prol
        rw [hsProl_eq, he]
        simp only [hzfT, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact Run.ret decode_done
      · intro r h0 h1 h2 h3; rw [hrx r h0 h1 h2 h3, hsp_x r]
      · intro k hk i
        have hk0 : k = 0 := by omega
        subst hk0
        simp only [hmem, hsp_x, hsp_mem, Nat.mul_zero, Nat.add_zero]
        constructor
        · have hreg : ∀ p, (s.x x0).toNat ≤ p → p < (s.x x0).toNat + 16 →
              storeVec4 (storeVec4 s.mem (s.x x0).toNat
                (compSgdVec4W nl (loadVec4 s.mem (s.x x0).toNat)
                  (loadVec4 s.mem (s.x x1).toNat) (loadVec4 s.mem (s.x x2).toNat)))
                (s.x x1).toNat
                (compSgdVec4C nl (loadVec4 s.mem (s.x x0).toNat)
                  (loadVec4 s.mem (s.x x1).toNat) (loadVec4 s.mem (s.x x2).toNat)) p =
              storeVec4 s.mem (s.x x0).toNat
                (compSgdVec4W nl (loadVec4 s.mem (s.x x0).toNat)
                  (loadVec4 s.mem (s.x x1).toNat) (loadVec4 s.mem (s.x x2).toNat)) p :=
            fun p h1 h2 => storeVec4_outside _ _ p _ (by omega)
          rw [loadVec4_eq_of_region hreg, loadVec4_storeVec4_same]; rfl
        · rw [loadVec4_storeVec4_same]; rfl
      · intro p hpw hpc
        simp only [hmem, hsp_x, hsp_mem]
        rw [storeVec4_outside _ _ p _ (by omega), storeVec4_outside _ _ p _ (by omega)]
    | succ m' =>
      have hsub : sProl.x x3 - BitVec.ofNat 64 1 = BitVec.ofNat 64 (m' + 1) := by
        rw [hsp_x x3, hx3]; exact sub1_toNat (m' + 1) hn
      have hzfF : e.zf = false := by
        rw [hzf, hsub]
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro h0; have htn := congrArg BitVec.toNat h0; simp only [BitVec.toNat_ofNat] at htn; omega
      have hn0 : (e.x x0).toNat = (s.x x0).toNat + 16 := by rw [he0, hsp_x]; exact add16_toNat _ (by omega)
      have hn1 : (e.x x1).toNat = (s.x x1).toNat + 16 := by rw [he1, hsp_x]; exact add16_toNat _ (by omega)
      have hn2 : (e.x x2).toNat = (s.x x2).toNat + 16 := by rw [he2, hsp_x]; exact add16_toNat _ (by omega)
      have hmw' : ∀ p, (e.x x0).toNat ≤ p → p < (e.x x0).toNat + 16 * (m' + 1) → e.mem p = s.mem p := by
        intro p h1 h2; simp only [hmem, hsp_x, hsp_mem]
        rw [storeVec4_outside _ _ p _ (by rw [hn0] at h1 h2; omega),
            storeVec4_outside _ _ p _ (by rw [hn0] at h1 h2; omega)]
      have hmc' : ∀ p, (e.x x1).toNat ≤ p → p < (e.x x1).toNat + 16 * (m' + 1) → e.mem p = s.mem p := by
        intro p h1 h2; simp only [hmem, hsp_x, hsp_mem]
        rw [storeVec4_outside _ _ p _ (by rw [hn1] at h1 h2; omega),
            storeVec4_outside _ _ p _ (by rw [hn1] at h1 h2; omega)]
      have hmg' : ∀ p, (e.x x2).toNat ≤ p → p < (e.x x2).toNat + 16 * (m' + 1) → e.mem p = s.mem p := by
        intro p h1 h2; simp only [hmem, hsp_x, hsp_mem]
        rw [storeVec4_outside _ _ p _ (by rw [hn2] at h1 h2; omega),
            storeVec4_outside _ _ p _ (by rw [hn2] at h1 h2; omega)]
      obtain ⟨sFinal, hrun8, hrx', hmem'⟩ :=
        loop_run nl s.mem (m' + 1) e (by omega) (by omega) (by rw [he3, hsub])
          hev7 (by rw [hn0]; omega) (by rw [hn1]; omega) (by rw [hn2]; omega)
          hmw' hmc' hmg' (by rw [hn0, hn1]; omega) (by rw [hn0, hn2]; omega) (by rw [hn1, hn2]; omega)
      have hmem_full : sFinal.mem = compSgdMemNeon nl s.mem (m' + 2)
          (s.x x0).toNat (s.x x1).toNat (s.x x2).toNat s.mem := by
        rw [hmem', hn0, hn1, hn2, hmem, hsp_x, hsp_mem]
        rfl
      refine ⟨sFinal, ?_, ?_, ?_, ?_⟩
      · apply Run.cbz decode_entry
        simp only [eval, List.foldl_nil, hcbz, Bool.false_eq_true, ↓reduceIte]
        apply Run.bne decode_prol
        rw [hsProl_eq, he]
        simp only [hzfF, Bool.not_false, ↓reduceIte]
        exact hrun8
      · intro r h0 h1 h2 h3; rw [hrx' r h0 h1 h2 h3, hrx r h0 h1 h2 h3, hsp_x r]
      · intro k hk i; rw [hmem_full]; exact compSgdMemNeon_read nl s.mem (m' + 2) _ _ _ s.mem hdwc k hk i
      · intro p hpw hpc; rw [hmem_full]; exact compSgdMemNeon_outside nl s.mem (m' + 2) _ _ _ s.mem p hpw hpc

/-- The NEON and x86 lane functions agree under the listed finiteness
hypotheses. -/
theorem neon_comp_sgd_eq_avx512 (negLr w c g : DWord)
    (hnl : negLr.toNat % 0x80000000 < 0x7f800000)
    (hw  : w.toNat % 0x80000000 < 0x7f800000)
    (hc  : c.toNat % 0x80000000 < 0x7f800000)
    (hg  : g.toNat % 0x80000000 < 0x7f800000)
    (hd  : (fmul32 negLr g).toNat % 0x80000000 < 0x7f800000)
    (hy  : (fadd32 (fmul32 negLr g) c).toNat % 0x80000000 < 0x7f800000)
    (hwn : (fadd32 w (fadd32 (fmul32 negLr g) c)).toNat % 0x80000000 < 0x7f800000)
    (hv  : (fsub32 (fadd32 w (fadd32 (fmul32 negLr g) c)) w).toNat % 0x80000000 < 0x7f800000)
    (hwe : (fsub32 (fadd32 w (fadd32 (fmul32 negLr g) c))
                   (fsub32 (fadd32 w (fadd32 (fmul32 negLr g) c)) w)).toNat % 0x80000000 < 0x7f800000)
    (hdw : (fsub32 w (fsub32 (fadd32 w (fadd32 (fmul32 negLr g) c))
                             (fsub32 (fadd32 w (fadd32 (fmul32 negLr g) c)) w))).toNat % 0x80000000 < 0x7f800000)
    (hdy : (fsub32 (fadd32 (fmul32 negLr g) c)
                   (fsub32 (fadd32 w (fadd32 (fmul32 negLr g) c)) w)).toNat % 0x80000000 < 0x7f800000) :
    compSgdLaneNeon negLr w c g = AsIf.X86.CompSGD.compSgdLaneX86 negLr w c g := by
  unfold compSgdLaneNeon AsIf.X86.CompSGD.compSgdLaneX86
  have e1 := AsIf.AArch64.EFTDot2NEON.fmul32_eq_x86 negLr g hnl hg
  have e2 := AsIf.AArch64.EFTDot2NEON.fadd32_eq_x86 (fmul32 negLr g) c hd hc
  have e3 := AsIf.AArch64.EFTDot2NEON.fadd32_eq_x86 w (fadd32 (fmul32 negLr g) c) hw hy
  have e4 := AsIf.AArch64.EFTDot2NEON.fsub32_eq_x86 (fadd32 w (fadd32 (fmul32 negLr g) c)) w hwn hw
  have e5 := AsIf.AArch64.EFTDot2NEON.fsub32_eq_x86 (fadd32 w (fadd32 (fmul32 negLr g) c))
               (fsub32 (fadd32 w (fadd32 (fmul32 negLr g) c)) w) hwn hv
  have e6 := AsIf.AArch64.EFTDot2NEON.fsub32_eq_x86 w
               (fsub32 (fadd32 w (fadd32 (fmul32 negLr g) c))
                       (fsub32 (fadd32 w (fadd32 (fmul32 negLr g) c)) w)) hw hwe
  have e7 := AsIf.AArch64.EFTDot2NEON.fsub32_eq_x86 (fadd32 (fmul32 negLr g) c)
               (fsub32 (fadd32 w (fadd32 (fmul32 negLr g) c)) w) hy hv
  have e8 := AsIf.AArch64.EFTDot2NEON.fadd32_eq_x86
               (fsub32 w (fsub32 (fadd32 w (fadd32 (fmul32 negLr g) c))
                                 (fsub32 (fadd32 w (fadd32 (fmul32 negLr g) c)) w)))
               (fsub32 (fadd32 (fmul32 negLr g) c)
                       (fsub32 (fadd32 w (fadd32 (fmul32 negLr g) c)) w)) hdw hdy
  simp only [AsIf.X86.ISA.fpBin32] at e1 e2 e3 e4 e5 e6 e7 e8
  simp only [Prod.mk.injEq]
  exact ⟨by rw [← e1, ← e2, ← e3], by rw [← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7, ← e8]⟩

end AsIf.AArch64.CompSGDNEON
