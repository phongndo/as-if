import AsIf.AArch64.EFTDot2NEON
import AsIf.X86.AdamWMoments

/-!
AdamW first and second moment update, a loop over four-lane vectors: the 80
bytes of `as_if_adamw_moments_neon_loop`
(`kernels/aarch64/adamw_moments_neon.S`).

`adamw_moments_neon_loop_correct` assumes nonwrapping buffers and the listed
aliasing conditions, and covers any vector count below 2^64: termination,
preserved registers, memory outside the outputs and every stored lane.

`neon_adamw_moments_eq_avx512` equates the lane arithmetic with the x86 model
when the listed inputs and intermediate results are finite.
-/

namespace AsIf.AArch64.AdamWMomentsNEON

open AsIf AsIf.AArch64.ISA

/-- Exact 80-byte `.text` of `as_if_adamw_moments_neon_loop`
(`kernels/aarch64/adamw_moments_neon.S`,
SHA-256 `d8e30e734c15a265d6bb23c1728ddb49ed67fac7b3d3b7e1bfc97b2b6697d347`). -/
def bytes : List Byte :=
  [ 0x63, 0x02, 0x00, 0xb4, 0x04, 0x04, 0x04, 0x4e, 0x25, 0x04, 0x04, 0x4e,
    0x46, 0x04, 0x04, 0x4e, 0x67, 0x04, 0x04, 0x4e, 0x00, 0x00, 0xc0, 0x3d,
    0x21, 0x00, 0xc0, 0x3d, 0x42, 0x04, 0xc1, 0x3c, 0x80, 0xdc, 0x20, 0x6e,
    0xa3, 0xdc, 0x22, 0x6e, 0x00, 0xd4, 0x23, 0x4e, 0x42, 0xdc, 0x22, 0x6e,
    0xc1, 0xdc, 0x21, 0x6e, 0xe2, 0xdc, 0x22, 0x6e, 0x21, 0xd4, 0x22, 0x4e,
    0x00, 0x04, 0x81, 0x3c, 0x21, 0x04, 0x81, 0x3c, 0x63, 0x04, 0x00, 0xf1,
    0x61, 0xfe, 0xff, 0x54, 0xc0, 0x03, 0x5f, 0xd6 ]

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
private abbrev v6 : VReg := ⟨6, by decide⟩
private abbrev v7 : VReg := ⟨7, by decide⟩

private def opsLoop : List Instr :=
  [ .ldrQ v0 x0,
    .ldrQ v1 x1,
    .ldrQPost16 v2 x2,
    .fmul4s v0 v4 v0,
    .fmul4s v3 v5 v2,
    .fadd4s v0 v0 v3,
    .fmul4s v2 v2 v2,
    .fmul4s v1 v6 v1,
    .fmul4s v2 v7 v2,
    .fadd4s v1 v1 v2,
    .strQPost16 v0 x0,
    .strQPost16 v1 x1,
    .subsX1 x3 x3 ]

private def opsEntry : List Instr :=
  .dup4s v4 v0 :: .dup4s v5 v1 :: .dup4s v6 v2 :: .dup4s v7 v3 :: opsLoop

theorem decode_entry : decodeAt bytes 0  = some ([],       .cbz x3 76 4)  := by decide +kernel
theorem decode_prol  : decodeAt bytes 4  = some (opsEntry, .bne 20 76)    := by decide +kernel
theorem decode_loop  : decodeAt bytes 20 = some (opsLoop,  .bne 20 76)    := by decide +kernel
theorem decode_done  : decodeAt bytes 76 = some ([],       .ret)          := by decide +kernel

/-- Lane function of the NEON leaf. Every operation is rounded separately. -/
def adamwLaneNeon (b1 om1 b2 om2 m v g : DWord) : DWord × DWord :=
  let mNew := fadd32 (fmul32 b1 m) (fmul32 om1 g)
  let g2   := fmul32 g g
  let vNew := fadd32 (fmul32 b2 v) (fmul32 om2 g2)
  (mNew, vNew)

def adamwVec4M (b1 om1 b2 om2 : DWord) (vm vv vg : Vec4) : Vec4 :=
  fun i => (adamwLaneNeon b1 om1 b2 om2 (vm i) (vv i) (vg i)).1

def adamwVec4V (b1 om1 b2 om2 : DWord) (vm vv vg : Vec4) : Vec4 :=
  fun i => (adamwLaneNeon b1 om1 b2 om2 (vm i) (vv i) (vg i)).2

def adamwMemNeon (b1 om1 b2 om2 : DWord) (src : Memory) : Nat → Nat → Nat → Nat → Memory → Memory
  | 0, _, _, _, mem => mem
  | n + 1, pm, pv, pg, mem =>
    let vm := loadVec4 src pm
    let vv := loadVec4 src pv
    let vg := loadVec4 src pg
    let m1 := storeVec4 mem pm (adamwVec4M b1 om1 b2 om2 vm vv vg)
    let m2 := storeVec4 m1  pv (adamwVec4V b1 om1 b2 om2 vm vv vg)
    adamwMemNeon b1 om1 b2 om2 src n (pm + 16) (pv + 16) (pg + 16) m2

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

private theorem adamwMemNeon_outside (b1 om1 b2 om2 : DWord) (src : Memory) :
    ∀ n pm pv pg m p,
      (p < pm ∨ pm + 16 * n ≤ p) →
      (p < pv ∨ pv + 16 * n ≤ p) →
      adamwMemNeon b1 om1 b2 om2 src n pm pv pg m p = m p
  | 0, _, _, _, _, _, _, _ => rfl
  | n + 1, pm, pv, pg, m, p, hpm, hpv => by
    simp only [adamwMemNeon]
    rw [adamwMemNeon_outside b1 om1 b2 om2 src n (pm + 16) (pv + 16) (pg + 16) _ p (by omega) (by omega)]
    rw [storeVec4_outside _ pv p _ (by omega), storeVec4_outside _ pm p _ (by omega)]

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

private theorem adamwMemNeon_read (b1 om1 b2 om2 : DWord) (src : Memory) :
    ∀ n pm pv pg m,
      (pm + 16 * n ≤ pv ∨ pv + 16 * n ≤ pm) →
      ∀ k < n, ∀ i : Fin 4,
        let r := adamwLaneNeon b1 om1 b2 om2
          (loadVec4 src (pm + 16 * k) i)
          (loadVec4 src (pv + 16 * k) i)
          (loadVec4 src (pg + 16 * k) i)
        loadVec4 (adamwMemNeon b1 om1 b2 om2 src n pm pv pg m) (pm + 16 * k) i = r.1 ∧
        loadVec4 (adamwMemNeon b1 om1 b2 om2 src n pm pv pg m) (pv + 16 * k) i = r.2
  | 0, _, _, _, _, _, _, hk, _ => by omega
  | n + 1, pm, pv, pg, m, hdmv, 0, _, i => by
    simp only [adamwMemNeon, Nat.mul_zero, Nat.add_zero]
    constructor
    · have hreg : ∀ p, pm ≤ p → p < pm + 16 →
          adamwMemNeon b1 om1 b2 om2 src n (pm + 16) (pv + 16) (pg + 16)
            (storeVec4 (storeVec4 m pm (adamwVec4M b1 om1 b2 om2 (loadVec4 src pm) (loadVec4 src pv) (loadVec4 src pg)))
                       pv (adamwVec4V b1 om1 b2 om2 (loadVec4 src pm) (loadVec4 src pv) (loadVec4 src pg))) p =
          storeVec4 m pm (adamwVec4M b1 om1 b2 om2 (loadVec4 src pm) (loadVec4 src pv) (loadVec4 src pg)) p := by
        intro p h1 h2
        rw [adamwMemNeon_outside b1 om1 b2 om2 src n _ _ _ _ p (by omega) (by omega)]
        rw [storeVec4_outside _ pv p _ (by omega)]
      rw [loadVec4_eq_of_region hreg, loadVec4_storeVec4_same]; rfl
    · have hreg : ∀ p, pv ≤ p → p < pv + 16 →
          adamwMemNeon b1 om1 b2 om2 src n (pm + 16) (pv + 16) (pg + 16)
            (storeVec4 (storeVec4 m pm (adamwVec4M b1 om1 b2 om2 (loadVec4 src pm) (loadVec4 src pv) (loadVec4 src pg)))
                       pv (adamwVec4V b1 om1 b2 om2 (loadVec4 src pm) (loadVec4 src pv) (loadVec4 src pg))) p =
          storeVec4 (storeVec4 m pm (adamwVec4M b1 om1 b2 om2 (loadVec4 src pm) (loadVec4 src pv) (loadVec4 src pg)))
                    pv (adamwVec4V b1 om1 b2 om2 (loadVec4 src pm) (loadVec4 src pv) (loadVec4 src pg)) p := by
        intro p h1 h2
        exact adamwMemNeon_outside b1 om1 b2 om2 src n _ _ _ _ p (by omega) (by omega)
      rw [loadVec4_eq_of_region hreg, loadVec4_storeVec4_same]; rfl
  | n + 1, pm, pv, pg, m, hdmv, k + 1, hk, i => by
    simp only [adamwMemNeon]
    have h1 : pm + 16 * (k + 1) = (pm + 16) + 16 * k := by omega
    have h2 : pv + 16 * (k + 1) = (pv + 16) + 16 * k := by omega
    have h3 : pg + 16 * (k + 1) = (pg + 16) + 16 * k := by omega
    rw [h1, h2, h3]
    exact adamwMemNeon_read b1 om1 b2 om2 src n (pm + 16) (pv + 16) (pg + 16) _ (by omega) k (by omega) i

private theorem add16_toNat (a : QWord) (h : a.toNat + 16 < 2 ^ 64) :
    (a + BitVec.ofNat 64 16).toNat = a.toNat + 16 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem sub1_toNat (k : Nat) (_hk : k + 1 < 2 ^ 64) :
    BitVec.ofNat 64 (k + 1) - BitVec.ofNat 64 1 = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem loop_step_summary (s : State) (b1 om1 b2 om2 : DWord)
    (hv4 : s.v v4 = fun _ => b1) (hv5 : s.v v5 = fun _ => om1)
    (hv6 : s.v v6 = fun _ => b2) (hv7 : s.v v7 = fun _ => om2) :
    let e := eval s opsLoop
    let vm := loadVec4 s.mem (s.x x0).toNat
    let vv := loadVec4 s.mem (s.x x1).toNat
    let vg := loadVec4 s.mem (s.x x2).toNat
    e.x x0 = s.x x0 + BitVec.ofNat 64 16 ∧
    e.x x1 = s.x x1 + BitVec.ofNat 64 16 ∧
    e.x x2 = s.x x2 + BitVec.ofNat 64 16 ∧
    e.x x3 = s.x x3 - BitVec.ofNat 64 1 ∧
    (∀ r : XReg, r ≠ x0 → r ≠ x1 → r ≠ x2 → r ≠ x3 → e.x r = s.x r) ∧
    (e.v v4 = (fun _ => b1) ∧ e.v v5 = (fun _ => om1) ∧ e.v v6 = (fun _ => b2) ∧ e.v v7 = (fun _ => om2)) ∧
    e.mem = storeVec4 (storeVec4 s.mem (s.x x0).toNat (adamwVec4M b1 om1 b2 om2 vm vv vg))
                      (s.x x1).toNat (adamwVec4V b1 om1 b2 om2 vm vv vg) ∧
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
  · exact ⟨by simp [v0, v1, v2, v3, v4]; exact hv4,
           by simp [v0, v1, v2, v3, v5]; exact hv5,
           by simp [v0, v1, v2, v3, v6]; exact hv6,
           by simp [v0, v1, v2, v3, v7]; exact hv7⟩
  · simp [x0, x1, x2, v0, v1, v2, v3, v4, v5, v6, v7]
    have h4 : ∀ i, s.v 4 i = b1  := fun i => congrFun hv4 i
    have h5 : ∀ i, s.v 5 i = om1 := fun i => congrFun hv5 i
    have h6 : ∀ i, s.v 6 i = b2  := fun i => congrFun hv6 i
    have h7 : ∀ i, s.v 7 i = om2 := fun i => congrFun hv7 i
    congr 1
    · congr 1; funext i; simp only [adamwVec4M, adamwLaneNeon, h4, h5]
    · funext i; simp only [adamwVec4V, adamwLaneNeon, h6, h7]
  · simp [x0, x1, x2, x3]

private theorem loop_run (b1 om1 b2 om2 : DWord) (src : Memory) :
    ∀ k (s : State),
      k > 0 → k < 2 ^ 64 →
      s.x x3 = BitVec.ofNat 64 k →
      s.v v4 = (fun _ => b1) → s.v v5 = (fun _ => om1) →
      s.v v6 = (fun _ => b2) → s.v v7 = (fun _ => om2) →
      (s.x x0).toNat + 16 * k < 2 ^ 64 →
      (s.x x1).toNat + 16 * k < 2 ^ 64 →
      (s.x x2).toNat + 16 * k < 2 ^ 64 →
      (∀ p, (s.x x0).toNat ≤ p → p < (s.x x0).toNat + 16 * k → s.mem p = src p) →
      (∀ p, (s.x x1).toNat ≤ p → p < (s.x x1).toNat + 16 * k → s.mem p = src p) →
      (∀ p, (s.x x2).toNat ≤ p → p < (s.x x2).toNat + 16 * k → s.mem p = src p) →
      ((s.x x0).toNat + 16 * k ≤ (s.x x1).toNat ∨ (s.x x1).toNat + 16 * k ≤ (s.x x0).toNat) →
      ((s.x x0).toNat + 16 * k ≤ (s.x x2).toNat ∨ (s.x x2).toNat + 16 * k ≤ (s.x x0).toNat) →
      ((s.x x1).toNat + 16 * k ≤ (s.x x2).toNat ∨ (s.x x2).toNat + 16 * k ≤ (s.x x1).toNat) →
      ∃ sFinal, Run bytes 20 s sFinal ∧
        (∀ r : XReg, r ≠ x0 → r ≠ x1 → r ≠ x2 → r ≠ x3 → sFinal.x r = s.x r) ∧
        sFinal.mem = adamwMemNeon b1 om1 b2 om2 src k (s.x x0).toNat (s.x x1).toNat (s.x x2).toNat s.mem
  | 0, _, hk, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by omega
  | 1, s, _, _, hx3, hv4, hv5, hv6, hv7, _, _, _, hmm, hmv, hmg, _, _, _ => by
    have hsum := loop_step_summary s b1 om1 b2 om2 hv4 hv5 hv6 hv7
    generalize he : eval s opsLoop = e at hsum
    obtain ⟨_, _, _, _, hrx, _, hmem, hzf⟩ := hsum
    have hzfT : e.zf = true := by rw [hzf, hx3]; decide
    have hldm : loadVec4 s.mem (s.x x0).toNat = loadVec4 src (s.x x0).toNat :=
      loadVec4_eq_of_region (fun p h1 h2 => hmm p h1 (by omega))
    have hldv : loadVec4 s.mem (s.x x1).toNat = loadVec4 src (s.x x1).toNat :=
      loadVec4_eq_of_region (fun p h1 h2 => hmv p h1 (by omega))
    have hldg : loadVec4 s.mem (s.x x2).toNat = loadVec4 src (s.x x2).toNat :=
      loadVec4_eq_of_region (fun p h1 h2 => hmg p h1 (by omega))
    refine ⟨e, ?_, hrx, ?_⟩
    · apply Run.bne decode_loop
      rw [he]; simp only [hzfT, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact Run.ret decode_done
    · simp only [adamwMemNeon]; rw [hmem, hldm, hldv, hldg]
  | k + 2, s, _, hlt, hx3, hv4, hv5, hv6, hv7, hm, hv, hg, hmm, hmv, hmg, hdmv, hdmg, hdvg => by
    have hsum := loop_step_summary s b1 om1 b2 om2 hv4 hv5 hv6 hv7
    generalize he : eval s opsLoop = e at hsum
    obtain ⟨he0, he1, he2, he3, hrx, ⟨he4, he5, he6, he7⟩, hmem, hzf⟩ := hsum
    have hsub : s.x x3 - BitVec.ofNat 64 1 = BitVec.ofNat 64 (k + 1) := by
      rw [hx3]; exact sub1_toNat (k + 1) hlt
    have hzfF : e.zf = false := by
      rw [hzf, hsub]; simp only [beq_eq_false_iff_ne, ne_eq]
      intro h0; have htn := congrArg BitVec.toNat h0; simp only [BitVec.toNat_ofNat] at htn; omega
    have hn0 : (e.x x0).toNat = (s.x x0).toNat + 16 := by rw [he0]; exact add16_toNat _ (by omega)
    have hn1 : (e.x x1).toNat = (s.x x1).toNat + 16 := by rw [he1]; exact add16_toNat _ (by omega)
    have hn2 : (e.x x2).toNat = (s.x x2).toNat + 16 := by rw [he2]; exact add16_toNat _ (by omega)
    have hldm : loadVec4 s.mem (s.x x0).toNat = loadVec4 src (s.x x0).toNat :=
      loadVec4_eq_of_region (fun p h1 h2 => hmm p h1 (by omega))
    have hldv : loadVec4 s.mem (s.x x1).toNat = loadVec4 src (s.x x1).toNat :=
      loadVec4_eq_of_region (fun p h1 h2 => hmv p h1 (by omega))
    have hldg : loadVec4 s.mem (s.x x2).toNat = loadVec4 src (s.x x2).toNat :=
      loadVec4_eq_of_region (fun p h1 h2 => hmg p h1 (by omega))
    have hmm' : ∀ p, (e.x x0).toNat ≤ p → p < (e.x x0).toNat + 16 * (k + 1) → e.mem p = src p := by
      intro p h1 h2
      rw [hmem, storeVec4_outside _ _ _ _ (by rw [hn0] at h1 h2; omega),
                storeVec4_outside _ _ _ _ (by rw [hn0] at h1 h2; omega)]
      exact hmm p (by rw [hn0] at h1; omega) (by rw [hn0] at h2; omega)
    have hmv' : ∀ p, (e.x x1).toNat ≤ p → p < (e.x x1).toNat + 16 * (k + 1) → e.mem p = src p := by
      intro p h1 h2
      rw [hmem, storeVec4_outside _ _ _ _ (by rw [hn1] at h1 h2; omega),
                storeVec4_outside _ _ _ _ (by rw [hn1] at h1 h2; omega)]
      exact hmv p (by rw [hn1] at h1; omega) (by rw [hn1] at h2; omega)
    have hmg' : ∀ p, (e.x x2).toNat ≤ p → p < (e.x x2).toNat + 16 * (k + 1) → e.mem p = src p := by
      intro p h1 h2
      rw [hmem, storeVec4_outside _ _ _ _ (by rw [hn2] at h1 h2; omega),
                storeVec4_outside _ _ _ _ (by rw [hn2] at h1 h2; omega)]
      exact hmg p (by rw [hn2] at h1; omega) (by rw [hn2] at h2; omega)
    obtain ⟨sFinal, hrun_ih, hrx_ih, hmem_ih⟩ :=
      loop_run b1 om1 b2 om2 src (k + 1) e (by omega) (by omega) (by rw [he3, hsub])
        he4 he5 he6 he7 (by rw [hn0]; omega) (by rw [hn1]; omega) (by rw [hn2]; omega)
        hmm' hmv' hmg' (by rw [hn0, hn1]; omega) (by rw [hn0, hn2]; omega) (by rw [hn1, hn2]; omega)
    refine ⟨sFinal, ?_, ?_, ?_⟩
    · apply Run.bne decode_loop
      rw [he]; simp only [hzfF, Bool.not_false, ↓reduceIte]
      exact hrun_ih
    · intro r h0 h1 h2 h3; rw [hrx_ih r h0 h1 h2 h3, hrx r h0 h1 h2 h3]
    · rw [hmem_ih, hn0, hn1, hn2, hmem, hldm, hldv, hldg]; rfl

/-- Modeled execution of the 80 bytes of `as_if_adamw_moments_neon_loop`:
termination, preserved registers, memory frame and every stored lane. -/
theorem adamw_moments_neon_loop_correct (s : State) (n : Nat)
    (hn : n < 2 ^ 64)
    (hx3 : s.x x3 = BitVec.ofNat 64 n)
    (hm : (s.x x0).toNat + 16 * n < 2 ^ 64)
    (hv : (s.x x1).toNat + 16 * n < 2 ^ 64)
    (hg : (s.x x2).toNat + 16 * n < 2 ^ 64)
    (hdmv : (s.x x0).toNat + 16 * n ≤ (s.x x1).toNat ∨ (s.x x1).toNat + 16 * n ≤ (s.x x0).toNat)
    (hdmg : (s.x x0).toNat + 16 * n ≤ (s.x x2).toNat ∨ (s.x x2).toNat + 16 * n ≤ (s.x x0).toNat)
    (hdvg : (s.x x1).toNat + 16 * n ≤ (s.x x2).toNat ∨ (s.x x2).toNat + 16 * n ≤ (s.x x1).toNat) :
    let b1  := s.v v0 ⟨0, by decide⟩
    let om1 := s.v v1 ⟨0, by decide⟩
    let b2  := s.v v2 ⟨0, by decide⟩
    let om2 := s.v v3 ⟨0, by decide⟩
    ∃ sFinal, Run bytes 0 s sFinal ∧
      (∀ r : XReg, r ≠ x0 → r ≠ x1 → r ≠ x2 → r ≠ x3 → sFinal.x r = s.x r) ∧
      (∀ k < n, ∀ i : Fin 4,
        let r := adamwLaneNeon b1 om1 b2 om2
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
  let b1  := s.v v0 ⟨0, by decide⟩
  let om1 := s.v v1 ⟨0, by decide⟩
  let b2  := s.v v2 ⟨0, by decide⟩
  let om2 := s.v v3 ⟨0, by decide⟩
  cases n with
  | zero =>
    refine ⟨s, ?_, fun _ _ _ _ _ => rfl, fun _ hk => by omega, fun _ _ _ => rfl⟩
    apply Run.cbz decode_entry
    have hcbz : (s.x x3 == 0#64) = true := by rw [hx3]; decide
    simp only [eval, List.foldl_nil, hcbz, ↓reduceIte]
    exact Run.ret decode_done
  | succ m =>
    have hcbz : (s.x x3 == 0#64) = false := by
      rw [hx3]; simp only [beq_eq_false_iff_ne, ne_eq]
      intro h0; have htn := congrArg BitVec.toNat h0; simp only [BitVec.toNat_ofNat] at htn; omega
    let sProl : State := eval s [.dup4s v4 v0, .dup4s v5 v1, .dup4s v6 v2, .dup4s v7 v3]
    have hsProl_eq : eval s opsEntry = eval sProl opsLoop := by
      simp [sProl, opsEntry, eval]
    have hsp_v4 : sProl.v v4 = (fun _ => b1)  := by simp [sProl, eval, step, State.setV, v0, v4, v5, v6, v7, b1]
    have hsp_v5 : sProl.v v5 = (fun _ => om1) := by simp [sProl, eval, step, State.setV, v1, v4, v5, v6, v7, om1]
    have hsp_v6 : sProl.v v6 = (fun _ => b2)  := by simp [sProl, eval, step, State.setV, v2, v4, v5, v6, v7, b2]
    have hsp_v7 : sProl.v v7 = (fun _ => om2) := by simp [sProl, eval, step, State.setV, v3, v4, v5, v6, v7, om2]
    have hsp_x : ∀ r, sProl.x r = s.x r := by intro r; simp [sProl, eval, step, State.setV]
    have hsp_mem : sProl.mem = s.mem := by simp [sProl, eval, step, State.setV]
    have hsum := loop_step_summary sProl b1 om1 b2 om2 hsp_v4 hsp_v5 hsp_v6 hsp_v7
    generalize he : eval sProl opsLoop = e at hsum
    obtain ⟨he0, he1, he2, he3, hrx, ⟨he4, he5, he6, he7⟩, hmem, hzf⟩ := hsum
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
        constructor
        · have hreg : ∀ p, (s.x x0).toNat ≤ p → p < (s.x x0).toNat + 16 →
              storeVec4 (storeVec4 s.mem (s.x x0).toNat
                (adamwVec4M b1 om1 b2 om2 (loadVec4 s.mem (s.x x0).toNat)
                  (loadVec4 s.mem (s.x x1).toNat) (loadVec4 s.mem (s.x x2).toNat)))
                (s.x x1).toNat
                (adamwVec4V b1 om1 b2 om2 (loadVec4 s.mem (s.x x0).toNat)
                  (loadVec4 s.mem (s.x x1).toNat) (loadVec4 s.mem (s.x x2).toNat)) p =
              storeVec4 s.mem (s.x x0).toNat
                (adamwVec4M b1 om1 b2 om2 (loadVec4 s.mem (s.x x0).toNat)
                  (loadVec4 s.mem (s.x x1).toNat) (loadVec4 s.mem (s.x x2).toNat)) p :=
            fun p h1 h2 => storeVec4_outside _ _ p _ (by omega)
          rw [loadVec4_eq_of_region hreg, loadVec4_storeVec4_same]; rfl
        · rw [loadVec4_storeVec4_same]; rfl
      · intro p hpm hpv
        simp only [hmem, hsp_x, hsp_mem]
        rw [storeVec4_outside _ _ p _ (by omega), storeVec4_outside _ _ p _ (by omega)]
    | succ m' =>
      have hsub : sProl.x x3 - BitVec.ofNat 64 1 = BitVec.ofNat 64 (m' + 1) := by
        rw [hsp_x x3, hx3]; exact sub1_toNat (m' + 1) hn
      have hzfF : e.zf = false := by
        rw [hzf, hsub]; simp only [beq_eq_false_iff_ne, ne_eq]
        intro h0; have htn := congrArg BitVec.toNat h0; simp only [BitVec.toNat_ofNat] at htn; omega
      have hn0 : (e.x x0).toNat = (s.x x0).toNat + 16 := by rw [he0, hsp_x]; exact add16_toNat _ (by omega)
      have hn1 : (e.x x1).toNat = (s.x x1).toNat + 16 := by rw [he1, hsp_x]; exact add16_toNat _ (by omega)
      have hn2 : (e.x x2).toNat = (s.x x2).toNat + 16 := by rw [he2, hsp_x]; exact add16_toNat _ (by omega)
      have hmm' : ∀ p, (e.x x0).toNat ≤ p → p < (e.x x0).toNat + 16 * (m' + 1) → e.mem p = s.mem p := by
        intro p h1 h2; simp only [hmem, hsp_x, hsp_mem]
        rw [storeVec4_outside _ _ p _ (by rw [hn0] at h1 h2; omega),
            storeVec4_outside _ _ p _ (by rw [hn0] at h1 h2; omega)]
      have hmv' : ∀ p, (e.x x1).toNat ≤ p → p < (e.x x1).toNat + 16 * (m' + 1) → e.mem p = s.mem p := by
        intro p h1 h2; simp only [hmem, hsp_x, hsp_mem]
        rw [storeVec4_outside _ _ p _ (by rw [hn1] at h1 h2; omega),
            storeVec4_outside _ _ p _ (by rw [hn1] at h1 h2; omega)]
      have hmg' : ∀ p, (e.x x2).toNat ≤ p → p < (e.x x2).toNat + 16 * (m' + 1) → e.mem p = s.mem p := by
        intro p h1 h2; simp only [hmem, hsp_x, hsp_mem]
        rw [storeVec4_outside _ _ p _ (by rw [hn2] at h1 h2; omega),
            storeVec4_outside _ _ p _ (by rw [hn2] at h1 h2; omega)]
      obtain ⟨sFinal, hrun20, hrx', hmem'⟩ :=
        loop_run b1 om1 b2 om2 s.mem (m' + 1) e (by omega) (by omega) (by rw [he3, hsub])
          he4 he5 he6 he7 (by rw [hn0]; omega) (by rw [hn1]; omega) (by rw [hn2]; omega)
          hmm' hmv' hmg' (by rw [hn0, hn1]; omega) (by rw [hn0, hn2]; omega) (by rw [hn1, hn2]; omega)
      have hmem_full : sFinal.mem = adamwMemNeon b1 om1 b2 om2 s.mem (m' + 2)
          (s.x x0).toNat (s.x x1).toNat (s.x x2).toNat s.mem := by
        rw [hmem', hn0, hn1, hn2, hmem, hsp_x, hsp_mem]; rfl
      refine ⟨sFinal, ?_, ?_, ?_, ?_⟩
      · apply Run.cbz decode_entry
        simp only [eval, List.foldl_nil, hcbz, Bool.false_eq_true, ↓reduceIte]
        apply Run.bne decode_prol
        rw [hsProl_eq, he]; simp only [hzfF, Bool.not_false, ↓reduceIte]
        exact hrun20
      · intro r h0 h1 h2 h3; rw [hrx' r h0 h1 h2 h3, hrx r h0 h1 h2 h3, hsp_x r]
      · intro k hk i; rw [hmem_full]; exact adamwMemNeon_read b1 om1 b2 om2 s.mem (m' + 2) _ _ _ s.mem hdmv k hk i
      · intro p hpm hpv; rw [hmem_full]; exact adamwMemNeon_outside b1 om1 b2 om2 s.mem (m' + 2) _ _ _ s.mem p hpm hpv

/-- The NEON and x86 lane functions agree under the listed finiteness
hypotheses. -/
theorem neon_adamw_moments_eq_avx512 (b1 om1 b2 om2 m v g : DWord)
    (hb1  : b1.toNat % 0x80000000 < 0x7f800000)
    (hom1 : om1.toNat % 0x80000000 < 0x7f800000)
    (hb2  : b2.toNat % 0x80000000 < 0x7f800000)
    (hom2 : om2.toNat % 0x80000000 < 0x7f800000)
    (hm   : m.toNat % 0x80000000 < 0x7f800000)
    (hv   : v.toNat % 0x80000000 < 0x7f800000)
    (hg   : g.toNat % 0x80000000 < 0x7f800000)
    (h1   : (fmul32 b1 m).toNat % 0x80000000 < 0x7f800000)
    (h2   : (fmul32 om1 g).toNat % 0x80000000 < 0x7f800000)
    (hg2  : (fmul32 g g).toNat % 0x80000000 < 0x7f800000)
    (h3   : (fmul32 b2 v).toNat % 0x80000000 < 0x7f800000)
    (h4   : (fmul32 om2 (fmul32 g g)).toNat % 0x80000000 < 0x7f800000) :
    adamwLaneNeon b1 om1 b2 om2 m v g = AsIf.X86.AdamWMoments.adamwLaneX86 b1 om1 b2 om2 m v g := by
  unfold adamwLaneNeon AsIf.X86.AdamWMoments.adamwLaneX86
  have e1 := AsIf.AArch64.EFTDot2NEON.fmul32_eq_x86 b1 m hb1 hm
  have e2 := AsIf.AArch64.EFTDot2NEON.fmul32_eq_x86 om1 g hom1 hg
  have e3 := AsIf.AArch64.EFTDot2NEON.fadd32_eq_x86 (fmul32 b1 m) (fmul32 om1 g) h1 h2
  have e4 := AsIf.AArch64.EFTDot2NEON.fmul32_eq_x86 g g hg hg
  have e5 := AsIf.AArch64.EFTDot2NEON.fmul32_eq_x86 b2 v hb2 hv
  have e6 := AsIf.AArch64.EFTDot2NEON.fmul32_eq_x86 om2 (fmul32 g g) hom2 hg2
  have e7 := AsIf.AArch64.EFTDot2NEON.fadd32_eq_x86 (fmul32 b2 v) (fmul32 om2 (fmul32 g g)) h3 h4
  simp only [AsIf.X86.ISA.fpBin32] at e1 e2 e3 e4 e5 e6 e7
  simp only [Prod.mk.injEq]
  exact ⟨by rw [← e1, ← e2, ← e3], by rw [← e4, ← e5, ← e6, ← e7]⟩

end AsIf.AArch64.AdamWMomentsNEON
