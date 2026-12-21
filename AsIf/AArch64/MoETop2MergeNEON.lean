import AsIf.AArch64.EFTDot2NEON
import AsIf.X86.MoETop2Merge

/-!
Two-term weighted sum `w0 * e0 + w1 * e1`, a loop over four-lane vectors: the
48 bytes of `as_if_moe_top2_merge_neon_loop`
(`kernels/aarch64/moe_top2_merge_neon.S`).

`neon_moe_top2_merge_correct` assumes nonwrapping buffers and the listed
aliasing conditions, and covers any vector count below 2^64: termination,
preserved registers, memory outside the outputs and every stored lane.

`neon_moe_top2_merge_eq_avx512` equates the lane arithmetic with the x86 model
when the listed inputs and intermediate results are finite.
-/

namespace AsIf.AArch64.MoETop2MergeNEON

open AsIf AsIf.AArch64.ISA

/-- Exact 48-byte `.text` of `as_if_moe_top2_merge_neon_loop`
(`kernels/aarch64/moe_top2_merge_neon.S`,
SHA-256 `35280dba51eb51b2cfdf92bf6d6bec226d58ea28217d67b5f5169adec470070f`). -/
def bytes : List Byte :=
  [ 0x63, 0x01, 0x00, 0xb4, 0x02, 0x04, 0x04, 0x4e, 0x23, 0x04, 0x04, 0x4e,
    0x20, 0x04, 0xc1, 0x3c, 0x41, 0x04, 0xc1, 0x3c, 0x40, 0xdc, 0x20, 0x6e,
    0x61, 0xdc, 0x21, 0x6e, 0x00, 0xd4, 0x21, 0x4e, 0x00, 0x04, 0x81, 0x3c,
    0x63, 0x04, 0x00, 0xf1, 0x21, 0xff, 0xff, 0x54, 0xc0, 0x03, 0x5f, 0xd6 ]

private abbrev x0 : XReg := ⟨0, by decide⟩
private abbrev x1 : XReg := ⟨1, by decide⟩
private abbrev x2 : XReg := ⟨2, by decide⟩
private abbrev x3 : XReg := ⟨3, by decide⟩
private abbrev v0 : VReg := ⟨0, by decide⟩
private abbrev v1 : VReg := ⟨1, by decide⟩
private abbrev v2 : VReg := ⟨2, by decide⟩
private abbrev v3 : VReg := ⟨3, by decide⟩

private def opsLoop : List Instr :=
  [ .ldrQPost16 v0 x1,
    .ldrQPost16 v1 x2,
    .fmul4s v0 v2 v0,
    .fmul4s v1 v3 v1,
    .fadd4s v0 v0 v1,
    .strQPost16 v0 x0,
    .subsX1 x3 x3 ]

private def opsEntry : List Instr :=
  .dup4s v2 v0 :: .dup4s v3 v1 :: opsLoop

theorem decode_entry : decodeAt bytes 0  = some ([],       .cbz x3 44 4) := by decide +kernel
theorem decode_prol  : decodeAt bytes 4  = some (opsEntry, .bne 12 44)   := by decide +kernel
theorem decode_loop  : decodeAt bytes 12 = some (opsLoop,  .bne 12 44)   := by decide +kernel
theorem decode_done  : decodeAt bytes 44 = some ([],       .ret)         := by decide +kernel

/-- Lane function of the NEON leaf. Every operation is rounded separately. -/
def moeTop2LaneNeon (w0 w1 e0 e1 : DWord) : DWord :=
  fadd32 (fmul32 w0 e0) (fmul32 w1 e1)

def moeTop2Vec4 (w0 w1 : DWord) (ve0 ve1 : Vec4) : Vec4 :=
  fun i => moeTop2LaneNeon w0 w1 (ve0 i) (ve1 i)

def moeTop2MemNeon (w0 w1 : DWord) (src : Memory) : Nat → Nat → Nat → Nat → Memory → Memory
  | 0, _, _, _, mem => mem
  | n + 1, pdst, pe0, pe1, mem =>
    let ve0 := loadVec4 src pe0
    let ve1 := loadVec4 src pe1
    let m1  := storeVec4 mem pdst (moeTop2Vec4 w0 w1 ve0 ve1)
    moeTop2MemNeon w0 w1 src n (pdst + 16) (pe0 + 16) (pe1 + 16) m1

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

private theorem moeTop2MemNeon_outside (w0 w1 : DWord) (src : Memory) :
    ∀ n pdst pe0 pe1 m p,
      (p < pdst ∨ pdst + 16 * n ≤ p) →
      moeTop2MemNeon w0 w1 src n pdst pe0 pe1 m p = m p
  | 0, _, _, _, _, _, _ => rfl
  | n + 1, pdst, pe0, pe1, m, p, hp => by
    simp only [moeTop2MemNeon]
    rw [moeTop2MemNeon_outside w0 w1 src n (pdst + 16) (pe0 + 16) (pe1 + 16) _ p (by omega)]
    rw [storeVec4_outside _ pdst p _ (by omega)]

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

private theorem moeTop2MemNeon_read (w0 w1 : DWord) (src : Memory) :
    ∀ n pdst pe0 pe1 m,
      ∀ k < n, ∀ i : Fin 4,
        loadVec4 (moeTop2MemNeon w0 w1 src n pdst pe0 pe1 m) (pdst + 16 * k) i =
          moeTop2LaneNeon w0 w1 (loadVec4 src (pe0 + 16 * k) i) (loadVec4 src (pe1 + 16 * k) i)
  | 0, _, _, _, _, _, hk, _ => by omega
  | n + 1, pdst, pe0, pe1, m, 0, _, i => by
    simp only [moeTop2MemNeon, Nat.mul_zero, Nat.add_zero]
    have hreg : ∀ p, pdst ≤ p → p < pdst + 16 →
        moeTop2MemNeon w0 w1 src n (pdst + 16) (pe0 + 16) (pe1 + 16)
          (storeVec4 m pdst (moeTop2Vec4 w0 w1 (loadVec4 src pe0) (loadVec4 src pe1))) p =
        storeVec4 m pdst (moeTop2Vec4 w0 w1 (loadVec4 src pe0) (loadVec4 src pe1)) p :=
      fun p h1 h2 => moeTop2MemNeon_outside w0 w1 src n _ _ _ _ p (by omega)
    rw [loadVec4_eq_of_region hreg, loadVec4_storeVec4_same]; rfl
  | n + 1, pdst, pe0, pe1, m, k + 1, hk, i => by
    simp only [moeTop2MemNeon]
    have h0 : pdst + 16 * (k + 1) = (pdst + 16) + 16 * k := by omega
    have h1 : pe0  + 16 * (k + 1) = (pe0  + 16) + 16 * k := by omega
    have h2 : pe1  + 16 * (k + 1) = (pe1  + 16) + 16 * k := by omega
    rw [h0, h1, h2]
    exact moeTop2MemNeon_read w0 w1 src n (pdst + 16) (pe0 + 16) (pe1 + 16) _ k (by omega) i

private theorem add16_toNat (a : QWord) (h : a.toNat + 16 < 2 ^ 64) :
    (a + BitVec.ofNat 64 16).toNat = a.toNat + 16 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem sub1_toNat (k : Nat) (_hk : k + 1 < 2 ^ 64) :
    BitVec.ofNat 64 (k + 1) - BitVec.ofNat 64 1 = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem loop_step_summary (s : State) (w0 w1 : DWord)
    (hv2 : s.v v2 = fun _ => w0) (hv3 : s.v v3 = fun _ => w1) :
    let e := eval s opsLoop
    let ve0 := loadVec4 s.mem (s.x x1).toNat
    let ve1 := loadVec4 s.mem (s.x x2).toNat
    e.x x0 = s.x x0 + BitVec.ofNat 64 16 ∧
    e.x x1 = s.x x1 + BitVec.ofNat 64 16 ∧
    e.x x2 = s.x x2 + BitVec.ofNat 64 16 ∧
    e.x x3 = s.x x3 - BitVec.ofNat 64 1 ∧
    (∀ r : XReg, r ≠ x0 → r ≠ x1 → r ≠ x2 → r ≠ x3 → e.x r = s.x r) ∧
    (e.v v2 = (fun _ => w0) ∧ e.v v3 = (fun _ => w1)) ∧
    e.mem = storeVec4 s.mem (s.x x0).toNat (moeTop2Vec4 w0 w1 ve0 ve1) ∧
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
  · exact ⟨by simp [v0, v1, v2]; exact hv2, by simp [v0, v1, v3]; exact hv3⟩
  · simp [x0, x1, x2, v0, v1, v2, v3]
    have h2 : ∀ i, s.v 2 i = w0 := fun i => congrFun hv2 i
    have h3 : ∀ i, s.v 3 i = w1 := fun i => congrFun hv3 i
    congr 1; funext i; simp only [moeTop2Vec4, moeTop2LaneNeon, h2, h3]
  · simp [x0, x1, x2, x3]

private theorem loop_run (w0 w1 : DWord) (src : Memory) :
    ∀ k (s : State),
      k > 0 → k < 2 ^ 64 →
      s.x x3 = BitVec.ofNat 64 k →
      s.v v2 = (fun _ => w0) → s.v v3 = (fun _ => w1) →
      (s.x x0).toNat + 16 * k < 2 ^ 64 →
      (s.x x1).toNat + 16 * k < 2 ^ 64 →
      (s.x x2).toNat + 16 * k < 2 ^ 64 →
      (∀ p, (s.x x1).toNat ≤ p → p < (s.x x1).toNat + 16 * k → s.mem p = src p) →
      (∀ p, (s.x x2).toNat ≤ p → p < (s.x x2).toNat + 16 * k → s.mem p = src p) →
      ((s.x x0).toNat + 16 * k ≤ (s.x x1).toNat ∨ (s.x x1).toNat + 16 * k ≤ (s.x x0).toNat) →
      ((s.x x0).toNat + 16 * k ≤ (s.x x2).toNat ∨ (s.x x2).toNat + 16 * k ≤ (s.x x0).toNat) →
      ∃ sFinal,
        Run bytes 12 s sFinal ∧
        (∀ r : XReg, r ≠ x0 → r ≠ x1 → r ≠ x2 → r ≠ x3 → sFinal.x r = s.x r) ∧
        sFinal.mem = moeTop2MemNeon w0 w1 src k (s.x x0).toNat (s.x x1).toNat (s.x x2).toNat s.mem
  | 0, _, hk, _, _, _, _, _, _, _, _, _, _, _ => by omega
  | 1, s, _, _, hx3, hv2, hv3, _, _, _, hme0, hme1, _, _ => by
    have hsum := loop_step_summary s w0 w1 hv2 hv3
    generalize he : eval s opsLoop = e at hsum
    obtain ⟨_, _, _, _, hrx, _, hmem, hzf⟩ := hsum
    have hzfT : e.zf = true := by rw [hzf, hx3]; decide
    have hve0 : loadVec4 s.mem (s.x x1).toNat = loadVec4 src (s.x x1).toNat :=
      loadVec4_eq_of_region (fun p h1 h2 => hme0 p h1 (by omega))
    have hve1 : loadVec4 s.mem (s.x x2).toNat = loadVec4 src (s.x x2).toNat :=
      loadVec4_eq_of_region (fun p h1 h2 => hme1 p h1 (by omega))
    refine ⟨e, ?_, hrx, ?_⟩
    · apply Run.bne decode_loop
      rw [he]; simp only [hzfT, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact Run.ret decode_done
    · rw [hmem, hve0, hve1]; rfl
  | k + 2, s, _, hk, hx3, hv2, hv3, h0b, h1b, h2b, hme0, hme1, hd01, hd02 => by
    have hsum := loop_step_summary s w0 w1 hv2 hv3
    generalize he : eval s opsLoop = e at hsum
    obtain ⟨he0, he1, he2, he3, hrx, ⟨he_v2, he_v3⟩, hmem, hzf⟩ := hsum
    have hsub : s.x x3 - BitVec.ofNat 64 1 = BitVec.ofNat 64 (k + 1) := by
      rw [hx3]; exact sub1_toNat (k + 1) hk
    have hzfF : e.zf = false := by
      rw [hzf, hsub]; simp only [beq_eq_false_iff_ne, ne_eq]
      intro h0; have htn := congrArg BitVec.toNat h0; simp only [BitVec.toNat_ofNat] at htn; omega
    have hn0 : (e.x x0).toNat = (s.x x0).toNat + 16 := by rw [he0]; exact add16_toNat _ (by omega)
    have hn1 : (e.x x1).toNat = (s.x x1).toNat + 16 := by rw [he1]; exact add16_toNat _ (by omega)
    have hn2 : (e.x x2).toNat = (s.x x2).toNat + 16 := by rw [he2]; exact add16_toNat _ (by omega)
    have hve0 : loadVec4 s.mem (s.x x1).toNat = loadVec4 src (s.x x1).toNat :=
      loadVec4_eq_of_region (fun p h1 h2 => hme0 p h1 (by omega))
    have hve1 : loadVec4 s.mem (s.x x2).toNat = loadVec4 src (s.x x2).toNat :=
      loadVec4_eq_of_region (fun p h1 h2 => hme1 p h1 (by omega))
    have hme0' : ∀ p, (e.x x1).toNat ≤ p → p < (e.x x1).toNat + 16 * (k + 1) → e.mem p = src p := by
      intro p h1 h2; rw [hmem, storeVec4_outside _ _ p _ (by rw [hn1] at h1 h2; omega)]
      exact hme0 p (by rw [hn1] at h1; omega) (by rw [hn1] at h2; omega)
    have hme1' : ∀ p, (e.x x2).toNat ≤ p → p < (e.x x2).toNat + 16 * (k + 1) → e.mem p = src p := by
      intro p h1 h2; rw [hmem, storeVec4_outside _ _ p _ (by rw [hn2] at h1 h2; omega)]
      exact hme1 p (by rw [hn2] at h1; omega) (by rw [hn2] at h2; omega)
    obtain ⟨sFinal, hrun, hrx', hmem'⟩ :=
      loop_run w0 w1 src (k + 1) e (by omega) (by omega) (by rw [he3, hsub])
        he_v2 he_v3 (by rw [hn0]; omega) (by rw [hn1]; omega) (by rw [hn2]; omega)
        hme0' hme1' (by rw [hn0, hn1]; omega) (by rw [hn0, hn2]; omega)
    refine ⟨sFinal, ?_, ?_, ?_⟩
    · apply Run.bne decode_loop
      rw [he]; simp only [hzfF, Bool.not_false, ↓reduceIte]
      exact hrun
    · intro r h0 h1 h2 h3; rw [hrx' r h0 h1 h2 h3, hrx r h0 h1 h2 h3]
    · rw [hmem', hn0, hn1, hn2, hmem, hve0, hve1]; rfl

/-- Modeled execution of the 48 bytes of `as_if_moe_top2_merge_neon_loop`:
termination, preserved registers, memory frame and every stored lane. -/
theorem neon_moe_top2_merge_correct (s : State) (n : Nat)
    (hn   : n < 2 ^ 64)
    (hx3  : s.x x3 = BitVec.ofNat 64 n)
    (h0b  : (s.x x0).toNat + 16 * n < 2 ^ 64)
    (h1b  : (s.x x1).toNat + 16 * n < 2 ^ 64)
    (h2b  : (s.x x2).toNat + 16 * n < 2 ^ 64)
    (hd01 : (s.x x0).toNat + 16 * n ≤ (s.x x1).toNat ∨ (s.x x1).toNat + 16 * n ≤ (s.x x0).toNat)
    (hd02 : (s.x x0).toNat + 16 * n ≤ (s.x x2).toNat ∨ (s.x x2).toNat + 16 * n ≤ (s.x x0).toNat) :
    let w0 := s.v v0 ⟨0, by decide⟩
    let w1 := s.v v1 ⟨0, by decide⟩
    ∃ sFinal,
      Run bytes 0 s sFinal ∧
      (∀ r : XReg, r ≠ x0 → r ≠ x1 → r ≠ x2 → r ≠ x3 → sFinal.x r = s.x r) ∧
      (∀ k < n, ∀ i : Fin 4,
        loadVec4 sFinal.mem ((s.x x0).toNat + 16 * k) i =
          moeTop2LaneNeon w0 w1
            (loadVec4 s.mem ((s.x x1).toNat + 16 * k) i)
            (loadVec4 s.mem ((s.x x2).toNat + 16 * k) i)) ∧
      (∀ p, (p < (s.x x0).toNat ∨ (s.x x0).toNat + 16 * n ≤ p) →
        sFinal.mem p = s.mem p) := by
  dsimp only
  let w0 := s.v v0 ⟨0, by decide⟩
  let w1 := s.v v1 ⟨0, by decide⟩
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
    let sProl : State := eval s [.dup4s v2 v0, .dup4s v3 v1]
    have hsProl_eq : eval s opsEntry = eval sProl opsLoop := by simp [sProl, opsEntry, eval]
    have hsp_v2 : sProl.v v2 = (fun _ => w0) := by simp [sProl, eval, step, State.setV, v0, v2, v3, w0]
    have hsp_v3 : sProl.v v3 = (fun _ => w1) := by simp [sProl, eval, step, State.setV, v1, v2, v3, w1]
    have hsp_x : ∀ r, sProl.x r = s.x r := by intro r; simp [sProl, eval, step, State.setV]
    have hsp_mem : sProl.mem = s.mem := by simp [sProl, eval, step, State.setV]
    have hsum := loop_step_summary sProl w0 w1 hsp_v2 hsp_v3
    generalize he : eval sProl opsLoop = e at hsum
    obtain ⟨he0, he1, he2, he3, hrx, ⟨he_v2, he_v3⟩, hmem, hzf⟩ := hsum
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
      have hme0' : ∀ p, (e.x x1).toNat ≤ p → p < (e.x x1).toNat + 16 * (m' + 1) → e.mem p = s.mem p := by
        intro p h1 h2; simp only [hmem, hsp_x, hsp_mem]
        exact storeVec4_outside _ _ p _ (by rw [hn1] at h1 h2; omega)
      have hme1' : ∀ p, (e.x x2).toNat ≤ p → p < (e.x x2).toNat + 16 * (m' + 1) → e.mem p = s.mem p := by
        intro p h1 h2; simp only [hmem, hsp_x, hsp_mem]
        exact storeVec4_outside _ _ p _ (by rw [hn2] at h1 h2; omega)
      obtain ⟨sFinal, hrun12, hrx', hmem'⟩ :=
        loop_run w0 w1 s.mem (m' + 1) e (by omega) (by omega) (by rw [he3, hsub])
          he_v2 he_v3 (by rw [hn0]; omega) (by rw [hn1]; omega) (by rw [hn2]; omega)
          hme0' hme1' (by rw [hn0, hn1]; omega) (by rw [hn0, hn2]; omega)
      have hmem_full : sFinal.mem = moeTop2MemNeon w0 w1 s.mem (m' + 2)
          (s.x x0).toNat (s.x x1).toNat (s.x x2).toNat s.mem := by
        rw [hmem', hn0, hn1, hn2, hmem, hsp_x, hsp_mem]; rfl
      refine ⟨sFinal, ?_, ?_, ?_, ?_⟩
      · apply Run.cbz decode_entry
        simp only [eval, List.foldl_nil, hcbz, Bool.false_eq_true, ↓reduceIte]
        apply Run.bne decode_prol
        rw [hsProl_eq, he]; simp only [hzfF, Bool.not_false, ↓reduceIte]
        exact hrun12
      · intro r h0 h1 h2 h3; rw [hrx' r h0 h1 h2 h3, hrx r h0 h1 h2 h3, hsp_x r]
      · intro k hk i; rw [hmem_full]; exact moeTop2MemNeon_read w0 w1 s.mem (m' + 2) _ _ _ s.mem k hk i
      · intro p hp; rw [hmem_full]; exact moeTop2MemNeon_outside w0 w1 s.mem (m' + 2) _ _ _ s.mem p hp

/-- The NEON and x86 lane functions agree under the listed finiteness
hypotheses. -/
theorem neon_moe_top2_merge_eq_avx512 (w0 w1 e0 e1 : DWord)
    (hw0 : w0.toNat % 0x80000000 < 0x7f800000)
    (hw1 : w1.toNat % 0x80000000 < 0x7f800000)
    (he0 : e0.toNat % 0x80000000 < 0x7f800000)
    (he1 : e1.toNat % 0x80000000 < 0x7f800000)
    (hp0 : (fmul32 w0 e0).toNat % 0x80000000 < 0x7f800000)
    (hp1 : (fmul32 w1 e1).toNat % 0x80000000 < 0x7f800000) :
    moeTop2LaneNeon w0 w1 e0 e1 =
      AsIf.X86.MoETop2Merge.moeTop2LaneX86 w0 w1 e0 e1 := by
  unfold moeTop2LaneNeon AsIf.X86.MoETop2Merge.moeTop2LaneX86
  have m0 := AsIf.AArch64.EFTDot2NEON.fmul32_eq_x86 w0 e0 hw0 he0
  have m1 := AsIf.AArch64.EFTDot2NEON.fmul32_eq_x86 w1 e1 hw1 he1
  have a0 := AsIf.AArch64.EFTDot2NEON.fadd32_eq_x86 (fmul32 w0 e0) (fmul32 w1 e1) hp0 hp1
  simp only [AsIf.X86.ISA.fpBin32] at m0 m1 a0
  rw [← m0, ← m1, ← a0]

end AsIf.AArch64.MoETop2MergeNEON
