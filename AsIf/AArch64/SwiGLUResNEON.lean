import AsIf.AArch64.EFTDot2NEON
import AsIf.X86.SwiGLURes

/-!
Gated residual `res + gate * up`, a loop over four-lane vectors: the 40 bytes
of `as_if_swiglu_res_neon_loop` (`kernels/aarch64/swiglu_res_neon.S`).

`neon_swiglu_res_correct` assumes nonwrapping buffers and the listed aliasing
conditions, and covers any vector count below 2^64: termination, preserved
registers, memory outside the outputs and every stored lane.

`neon_swiglu_res_eq_avx512` equates the lane arithmetic with the x86 model
when the listed inputs and intermediate results are finite.
-/

namespace AsIf.AArch64.SwiGLUResNEON

open AsIf AsIf.AArch64.ISA

/-- Exact 40-byte `.text` of `as_if_swiglu_res_neon_loop`
(`kernels/aarch64/swiglu_res_neon.S`,
SHA-256 `e7e7dcfdf7fcc555ec5d15eaeb9c7573c82c22fa8eeb157f6883b9ee4177f5ce`). -/
def bytes : List Byte :=
  [ 0x23, 0x01, 0x00, 0xb4, 0x00, 0x00, 0xc0, 0x3d, 0x21, 0x04, 0xc1, 0x3c,
    0x42, 0x04, 0xc1, 0x3c, 0x21, 0xdc, 0x22, 0x6e, 0x00, 0xd4, 0x21, 0x4e,
    0x00, 0x04, 0x81, 0x3c, 0x63, 0x04, 0x00, 0xf1, 0x21, 0xff, 0xff, 0x54,
    0xc0, 0x03, 0x5f, 0xd6 ]

private abbrev x0 : XReg := ⟨0, by decide⟩
private abbrev x1 : XReg := ⟨1, by decide⟩
private abbrev x2 : XReg := ⟨2, by decide⟩
private abbrev x3 : XReg := ⟨3, by decide⟩
private abbrev v0 : VReg := ⟨0, by decide⟩
private abbrev v1 : VReg := ⟨1, by decide⟩
private abbrev v2 : VReg := ⟨2, by decide⟩

private def opsLoop : List Instr :=
  [ .ldrQ v0 x0,
    .ldrQPost16 v1 x1,
    .ldrQPost16 v2 x2,
    .fmul4s v1 v1 v2,
    .fadd4s v0 v0 v1,
    .strQPost16 v0 x0,
    .subsX1 x3 x3 ]

theorem decode_entry : decodeAt bytes 0  = some ([],      .cbz x3 36 4) := by decide +kernel
theorem decode_loop  : decodeAt bytes 4  = some (opsLoop, .bne 4 36)    := by decide +kernel
theorem decode_done  : decodeAt bytes 36 = some ([],      .ret)         := by decide +kernel

/-- Lane function of the NEON leaf. Every operation is rounded separately. -/
def swigluResLaneNeon (res gate up : DWord) : DWord :=
  fadd32 res (fmul32 gate up)

def swigluResVec4 (vr vg vu : Vec4) : Vec4 :=
  fun i => swigluResLaneNeon (vr i) (vg i) (vu i)

def swigluResMemNeon (src : Memory) : Nat → Nat → Nat → Nat → Memory → Memory
  | 0, _, _, _, mem => mem
  | n + 1, pr, pg, pu, mem =>
    let vr := loadVec4 src pr
    let vg := loadVec4 src pg
    let vu := loadVec4 src pu
    let m1 := storeVec4 mem pr (swigluResVec4 vr vg vu)
    swigluResMemNeon src n (pr + 16) (pg + 16) (pu + 16) m1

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

private theorem swigluResMemNeon_outside (src : Memory) :
    ∀ n pr pg pu m p,
      (p < pr ∨ pr + 16 * n ≤ p) →
      swigluResMemNeon src n pr pg pu m p = m p
  | 0, _, _, _, _, _, _ => rfl
  | n + 1, pr, pg, pu, m, p, hp => by
    simp only [swigluResMemNeon]
    rw [swigluResMemNeon_outside src n (pr + 16) (pg + 16) (pu + 16) _ p (by omega)]
    rw [storeVec4_outside _ pr p _ (by omega)]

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

private theorem swigluResMemNeon_read (src : Memory) :
    ∀ n pr pg pu m,
      ∀ k < n, ∀ i : Fin 4,
        loadVec4 (swigluResMemNeon src n pr pg pu m) (pr + 16 * k) i =
          swigluResLaneNeon
            (loadVec4 src (pr + 16 * k) i)
            (loadVec4 src (pg + 16 * k) i)
            (loadVec4 src (pu + 16 * k) i)
  | 0, _, _, _, _, _, hk, _ => by omega
  | n + 1, pr, pg, pu, m, 0, _, i => by
    simp only [swigluResMemNeon, Nat.mul_zero, Nat.add_zero]
    have hreg : ∀ p, pr ≤ p → p < pr + 16 →
        swigluResMemNeon src n (pr + 16) (pg + 16) (pu + 16)
          (storeVec4 m pr (swigluResVec4 (loadVec4 src pr) (loadVec4 src pg) (loadVec4 src pu))) p =
        storeVec4 m pr (swigluResVec4 (loadVec4 src pr) (loadVec4 src pg) (loadVec4 src pu)) p :=
      fun p h1 h2 => swigluResMemNeon_outside src n _ _ _ _ p (by omega)
    rw [loadVec4_eq_of_region hreg, loadVec4_storeVec4_same]; rfl
  | n + 1, pr, pg, pu, m, k + 1, hk, i => by
    simp only [swigluResMemNeon]
    have h1 : pr + 16 * (k + 1) = (pr + 16) + 16 * k := by omega
    have h2 : pg + 16 * (k + 1) = (pg + 16) + 16 * k := by omega
    have h3 : pu + 16 * (k + 1) = (pu + 16) + 16 * k := by omega
    rw [h1, h2, h3]
    exact swigluResMemNeon_read src n (pr + 16) (pg + 16) (pu + 16) _ k (by omega) i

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
    let vr := loadVec4 s.mem (s.x x0).toNat
    let vg := loadVec4 s.mem (s.x x1).toNat
    let vu := loadVec4 s.mem (s.x x2).toNat
    e.x x0 = s.x x0 + BitVec.ofNat 64 16 ∧
    e.x x1 = s.x x1 + BitVec.ofNat 64 16 ∧
    e.x x2 = s.x x2 + BitVec.ofNat 64 16 ∧
    e.x x3 = s.x x3 - BitVec.ofNat 64 1 ∧
    (∀ r : XReg, r ≠ x0 → r ≠ x1 → r ≠ x2 → r ≠ x3 → e.x r = s.x r) ∧
    e.mem = storeVec4 s.mem (s.x x0).toNat (swigluResVec4 vr vg vu) ∧
    e.zf = (s.x x3 - BitVec.ofNat 64 1 == 0#64) := by
  dsimp only
  simp only [opsLoop, eval, List.foldl_cons, List.foldl_nil, step, State.setV, State.setX]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [x0, x1, x2, x3]
  · simp [x0, x1, x2, x3]
  · simp [x0, x1, x2, x3]
  · simp [x0, x1, x2, x3]
  · intro r hr0 hr1 hr2 hr3
    have h0 : r ≠ 0 := hr0; have h1 : r ≠ 1 := hr1
    simp [h0, h1, hr2, hr3]
  · simp [x0, x1, x2, v0, v1, v2]; rfl
  · simp [x0, x1, x2, x3]

private theorem loop_run (src : Memory) :
    ∀ k (s : State),
      k > 0 → k < 2 ^ 64 →
      s.x x3 = BitVec.ofNat 64 k →
      (s.x x0).toNat + 16 * k < 2 ^ 64 →
      (s.x x1).toNat + 16 * k < 2 ^ 64 →
      (s.x x2).toNat + 16 * k < 2 ^ 64 →
      (∀ p, (s.x x0).toNat ≤ p → p < (s.x x0).toNat + 16 * k → s.mem p = src p) →
      (∀ p, (s.x x1).toNat ≤ p → p < (s.x x1).toNat + 16 * k → s.mem p = src p) →
      (∀ p, (s.x x2).toNat ≤ p → p < (s.x x2).toNat + 16 * k → s.mem p = src p) →
      ((s.x x0).toNat + 16 * k ≤ (s.x x1).toNat ∨ (s.x x1).toNat + 16 * k ≤ (s.x x0).toNat) →
      ((s.x x0).toNat + 16 * k ≤ (s.x x2).toNat ∨ (s.x x2).toNat + 16 * k ≤ (s.x x0).toNat) →
      ∃ sFinal,
        Run bytes 4 s sFinal ∧
        (∀ r : XReg, r ≠ x0 → r ≠ x1 → r ≠ x2 → r ≠ x3 → sFinal.x r = s.x r) ∧
        sFinal.mem = swigluResMemNeon src k (s.x x0).toNat (s.x x1).toNat (s.x x2).toNat s.mem
  | 0, _, hk, _, _, _, _, _, _, _, _, _, _ => by omega
  | 1, s, _, _, hx3, _, _, _, hmr, hmg, hmu, _, _ => by
    have hsum := loop_step_summary s
    generalize he : eval s opsLoop = e at hsum
    obtain ⟨_, _, _, _, hrx, hmem, hzf⟩ := hsum
    have hzfT : e.zf = true := by rw [hzf, hx3]; decide
    have hvr : loadVec4 s.mem (s.x x0).toNat = loadVec4 src (s.x x0).toNat :=
      loadVec4_eq_of_region (fun p h1 h2 => hmr p h1 (by omega))
    have hvg : loadVec4 s.mem (s.x x1).toNat = loadVec4 src (s.x x1).toNat :=
      loadVec4_eq_of_region (fun p h1 h2 => hmg p h1 (by omega))
    have hvu : loadVec4 s.mem (s.x x2).toNat = loadVec4 src (s.x x2).toNat :=
      loadVec4_eq_of_region (fun p h1 h2 => hmu p h1 (by omega))
    refine ⟨e, ?_, hrx, ?_⟩
    · apply Run.bne decode_loop
      rw [he]; simp only [hzfT, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact Run.ret decode_done
    · rw [hmem, hvr, hvg, hvu]; rfl
  | k + 2, s, _, hk, hx3, h0b, h1b, h2b, hmr, hmg, hmu, hd01, hd02 => by
    have hsum := loop_step_summary s
    generalize he : eval s opsLoop = e at hsum
    obtain ⟨he0, he1, he2, he3, hrx, hmem, hzf⟩ := hsum
    have hsub : s.x x3 - BitVec.ofNat 64 1 = BitVec.ofNat 64 (k + 1) := by
      rw [hx3]; exact sub1_toNat (k + 1) hk
    have hzfF : e.zf = false := by
      rw [hzf, hsub]; simp only [beq_eq_false_iff_ne, ne_eq]
      intro h0; have htn := congrArg BitVec.toNat h0; simp only [BitVec.toNat_ofNat] at htn; omega
    have hn0 : (e.x x0).toNat = (s.x x0).toNat + 16 := by rw [he0]; exact add16_toNat _ (by omega)
    have hn1 : (e.x x1).toNat = (s.x x1).toNat + 16 := by rw [he1]; exact add16_toNat _ (by omega)
    have hn2 : (e.x x2).toNat = (s.x x2).toNat + 16 := by rw [he2]; exact add16_toNat _ (by omega)
    have hvr : loadVec4 s.mem (s.x x0).toNat = loadVec4 src (s.x x0).toNat :=
      loadVec4_eq_of_region (fun p h1 h2 => hmr p h1 (by omega))
    have hvg : loadVec4 s.mem (s.x x1).toNat = loadVec4 src (s.x x1).toNat :=
      loadVec4_eq_of_region (fun p h1 h2 => hmg p h1 (by omega))
    have hvu : loadVec4 s.mem (s.x x2).toNat = loadVec4 src (s.x x2).toNat :=
      loadVec4_eq_of_region (fun p h1 h2 => hmu p h1 (by omega))
    have hmr' : ∀ p, (e.x x0).toNat ≤ p → p < (e.x x0).toNat + 16 * (k + 1) → e.mem p = src p := by
      intro p h1 h2; rw [hmem, storeVec4_outside _ _ p _ (by rw [hn0] at h1 h2; omega)]
      exact hmr p (by rw [hn0] at h1; omega) (by rw [hn0] at h2; omega)
    have hmg' : ∀ p, (e.x x1).toNat ≤ p → p < (e.x x1).toNat + 16 * (k + 1) → e.mem p = src p := by
      intro p h1 h2; rw [hmem, storeVec4_outside _ _ p _ (by rw [hn1] at h1 h2; omega)]
      exact hmg p (by rw [hn1] at h1; omega) (by rw [hn1] at h2; omega)
    have hmu' : ∀ p, (e.x x2).toNat ≤ p → p < (e.x x2).toNat + 16 * (k + 1) → e.mem p = src p := by
      intro p h1 h2; rw [hmem, storeVec4_outside _ _ p _ (by rw [hn2] at h1 h2; omega)]
      exact hmu p (by rw [hn2] at h1; omega) (by rw [hn2] at h2; omega)
    obtain ⟨sFinal, hrun, hrx', hmem'⟩ :=
      loop_run src (k + 1) e (by omega) (by omega) (by rw [he3, hsub])
        (by rw [hn0]; omega) (by rw [hn1]; omega) (by rw [hn2]; omega)
        hmr' hmg' hmu' (by rw [hn0, hn1]; omega) (by rw [hn0, hn2]; omega)
    refine ⟨sFinal, ?_, ?_, ?_⟩
    · apply Run.bne decode_loop
      rw [he]; simp only [hzfF, Bool.not_false, ↓reduceIte]
      exact hrun
    · intro r h0 h1 h2 h3; rw [hrx' r h0 h1 h2 h3, hrx r h0 h1 h2 h3]
    · rw [hmem', hn0, hn1, hn2, hmem, hvr, hvg, hvu]; rfl

/-- Modeled execution of the 40 bytes of `as_if_swiglu_res_neon_loop`:
termination, preserved registers, memory frame and every stored lane. -/
theorem neon_swiglu_res_correct (s : State) (n : Nat)
    (hn   : n < 2 ^ 64)
    (hx3  : s.x x3 = BitVec.ofNat 64 n)
    (h0b  : (s.x x0).toNat + 16 * n < 2 ^ 64)
    (h1b  : (s.x x1).toNat + 16 * n < 2 ^ 64)
    (h2b  : (s.x x2).toNat + 16 * n < 2 ^ 64)
    (hd01 : (s.x x0).toNat + 16 * n ≤ (s.x x1).toNat ∨ (s.x x1).toNat + 16 * n ≤ (s.x x0).toNat)
    (hd02 : (s.x x0).toNat + 16 * n ≤ (s.x x2).toNat ∨ (s.x x2).toNat + 16 * n ≤ (s.x x0).toNat) :
    ∃ sFinal,
      Run bytes 0 s sFinal ∧
      (∀ r : XReg, r ≠ x0 → r ≠ x1 → r ≠ x2 → r ≠ x3 → sFinal.x r = s.x r) ∧
      (∀ k < n, ∀ i : Fin 4,
        loadVec4 sFinal.mem ((s.x x0).toNat + 16 * k) i =
          swigluResLaneNeon
            (loadVec4 s.mem ((s.x x0).toNat + 16 * k) i)
            (loadVec4 s.mem ((s.x x1).toNat + 16 * k) i)
            (loadVec4 s.mem ((s.x x2).toNat + 16 * k) i)) ∧
      (∀ p, (p < (s.x x0).toNat ∨ (s.x x0).toNat + 16 * n ≤ p) →
        sFinal.mem p = s.mem p) := by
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
    obtain ⟨sFinal, hrun4, hrx, hmem⟩ :=
      loop_run s.mem (m + 1) s (by omega) hn hx3 h0b h1b h2b
        (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) hd01 hd02
    refine ⟨sFinal, ?_, hrx, ?_, ?_⟩
    · apply Run.cbz decode_entry
      simp only [eval, List.foldl_nil, hcbz, Bool.false_eq_true, ↓reduceIte]
      exact hrun4
    · intro k hk i; rw [hmem]; exact swigluResMemNeon_read s.mem (m + 1) _ _ _ s.mem k hk i
    · intro p hp; rw [hmem]; exact swigluResMemNeon_outside s.mem (m + 1) _ _ _ s.mem p hp

/-- The NEON and x86 lane functions agree under the listed finiteness
hypotheses. -/
theorem neon_swiglu_res_eq_avx512 (res gate up : DWord)
    (hr : res.toNat % 0x80000000 < 0x7f800000)
    (hg : gate.toNat % 0x80000000 < 0x7f800000)
    (hu : up.toNat % 0x80000000 < 0x7f800000)
    (hp : (fmul32 gate up).toNat % 0x80000000 < 0x7f800000) :
    swigluResLaneNeon res gate up = AsIf.X86.SwiGLURes.swigluResLaneX86 res gate up := by
  unfold swigluResLaneNeon AsIf.X86.SwiGLURes.swigluResLaneX86
  have e1 := AsIf.AArch64.EFTDot2NEON.fmul32_eq_x86 gate up hg hu
  have e2 := AsIf.AArch64.EFTDot2NEON.fadd32_eq_x86 res (fmul32 gate up) hr hp
  simp only [AsIf.X86.ISA.fpBin32] at e1 e2
  rw [← e1, ← e2]

end AsIf.AArch64.SwiGLUResNEON
