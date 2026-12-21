import AsIf.AArch64.EFTDot2NEON
import AsIf.X86.DFMul

/-!
Double-word binary32 multiplication, a loop over four-lane vectors: the 72
bytes of `as_if_df_mul_neon_loop` (`kernels/aarch64/df_mul_neon.S`).

`neon_df_mul_correct` assumes nonwrapping buffers and the listed aliasing
conditions, and covers any vector count below 2^64: termination, preserved
registers, memory outside the outputs and every stored lane.

`neon_df_mul_hi_eq_avx512` and `neon_df_mul_lo_eq_avx512` equate the lane
arithmetic with the x86 model when the listed inputs and intermediate results
are finite.
-/

namespace AsIf.AArch64.DFMulNEON

open AsIf AsIf.AArch64.ISA

/-- Exact 72-byte `.text` of `as_if_df_mul_neon_loop`
(`kernels/aarch64/df_mul_neon.S`,
SHA-256 `c0c5c32d8f2204579a82bb212fcc41a09c4bccdab3d0d2da43155b1515e8014d`). -/
def bytes : List Byte :=
  [ 0x24, 0x02, 0x00, 0xb4, 0x00, 0x00, 0xc0, 0x3d, 0x21, 0x00, 0xc0, 0x3d,
    0x42, 0x04, 0xc1, 0x3c, 0x63, 0x04, 0xc1, 0x3c, 0x04, 0xdc, 0x22, 0x6e,
    0x85, 0xf8, 0xa0, 0x6e, 0x05, 0xcc, 0x22, 0x4e, 0x05, 0xcc, 0x23, 0x4e,
    0x25, 0xcc, 0x22, 0x4e, 0x80, 0xd4, 0x25, 0x4e, 0x01, 0xd4, 0xa4, 0x4e,
    0xa1, 0xd4, 0xa1, 0x4e, 0x00, 0x04, 0x81, 0x3c, 0x21, 0x04, 0x81, 0x3c,
    0x84, 0x04, 0x00, 0xf1, 0x21, 0xfe, 0xff, 0x54, 0xc0, 0x03, 0x5f, 0xd6 ]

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

private def opsLoop : List Instr :=
  [ .ldrQ v0 x0,
    .ldrQ v1 x1,
    .ldrQPost16 v2 x2,
    .ldrQPost16 v3 x3,
    .fmul4s v4 v0 v2,
    .fneg4s v5 v4,
    .fmla4s v5 v0 v2,
    .fmla4s v5 v0 v3,
    .fmla4s v5 v1 v2,
    .fadd4s v0 v4 v5,
    .fsub4s v1 v0 v4,
    .fsub4s v1 v5 v1,
    .strQPost16 v0 x0,
    .strQPost16 v1 x1,
    .subsX1 x4 x4 ]

theorem decode_entry : decodeAt bytes 0  = some ([],      .cbz x4 68 4) := by decide +kernel
theorem decode_loop  : decodeAt bytes 4  = some (opsLoop, .bne 4 68)    := by decide +kernel
theorem decode_done  : decodeAt bytes 68 = some ([],      .ret)         := by decide +kernel

def dfMulHiNeon (xh xl yh yl : DWord) : DWord :=
  let p  := fmul32 xh yh
  let e0 := fma32 xh yh (fneg32 p)
  let e1 := fma32 xh yl e0
  let e2 := fma32 xl yh e1
  fadd32 p e2

def dfMulLoNeon (xh xl yh yl : DWord) : DWord :=
  let p  := fmul32 xh yh
  let e0 := fma32 xh yh (fneg32 p)
  let e1 := fma32 xh yl e0
  let e2 := fma32 xl yh e1
  let ph := fadd32 p e2
  fsub32 e2 (fsub32 ph p)

def dfMulHiVec4 (vxh vxl vyh vyl : Vec4) : Vec4 := fun i => dfMulHiNeon (vxh i) (vxl i) (vyh i) (vyl i)
def dfMulLoVec4 (vxh vxl vyh vyl : Vec4) : Vec4 := fun i => dfMulLoNeon (vxh i) (vxl i) (vyh i) (vyl i)

def dfMulMemNeon (src : Memory) : Nat → Nat → Nat → Nat → Nat → Memory → Memory
  | 0, _, _, _, _, mem => mem
  | n + 1, p0, p1, p2, p3, mem =>
    let vh := dfMulHiVec4 (loadVec4 src p0) (loadVec4 src p1) (loadVec4 src p2) (loadVec4 src p3)
    let vl := dfMulLoVec4 (loadVec4 src p0) (loadVec4 src p1) (loadVec4 src p2) (loadVec4 src p3)
    let m1 := storeVec4 mem p0 vh
    let m2 := storeVec4 m1 p1 vl
    dfMulMemNeon src n (p0 + 16) (p1 + 16) (p2 + 16) (p3 + 16) m2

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

private theorem dfMulMemNeon_outside (src : Memory) :
    ∀ n p0 p1 p2 p3 m p,
      (p < p0 ∨ p0 + 16 * n ≤ p) →
      (p < p1 ∨ p1 + 16 * n ≤ p) →
      dfMulMemNeon src n p0 p1 p2 p3 m p = m p
  | 0, _, _, _, _, _, _, _, _ => rfl
  | n + 1, p0, p1, p2, p3, m, p, hp0, hp1 => by
    simp only [dfMulMemNeon]
    rw [dfMulMemNeon_outside src n (p0 + 16) (p1 + 16) (p2 + 16) (p3 + 16) _ p
      (by omega) (by omega)]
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

private theorem dfMulMemNeon_readHi (src : Memory) :
    ∀ n p0 p1 p2 p3 m,
      (p0 + 16 * n ≤ p1 ∨ p1 + 16 * n ≤ p0) →
      ∀ k < n, ∀ i : Fin 4,
        loadVec4 (dfMulMemNeon src n p0 p1 p2 p3 m) (p0 + 16 * k) i =
          dfMulHiNeon (loadVec4 src (p0 + 16 * k) i) (loadVec4 src (p1 + 16 * k) i)
            (loadVec4 src (p2 + 16 * k) i) (loadVec4 src (p3 + 16 * k) i)
  | 0, _, _, _, _, _, _, _, hk, _ => by omega
  | n + 1, p0, p1, p2, p3, m, hd01, 0, _, i => by
    simp only [dfMulMemNeon, Nat.mul_zero, Nat.add_zero]
    have hreg : ∀ p, p0 ≤ p → p < p0 + 16 →
        dfMulMemNeon src n (p0 + 16) (p1 + 16) (p2 + 16) (p3 + 16)
          (storeVec4 (storeVec4 m p0 (dfMulHiVec4 (loadVec4 src p0) (loadVec4 src p1) (loadVec4 src p2) (loadVec4 src p3)))
            p1 (dfMulLoVec4 (loadVec4 src p0) (loadVec4 src p1) (loadVec4 src p2) (loadVec4 src p3))) p =
        storeVec4 (storeVec4 m p0 (dfMulHiVec4 (loadVec4 src p0) (loadVec4 src p1) (loadVec4 src p2) (loadVec4 src p3)))
          p1 (dfMulLoVec4 (loadVec4 src p0) (loadVec4 src p1) (loadVec4 src p2) (loadVec4 src p3)) p :=
      fun p h1 h2 => dfMulMemNeon_outside src n _ _ _ _ _ p (by omega) (by omega)
    rw [loadVec4_eq_of_region hreg, loadVec4_storeVec4_disjoint _ _ (by omega),
        loadVec4_storeVec4_same]; rfl
  | n + 1, p0, p1, p2, p3, m, hd01, k + 1, hk, i => by
    simp only [dfMulMemNeon]
    have h0 : p0 + 16 * (k + 1) = (p0 + 16) + 16 * k := by omega
    have h1 : p1 + 16 * (k + 1) = (p1 + 16) + 16 * k := by omega
    have h2 : p2 + 16 * (k + 1) = (p2 + 16) + 16 * k := by omega
    have h3 : p3 + 16 * (k + 1) = (p3 + 16) + 16 * k := by omega
    rw [h0, h1, h2, h3]
    exact dfMulMemNeon_readHi src n (p0 + 16) (p1 + 16) (p2 + 16) (p3 + 16) _
      (by omega) k (by omega) i

private theorem dfMulMemNeon_readLo (src : Memory) :
    ∀ n p0 p1 p2 p3 m,
      (p0 + 16 * n ≤ p1 ∨ p1 + 16 * n ≤ p0) →
      ∀ k < n, ∀ i : Fin 4,
        loadVec4 (dfMulMemNeon src n p0 p1 p2 p3 m) (p1 + 16 * k) i =
          dfMulLoNeon (loadVec4 src (p0 + 16 * k) i) (loadVec4 src (p1 + 16 * k) i)
            (loadVec4 src (p2 + 16 * k) i) (loadVec4 src (p3 + 16 * k) i)
  | 0, _, _, _, _, _, _, _, hk, _ => by omega
  | n + 1, p0, p1, p2, p3, m, hd01, 0, _, i => by
    simp only [dfMulMemNeon, Nat.mul_zero, Nat.add_zero]
    have hreg : ∀ p, p1 ≤ p → p < p1 + 16 →
        dfMulMemNeon src n (p0 + 16) (p1 + 16) (p2 + 16) (p3 + 16)
          (storeVec4 (storeVec4 m p0 (dfMulHiVec4 (loadVec4 src p0) (loadVec4 src p1) (loadVec4 src p2) (loadVec4 src p3)))
            p1 (dfMulLoVec4 (loadVec4 src p0) (loadVec4 src p1) (loadVec4 src p2) (loadVec4 src p3))) p =
        storeVec4 (storeVec4 m p0 (dfMulHiVec4 (loadVec4 src p0) (loadVec4 src p1) (loadVec4 src p2) (loadVec4 src p3)))
          p1 (dfMulLoVec4 (loadVec4 src p0) (loadVec4 src p1) (loadVec4 src p2) (loadVec4 src p3)) p :=
      fun p h1 h2 => dfMulMemNeon_outside src n _ _ _ _ _ p (by omega) (by omega)
    rw [loadVec4_eq_of_region hreg, loadVec4_storeVec4_same]; rfl
  | n + 1, p0, p1, p2, p3, m, hd01, k + 1, hk, i => by
    simp only [dfMulMemNeon]
    have h0 : p0 + 16 * (k + 1) = (p0 + 16) + 16 * k := by omega
    have h1 : p1 + 16 * (k + 1) = (p1 + 16) + 16 * k := by omega
    have h2 : p2 + 16 * (k + 1) = (p2 + 16) + 16 * k := by omega
    have h3 : p3 + 16 * (k + 1) = (p3 + 16) + 16 * k := by omega
    rw [h0, h1, h2, h3]
    exact dfMulMemNeon_readLo src n (p0 + 16) (p1 + 16) (p2 + 16) (p3 + 16) _
      (by omega) k (by omega) i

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
    let vh := dfMulHiVec4 (loadVec4 s.mem (s.x x0).toNat) (loadVec4 s.mem (s.x x1).toNat)
                (loadVec4 s.mem (s.x x2).toNat) (loadVec4 s.mem (s.x x3).toNat)
    let vl := dfMulLoVec4 (loadVec4 s.mem (s.x x0).toNat) (loadVec4 s.mem (s.x x1).toNat)
                (loadVec4 s.mem (s.x x2).toNat) (loadVec4 s.mem (s.x x3).toNat)
    e.x x0 = s.x x0 + BitVec.ofNat 64 16 ∧
    e.x x1 = s.x x1 + BitVec.ofNat 64 16 ∧
    e.x x2 = s.x x2 + BitVec.ofNat 64 16 ∧
    e.x x3 = s.x x3 + BitVec.ofNat 64 16 ∧
    e.x x4 = s.x x4 - BitVec.ofNat 64 1 ∧
    (∀ r : XReg, r ≠ x0 → r ≠ x1 → r ≠ x2 → r ≠ x3 → r ≠ x4 → e.x r = s.x r) ∧
    e.mem = storeVec4 (storeVec4 s.mem (s.x x0).toNat vh) (s.x x1).toNat vl ∧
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
  · simp [x0, x1, x2, x3, v0, v1, v2, v3, v4, v5]; rfl
  · simp [x0, x1, x2, x3, x4]

private theorem loop_run (src : Memory) :
    ∀ k (s : State),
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
        sFinal.mem = dfMulMemNeon src k
          (s.x x0).toNat (s.x x1).toNat (s.x x2).toNat (s.x x3).toNat s.mem
  | 0, _, hk, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by omega
  | 1, s, _, _, hx4, _, _, _, _, hm0, hm1, hm2, hm3, _, _, _, _, _ => by
    have hsum := loop_step_summary s
    generalize he : eval s opsLoop = e at hsum
    obtain ⟨_, _, _, _, _, hrx, hmem, hzf⟩ := hsum
    have hzfT : e.zf = true := by rw [hzf, hx4]; decide
    have h0 : loadVec4 s.mem (s.x x0).toNat = loadVec4 src (s.x x0).toNat :=
      loadVec4_eq_of_region (fun p a b => hm0 p a (by omega))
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
    · simp only [dfMulMemNeon, hmem, h0, h1, h2, h3]
  | m + 2, s, _, hlt, hx4, h0b, h1b, h2b, h3b, hm0, hm1, hm2, hm3, hd01, hd02, hd03, hd12, hd13 => by
    have hsum := loop_step_summary s
    generalize he : eval s opsLoop = e at hsum
    obtain ⟨hx0, hx1, hx2, hx3, hx4', hrx, hmem, hzf⟩ := hsum
    have hx4e : e.x x4 = BitVec.ofNat 64 (m + 1) := by rw [hx4', hx4]; exact sub1_toNat (m + 1) hlt
    have hzfF : e.zf = false := by
      rw [hzf, hx4, sub1_toNat (m + 1) hlt]
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro h0; have htn := congrArg BitVec.toNat h0; simp only [BitVec.toNat_ofNat] at htn; omega
    have hn0 : (e.x x0).toNat = (s.x x0).toNat + 16 := by rw [hx0]; exact add16_toNat _ (by omega)
    have hn1 : (e.x x1).toNat = (s.x x1).toNat + 16 := by rw [hx1]; exact add16_toNat _ (by omega)
    have hn2 : (e.x x2).toNat = (s.x x2).toNat + 16 := by rw [hx2]; exact add16_toNat _ (by omega)
    have hn3 : (e.x x3).toNat = (s.x x3).toNat + 16 := by rw [hx3]; exact add16_toNat _ (by omega)
    have h0 : loadVec4 s.mem (s.x x0).toNat = loadVec4 src (s.x x0).toNat :=
      loadVec4_eq_of_region (fun p a b => hm0 p a (by omega))
    have h1 : loadVec4 s.mem (s.x x1).toNat = loadVec4 src (s.x x1).toNat :=
      loadVec4_eq_of_region (fun p a b => hm1 p a (by omega))
    have h2 : loadVec4 s.mem (s.x x2).toNat = loadVec4 src (s.x x2).toNat :=
      loadVec4_eq_of_region (fun p a b => hm2 p a (by omega))
    have h3 : loadVec4 s.mem (s.x x3).toNat = loadVec4 src (s.x x3).toNat :=
      loadVec4_eq_of_region (fun p a b => hm3 p a (by omega))
    have hm0' : ∀ p, (e.x x0).toNat ≤ p → p < (e.x x0).toNat + 16 * (m + 1) → e.mem p = src p := by
      intro p ha hb; rw [hn0] at ha hb
      rw [hmem, storeVec4_outside _ _ p _ (by omega), storeVec4_outside _ _ p _ (by omega)]
      exact hm0 p (by omega) (by omega)
    have hm1' : ∀ p, (e.x x1).toNat ≤ p → p < (e.x x1).toNat + 16 * (m + 1) → e.mem p = src p := by
      intro p ha hb; rw [hn1] at ha hb
      rw [hmem, storeVec4_outside _ _ p _ (by omega), storeVec4_outside _ _ p _ (by omega)]
      exact hm1 p (by omega) (by omega)
    have hm2' : ∀ p, (e.x x2).toNat ≤ p → p < (e.x x2).toNat + 16 * (m + 1) → e.mem p = src p := by
      intro p ha hb; rw [hn2] at ha hb
      rw [hmem, storeVec4_outside _ _ p _ (by omega), storeVec4_outside _ _ p _ (by omega)]
      exact hm2 p (by omega) (by omega)
    have hm3' : ∀ p, (e.x x3).toNat ≤ p → p < (e.x x3).toNat + 16 * (m + 1) → e.mem p = src p := by
      intro p ha hb; rw [hn3] at ha hb
      rw [hmem, storeVec4_outside _ _ p _ (by omega), storeVec4_outside _ _ p _ (by omega)]
      exact hm3 p (by omega) (by omega)
    obtain ⟨sFinal, hrun, hrx', hmem'⟩ :=
      loop_run src (m + 1) e (by omega) (by omega) hx4e
        (by rw [hn0]; omega) (by rw [hn1]; omega) (by rw [hn2]; omega) (by rw [hn3]; omega)
        hm0' hm1' hm2' hm3'
        (by rw [hn0, hn1]; omega) (by rw [hn0, hn2]; omega) (by rw [hn0, hn3]; omega)
        (by rw [hn1, hn2]; omega) (by rw [hn1, hn3]; omega)
    refine ⟨sFinal, ?_, ?_, ?_⟩
    · apply Run.bne decode_loop
      rw [he]; simp only [hzfF, Bool.not_false, ↓reduceIte]
      exact hrun
    · intro r a0 a1 a2 a3 a4; rw [hrx' r a0 a1 a2 a3 a4, hrx r a0 a1 a2 a3 a4]
    · rw [hmem', hn0, hn1, hn2, hn3, hmem, h0, h1, h2, h3]; rfl

theorem neon_df_mul_correct (s : State) (n : Nat)
    (hn   : n < 2 ^ 64)
    (hx4  : s.x x4 = BitVec.ofNat 64 n)
    (h0b  : (s.x x0).toNat + 16 * n < 2 ^ 64)
    (h1b  : (s.x x1).toNat + 16 * n < 2 ^ 64)
    (h2b  : (s.x x2).toNat + 16 * n < 2 ^ 64)
    (h3b  : (s.x x3).toNat + 16 * n < 2 ^ 64)
    (hd01 : (s.x x0).toNat + 16 * n ≤ (s.x x1).toNat ∨ (s.x x1).toNat + 16 * n ≤ (s.x x0).toNat)
    (hd02 : (s.x x0).toNat + 16 * n ≤ (s.x x2).toNat ∨ (s.x x2).toNat + 16 * n ≤ (s.x x0).toNat)
    (hd03 : (s.x x0).toNat + 16 * n ≤ (s.x x3).toNat ∨ (s.x x3).toNat + 16 * n ≤ (s.x x0).toNat)
    (hd12 : (s.x x1).toNat + 16 * n ≤ (s.x x2).toNat ∨ (s.x x2).toNat + 16 * n ≤ (s.x x1).toNat)
    (hd13 : (s.x x1).toNat + 16 * n ≤ (s.x x3).toNat ∨ (s.x x3).toNat + 16 * n ≤ (s.x x1).toNat) :
    ∃ sFinal,
      Run bytes 0 s sFinal ∧
      (∀ r : XReg, r ≠ x0 → r ≠ x1 → r ≠ x2 → r ≠ x3 → r ≠ x4 → sFinal.x r = s.x r) ∧
      (∀ k < n, ∀ i : Fin 4,
        loadVec4 sFinal.mem ((s.x x0).toNat + 16 * k) i =
          dfMulHiNeon (loadVec4 s.mem ((s.x x0).toNat + 16 * k) i)
            (loadVec4 s.mem ((s.x x1).toNat + 16 * k) i)
            (loadVec4 s.mem ((s.x x2).toNat + 16 * k) i)
            (loadVec4 s.mem ((s.x x3).toNat + 16 * k) i)) ∧
      (∀ k < n, ∀ i : Fin 4,
        loadVec4 sFinal.mem ((s.x x1).toNat + 16 * k) i =
          dfMulLoNeon (loadVec4 s.mem ((s.x x0).toNat + 16 * k) i)
            (loadVec4 s.mem ((s.x x1).toNat + 16 * k) i)
            (loadVec4 s.mem ((s.x x2).toNat + 16 * k) i)
            (loadVec4 s.mem ((s.x x3).toNat + 16 * k) i)) ∧
      (∀ p,
        (p < (s.x x0).toNat ∨ (s.x x0).toNat + 16 * n ≤ p) →
        (p < (s.x x1).toNat ∨ (s.x x1).toNat + 16 * n ≤ p) →
        sFinal.mem p = s.mem p) := by
  cases n with
  | zero =>
    refine ⟨s, ?_, fun _ _ _ _ _ _ => rfl, fun _ hk => by omega, fun _ hk => by omega,
      fun _ _ _ => rfl⟩
    apply Run.cbz decode_entry
    have hcbz : (s.x x4 == 0#64) = true := by rw [hx4]; decide
    simp only [eval, List.foldl_nil, hcbz, ↓reduceIte]
    exact Run.ret decode_done
  | succ m =>
    have hcbz : (s.x x4 == 0#64) = false := by
      rw [hx4]; simp only [beq_eq_false_iff_ne, ne_eq]
      intro h0; have htn := congrArg BitVec.toNat h0; simp only [BitVec.toNat_ofNat] at htn; omega
    obtain ⟨sFinal, hrun4, hrx, hmem⟩ :=
      loop_run s.mem (m + 1) s (by omega) hn hx4 h0b h1b h2b h3b
        (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
        hd01 hd02 hd03 hd12 hd13
    refine ⟨sFinal, ?_, hrx, ?_, ?_, ?_⟩
    · apply Run.cbz decode_entry
      simp only [eval, List.foldl_nil, hcbz, Bool.false_eq_true, ↓reduceIte]
      exact hrun4
    · intro k hk i; rw [hmem]
      exact dfMulMemNeon_readHi s.mem (m + 1) _ _ _ _ s.mem hd01 k hk i
    · intro k hk i; rw [hmem]
      exact dfMulMemNeon_readLo s.mem (m + 1) _ _ _ _ s.mem hd01 k hk i
    · intro p hp0 hp1; rw [hmem]
      exact dfMulMemNeon_outside s.mem (m + 1) _ _ _ _ s.mem p hp0 hp1

theorem neon_df_mul_hi_eq_avx512 (xh xl yh yl : DWord)
    (hxh : EFTDot2NEON.isFinite32 xh) (hxl : EFTDot2NEON.isFinite32 xl)
    (hyh : EFTDot2NEON.isFinite32 yh) (hyl : EFTDot2NEON.isFinite32 yl)
    (hp  : EFTDot2NEON.isFinite32 (fmul32 xh yh))
    (he0 : EFTDot2NEON.isFinite32 (fma32 xh yh (fneg32 (fmul32 xh yh))))
    (he1 : EFTDot2NEON.isFinite32 (fma32 xh yl (fma32 xh yh (fneg32 (fmul32 xh yh)))))
    (he2 : EFTDot2NEON.isFinite32 (fma32 xl yh (fma32 xh yl (fma32 xh yh (fneg32 (fmul32 xh yh)))))) :
    dfMulHiNeon xh xl yh yl = AsIf.X86.DFMul.dfMulHiX86 xh xl yh yl := by
  unfold dfMulHiNeon AsIf.X86.DFMul.dfMulHiX86
  dsimp only
  have hm0 := EFTDot2NEON.fmul32_eq_x86 xh yh hxh hyh
  have hf0 := EFTDot2NEON.fmsub32_eq_x86 xh yh (fmul32 xh yh) hxh hyh hp
  have hf1 := EFTDot2NEON.fmadd32_eq_x86 xh yl _ hxh hyl he0
  have hf2 := EFTDot2NEON.fmadd32_eq_x86 xl yh _ hxl hyh he1
  have ha0 := EFTDot2NEON.fadd32_eq_x86 (fmul32 xh yh) _ hp he2
  simp only [AsIf.X86.ISA.fpBin32] at hm0 ha0
  rw [ha0, hf2, hf1, hf0, hm0]

theorem neon_df_mul_lo_eq_avx512 (xh xl yh yl : DWord)
    (hxh : EFTDot2NEON.isFinite32 xh) (hxl : EFTDot2NEON.isFinite32 xl)
    (hyh : EFTDot2NEON.isFinite32 yh) (hyl : EFTDot2NEON.isFinite32 yl)
    (hp  : EFTDot2NEON.isFinite32 (fmul32 xh yh))
    (he0 : EFTDot2NEON.isFinite32 (fma32 xh yh (fneg32 (fmul32 xh yh))))
    (he1 : EFTDot2NEON.isFinite32 (fma32 xh yl (fma32 xh yh (fneg32 (fmul32 xh yh)))))
    (he2 : EFTDot2NEON.isFinite32 (fma32 xl yh (fma32 xh yl (fma32 xh yh (fneg32 (fmul32 xh yh))))))
    (hph : EFTDot2NEON.isFinite32 (dfMulHiNeon xh xl yh yl))
    (hd  : EFTDot2NEON.isFinite32 (fsub32 (dfMulHiNeon xh xl yh yl) (fmul32 xh yh))) :
    dfMulLoNeon xh xl yh yl = AsIf.X86.DFMul.dfMulLoX86 xh xl yh yl := by
  unfold dfMulLoNeon AsIf.X86.DFMul.dfMulLoX86
  dsimp only
  have hhi := neon_df_mul_hi_eq_avx512 xh xl yh yl hxh hxl hyh hyl hp he0 he1 he2
  unfold dfMulHiNeon AsIf.X86.DFMul.dfMulHiX86 at hhi
  unfold dfMulHiNeon at hph hd
  dsimp only at hhi hph hd
  have hm0 := EFTDot2NEON.fmul32_eq_x86 xh yh hxh hyh
  have hf0 := EFTDot2NEON.fmsub32_eq_x86 xh yh (fmul32 xh yh) hxh hyh hp
  have hf1 := EFTDot2NEON.fmadd32_eq_x86 xh yl _ hxh hyl he0
  have hf2 := EFTDot2NEON.fmadd32_eq_x86 xl yh _ hxl hyh he1
  have hs1 := EFTDot2NEON.fsub32_eq_x86 _ _ hph hp
  have hs2 := EFTDot2NEON.fsub32_eq_x86 _ _ he2 hd
  simp only [AsIf.X86.ISA.fpBin32] at hm0 hs1 hs2
  rw [hs2, hs1, hhi, hf2, hf1, hf0, hm0]

end AsIf.AArch64.DFMulNEON
