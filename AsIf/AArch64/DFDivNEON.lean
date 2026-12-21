import AsIf.AArch64.EFTDot2NEON
import AsIf.X86.DFDiv

/-!
Double-word binary32 division, a loop over four-lane vectors: the 76 bytes of
`as_if_df_div_neon_loop` (`kernels/aarch64/df_div_neon.S`).

`neon_df_div_correct` assumes nonwrapping buffers and the listed aliasing
conditions, and covers any vector count below 2^64: termination, preserved
registers, memory outside the outputs and every stored lane.

`neon_df_div_hi_eq_avx512` and `neon_df_div_lo_eq_avx512` equate the lane
arithmetic with the x86 model when the listed inputs and intermediate results
are finite.
-/

namespace AsIf.AArch64.DFDivNEON

open AsIf AsIf.AArch64.ISA

/-- Exact 76-byte `.text` of `as_if_df_div_neon_loop`
(`kernels/aarch64/df_div_neon.S`,
SHA-256 `53fd31b3d62374ed6a76ea75c8a477fb8a9d14176958362bb14908bf1840a309`). -/
def bytes : List Byte :=
  [ 0x44, 0x02, 0x00, 0xb4, 0x00, 0x00, 0xc0, 0x3d, 0x21, 0x00, 0xc0, 0x3d,
    0x42, 0x04, 0xc1, 0x3c, 0x63, 0x04, 0xc1, 0x3c, 0x04, 0xfc, 0x22, 0x6e,
    0x85, 0xf8, 0xa0, 0x6e, 0xa0, 0xcc, 0x22, 0x4e, 0x00, 0xd4, 0x21, 0x4e,
    0xa0, 0xcc, 0x23, 0x4e, 0x05, 0xfc, 0x22, 0x6e, 0x80, 0xd4, 0x25, 0x4e,
    0x01, 0xd4, 0xa4, 0x4e, 0xa1, 0xd4, 0xa1, 0x4e, 0x00, 0x04, 0x81, 0x3c,
    0x21, 0x04, 0x81, 0x3c, 0x84, 0x04, 0x00, 0xf1, 0x01, 0xfe, 0xff, 0x54,
    0xc0, 0x03, 0x5f, 0xd6 ]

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
    .fdiv4s v4 v0 v2,
    .fneg4s v5 v4,
    .fmla4s v0 v5 v2,
    .fadd4s v0 v0 v1,
    .fmla4s v0 v5 v3,
    .fdiv4s v5 v0 v2,
    .fadd4s v0 v4 v5,
    .fsub4s v1 v0 v4,
    .fsub4s v1 v5 v1,
    .strQPost16 v0 x0,
    .strQPost16 v1 x1,
    .subsX1 x4 x4 ]

theorem decode_entry : decodeAt bytes 0  = some ([],      .cbz x4 72 4) := by decide +kernel
theorem decode_loop  : decodeAt bytes 4  = some (opsLoop, .bne 4 72)    := by decide +kernel
theorem decode_done  : decodeAt bytes 72 = some ([],      .ret)         := by decide +kernel

def dfDivHiNeon (xh xl yh yl : DWord) : DWord :=
  let q1 := fdiv32 xh yh
  let r0 := fma32 (fneg32 q1) yh xh
  let r1 := fadd32 r0 xl
  let r2 := fma32 (fneg32 q1) yl r1
  let q2 := fdiv32 r2 yh
  fadd32 q1 q2

def dfDivLoNeon (xh xl yh yl : DWord) : DWord :=
  let q1 := fdiv32 xh yh
  let r0 := fma32 (fneg32 q1) yh xh
  let r1 := fadd32 r0 xl
  let r2 := fma32 (fneg32 q1) yl r1
  let q2 := fdiv32 r2 yh
  let qh := fadd32 q1 q2
  fsub32 q2 (fsub32 qh q1)

def dfDivHiVec4 (vxh vxl vyh vyl : Vec4) : Vec4 := fun i => dfDivHiNeon (vxh i) (vxl i) (vyh i) (vyl i)
def dfDivLoVec4 (vxh vxl vyh vyl : Vec4) : Vec4 := fun i => dfDivLoNeon (vxh i) (vxl i) (vyh i) (vyl i)

def dfDivMemNeon (src : Memory) : Nat → Nat → Nat → Nat → Nat → Memory → Memory
  | 0, _, _, _, _, mem => mem
  | n + 1, p0, p1, p2, p3, mem =>
    let vh := dfDivHiVec4 (loadVec4 src p0) (loadVec4 src p1) (loadVec4 src p2) (loadVec4 src p3)
    let vl := dfDivLoVec4 (loadVec4 src p0) (loadVec4 src p1) (loadVec4 src p2) (loadVec4 src p3)
    let m1 := storeVec4 mem p0 vh
    let m2 := storeVec4 m1 p1 vl
    dfDivMemNeon src n (p0 + 16) (p1 + 16) (p2 + 16) (p3 + 16) m2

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

private theorem dfDivMemNeon_outside (src : Memory) :
    ∀ n p0 p1 p2 p3 m p,
      (p < p0 ∨ p0 + 16 * n ≤ p) →
      (p < p1 ∨ p1 + 16 * n ≤ p) →
      dfDivMemNeon src n p0 p1 p2 p3 m p = m p
  | 0, _, _, _, _, _, _, _, _ => rfl
  | n + 1, p0, p1, p2, p3, m, p, hp0, hp1 => by
    simp only [dfDivMemNeon]
    rw [dfDivMemNeon_outside src n (p0 + 16) (p1 + 16) (p2 + 16) (p3 + 16) _ p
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

private theorem dfDivMemNeon_readHi (src : Memory) :
    ∀ n p0 p1 p2 p3 m,
      (p0 + 16 * n ≤ p1 ∨ p1 + 16 * n ≤ p0) →
      ∀ k < n, ∀ i : Fin 4,
        loadVec4 (dfDivMemNeon src n p0 p1 p2 p3 m) (p0 + 16 * k) i =
          dfDivHiNeon (loadVec4 src (p0 + 16 * k) i) (loadVec4 src (p1 + 16 * k) i)
            (loadVec4 src (p2 + 16 * k) i) (loadVec4 src (p3 + 16 * k) i)
  | 0, _, _, _, _, _, _, _, hk, _ => by omega
  | n + 1, p0, p1, p2, p3, m, hd01, 0, _, i => by
    simp only [dfDivMemNeon, Nat.mul_zero, Nat.add_zero]
    have hreg : ∀ p, p0 ≤ p → p < p0 + 16 →
        dfDivMemNeon src n (p0 + 16) (p1 + 16) (p2 + 16) (p3 + 16)
          (storeVec4 (storeVec4 m p0 (dfDivHiVec4 (loadVec4 src p0) (loadVec4 src p1) (loadVec4 src p2) (loadVec4 src p3)))
            p1 (dfDivLoVec4 (loadVec4 src p0) (loadVec4 src p1) (loadVec4 src p2) (loadVec4 src p3))) p =
        storeVec4 (storeVec4 m p0 (dfDivHiVec4 (loadVec4 src p0) (loadVec4 src p1) (loadVec4 src p2) (loadVec4 src p3)))
          p1 (dfDivLoVec4 (loadVec4 src p0) (loadVec4 src p1) (loadVec4 src p2) (loadVec4 src p3)) p :=
      fun p h1 h2 => dfDivMemNeon_outside src n _ _ _ _ _ p (by omega) (by omega)
    rw [loadVec4_eq_of_region hreg, loadVec4_storeVec4_disjoint _ _ (by omega),
        loadVec4_storeVec4_same]; rfl
  | n + 1, p0, p1, p2, p3, m, hd01, k + 1, hk, i => by
    simp only [dfDivMemNeon]
    have h0 : p0 + 16 * (k + 1) = (p0 + 16) + 16 * k := by omega
    have h1 : p1 + 16 * (k + 1) = (p1 + 16) + 16 * k := by omega
    have h2 : p2 + 16 * (k + 1) = (p2 + 16) + 16 * k := by omega
    have h3 : p3 + 16 * (k + 1) = (p3 + 16) + 16 * k := by omega
    rw [h0, h1, h2, h3]
    exact dfDivMemNeon_readHi src n (p0 + 16) (p1 + 16) (p2 + 16) (p3 + 16) _
      (by omega) k (by omega) i

private theorem dfDivMemNeon_readLo (src : Memory) :
    ∀ n p0 p1 p2 p3 m,
      (p0 + 16 * n ≤ p1 ∨ p1 + 16 * n ≤ p0) →
      ∀ k < n, ∀ i : Fin 4,
        loadVec4 (dfDivMemNeon src n p0 p1 p2 p3 m) (p1 + 16 * k) i =
          dfDivLoNeon (loadVec4 src (p0 + 16 * k) i) (loadVec4 src (p1 + 16 * k) i)
            (loadVec4 src (p2 + 16 * k) i) (loadVec4 src (p3 + 16 * k) i)
  | 0, _, _, _, _, _, _, _, hk, _ => by omega
  | n + 1, p0, p1, p2, p3, m, hd01, 0, _, i => by
    simp only [dfDivMemNeon, Nat.mul_zero, Nat.add_zero]
    have hreg : ∀ p, p1 ≤ p → p < p1 + 16 →
        dfDivMemNeon src n (p0 + 16) (p1 + 16) (p2 + 16) (p3 + 16)
          (storeVec4 (storeVec4 m p0 (dfDivHiVec4 (loadVec4 src p0) (loadVec4 src p1) (loadVec4 src p2) (loadVec4 src p3)))
            p1 (dfDivLoVec4 (loadVec4 src p0) (loadVec4 src p1) (loadVec4 src p2) (loadVec4 src p3))) p =
        storeVec4 (storeVec4 m p0 (dfDivHiVec4 (loadVec4 src p0) (loadVec4 src p1) (loadVec4 src p2) (loadVec4 src p3)))
          p1 (dfDivLoVec4 (loadVec4 src p0) (loadVec4 src p1) (loadVec4 src p2) (loadVec4 src p3)) p :=
      fun p h1 h2 => dfDivMemNeon_outside src n _ _ _ _ _ p (by omega) (by omega)
    rw [loadVec4_eq_of_region hreg, loadVec4_storeVec4_same]; rfl
  | n + 1, p0, p1, p2, p3, m, hd01, k + 1, hk, i => by
    simp only [dfDivMemNeon]
    have h0 : p0 + 16 * (k + 1) = (p0 + 16) + 16 * k := by omega
    have h1 : p1 + 16 * (k + 1) = (p1 + 16) + 16 * k := by omega
    have h2 : p2 + 16 * (k + 1) = (p2 + 16) + 16 * k := by omega
    have h3 : p3 + 16 * (k + 1) = (p3 + 16) + 16 * k := by omega
    rw [h0, h1, h2, h3]
    exact dfDivMemNeon_readLo src n (p0 + 16) (p1 + 16) (p2 + 16) (p3 + 16) _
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
    let vh := dfDivHiVec4 (loadVec4 s.mem (s.x x0).toNat) (loadVec4 s.mem (s.x x1).toNat)
                (loadVec4 s.mem (s.x x2).toNat) (loadVec4 s.mem (s.x x3).toNat)
    let vl := dfDivLoVec4 (loadVec4 s.mem (s.x x0).toNat) (loadVec4 s.mem (s.x x1).toNat)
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
        sFinal.mem = dfDivMemNeon src k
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
    · simp only [dfDivMemNeon, hmem, h0, h1, h2, h3]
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

theorem neon_df_div_correct (s : State) (n : Nat)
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
          dfDivHiNeon (loadVec4 s.mem ((s.x x0).toNat + 16 * k) i)
            (loadVec4 s.mem ((s.x x1).toNat + 16 * k) i)
            (loadVec4 s.mem ((s.x x2).toNat + 16 * k) i)
            (loadVec4 s.mem ((s.x x3).toNat + 16 * k) i)) ∧
      (∀ k < n, ∀ i : Fin 4,
        loadVec4 sFinal.mem ((s.x x1).toNat + 16 * k) i =
          dfDivLoNeon (loadVec4 s.mem ((s.x x0).toNat + 16 * k) i)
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
      exact dfDivMemNeon_readHi s.mem (m + 1) _ _ _ _ s.mem hd01 k hk i
    · intro k hk i; rw [hmem]
      exact dfDivMemNeon_readLo s.mem (m + 1) _ _ _ _ s.mem hd01 k hk i
    · intro p hp0 hp1; rw [hmem]
      exact dfDivMemNeon_outside s.mem (m + 1) _ _ _ _ s.mem p hp0 hp1

theorem neon_df_div_hi_eq_avx512 (xh xl yh yl : DWord)
    (hxh : EFTDot2NEON.isFinite32 xh) (hxl : EFTDot2NEON.isFinite32 xl)
    (hyh : EFTDot2NEON.isFinite32 yh) (hyz : EFTDot2NEON.isNonZero32 yh)
    (hyl : EFTDot2NEON.isFinite32 yl)
    (hq1 : EFTDot2NEON.isFinite32 (fdiv32 xh yh))
    (hr0 : EFTDot2NEON.isFinite32 (fma32 (fneg32 (fdiv32 xh yh)) yh xh))
    (hr1 : EFTDot2NEON.isFinite32 (fadd32 (fma32 (fneg32 (fdiv32 xh yh)) yh xh) xl))
    (hr2 : EFTDot2NEON.isFinite32 (fma32 (fneg32 (fdiv32 xh yh)) yl (fadd32 (fma32 (fneg32 (fdiv32 xh yh)) yh xh) xl)))
    (hq2 : EFTDot2NEON.isFinite32 (fdiv32 (fma32 (fneg32 (fdiv32 xh yh)) yl (fadd32 (fma32 (fneg32 (fdiv32 xh yh)) yh xh) xl)) yh)) :
    dfDivHiNeon xh xl yh yl = AsIf.X86.DFDiv.dfDivHiX86 xh xl yh yl := by
  unfold dfDivHiNeon AsIf.X86.DFDiv.dfDivHiX86
  dsimp only
  have hd1 := EFTDot2NEON.fdiv32_eq_x86 xh yh hxh hyh hyz
  have hf0 := EFTDot2NEON.fnmadd32_eq_x86 (fdiv32 xh yh) yh xh hq1 hyh hxh
  have ha1 := EFTDot2NEON.fadd32_eq_x86 _ xl hr0 hxl
  have hf1 := EFTDot2NEON.fnmadd32_eq_x86 (fdiv32 xh yh) yl _ hq1 hyl hr1
  have hd2 := EFTDot2NEON.fdiv32_eq_x86 _ yh hr2 hyh hyz
  have ha2 := EFTDot2NEON.fadd32_eq_x86 (fdiv32 xh yh) _ hq1 hq2
  simp only [AsIf.X86.ISA.fpBin32] at hd1 ha1 hd2 ha2
  rw [ha2, hd2, hf1, ha1, hf0, hd1]

theorem neon_df_div_lo_eq_avx512 (xh xl yh yl : DWord)
    (hxh : EFTDot2NEON.isFinite32 xh) (hxl : EFTDot2NEON.isFinite32 xl)
    (hyh : EFTDot2NEON.isFinite32 yh) (hyz : EFTDot2NEON.isNonZero32 yh)
    (hyl : EFTDot2NEON.isFinite32 yl)
    (hq1 : EFTDot2NEON.isFinite32 (fdiv32 xh yh))
    (hr0 : EFTDot2NEON.isFinite32 (fma32 (fneg32 (fdiv32 xh yh)) yh xh))
    (hr1 : EFTDot2NEON.isFinite32 (fadd32 (fma32 (fneg32 (fdiv32 xh yh)) yh xh) xl))
    (hr2 : EFTDot2NEON.isFinite32 (fma32 (fneg32 (fdiv32 xh yh)) yl (fadd32 (fma32 (fneg32 (fdiv32 xh yh)) yh xh) xl)))
    (hq2 : EFTDot2NEON.isFinite32 (fdiv32 (fma32 (fneg32 (fdiv32 xh yh)) yl (fadd32 (fma32 (fneg32 (fdiv32 xh yh)) yh xh) xl)) yh))
    (hqh : EFTDot2NEON.isFinite32 (dfDivHiNeon xh xl yh yl))
    (hd  : EFTDot2NEON.isFinite32 (fsub32 (dfDivHiNeon xh xl yh yl) (fdiv32 xh yh))) :
    dfDivLoNeon xh xl yh yl = AsIf.X86.DFDiv.dfDivLoX86 xh xl yh yl := by
  unfold dfDivLoNeon AsIf.X86.DFDiv.dfDivLoX86
  dsimp only
  have hhi := neon_df_div_hi_eq_avx512 xh xl yh yl hxh hxl hyh hyz hyl hq1 hr0 hr1 hr2 hq2
  unfold dfDivHiNeon AsIf.X86.DFDiv.dfDivHiX86 at hhi
  unfold dfDivHiNeon at hqh hd
  dsimp only at hhi hqh hd
  have hd1 := EFTDot2NEON.fdiv32_eq_x86 xh yh hxh hyh hyz
  have hf0 := EFTDot2NEON.fnmadd32_eq_x86 (fdiv32 xh yh) yh xh hq1 hyh hxh
  have ha1 := EFTDot2NEON.fadd32_eq_x86 _ xl hr0 hxl
  have hf1 := EFTDot2NEON.fnmadd32_eq_x86 (fdiv32 xh yh) yl _ hq1 hyl hr1
  have hd2 := EFTDot2NEON.fdiv32_eq_x86 _ yh hr2 hyh hyz
  have hs1 := EFTDot2NEON.fsub32_eq_x86 _ _ hqh hq1
  have hs2 := EFTDot2NEON.fsub32_eq_x86 _ _ hq2 hd
  simp only [AsIf.X86.ISA.fpBin32] at hd1 ha1 hd2 hs1 hs2
  rw [hs2, hs1, hhi, hd2, hf1, ha1, hf0, hd1]

end AsIf.AArch64.DFDivNEON
