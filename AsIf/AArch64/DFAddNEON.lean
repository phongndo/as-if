import AsIf.AArch64.EFTDot2NEON
import AsIf.X86.DFAdd

/-!
Double-word binary32 addition, a loop over four-lane vectors: the 84 bytes of
`as_if_df_add_neon_loop` (`kernels/aarch64/df_add_neon.S`).

`neon_df_add_correct` assumes nonwrapping buffers and the listed aliasing
conditions, and covers any vector count below 2^64: termination, preserved
registers, memory outside the outputs and every stored lane.

`neon_df_add_hi_eq_avx512` and `neon_df_add_lo_eq_avx512` equate the lane
arithmetic with the x86 model when the listed inputs and intermediate results
are finite.
-/

namespace AsIf.AArch64.DFAddNEON

open AsIf AsIf.AArch64.ISA

/-- Exact 84-byte `.text` of `as_if_df_add_neon_loop`
(`kernels/aarch64/df_add_neon.S`,
SHA-256 `5aac6f42fd1f57bc73d67a62cbb541616b343bf77e357f4a857aa0da75c56364`). -/
def bytes : List Byte :=
  [ 0x84, 0x02, 0x00, 0xb4, 0x00, 0x00, 0xc0, 0x3d, 0x21, 0x00, 0xc0, 0x3d,
    0x42, 0x04, 0xc1, 0x3c, 0x63, 0x04, 0xc1, 0x3c, 0x04, 0xd4, 0x22, 0x4e,
    0x85, 0xd4, 0xa0, 0x4e, 0x86, 0xd4, 0xa5, 0x4e, 0x00, 0xd4, 0xa6, 0x4e,
    0x42, 0xd4, 0xa5, 0x4e, 0x00, 0xd4, 0x22, 0x4e, 0x21, 0xd4, 0x23, 0x4e,
    0x00, 0xd4, 0x21, 0x4e, 0x81, 0xd4, 0x20, 0x4e, 0x22, 0xd4, 0xa4, 0x4e,
    0x00, 0xd4, 0xa2, 0x4e, 0x01, 0x04, 0x81, 0x3c, 0x20, 0x04, 0x81, 0x3c,
    0x84, 0x04, 0x00, 0xf1, 0xc1, 0xfd, 0xff, 0x54, 0xc0, 0x03, 0x5f, 0xd6 ]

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
private abbrev v6 : VReg := ⟨6, by decide⟩

private def opsLoop : List Instr :=
  [ .ldrQ v0 x0,
    .ldrQ v1 x1,
    .ldrQPost16 v2 x2,
    .ldrQPost16 v3 x3,
    .fadd4s v4 v0 v2,
    .fsub4s v5 v4 v0,
    .fsub4s v6 v4 v5,
    .fsub4s v0 v0 v6,
    .fsub4s v2 v2 v5,
    .fadd4s v0 v0 v2,
    .fadd4s v1 v1 v3,
    .fadd4s v0 v0 v1,
    .fadd4s v1 v4 v0,
    .fsub4s v2 v1 v4,
    .fsub4s v0 v0 v2,
    .strQPost16 v1 x0,
    .strQPost16 v0 x1,
    .subsX1 x4 x4 ]

theorem decode_entry : decodeAt bytes 0  = some ([],      .cbz x4 80 4) := by decide +kernel
theorem decode_loop  : decodeAt bytes 4  = some (opsLoop, .bne 4 80)    := by decide +kernel
theorem decode_done  : decodeAt bytes 80 = some ([],      .ret)         := by decide +kernel

def dfAddHiNeon (xh xl yh yl : DWord) : DWord :=
  let s   := fadd32 xh yh
  let v   := fsub32 s xh
  let xh' := fsub32 s v
  let e   := fadd32 (fsub32 xh xh') (fsub32 yh v)
  let t   := fadd32 e (fadd32 xl yl)
  fadd32 s t

def dfAddLoNeon (xh xl yh yl : DWord) : DWord :=
  let s   := fadd32 xh yh
  let v   := fsub32 s xh
  let xh' := fsub32 s v
  let e   := fadd32 (fsub32 xh xh') (fsub32 yh v)
  let t   := fadd32 e (fadd32 xl yl)
  let sh  := fadd32 s t
  fsub32 t (fsub32 sh s)

def dfAddHiVec4 (vxh vxl vyh vyl : Vec4) : Vec4 := fun i => dfAddHiNeon (vxh i) (vxl i) (vyh i) (vyl i)
def dfAddLoVec4 (vxh vxl vyh vyl : Vec4) : Vec4 := fun i => dfAddLoNeon (vxh i) (vxl i) (vyh i) (vyl i)

def dfAddMemNeon (src : Memory) : Nat → Nat → Nat → Nat → Nat → Memory → Memory
  | 0, _, _, _, _, mem => mem
  | n + 1, p0, p1, p2, p3, mem =>
    let vh := dfAddHiVec4 (loadVec4 src p0) (loadVec4 src p1) (loadVec4 src p2) (loadVec4 src p3)
    let vl := dfAddLoVec4 (loadVec4 src p0) (loadVec4 src p1) (loadVec4 src p2) (loadVec4 src p3)
    let m1 := storeVec4 mem p0 vh
    let m2 := storeVec4 m1 p1 vl
    dfAddMemNeon src n (p0 + 16) (p1 + 16) (p2 + 16) (p3 + 16) m2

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

private theorem dfAddMemNeon_outside (src : Memory) :
    ∀ n p0 p1 p2 p3 m p,
      (p < p0 ∨ p0 + 16 * n ≤ p) →
      (p < p1 ∨ p1 + 16 * n ≤ p) →
      dfAddMemNeon src n p0 p1 p2 p3 m p = m p
  | 0, _, _, _, _, _, _, _, _ => rfl
  | n + 1, p0, p1, p2, p3, m, p, hp0, hp1 => by
    simp only [dfAddMemNeon]
    rw [dfAddMemNeon_outside src n (p0 + 16) (p1 + 16) (p2 + 16) (p3 + 16) _ p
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

private theorem dfAddMemNeon_readHi (src : Memory) :
    ∀ n p0 p1 p2 p3 m,
      (p0 + 16 * n ≤ p1 ∨ p1 + 16 * n ≤ p0) →
      ∀ k < n, ∀ i : Fin 4,
        loadVec4 (dfAddMemNeon src n p0 p1 p2 p3 m) (p0 + 16 * k) i =
          dfAddHiNeon (loadVec4 src (p0 + 16 * k) i) (loadVec4 src (p1 + 16 * k) i)
            (loadVec4 src (p2 + 16 * k) i) (loadVec4 src (p3 + 16 * k) i)
  | 0, _, _, _, _, _, _, _, hk, _ => by omega
  | n + 1, p0, p1, p2, p3, m, hd01, 0, _, i => by
    simp only [dfAddMemNeon, Nat.mul_zero, Nat.add_zero]
    have hreg : ∀ p, p0 ≤ p → p < p0 + 16 →
        dfAddMemNeon src n (p0 + 16) (p1 + 16) (p2 + 16) (p3 + 16)
          (storeVec4 (storeVec4 m p0 (dfAddHiVec4 (loadVec4 src p0) (loadVec4 src p1) (loadVec4 src p2) (loadVec4 src p3)))
            p1 (dfAddLoVec4 (loadVec4 src p0) (loadVec4 src p1) (loadVec4 src p2) (loadVec4 src p3))) p =
        storeVec4 (storeVec4 m p0 (dfAddHiVec4 (loadVec4 src p0) (loadVec4 src p1) (loadVec4 src p2) (loadVec4 src p3)))
          p1 (dfAddLoVec4 (loadVec4 src p0) (loadVec4 src p1) (loadVec4 src p2) (loadVec4 src p3)) p :=
      fun p h1 h2 => dfAddMemNeon_outside src n _ _ _ _ _ p (by omega) (by omega)
    rw [loadVec4_eq_of_region hreg, loadVec4_storeVec4_disjoint _ _ (by omega),
        loadVec4_storeVec4_same]; rfl
  | n + 1, p0, p1, p2, p3, m, hd01, k + 1, hk, i => by
    simp only [dfAddMemNeon]
    have h0 : p0 + 16 * (k + 1) = (p0 + 16) + 16 * k := by omega
    have h1 : p1 + 16 * (k + 1) = (p1 + 16) + 16 * k := by omega
    have h2 : p2 + 16 * (k + 1) = (p2 + 16) + 16 * k := by omega
    have h3 : p3 + 16 * (k + 1) = (p3 + 16) + 16 * k := by omega
    rw [h0, h1, h2, h3]
    exact dfAddMemNeon_readHi src n (p0 + 16) (p1 + 16) (p2 + 16) (p3 + 16) _
      (by omega) k (by omega) i

private theorem dfAddMemNeon_readLo (src : Memory) :
    ∀ n p0 p1 p2 p3 m,
      (p0 + 16 * n ≤ p1 ∨ p1 + 16 * n ≤ p0) →
      ∀ k < n, ∀ i : Fin 4,
        loadVec4 (dfAddMemNeon src n p0 p1 p2 p3 m) (p1 + 16 * k) i =
          dfAddLoNeon (loadVec4 src (p0 + 16 * k) i) (loadVec4 src (p1 + 16 * k) i)
            (loadVec4 src (p2 + 16 * k) i) (loadVec4 src (p3 + 16 * k) i)
  | 0, _, _, _, _, _, _, _, hk, _ => by omega
  | n + 1, p0, p1, p2, p3, m, hd01, 0, _, i => by
    simp only [dfAddMemNeon, Nat.mul_zero, Nat.add_zero]
    have hreg : ∀ p, p1 ≤ p → p < p1 + 16 →
        dfAddMemNeon src n (p0 + 16) (p1 + 16) (p2 + 16) (p3 + 16)
          (storeVec4 (storeVec4 m p0 (dfAddHiVec4 (loadVec4 src p0) (loadVec4 src p1) (loadVec4 src p2) (loadVec4 src p3)))
            p1 (dfAddLoVec4 (loadVec4 src p0) (loadVec4 src p1) (loadVec4 src p2) (loadVec4 src p3))) p =
        storeVec4 (storeVec4 m p0 (dfAddHiVec4 (loadVec4 src p0) (loadVec4 src p1) (loadVec4 src p2) (loadVec4 src p3)))
          p1 (dfAddLoVec4 (loadVec4 src p0) (loadVec4 src p1) (loadVec4 src p2) (loadVec4 src p3)) p :=
      fun p h1 h2 => dfAddMemNeon_outside src n _ _ _ _ _ p (by omega) (by omega)
    rw [loadVec4_eq_of_region hreg, loadVec4_storeVec4_same]; rfl
  | n + 1, p0, p1, p2, p3, m, hd01, k + 1, hk, i => by
    simp only [dfAddMemNeon]
    have h0 : p0 + 16 * (k + 1) = (p0 + 16) + 16 * k := by omega
    have h1 : p1 + 16 * (k + 1) = (p1 + 16) + 16 * k := by omega
    have h2 : p2 + 16 * (k + 1) = (p2 + 16) + 16 * k := by omega
    have h3 : p3 + 16 * (k + 1) = (p3 + 16) + 16 * k := by omega
    rw [h0, h1, h2, h3]
    exact dfAddMemNeon_readLo src n (p0 + 16) (p1 + 16) (p2 + 16) (p3 + 16) _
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
    let vh := dfAddHiVec4 (loadVec4 s.mem (s.x x0).toNat) (loadVec4 s.mem (s.x x1).toNat)
                (loadVec4 s.mem (s.x x2).toNat) (loadVec4 s.mem (s.x x3).toNat)
    let vl := dfAddLoVec4 (loadVec4 s.mem (s.x x0).toNat) (loadVec4 s.mem (s.x x1).toNat)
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
  · simp [x0, x1, x2, x3, v0, v1, v2, v3, v4, v5, v6]; rfl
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
        sFinal.mem = dfAddMemNeon src k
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
    · rw [hmem, h0, h1, h2, h3]; rfl
  | k + 2, s, _, hk, hx4, h0b, h1b, h2b, h3b, hm0, hm1, hm2, hm3, hd01, hd02, hd03, hd12, hd13 => by
    have hsum := loop_step_summary s
    generalize he : eval s opsLoop = e at hsum
    obtain ⟨he0, he1, he2, he3, he4, hrx, hmem, hzf⟩ := hsum
    have hsub : s.x x4 - BitVec.ofNat 64 1 = BitVec.ofNat 64 (k + 1) := by
      rw [hx4]; exact sub1_toNat (k + 1) hk
    have hzfF : e.zf = false := by
      rw [hzf, hsub]; simp only [beq_eq_false_iff_ne, ne_eq]
      intro h0; have htn := congrArg BitVec.toNat h0; simp only [BitVec.toNat_ofNat] at htn; omega
    have hn0 : (e.x x0).toNat = (s.x x0).toNat + 16 := by rw [he0]; exact add16_toNat _ (by omega)
    have hn1 : (e.x x1).toNat = (s.x x1).toNat + 16 := by rw [he1]; exact add16_toNat _ (by omega)
    have hn2 : (e.x x2).toNat = (s.x x2).toNat + 16 := by rw [he2]; exact add16_toNat _ (by omega)
    have hn3 : (e.x x3).toNat = (s.x x3).toNat + 16 := by rw [he3]; exact add16_toNat _ (by omega)
    have h0 : loadVec4 s.mem (s.x x0).toNat = loadVec4 src (s.x x0).toNat :=
      loadVec4_eq_of_region (fun p a b => hm0 p a (by omega))
    have h1 : loadVec4 s.mem (s.x x1).toNat = loadVec4 src (s.x x1).toNat :=
      loadVec4_eq_of_region (fun p a b => hm1 p a (by omega))
    have h2 : loadVec4 s.mem (s.x x2).toNat = loadVec4 src (s.x x2).toNat :=
      loadVec4_eq_of_region (fun p a b => hm2 p a (by omega))
    have h3 : loadVec4 s.mem (s.x x3).toNat = loadVec4 src (s.x x3).toNat :=
      loadVec4_eq_of_region (fun p a b => hm3 p a (by omega))
    have hm0' : ∀ p, (e.x x0).toNat ≤ p → p < (e.x x0).toNat + 16 * (k + 1) → e.mem p = src p := by
      intro p a b
      rw [hmem, storeVec4_outside _ _ p _ (by rw [hn0] at a b; omega),
          storeVec4_outside _ _ p _ (by rw [hn0] at a b; omega)]
      exact hm0 p (by rw [hn0] at a; omega) (by rw [hn0] at b; omega)
    have hm1' : ∀ p, (e.x x1).toNat ≤ p → p < (e.x x1).toNat + 16 * (k + 1) → e.mem p = src p := by
      intro p a b
      rw [hmem, storeVec4_outside _ _ p _ (by rw [hn1] at a b; omega),
          storeVec4_outside _ _ p _ (by rw [hn1] at a b; omega)]
      exact hm1 p (by rw [hn1] at a; omega) (by rw [hn1] at b; omega)
    have hm2' : ∀ p, (e.x x2).toNat ≤ p → p < (e.x x2).toNat + 16 * (k + 1) → e.mem p = src p := by
      intro p a b
      rw [hmem, storeVec4_outside _ _ p _ (by rw [hn2] at a b; omega),
          storeVec4_outside _ _ p _ (by rw [hn2] at a b; omega)]
      exact hm2 p (by rw [hn2] at a; omega) (by rw [hn2] at b; omega)
    have hm3' : ∀ p, (e.x x3).toNat ≤ p → p < (e.x x3).toNat + 16 * (k + 1) → e.mem p = src p := by
      intro p a b
      rw [hmem, storeVec4_outside _ _ p _ (by rw [hn3] at a b; omega),
          storeVec4_outside _ _ p _ (by rw [hn3] at a b; omega)]
      exact hm3 p (by rw [hn3] at a; omega) (by rw [hn3] at b; omega)
    obtain ⟨sFinal, hrun, hrx', hmem'⟩ :=
      loop_run src (k + 1) e (by omega) (by omega) (by rw [he4, hsub])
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

theorem neon_df_add_correct (s : State) (n : Nat)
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
          dfAddHiNeon (loadVec4 s.mem ((s.x x0).toNat + 16 * k) i)
            (loadVec4 s.mem ((s.x x1).toNat + 16 * k) i)
            (loadVec4 s.mem ((s.x x2).toNat + 16 * k) i)
            (loadVec4 s.mem ((s.x x3).toNat + 16 * k) i)) ∧
      (∀ k < n, ∀ i : Fin 4,
        loadVec4 sFinal.mem ((s.x x1).toNat + 16 * k) i =
          dfAddLoNeon (loadVec4 s.mem ((s.x x0).toNat + 16 * k) i)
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
      exact dfAddMemNeon_readHi s.mem (m + 1) _ _ _ _ s.mem hd01 k hk i
    · intro k hk i; rw [hmem]
      exact dfAddMemNeon_readLo s.mem (m + 1) _ _ _ _ s.mem hd01 k hk i
    · intro p hp0 hp1; rw [hmem]
      exact dfAddMemNeon_outside s.mem (m + 1) _ _ _ _ s.mem p hp0 hp1

theorem neon_df_add_hi_eq_avx512 (xh xl yh yl : DWord)
    (hxh : EFTDot2NEON.isFinite32 xh) (hxl : EFTDot2NEON.isFinite32 xl)
    (hyh : EFTDot2NEON.isFinite32 yh) (hyl : EFTDot2NEON.isFinite32 yl)
    (hs  : EFTDot2NEON.isFinite32 (fadd32 xh yh))
    (hv  : EFTDot2NEON.isFinite32 (fsub32 (fadd32 xh yh) xh))
    (hx' : EFTDot2NEON.isFinite32 (fsub32 (fadd32 xh yh) (fsub32 (fadd32 xh yh) xh)))
    (hdx : EFTDot2NEON.isFinite32 (fsub32 xh (fsub32 (fadd32 xh yh) (fsub32 (fadd32 xh yh) xh))))
    (hdy : EFTDot2NEON.isFinite32 (fsub32 yh (fsub32 (fadd32 xh yh) xh)))
    (he  : EFTDot2NEON.isFinite32 (fadd32 (fsub32 xh (fsub32 (fadd32 xh yh) (fsub32 (fadd32 xh yh) xh)))
                                          (fsub32 yh (fsub32 (fadd32 xh yh) xh))))
    (hl  : EFTDot2NEON.isFinite32 (fadd32 xl yl))
    (ht  : EFTDot2NEON.isFinite32 (fadd32 (fadd32 (fsub32 xh (fsub32 (fadd32 xh yh) (fsub32 (fadd32 xh yh) xh)))
                                                  (fsub32 yh (fsub32 (fadd32 xh yh) xh)))
                                          (fadd32 xl yl))) :
    dfAddHiNeon xh xl yh yl = AsIf.X86.DFAdd.dfAddHiX86 xh xl yh yl := by
  unfold dfAddHiNeon AsIf.X86.DFAdd.dfAddHiX86
  dsimp only
  have ha1 := EFTDot2NEON.fadd32_eq_x86 xh yh hxh hyh
  have hs1 := EFTDot2NEON.fsub32_eq_x86 (fadd32 xh yh) xh hs hxh
  have hs2 := EFTDot2NEON.fsub32_eq_x86 (fadd32 xh yh) (fsub32 (fadd32 xh yh) xh) hs hv
  have hs3 := EFTDot2NEON.fsub32_eq_x86 xh _ hxh hx'
  have hs4 := EFTDot2NEON.fsub32_eq_x86 yh _ hyh hv
  have ha2 := EFTDot2NEON.fadd32_eq_x86 _ _ hdx hdy
  have ha3 := EFTDot2NEON.fadd32_eq_x86 xl yl hxl hyl
  have ha4 := EFTDot2NEON.fadd32_eq_x86 _ _ he hl
  have ha5 := EFTDot2NEON.fadd32_eq_x86 _ _ hs ht
  simp only [AsIf.X86.ISA.fpBin32] at ha1 hs1 hs2 hs3 hs4 ha2 ha3 ha4 ha5
  rw [ha5, ha4, ha3, ha2, hs3, hs4, hs2, hs1, ha1]

theorem neon_df_add_lo_eq_avx512 (xh xl yh yl : DWord)
    (hxh : EFTDot2NEON.isFinite32 xh) (hxl : EFTDot2NEON.isFinite32 xl)
    (hyh : EFTDot2NEON.isFinite32 yh) (hyl : EFTDot2NEON.isFinite32 yl)
    (hs  : EFTDot2NEON.isFinite32 (fadd32 xh yh))
    (hv  : EFTDot2NEON.isFinite32 (fsub32 (fadd32 xh yh) xh))
    (hx' : EFTDot2NEON.isFinite32 (fsub32 (fadd32 xh yh) (fsub32 (fadd32 xh yh) xh)))
    (hdx : EFTDot2NEON.isFinite32 (fsub32 xh (fsub32 (fadd32 xh yh) (fsub32 (fadd32 xh yh) xh))))
    (hdy : EFTDot2NEON.isFinite32 (fsub32 yh (fsub32 (fadd32 xh yh) xh)))
    (he  : EFTDot2NEON.isFinite32 (fadd32 (fsub32 xh (fsub32 (fadd32 xh yh) (fsub32 (fadd32 xh yh) xh)))
                                          (fsub32 yh (fsub32 (fadd32 xh yh) xh))))
    (hl  : EFTDot2NEON.isFinite32 (fadd32 xl yl))
    (ht  : EFTDot2NEON.isFinite32 (fadd32 (fadd32 (fsub32 xh (fsub32 (fadd32 xh yh) (fsub32 (fadd32 xh yh) xh)))
                                                  (fsub32 yh (fsub32 (fadd32 xh yh) xh)))
                                          (fadd32 xl yl)))
    (hsh : EFTDot2NEON.isFinite32 (dfAddHiNeon xh xl yh yl))
    (hd  : EFTDot2NEON.isFinite32 (fsub32 (dfAddHiNeon xh xl yh yl) (fadd32 xh yh))) :
    dfAddLoNeon xh xl yh yl = AsIf.X86.DFAdd.dfAddLoX86 xh xl yh yl := by
  unfold dfAddLoNeon AsIf.X86.DFAdd.dfAddLoX86
  dsimp only
  have hhi := neon_df_add_hi_eq_avx512 xh xl yh yl hxh hxl hyh hyl hs hv hx' hdx hdy he hl ht
  unfold dfAddHiNeon AsIf.X86.DFAdd.dfAddHiX86 at hhi
  unfold dfAddHiNeon at hsh hd
  dsimp only at hhi hsh hd
  have ha1 := EFTDot2NEON.fadd32_eq_x86 xh yh hxh hyh
  have hs1 := EFTDot2NEON.fsub32_eq_x86 (fadd32 xh yh) xh hs hxh
  have hs2 := EFTDot2NEON.fsub32_eq_x86 (fadd32 xh yh) (fsub32 (fadd32 xh yh) xh) hs hv
  have hs3 := EFTDot2NEON.fsub32_eq_x86 xh _ hxh hx'
  have hs4 := EFTDot2NEON.fsub32_eq_x86 yh _ hyh hv
  have ha2 := EFTDot2NEON.fadd32_eq_x86 _ _ hdx hdy
  have ha3 := EFTDot2NEON.fadd32_eq_x86 xl yl hxl hyl
  have ha4 := EFTDot2NEON.fadd32_eq_x86 _ _ he hl
  have hs5 := EFTDot2NEON.fsub32_eq_x86 _ _ hsh hs
  have hs6 := EFTDot2NEON.fsub32_eq_x86 _ _ ht hd
  simp only [AsIf.X86.ISA.fpBin32] at ha1 hs1 hs2 hs3 hs4 ha2 ha3 ha4 hs5 hs6
  rw [hs6, hs5, hhi, ha4, ha3, ha2, hs3, hs4, hs2, hs1, ha1]

end AsIf.AArch64.DFAddNEON
