import AsIf.AArch64.EFTDot2NEON
import AsIf.X86.DFRsqrt

/-!
Double-word binary32 `scale / sqrt x`, a loop over four-lane vectors: the 96
bytes of `as_if_df_rsqrt_neon_loop` (`kernels/aarch64/df_rsqrt_neon.S`).

`neon_df_rsqrt_correct` assumes nonwrapping buffers and the listed aliasing
conditions, and covers any vector count below 2^64: termination, preserved
registers, memory outside the outputs and every stored lane.

`neon_df_rsqrt_hi_eq_avx512` and `neon_df_rsqrt_lo_eq_avx512` equate the lane
arithmetic with the x86 model when the listed inputs and intermediate results
are finite.
-/

namespace AsIf.AArch64.DFRsqrtNEON

open AsIf AsIf.AArch64.ISA

/-- Exact 96-byte `.text` of `as_if_df_rsqrt_neon_loop`
(`kernels/aarch64/df_rsqrt_neon.S`,
SHA-256 `87e2e3c8fcdeafc139d65a6f9b6a19a43977a419d811a5c30f5ba0b48bc347d1`). -/
def bytes : List Byte :=
  [ 0x06, 0x04, 0x04, 0x4e, 0xc2, 0x02, 0x00, 0xb4, 0x00, 0x00, 0xc0, 0x3d,
    0x21, 0x00, 0xc0, 0x3d, 0x02, 0xf8, 0xa1, 0x6e, 0x43, 0xf8, 0xa0, 0x6e,
    0x60, 0xcc, 0x22, 0x4e, 0x00, 0xd4, 0x21, 0x4e, 0x43, 0xd4, 0x22, 0x4e,
    0x03, 0xfc, 0x23, 0x6e, 0xc5, 0xfc, 0x22, 0x6e, 0xa4, 0xf8, 0xa0, 0x6e,
    0xc0, 0x1c, 0xa6, 0x4e, 0x80, 0xcc, 0x22, 0x4e, 0x80, 0xcc, 0x23, 0x4e,
    0x03, 0xfc, 0x22, 0x6e, 0xa0, 0xd4, 0x23, 0x4e, 0x01, 0xd4, 0xa5, 0x4e,
    0x61, 0xd4, 0xa1, 0x4e, 0x00, 0x04, 0x81, 0x3c, 0x21, 0x04, 0x81, 0x3c,
    0x42, 0x04, 0x00, 0xf1, 0x81, 0xfd, 0xff, 0x54, 0xc0, 0x03, 0x5f, 0xd6 ]

private abbrev x0 : XReg := ⟨0, by decide⟩
private abbrev x1 : XReg := ⟨1, by decide⟩
private abbrev x2 : XReg := ⟨2, by decide⟩
private abbrev v0 : VReg := ⟨0, by decide⟩
private abbrev v1 : VReg := ⟨1, by decide⟩
private abbrev v2 : VReg := ⟨2, by decide⟩
private abbrev v3 : VReg := ⟨3, by decide⟩
private abbrev v4 : VReg := ⟨4, by decide⟩
private abbrev v5 : VReg := ⟨5, by decide⟩
private abbrev v6 : VReg := ⟨6, by decide⟩

private def opsEntry : List Instr := [ .dup4s v6 v0 ]

private def opsLoop : List Instr :=
  [ .ldrQ v0 x0,
    .ldrQ v1 x1,
    .fsqrt4s v2 v0,
    .fneg4s v3 v2,
    .fmla4s v0 v3 v2,
    .fadd4s v0 v0 v1,
    .fadd4s v3 v2 v2,
    .fdiv4s v3 v0 v3,
    .fdiv4s v5 v6 v2,
    .fneg4s v4 v5,
    .orr16b v0 v6 v6,
    .fmla4s v0 v4 v2,
    .fmla4s v0 v4 v3,
    .fdiv4s v3 v0 v2,
    .fadd4s v0 v5 v3,
    .fsub4s v1 v0 v5,
    .fsub4s v1 v3 v1,
    .strQPost16 v0 x0,
    .strQPost16 v1 x1,
    .subsX1 x2 x2 ]

theorem decode_entry : decodeAt bytes 0  = some (opsEntry, .cbz x2 92 8) := by decide +kernel
theorem decode_loop  : decodeAt bytes 8  = some (opsLoop,  .bne 8 92)   := by decide +kernel
theorem decode_done  : decodeAt bytes 92 = some ([],       .ret)        := by decide +kernel

def dfRsqrtHiNeon (sc xh xl : DWord) : DWord :=
  let s0 := fsqrt32 xh
  let r0 := fma32 (fneg32 s0) s0 xh
  let r1 := fadd32 r0 xl
  let d  := fadd32 s0 s0
  let s1 := fdiv32 r1 d
  let q1 := fdiv32 sc s0
  let t0 := fma32 (fneg32 q1) s0 sc
  let t1 := fma32 (fneg32 q1) s1 t0
  let q2 := fdiv32 t1 s0
  fadd32 q1 q2

def dfRsqrtLoNeon (sc xh xl : DWord) : DWord :=
  let s0 := fsqrt32 xh
  let r0 := fma32 (fneg32 s0) s0 xh
  let r1 := fadd32 r0 xl
  let d  := fadd32 s0 s0
  let s1 := fdiv32 r1 d
  let q1 := fdiv32 sc s0
  let t0 := fma32 (fneg32 q1) s0 sc
  let t1 := fma32 (fneg32 q1) s1 t0
  let q2 := fdiv32 t1 s0
  let rh := fadd32 q1 q2
  fsub32 q2 (fsub32 rh q1)

def dfRsqrtHiVec4 (sc : DWord) (vxh vxl : Vec4) : Vec4 := fun i => dfRsqrtHiNeon sc (vxh i) (vxl i)
def dfRsqrtLoVec4 (sc : DWord) (vxh vxl : Vec4) : Vec4 := fun i => dfRsqrtLoNeon sc (vxh i) (vxl i)

def dfRsqrtMemNeon (sc : DWord) (src : Memory) : Nat → Nat → Nat → Memory → Memory
  | 0, _, _, mem => mem
  | n + 1, p0, p1, mem =>
    let vh := dfRsqrtHiVec4 sc (loadVec4 src p0) (loadVec4 src p1)
    let vl := dfRsqrtLoVec4 sc (loadVec4 src p0) (loadVec4 src p1)
    let m1 := storeVec4 mem p0 vh
    let m2 := storeVec4 m1 p1 vl
    dfRsqrtMemNeon sc src n (p0 + 16) (p1 + 16) m2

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

private theorem dfRsqrtMemNeon_outside (sc : DWord) (src : Memory) :
    ∀ n p0 p1 m p,
      (p < p0 ∨ p0 + 16 * n ≤ p) →
      (p < p1 ∨ p1 + 16 * n ≤ p) →
      dfRsqrtMemNeon sc src n p0 p1 m p = m p
  | 0, _, _, _, _, _, _ => rfl
  | n + 1, p0, p1, m, p, hp0, hp1 => by
    simp only [dfRsqrtMemNeon]
    rw [dfRsqrtMemNeon_outside sc src n (p0 + 16) (p1 + 16) _ p (by omega) (by omega)]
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

private theorem dfRsqrtMemNeon_readHi (sc : DWord) (src : Memory) :
    ∀ n p0 p1 m,
      (p0 + 16 * n ≤ p1 ∨ p1 + 16 * n ≤ p0) →
      ∀ k < n, ∀ i : Fin 4,
        loadVec4 (dfRsqrtMemNeon sc src n p0 p1 m) (p0 + 16 * k) i =
          dfRsqrtHiNeon sc (loadVec4 src (p0 + 16 * k) i) (loadVec4 src (p1 + 16 * k) i)
  | 0, _, _, _, _, _, hk, _ => by omega
  | n + 1, p0, p1, m, hd01, 0, _, i => by
    simp only [dfRsqrtMemNeon, Nat.mul_zero, Nat.add_zero]
    have hreg : ∀ p, p0 ≤ p → p < p0 + 16 →
        dfRsqrtMemNeon sc src n (p0 + 16) (p1 + 16)
          (storeVec4 (storeVec4 m p0 (dfRsqrtHiVec4 sc (loadVec4 src p0) (loadVec4 src p1)))
            p1 (dfRsqrtLoVec4 sc (loadVec4 src p0) (loadVec4 src p1))) p =
        storeVec4 (storeVec4 m p0 (dfRsqrtHiVec4 sc (loadVec4 src p0) (loadVec4 src p1)))
          p1 (dfRsqrtLoVec4 sc (loadVec4 src p0) (loadVec4 src p1)) p :=
      fun p h1 h2 => dfRsqrtMemNeon_outside sc src n _ _ _ p (by omega) (by omega)
    rw [loadVec4_eq_of_region hreg, loadVec4_storeVec4_disjoint _ _ (by omega),
        loadVec4_storeVec4_same]; rfl
  | n + 1, p0, p1, m, hd01, k + 1, hk, i => by
    simp only [dfRsqrtMemNeon]
    have h0 : p0 + 16 * (k + 1) = (p0 + 16) + 16 * k := by omega
    have h1 : p1 + 16 * (k + 1) = (p1 + 16) + 16 * k := by omega
    rw [h0, h1]
    exact dfRsqrtMemNeon_readHi sc src n (p0 + 16) (p1 + 16) _ (by omega) k (by omega) i

private theorem dfRsqrtMemNeon_readLo (sc : DWord) (src : Memory) :
    ∀ n p0 p1 m,
      (p0 + 16 * n ≤ p1 ∨ p1 + 16 * n ≤ p0) →
      ∀ k < n, ∀ i : Fin 4,
        loadVec4 (dfRsqrtMemNeon sc src n p0 p1 m) (p1 + 16 * k) i =
          dfRsqrtLoNeon sc (loadVec4 src (p0 + 16 * k) i) (loadVec4 src (p1 + 16 * k) i)
  | 0, _, _, _, _, _, hk, _ => by omega
  | n + 1, p0, p1, m, hd01, 0, _, i => by
    simp only [dfRsqrtMemNeon, Nat.mul_zero, Nat.add_zero]
    have hreg : ∀ p, p1 ≤ p → p < p1 + 16 →
        dfRsqrtMemNeon sc src n (p0 + 16) (p1 + 16)
          (storeVec4 (storeVec4 m p0 (dfRsqrtHiVec4 sc (loadVec4 src p0) (loadVec4 src p1)))
            p1 (dfRsqrtLoVec4 sc (loadVec4 src p0) (loadVec4 src p1))) p =
        storeVec4 (storeVec4 m p0 (dfRsqrtHiVec4 sc (loadVec4 src p0) (loadVec4 src p1)))
          p1 (dfRsqrtLoVec4 sc (loadVec4 src p0) (loadVec4 src p1)) p :=
      fun p h1 h2 => dfRsqrtMemNeon_outside sc src n _ _ _ p (by omega) (by omega)
    rw [loadVec4_eq_of_region hreg, loadVec4_storeVec4_same]; rfl
  | n + 1, p0, p1, m, hd01, k + 1, hk, i => by
    simp only [dfRsqrtMemNeon]
    have h0 : p0 + 16 * (k + 1) = (p0 + 16) + 16 * k := by omega
    have h1 : p1 + 16 * (k + 1) = (p1 + 16) + 16 * k := by omega
    rw [h0, h1]
    exact dfRsqrtMemNeon_readLo sc src n (p0 + 16) (p1 + 16) _ (by omega) k (by omega) i

private theorem add16_toNat (a : QWord) (h : a.toNat + 16 < 2 ^ 64) :
    (a + BitVec.ofNat 64 16).toNat = a.toNat + 16 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem sub1_toNat (k : Nat) (_hk : k + 1 < 2 ^ 64) :
    BitVec.ofNat 64 (k + 1) - BitVec.ofNat 64 1 = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem loop_step_summary (sc : DWord) (s : State) (hv6 : s.v v6 = fun _ => sc) :
    let e := eval s opsLoop
    let vh := dfRsqrtHiVec4 sc (loadVec4 s.mem (s.x x0).toNat) (loadVec4 s.mem (s.x x1).toNat)
    let vl := dfRsqrtLoVec4 sc (loadVec4 s.mem (s.x x0).toNat) (loadVec4 s.mem (s.x x1).toNat)
    e.x x0 = s.x x0 + BitVec.ofNat 64 16 ∧
    e.x x1 = s.x x1 + BitVec.ofNat 64 16 ∧
    e.x x2 = s.x x2 - BitVec.ofNat 64 1 ∧
    (∀ r : XReg, r ≠ x0 → r ≠ x1 → r ≠ x2 → e.x r = s.x r) ∧
    e.v v6 = (fun _ => sc) ∧
    e.mem = storeVec4 (storeVec4 s.mem (s.x x0).toNat vh) (s.x x1).toNat vl ∧
    e.zf = (s.x x2 - BitVec.ofNat 64 1 == 0#64) := by
  have hv6' : s.v 6 = fun _ => sc := hv6
  dsimp only
  simp only [opsLoop, eval, List.foldl_cons, List.foldl_nil, step, State.setV, State.setX]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [x0, x1, x2]
  · simp [x0, x1, x2]
  · simp [x0, x1, x2]
  · intro r hr0 hr1 hr2
    have h0 : r ≠ 0 := hr0; have h1 : r ≠ 1 := hr1
    simp [h0, h1, hr2]
  · simp [v0, v1, v2, v3, v4, v5, v6, hv6']
  · simp [x0, x1, v0, v1, v2, v3, v4, v5, v6, hv6']; rfl
  · simp [x0, x1, x2]

private theorem loop_run (sc : DWord) (src : Memory) :
    ∀ k (s : State),
      k > 0 → k < 2 ^ 64 →
      s.x x2 = BitVec.ofNat 64 k →
      s.v v6 = (fun _ => sc) →
      (s.x x0).toNat + 16 * k < 2 ^ 64 →
      (s.x x1).toNat + 16 * k < 2 ^ 64 →
      (∀ p, (s.x x0).toNat ≤ p → p < (s.x x0).toNat + 16 * k → s.mem p = src p) →
      (∀ p, (s.x x1).toNat ≤ p → p < (s.x x1).toNat + 16 * k → s.mem p = src p) →
      ((s.x x0).toNat + 16 * k ≤ (s.x x1).toNat ∨ (s.x x1).toNat + 16 * k ≤ (s.x x0).toNat) →
      ∃ sFinal,
        Run bytes 8 s sFinal ∧
        (∀ r : XReg, r ≠ x0 → r ≠ x1 → r ≠ x2 → sFinal.x r = s.x r) ∧
        sFinal.mem = dfRsqrtMemNeon sc src k (s.x x0).toNat (s.x x1).toNat s.mem
  | 0, _, hk, _, _, _, _, _, _, _, _ => by omega
  | 1, s, _, _, hx2, hv6, _, _, hm0, hm1, _ => by
    have hsum := loop_step_summary sc s hv6
    generalize he : eval s opsLoop = e at hsum
    obtain ⟨_, _, _, hrx, _, hmem, hzf⟩ := hsum
    have hzfT : e.zf = true := by rw [hzf, hx2]; decide
    have h0 : loadVec4 s.mem (s.x x0).toNat = loadVec4 src (s.x x0).toNat :=
      loadVec4_eq_of_region (fun p a b => hm0 p a (by omega))
    have h1 : loadVec4 s.mem (s.x x1).toNat = loadVec4 src (s.x x1).toNat :=
      loadVec4_eq_of_region (fun p a b => hm1 p a (by omega))
    refine ⟨e, ?_, hrx, ?_⟩
    · apply Run.bne decode_loop
      rw [he]; simp only [hzfT, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact Run.ret decode_done
    · simp only [dfRsqrtMemNeon, hmem, h0, h1]
  | m + 2, s, _, hlt, hx2, hv6, h0b, h1b, hm0, hm1, hd01 => by
    have hsum := loop_step_summary sc s hv6
    generalize he : eval s opsLoop = e at hsum
    obtain ⟨hx0, hx1, hx2', hrx, hv6', hmem, hzf⟩ := hsum
    have hx2e : e.x x2 = BitVec.ofNat 64 (m + 1) := by rw [hx2', hx2]; exact sub1_toNat (m + 1) hlt
    have hzfF : e.zf = false := by
      rw [hzf, hx2, sub1_toNat (m + 1) hlt]
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro h0; have htn := congrArg BitVec.toNat h0; simp only [BitVec.toNat_ofNat] at htn; omega
    have hn0 : (e.x x0).toNat = (s.x x0).toNat + 16 := by rw [hx0]; exact add16_toNat _ (by omega)
    have hn1 : (e.x x1).toNat = (s.x x1).toNat + 16 := by rw [hx1]; exact add16_toNat _ (by omega)
    have h0 : loadVec4 s.mem (s.x x0).toNat = loadVec4 src (s.x x0).toNat :=
      loadVec4_eq_of_region (fun p a b => hm0 p a (by omega))
    have h1 : loadVec4 s.mem (s.x x1).toNat = loadVec4 src (s.x x1).toNat :=
      loadVec4_eq_of_region (fun p a b => hm1 p a (by omega))
    have hm0' : ∀ p, (e.x x0).toNat ≤ p → p < (e.x x0).toNat + 16 * (m + 1) → e.mem p = src p := by
      intro p ha hb; rw [hn0] at ha hb
      rw [hmem, storeVec4_outside _ _ p _ (by omega), storeVec4_outside _ _ p _ (by omega)]
      exact hm0 p (by omega) (by omega)
    have hm1' : ∀ p, (e.x x1).toNat ≤ p → p < (e.x x1).toNat + 16 * (m + 1) → e.mem p = src p := by
      intro p ha hb; rw [hn1] at ha hb
      rw [hmem, storeVec4_outside _ _ p _ (by omega), storeVec4_outside _ _ p _ (by omega)]
      exact hm1 p (by omega) (by omega)
    obtain ⟨sFinal, hrun, hrx', hmem'⟩ :=
      loop_run sc src (m + 1) e (by omega) (by omega) hx2e hv6'
        (by rw [hn0]; omega) (by rw [hn1]; omega) hm0' hm1' (by rw [hn0, hn1]; omega)
    refine ⟨sFinal, ?_, ?_, ?_⟩
    · apply Run.bne decode_loop
      rw [he]; simp only [hzfF, Bool.not_false, ↓reduceIte]
      exact hrun
    · intro r a0 a1 a2; rw [hrx' r a0 a1 a2, hrx r a0 a1 a2]
    · rw [hmem', hn0, hn1, hmem, h0, h1]; rfl

theorem neon_df_rsqrt_correct (s : State) (n : Nat)
    (hn   : n < 2 ^ 64)
    (hx2  : s.x x2 = BitVec.ofNat 64 n)
    (h0b  : (s.x x0).toNat + 16 * n < 2 ^ 64)
    (h1b  : (s.x x1).toNat + 16 * n < 2 ^ 64)
    (hd01 : (s.x x0).toNat + 16 * n ≤ (s.x x1).toNat ∨ (s.x x1).toNat + 16 * n ≤ (s.x x0).toNat) :
    let sc : DWord := s.v v0 ⟨0, by decide⟩
    ∃ sFinal,
      Run bytes 0 s sFinal ∧
      (∀ r : XReg, r ≠ x0 → r ≠ x1 → r ≠ x2 → sFinal.x r = s.x r) ∧
      (∀ k < n, ∀ i : Fin 4,
        loadVec4 sFinal.mem ((s.x x0).toNat + 16 * k) i =
          dfRsqrtHiNeon sc (loadVec4 s.mem ((s.x x0).toNat + 16 * k) i)
            (loadVec4 s.mem ((s.x x1).toNat + 16 * k) i)) ∧
      (∀ k < n, ∀ i : Fin 4,
        loadVec4 sFinal.mem ((s.x x1).toNat + 16 * k) i =
          dfRsqrtLoNeon sc (loadVec4 s.mem ((s.x x0).toNat + 16 * k) i)
            (loadVec4 s.mem ((s.x x1).toNat + 16 * k) i)) ∧
      (∀ p,
        (p < (s.x x0).toNat ∨ (s.x x0).toNat + 16 * n ≤ p) →
        (p < (s.x x1).toNat ∨ (s.x x1).toNat + 16 * n ≤ p) →
        sFinal.mem p = s.mem p) := by
  dsimp only
  let sE := eval s opsEntry
  have hsE_x : ∀ r, sE.x r = s.x r := fun _ => rfl
  have hsE_mem : sE.mem = s.mem := rfl
  have hsE_v6 : sE.v v6 = (fun _ => s.v v0 ⟨0, by decide⟩) := by
    simp [sE, opsEntry, eval, step, State.setV]
  cases n with
  | zero =>
    refine ⟨sE, ?_, fun r _ _ _ => hsE_x r, fun _ hk => by omega, fun _ hk => by omega,
      fun _ _ _ => rfl⟩
    apply Run.cbz decode_entry
    have hcbz : (sE.x x2 == 0#64) = true := by rw [hsE_x, hx2]; decide
    simp only [sE] at hcbz
    rw [hcbz]; simp only [↓reduceIte]
    exact Run.ret decode_done
  | succ m =>
    have hcbz : (sE.x x2 == 0#64) = false := by
      rw [hsE_x, hx2]; simp only [beq_eq_false_iff_ne, ne_eq]
      intro h0; have htn := congrArg BitVec.toNat h0; simp only [BitVec.toNat_ofNat] at htn; omega
    obtain ⟨sFinal, hrun8, hrx, hmem⟩ :=
      loop_run (s.v v0 ⟨0, by decide⟩) s.mem (m + 1) sE (by omega) hn
        (by rw [hsE_x, hx2]) hsE_v6
        (by rw [hsE_x]; exact h0b) (by rw [hsE_x]; exact h1b)
        (fun _ _ _ => rfl) (fun _ _ _ => rfl)
        (by rw [hsE_x, hsE_x]; exact hd01)
    refine ⟨sFinal, ?_, ?_, ?_, ?_, ?_⟩
    · apply Run.cbz decode_entry
      simp only [sE] at hcbz
      rw [hcbz]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact hrun8
    · intro r a0 a1 a2; rw [hrx r a0 a1 a2, hsE_x r]
    · intro k hk i; rw [hmem, hsE_x, hsE_x, hsE_mem]
      exact dfRsqrtMemNeon_readHi _ s.mem (m + 1) _ _ s.mem hd01 k hk i
    · intro k hk i; rw [hmem, hsE_x, hsE_x, hsE_mem]
      exact dfRsqrtMemNeon_readLo _ s.mem (m + 1) _ _ s.mem hd01 k hk i
    · intro p hp0 hp1; rw [hmem, hsE_x, hsE_x, hsE_mem]
      exact dfRsqrtMemNeon_outside _ s.mem (m + 1) _ _ s.mem p hp0 hp1

theorem neon_df_rsqrt_hi_eq_avx512 (sc xh xl : DWord)
    (hsc  : EFTDot2NEON.isFinite32 sc)
    (hxhP : EFTDot2NEON.isNonNegFinite32 xh)
    (hxh  : EFTDot2NEON.isFinite32 xh) (hxl : EFTDot2NEON.isFinite32 xl)
    (hs0  : EFTDot2NEON.isFinite32 (fsqrt32 xh))
    (hs0z : EFTDot2NEON.isNonZero32 (fsqrt32 xh))
    (hr0  : EFTDot2NEON.isFinite32 (fma32 (fneg32 (fsqrt32 xh)) (fsqrt32 xh) xh))
    (hr1  : EFTDot2NEON.isFinite32 (fadd32 (fma32 (fneg32 (fsqrt32 xh)) (fsqrt32 xh) xh) xl))
    (hd   : EFTDot2NEON.isFinite32 (fadd32 (fsqrt32 xh) (fsqrt32 xh)))
    (hdz  : EFTDot2NEON.isNonZero32 (fadd32 (fsqrt32 xh) (fsqrt32 xh)))
    (hs1  : EFTDot2NEON.isFinite32 (fdiv32 (fadd32 (fma32 (fneg32 (fsqrt32 xh)) (fsqrt32 xh) xh) xl) (fadd32 (fsqrt32 xh) (fsqrt32 xh))))
    (hq1  : EFTDot2NEON.isFinite32 (fdiv32 sc (fsqrt32 xh)))
    (ht0  : EFTDot2NEON.isFinite32 (fma32 (fneg32 (fdiv32 sc (fsqrt32 xh))) (fsqrt32 xh) sc))
    (ht1  : EFTDot2NEON.isFinite32 (fma32 (fneg32 (fdiv32 sc (fsqrt32 xh)))
              (fdiv32 (fadd32 (fma32 (fneg32 (fsqrt32 xh)) (fsqrt32 xh) xh) xl) (fadd32 (fsqrt32 xh) (fsqrt32 xh)))
              (fma32 (fneg32 (fdiv32 sc (fsqrt32 xh))) (fsqrt32 xh) sc)))
    (hq2  : EFTDot2NEON.isFinite32 (fdiv32
              (fma32 (fneg32 (fdiv32 sc (fsqrt32 xh)))
                (fdiv32 (fadd32 (fma32 (fneg32 (fsqrt32 xh)) (fsqrt32 xh) xh) xl) (fadd32 (fsqrt32 xh) (fsqrt32 xh)))
                (fma32 (fneg32 (fdiv32 sc (fsqrt32 xh))) (fsqrt32 xh) sc))
              (fsqrt32 xh))) :
    dfRsqrtHiNeon sc xh xl = AsIf.X86.DFRsqrt.dfRsqrtHiX86 sc xh xl := by
  unfold dfRsqrtHiNeon AsIf.X86.DFRsqrt.dfRsqrtHiX86
  dsimp only
  have hsq := EFTDot2NEON.fsqrt32_eq_x86 xh hxhP
  have hf0 := EFTDot2NEON.fnmadd32_eq_x86 (fsqrt32 xh) (fsqrt32 xh) xh hs0 hs0 hxh
  have ha1 := EFTDot2NEON.fadd32_eq_x86 _ xl hr0 hxl
  have ha2 := EFTDot2NEON.fadd32_eq_x86 (fsqrt32 xh) (fsqrt32 xh) hs0 hs0
  have hd1 := EFTDot2NEON.fdiv32_eq_x86 _ _ hr1 hd hdz
  have hd2 := EFTDot2NEON.fdiv32_eq_x86 sc (fsqrt32 xh) hsc hs0 hs0z
  have hf1 := EFTDot2NEON.fnmadd32_eq_x86 (fdiv32 sc (fsqrt32 xh)) (fsqrt32 xh) sc hq1 hs0 hsc
  have hf2 := EFTDot2NEON.fnmadd32_eq_x86 (fdiv32 sc (fsqrt32 xh)) _ _ hq1 hs1 ht0
  have hd3 := EFTDot2NEON.fdiv32_eq_x86 _ (fsqrt32 xh) ht1 hs0 hs0z
  have ha3 := EFTDot2NEON.fadd32_eq_x86 (fdiv32 sc (fsqrt32 xh)) _ hq1 hq2
  simp only [AsIf.X86.ISA.fpBin32] at ha1 ha2 hd1 hd2 hd3 ha3
  rw [ha3, hd3, hf2, hf1, hd2, hd1, ha2, ha1, hf0, hsq]

theorem neon_df_rsqrt_lo_eq_avx512 (sc xh xl : DWord)
    (hsc  : EFTDot2NEON.isFinite32 sc)
    (hxhP : EFTDot2NEON.isNonNegFinite32 xh)
    (hxh  : EFTDot2NEON.isFinite32 xh) (hxl : EFTDot2NEON.isFinite32 xl)
    (hs0  : EFTDot2NEON.isFinite32 (fsqrt32 xh))
    (hs0z : EFTDot2NEON.isNonZero32 (fsqrt32 xh))
    (hr0  : EFTDot2NEON.isFinite32 (fma32 (fneg32 (fsqrt32 xh)) (fsqrt32 xh) xh))
    (hr1  : EFTDot2NEON.isFinite32 (fadd32 (fma32 (fneg32 (fsqrt32 xh)) (fsqrt32 xh) xh) xl))
    (hd   : EFTDot2NEON.isFinite32 (fadd32 (fsqrt32 xh) (fsqrt32 xh)))
    (hdz  : EFTDot2NEON.isNonZero32 (fadd32 (fsqrt32 xh) (fsqrt32 xh)))
    (hs1  : EFTDot2NEON.isFinite32 (fdiv32 (fadd32 (fma32 (fneg32 (fsqrt32 xh)) (fsqrt32 xh) xh) xl) (fadd32 (fsqrt32 xh) (fsqrt32 xh))))
    (hq1  : EFTDot2NEON.isFinite32 (fdiv32 sc (fsqrt32 xh)))
    (ht0  : EFTDot2NEON.isFinite32 (fma32 (fneg32 (fdiv32 sc (fsqrt32 xh))) (fsqrt32 xh) sc))
    (ht1  : EFTDot2NEON.isFinite32 (fma32 (fneg32 (fdiv32 sc (fsqrt32 xh)))
              (fdiv32 (fadd32 (fma32 (fneg32 (fsqrt32 xh)) (fsqrt32 xh) xh) xl) (fadd32 (fsqrt32 xh) (fsqrt32 xh)))
              (fma32 (fneg32 (fdiv32 sc (fsqrt32 xh))) (fsqrt32 xh) sc)))
    (hq2  : EFTDot2NEON.isFinite32 (fdiv32
              (fma32 (fneg32 (fdiv32 sc (fsqrt32 xh)))
                (fdiv32 (fadd32 (fma32 (fneg32 (fsqrt32 xh)) (fsqrt32 xh) xh) xl) (fadd32 (fsqrt32 xh) (fsqrt32 xh)))
                (fma32 (fneg32 (fdiv32 sc (fsqrt32 xh))) (fsqrt32 xh) sc))
              (fsqrt32 xh)))
    (hrh  : EFTDot2NEON.isFinite32 (dfRsqrtHiNeon sc xh xl))
    (hdr  : EFTDot2NEON.isFinite32 (fsub32 (dfRsqrtHiNeon sc xh xl) (fdiv32 sc (fsqrt32 xh)))) :
    dfRsqrtLoNeon sc xh xl = AsIf.X86.DFRsqrt.dfRsqrtLoX86 sc xh xl := by
  unfold dfRsqrtLoNeon AsIf.X86.DFRsqrt.dfRsqrtLoX86
  dsimp only
  have hhi := neon_df_rsqrt_hi_eq_avx512 sc xh xl hsc hxhP hxh hxl hs0 hs0z hr0 hr1 hd hdz hs1 hq1 ht0 ht1 hq2
  unfold dfRsqrtHiNeon AsIf.X86.DFRsqrt.dfRsqrtHiX86 at hhi
  unfold dfRsqrtHiNeon at hrh hdr
  dsimp only at hhi hrh hdr
  have hsq := EFTDot2NEON.fsqrt32_eq_x86 xh hxhP
  have hf0 := EFTDot2NEON.fnmadd32_eq_x86 (fsqrt32 xh) (fsqrt32 xh) xh hs0 hs0 hxh
  have ha1 := EFTDot2NEON.fadd32_eq_x86 _ xl hr0 hxl
  have ha2 := EFTDot2NEON.fadd32_eq_x86 (fsqrt32 xh) (fsqrt32 xh) hs0 hs0
  have hd1 := EFTDot2NEON.fdiv32_eq_x86 _ _ hr1 hd hdz
  have hd2 := EFTDot2NEON.fdiv32_eq_x86 sc (fsqrt32 xh) hsc hs0 hs0z
  have hf1 := EFTDot2NEON.fnmadd32_eq_x86 (fdiv32 sc (fsqrt32 xh)) (fsqrt32 xh) sc hq1 hs0 hsc
  have hf2 := EFTDot2NEON.fnmadd32_eq_x86 (fdiv32 sc (fsqrt32 xh)) _ _ hq1 hs1 ht0
  have hd3 := EFTDot2NEON.fdiv32_eq_x86 _ (fsqrt32 xh) ht1 hs0 hs0z
  have hs1' := EFTDot2NEON.fsub32_eq_x86 _ _ hrh hq1
  have hs2' := EFTDot2NEON.fsub32_eq_x86 _ _ hq2 hdr
  simp only [AsIf.X86.ISA.fpBin32] at ha1 ha2 hd1 hd2 hd3 hs1' hs2'
  rw [hs2', hs1', hhi, hd3, hf2, hf1, hd2, hd1, ha2, ha1, hf0, hsq]

end AsIf.AArch64.DFRsqrtNEON
