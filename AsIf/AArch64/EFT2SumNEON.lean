import AsIf.AArch64.EFTDot2NEON
import AsIf.X86.EFT2Sum

/-!
End-to-end **Raw-Binary ARM64 NEON Knuth's Exact Two-Output `TwoSum`**
(`AsIf.AArch64.EFT2SumNEON`, `kernels/aarch64/eft_twosum_neon.S`, 56 bytes,
SHA-256 `bf32a5c81a1a318e...`) + **Cross-ISA Equivalence to Zen 5 AVX-512F**.
-/

namespace AsIf.AArch64.EFT2SumNEON

open AsIf AsIf.AArch64.ISA

/-- Exact 56-byte `.text` of `as_if_eft_twosum_neon_loop`
(`kernels/aarch64/eft_twosum_neon.S`,
SHA-256 `bf32a5c81a1a318e6c449fd1fbcb69e16bd33fd684dd76ff3d89609fbe583247`). -/
def bytes : List Byte :=
  [ 0xa4, 0x01, 0x00, 0xb4, 0x40, 0x04, 0xc1, 0x3c,
    0x61, 0x04, 0xc1, 0x3c, 0x02, 0xd4, 0x21, 0x4e,
    0x43, 0xd4, 0xa0, 0x4e, 0x44, 0xd4, 0xa3, 0x4e,
    0x00, 0xd4, 0xa4, 0x4e, 0x21, 0xd4, 0xa3, 0x4e,
    0x00, 0xd4, 0x21, 0x4e, 0x02, 0x04, 0x81, 0x3c,
    0x20, 0x04, 0x81, 0x3c, 0x84, 0x04, 0x00, 0xf1,
    0xa1, 0xfe, 0xff, 0x54, 0xc0, 0x03, 0x5f, 0xd6 ]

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

private def opsLoop : List Instr :=
  [ .ldrQPost16 v0 x2,
    .ldrQPost16 v1 x3,
    .fadd4s v2 v0 v1,
    .fsub4s v3 v2 v0,
    .fsub4s v4 v2 v3,
    .fsub4s v0 v0 v4,
    .fsub4s v1 v1 v3,
    .fadd4s v0 v0 v1,
    .strQPost16 v2 x0,
    .strQPost16 v0 x1,
    .subsX1 x4 x4 ]

theorem decode_entry : decodeAt bytes 0  = some ([],      .cbz x4 52 4) := by decide +kernel
theorem decode_loop  : decodeAt bytes 4  = some (opsLoop, .bne 4 52)    := by decide +kernel
theorem decode_done  : decodeAt bytes 52 = some ([],      .ret)         := by decide +kernel

def twoSumSNeon (a b : DWord) : DWord := fadd32 a b

def twoSumENeon (a b : DWord) : DWord :=
  let s  := fadd32 a b
  let bb := fsub32 s a
  let aa := fsub32 s bb
  fadd32 (fsub32 a aa) (fsub32 b bb)

def twoSumSVec4 (va vb : Vec4) : Vec4 := fun i => twoSumSNeon (va i) (vb i)
def twoSumEVec4 (va vb : Vec4) : Vec4 := fun i => twoSumENeon (va i) (vb i)

def twoSumMemNeon (src : Memory) : Nat → Nat → Nat → Nat → Nat → Memory → Memory
  | 0, _, _, _, _, mem => mem
  | n + 1, ps, pe, pa, pb, mem =>
    let vs := twoSumSVec4 (loadVec4 src pa) (loadVec4 src pb)
    let ve := twoSumEVec4 (loadVec4 src pa) (loadVec4 src pb)
    let m1 := storeVec4 mem ps vs
    let m2 := storeVec4 m1 pe ve
    twoSumMemNeon src n (ps + 16) (pe + 16) (pa + 16) (pb + 16) m2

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

private theorem twoSumMemNeon_outside (src : Memory) :
    ∀ n ps pe pa pb m p,
      (p < ps ∨ ps + 16 * n ≤ p) →
      (p < pe ∨ pe + 16 * n ≤ p) →
      twoSumMemNeon src n ps pe pa pb m p = m p
  | 0, _, _, _, _, _, _, _, _ => rfl
  | n + 1, ps, pe, pa, pb, m, p, hps, hpe => by
    simp only [twoSumMemNeon]
    rw [twoSumMemNeon_outside src n (ps + 16) (pe + 16) (pa + 16) (pb + 16) _ p
      (by omega) (by omega)]
    rw [storeVec4_outside _ pe p _ (by omega), storeVec4_outside _ ps p _ (by omega)]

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

private theorem twoSumMemNeon_readS (src : Memory) :
    ∀ n ps pe pa pb m,
      (ps + 16 * n ≤ pe ∨ pe + 16 * n ≤ ps) →
      ∀ k < n, ∀ i : Fin 4,
        loadVec4 (twoSumMemNeon src n ps pe pa pb m) (ps + 16 * k) i =
          twoSumSNeon (loadVec4 src (pa + 16 * k) i) (loadVec4 src (pb + 16 * k) i)
  | 0, _, _, _, _, _, _, _, hk, _ => by omega
  | n + 1, ps, pe, pa, pb, m, hdse, 0, _, i => by
    simp only [twoSumMemNeon, Nat.mul_zero, Nat.add_zero]
    have hreg : ∀ p, ps ≤ p → p < ps + 16 →
        twoSumMemNeon src n (ps + 16) (pe + 16) (pa + 16) (pb + 16)
          (storeVec4 (storeVec4 m ps (twoSumSVec4 (loadVec4 src pa) (loadVec4 src pb)))
            pe (twoSumEVec4 (loadVec4 src pa) (loadVec4 src pb))) p =
        storeVec4 (storeVec4 m ps (twoSumSVec4 (loadVec4 src pa) (loadVec4 src pb)))
          pe (twoSumEVec4 (loadVec4 src pa) (loadVec4 src pb)) p :=
      fun p h1 h2 => twoSumMemNeon_outside src n _ _ _ _ _ p (by omega) (by omega)
    rw [loadVec4_eq_of_region hreg, loadVec4_storeVec4_disjoint _ _ (by omega),
        loadVec4_storeVec4_same]; rfl
  | n + 1, ps, pe, pa, pb, m, hdse, k + 1, hk, i => by
    simp only [twoSumMemNeon]
    have h0 : ps + 16 * (k + 1) = (ps + 16) + 16 * k := by omega
    have h1 : pa + 16 * (k + 1) = (pa + 16) + 16 * k := by omega
    have h2 : pb + 16 * (k + 1) = (pb + 16) + 16 * k := by omega
    rw [h0, h1, h2]
    exact twoSumMemNeon_readS src n (ps + 16) (pe + 16) (pa + 16) (pb + 16) _
      (by omega) k (by omega) i

private theorem twoSumMemNeon_readE (src : Memory) :
    ∀ n ps pe pa pb m,
      (ps + 16 * n ≤ pe ∨ pe + 16 * n ≤ ps) →
      ∀ k < n, ∀ i : Fin 4,
        loadVec4 (twoSumMemNeon src n ps pe pa pb m) (pe + 16 * k) i =
          twoSumENeon (loadVec4 src (pa + 16 * k) i) (loadVec4 src (pb + 16 * k) i)
  | 0, _, _, _, _, _, _, _, hk, _ => by omega
  | n + 1, ps, pe, pa, pb, m, hdse, 0, _, i => by
    simp only [twoSumMemNeon, Nat.mul_zero, Nat.add_zero]
    have hreg : ∀ p, pe ≤ p → p < pe + 16 →
        twoSumMemNeon src n (ps + 16) (pe + 16) (pa + 16) (pb + 16)
          (storeVec4 (storeVec4 m ps (twoSumSVec4 (loadVec4 src pa) (loadVec4 src pb)))
            pe (twoSumEVec4 (loadVec4 src pa) (loadVec4 src pb))) p =
        storeVec4 (storeVec4 m ps (twoSumSVec4 (loadVec4 src pa) (loadVec4 src pb)))
          pe (twoSumEVec4 (loadVec4 src pa) (loadVec4 src pb)) p :=
      fun p h1 h2 => twoSumMemNeon_outside src n _ _ _ _ _ p (by omega) (by omega)
    rw [loadVec4_eq_of_region hreg, loadVec4_storeVec4_same]; rfl
  | n + 1, ps, pe, pa, pb, m, hdse, k + 1, hk, i => by
    simp only [twoSumMemNeon]
    have h0 : pe + 16 * (k + 1) = (pe + 16) + 16 * k := by omega
    have h1 : pa + 16 * (k + 1) = (pa + 16) + 16 * k := by omega
    have h2 : pb + 16 * (k + 1) = (pb + 16) + 16 * k := by omega
    rw [h0, h1, h2]
    exact twoSumMemNeon_readE src n (ps + 16) (pe + 16) (pa + 16) (pb + 16) _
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
    let vs := twoSumSVec4 (loadVec4 s.mem (s.x x2).toNat) (loadVec4 s.mem (s.x x3).toNat)
    let ve := twoSumEVec4 (loadVec4 s.mem (s.x x2).toNat) (loadVec4 s.mem (s.x x3).toNat)
    e.x x0 = s.x x0 + BitVec.ofNat 64 16 ∧
    e.x x1 = s.x x1 + BitVec.ofNat 64 16 ∧
    e.x x2 = s.x x2 + BitVec.ofNat 64 16 ∧
    e.x x3 = s.x x3 + BitVec.ofNat 64 16 ∧
    e.x x4 = s.x x4 - BitVec.ofNat 64 1 ∧
    (∀ r : XReg, r ≠ x0 → r ≠ x1 → r ≠ x2 → r ≠ x3 → r ≠ x4 → e.x r = s.x r) ∧
    e.mem = storeVec4 (storeVec4 s.mem (s.x x0).toNat vs) (s.x x1).toNat ve ∧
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
  · simp [x0, x1, x2, x3, v0, v1, v2, v3, v4]; rfl
  · simp [x0, x1, x2, x3, x4]

private theorem loop_run (src : Memory) :
    ∀ k (s : State),
      k > 0 → k < 2 ^ 64 →
      s.x x4 = BitVec.ofNat 64 k →
      (s.x x0).toNat + 16 * k < 2 ^ 64 →
      (s.x x1).toNat + 16 * k < 2 ^ 64 →
      (s.x x2).toNat + 16 * k < 2 ^ 64 →
      (s.x x3).toNat + 16 * k < 2 ^ 64 →
      (∀ p, (s.x x2).toNat ≤ p → p < (s.x x2).toNat + 16 * k → s.mem p = src p) →
      (∀ p, (s.x x3).toNat ≤ p → p < (s.x x3).toNat + 16 * k → s.mem p = src p) →
      ((s.x x0).toNat + 16 * k ≤ (s.x x2).toNat ∨ (s.x x2).toNat + 16 * k ≤ (s.x x0).toNat) →
      ((s.x x0).toNat + 16 * k ≤ (s.x x3).toNat ∨ (s.x x3).toNat + 16 * k ≤ (s.x x0).toNat) →
      ((s.x x1).toNat + 16 * k ≤ (s.x x2).toNat ∨ (s.x x2).toNat + 16 * k ≤ (s.x x1).toNat) →
      ((s.x x1).toNat + 16 * k ≤ (s.x x3).toNat ∨ (s.x x3).toNat + 16 * k ≤ (s.x x1).toNat) →
      ∃ sFinal,
        Run bytes 4 s sFinal ∧
        (∀ r : XReg, r ≠ x0 → r ≠ x1 → r ≠ x2 → r ≠ x3 → r ≠ x4 → sFinal.x r = s.x r) ∧
        sFinal.mem = twoSumMemNeon src k
          (s.x x0).toNat (s.x x1).toNat (s.x x2).toNat (s.x x3).toNat s.mem
  | 0, _, hk, _, _, _, _, _, _, _, _, _, _, _, _ => by omega
  | 1, s, _, _, hx4, _, _, _, _, hm2, hm3, _, _, _, _ => by
    have hsum := loop_step_summary s
    generalize he : eval s opsLoop = e at hsum
    obtain ⟨_, _, _, _, _, hrx, hmem, hzf⟩ := hsum
    have hzfT : e.zf = true := by rw [hzf, hx4]; decide
    have h2 : loadVec4 s.mem (s.x x2).toNat = loadVec4 src (s.x x2).toNat :=
      loadVec4_eq_of_region (fun p a b => hm2 p a (by omega))
    have h3 : loadVec4 s.mem (s.x x3).toNat = loadVec4 src (s.x x3).toNat :=
      loadVec4_eq_of_region (fun p a b => hm3 p a (by omega))
    refine ⟨e, ?_, hrx, ?_⟩
    · apply Run.bne decode_loop
      rw [he]; simp only [hzfT, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact Run.ret decode_done
    · rw [hmem, h2, h3]; rfl
  | k + 2, s, _, hk, hx4, h0b, h1b, h2b, h3b, hm2, hm3, hd02, hd03, hd12, hd13 => by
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
    have h2 : loadVec4 s.mem (s.x x2).toNat = loadVec4 src (s.x x2).toNat :=
      loadVec4_eq_of_region (fun p a b => hm2 p a (by omega))
    have h3 : loadVec4 s.mem (s.x x3).toNat = loadVec4 src (s.x x3).toNat :=
      loadVec4_eq_of_region (fun p a b => hm3 p a (by omega))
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
        hm2' hm3'
        (by rw [hn0, hn2]; omega) (by rw [hn0, hn3]; omega)
        (by rw [hn1, hn2]; omega) (by rw [hn1, hn3]; omega)
    refine ⟨sFinal, ?_, ?_, ?_⟩
    · apply Run.bne decode_loop
      rw [he]; simp only [hzfF, Bool.not_false, ↓reduceIte]
      exact hrun
    · intro r a0 a1 a2 a3 a4; rw [hrx' r a0 a1 a2 a3 a4, hrx r a0 a1 a2 a3 a4]
    · rw [hmem', hn0, hn1, hn2, hn3, hmem, h2, h3]; rfl

theorem neon_eft_twosum_correct (s : State) (n : Nat)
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
          twoSumSNeon
            (loadVec4 s.mem ((s.x x2).toNat + 16 * k) i)
            (loadVec4 s.mem ((s.x x3).toNat + 16 * k) i)) ∧
      (∀ k < n, ∀ i : Fin 4,
        loadVec4 sFinal.mem ((s.x x1).toNat + 16 * k) i =
          twoSumENeon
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
        (fun _ _ _ => rfl) (fun _ _ _ => rfl) hd02 hd03 hd12 hd13
    refine ⟨sFinal, ?_, hrx, ?_, ?_, ?_⟩
    · apply Run.cbz decode_entry
      simp only [eval, List.foldl_nil, hcbz, Bool.false_eq_true, ↓reduceIte]
      exact hrun4
    · intro k hk i; rw [hmem]
      exact twoSumMemNeon_readS s.mem (m + 1) _ _ _ _ s.mem hd01 k hk i
    · intro k hk i; rw [hmem]
      exact twoSumMemNeon_readE s.mem (m + 1) _ _ _ _ s.mem hd01 k hk i
    · intro p hp0 hp1; rw [hmem]
      exact twoSumMemNeon_outside s.mem (m + 1) _ _ _ _ s.mem p hp0 hp1

theorem neon_twosum_s_eq_avx512 (a b : DWord)
    (ha : EFTDot2NEON.isFinite32 a) (hb : EFTDot2NEON.isFinite32 b) :
    twoSumSNeon a b = AsIf.X86.EFT2Sum.twoSumSX86 a b := by
  unfold twoSumSNeon AsIf.X86.EFT2Sum.twoSumSX86
  have m0 := EFTDot2NEON.fadd32_eq_x86 a b ha hb
  simp only [AsIf.X86.ISA.fpBin32] at m0
  exact m0

theorem neon_twosum_e_eq_avx512 (a b : DWord)
    (ha   : EFTDot2NEON.isFinite32 a)
    (hb   : EFTDot2NEON.isFinite32 b)
    (hs   : EFTDot2NEON.isFinite32 (fadd32 a b))
    (hbb  : EFTDot2NEON.isFinite32 (fsub32 (fadd32 a b) a))
    (haa  : EFTDot2NEON.isFinite32 (fsub32 (fadd32 a b) (fsub32 (fadd32 a b) a)))
    (hda  : EFTDot2NEON.isFinite32 (fsub32 a (fsub32 (fadd32 a b) (fsub32 (fadd32 a b) a))))
    (hdb  : EFTDot2NEON.isFinite32 (fsub32 b (fsub32 (fadd32 a b) a))) :
    twoSumENeon a b = AsIf.X86.EFT2Sum.twoSumEX86 a b := by
  unfold twoSumENeon AsIf.X86.EFT2Sum.twoSumEX86
  have h1 := EFTDot2NEON.fadd32_eq_x86 a b ha hb
  have h2 := EFTDot2NEON.fsub32_eq_x86 (fadd32 a b) a hs ha
  have h3 := EFTDot2NEON.fsub32_eq_x86 (fadd32 a b) (fsub32 (fadd32 a b) a) hs hbb
  have h4 := EFTDot2NEON.fsub32_eq_x86 a (fsub32 (fadd32 a b) (fsub32 (fadd32 a b) a)) ha haa
  have h5 := EFTDot2NEON.fsub32_eq_x86 b (fsub32 (fadd32 a b) a) hb hbb
  have h6 := EFTDot2NEON.fadd32_eq_x86
    (fsub32 a (fsub32 (fadd32 a b) (fsub32 (fadd32 a b) a)))
    (fsub32 b (fsub32 (fadd32 a b) a)) hda hdb
  simp only [AsIf.X86.ISA.fpBin32] at h1 h2 h3 h4 h5 h6
  rw [h6, h4, h5, h3, h2, h1]

end AsIf.AArch64.EFT2SumNEON
