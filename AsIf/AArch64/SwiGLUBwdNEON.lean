import AsIf.AArch64.EFTDot2NEON
import AsIf.X86.SwiGLUBwd

/-!
SwiGLU backward step with two product outputs, a loop over four-lane vectors:
the 44 bytes of `as_if_swiglu_bwd_neon_loop`
(`kernels/aarch64/swiglu_bwd_neon.S`).

`neon_swiglu_bwd_correct` assumes nonwrapping buffers and the listed aliasing
conditions, and covers any vector count below 2^64: termination, preserved
registers, memory outside the outputs and every stored lane.

`neon_swiglu_dgate_eq_avx512` and `neon_swiglu_dup_eq_avx512` equate the lane
arithmetic with the x86 model when the listed inputs and intermediate results
are finite.
-/

namespace AsIf.AArch64.SwiGLUBwdNEON

open AsIf AsIf.AArch64.ISA

/-- Exact 44-byte `.text` of `as_if_swiglu_bwd_neon_loop`
(`kernels/aarch64/swiglu_bwd_neon.S`,
SHA-256 `2f3e149c98d1ac741c6243aedb1cf7ebe5f87d926801f8f6638edf3c7533a2dc`). -/
def bytes : List Byte :=
  [ 0x45, 0x01, 0x00, 0xb4, 0x40, 0x04, 0xc1, 0x3c, 0x61, 0x04, 0xc1, 0x3c,
    0x82, 0x04, 0xc1, 0x3c, 0x02, 0xdc, 0x22, 0x6e, 0x01, 0xdc, 0x21, 0x6e,
    0x02, 0x04, 0x81, 0x3c, 0x21, 0x04, 0x81, 0x3c, 0xa5, 0x04, 0x00, 0xf1,
    0x01, 0xff, 0xff, 0x54, 0xc0, 0x03, 0x5f, 0xd6 ]

private abbrev x0 : XReg := ⟨0, by decide⟩
private abbrev x1 : XReg := ⟨1, by decide⟩
private abbrev x2 : XReg := ⟨2, by decide⟩
private abbrev x3 : XReg := ⟨3, by decide⟩
private abbrev x4 : XReg := ⟨4, by decide⟩
private abbrev x5 : XReg := ⟨5, by decide⟩
private abbrev v0 : VReg := ⟨0, by decide⟩
private abbrev v1 : VReg := ⟨1, by decide⟩
private abbrev v2 : VReg := ⟨2, by decide⟩

private def opsLoop : List Instr :=
  [ .ldrQPost16 v0 x2,
    .ldrQPost16 v1 x3,
    .ldrQPost16 v2 x4,
    .fmul4s v2 v0 v2,
    .fmul4s v1 v0 v1,
    .strQPost16 v2 x0,
    .strQPost16 v1 x1,
    .subsX1 x5 x5 ]

theorem decode_entry : decodeAt bytes 0  = some ([],      .cbz x5 40 4) := by decide +kernel
theorem decode_loop  : decodeAt bytes 4  = some (opsLoop, .bne 4 40)    := by decide +kernel
theorem decode_done  : decodeAt bytes 40 = some ([],      .ret)         := by decide +kernel

def swigluDGateNeon (dy up : DWord) : DWord := fmul32 dy up
def swigluDUpNeon (dy gate : DWord) : DWord := fmul32 dy gate

def swigluDGateVec4 (vdy vu : Vec4) : Vec4 := fun i => swigluDGateNeon (vdy i) (vu i)
def swigluDUpVec4 (vdy vg : Vec4) : Vec4 := fun i => swigluDUpNeon (vdy i) (vg i)

def swigluBwdMemNeon (src : Memory) :
    Nat → Nat → Nat → Nat → Nat → Nat → Memory → Memory
  | 0, _, _, _, _, _, mem => mem
  | n + 1, pdg, pdu, pdy, pg, pu, mem =>
    let dg := swigluDGateVec4 (loadVec4 src pdy) (loadVec4 src pu)
    let du := swigluDUpVec4 (loadVec4 src pdy) (loadVec4 src pg)
    let m1 := storeVec4 mem pdg dg
    let m2 := storeVec4 m1 pdu du
    swigluBwdMemNeon src n (pdg + 16) (pdu + 16) (pdy + 16) (pg + 16) (pu + 16) m2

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

private theorem swigluBwdMemNeon_outside (src : Memory) :
    ∀ n pdg pdu pdy pg pu m p,
      (p < pdg ∨ pdg + 16 * n ≤ p) →
      (p < pdu ∨ pdu + 16 * n ≤ p) →
      swigluBwdMemNeon src n pdg pdu pdy pg pu m p = m p
  | 0, _, _, _, _, _, _, _, _, _ => rfl
  | n + 1, pdg, pdu, pdy, pg, pu, m, p, hpg, hpu => by
    simp only [swigluBwdMemNeon]
    rw [swigluBwdMemNeon_outside src n (pdg + 16) (pdu + 16) (pdy + 16) (pg + 16) (pu + 16) _ p
      (by omega) (by omega)]
    rw [storeVec4_outside _ pdu p _ (by omega), storeVec4_outside _ pdg p _ (by omega)]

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

private theorem swigluBwdMemNeon_readDG (src : Memory) :
    ∀ n pdg pdu pdy pg pu m,
      (pdg + 16 * n ≤ pdu ∨ pdu + 16 * n ≤ pdg) →
      ∀ k < n, ∀ i : Fin 4,
        loadVec4 (swigluBwdMemNeon src n pdg pdu pdy pg pu m) (pdg + 16 * k) i =
          swigluDGateNeon (loadVec4 src (pdy + 16 * k) i) (loadVec4 src (pu + 16 * k) i)
  | 0, _, _, _, _, _, _, _, _, hk, _ => by omega
  | n + 1, pdg, pdu, pdy, pg, pu, m, hdgu, 0, _, i => by
    simp only [swigluBwdMemNeon, Nat.mul_zero, Nat.add_zero]
    have hreg : ∀ p, pdg ≤ p → p < pdg + 16 →
        swigluBwdMemNeon src n (pdg + 16) (pdu + 16) (pdy + 16) (pg + 16) (pu + 16)
          (storeVec4 (storeVec4 m pdg (swigluDGateVec4 (loadVec4 src pdy) (loadVec4 src pu)))
            pdu (swigluDUpVec4 (loadVec4 src pdy) (loadVec4 src pg))) p =
        storeVec4 (storeVec4 m pdg (swigluDGateVec4 (loadVec4 src pdy) (loadVec4 src pu)))
          pdu (swigluDUpVec4 (loadVec4 src pdy) (loadVec4 src pg)) p :=
      fun p h1 h2 => swigluBwdMemNeon_outside src n _ _ _ _ _ _ p (by omega) (by omega)
    rw [loadVec4_eq_of_region hreg, loadVec4_storeVec4_disjoint _ _ (by omega),
        loadVec4_storeVec4_same]; rfl
  | n + 1, pdg, pdu, pdy, pg, pu, m, hdgu, k + 1, hk, i => by
    simp only [swigluBwdMemNeon]
    have h0 : pdg + 16 * (k + 1) = (pdg + 16) + 16 * k := by omega
    have h1 : pdy + 16 * (k + 1) = (pdy + 16) + 16 * k := by omega
    have h2 : pu  + 16 * (k + 1) = (pu  + 16) + 16 * k := by omega
    rw [h0, h1, h2]
    exact swigluBwdMemNeon_readDG src n (pdg + 16) (pdu + 16) (pdy + 16) (pg + 16) (pu + 16) _
      (by omega) k (by omega) i

private theorem swigluBwdMemNeon_readDU (src : Memory) :
    ∀ n pdg pdu pdy pg pu m,
      (pdg + 16 * n ≤ pdu ∨ pdu + 16 * n ≤ pdg) →
      ∀ k < n, ∀ i : Fin 4,
        loadVec4 (swigluBwdMemNeon src n pdg pdu pdy pg pu m) (pdu + 16 * k) i =
          swigluDUpNeon (loadVec4 src (pdy + 16 * k) i) (loadVec4 src (pg + 16 * k) i)
  | 0, _, _, _, _, _, _, _, _, hk, _ => by omega
  | n + 1, pdg, pdu, pdy, pg, pu, m, hdgu, 0, _, i => by
    simp only [swigluBwdMemNeon, Nat.mul_zero, Nat.add_zero]
    have hreg : ∀ p, pdu ≤ p → p < pdu + 16 →
        swigluBwdMemNeon src n (pdg + 16) (pdu + 16) (pdy + 16) (pg + 16) (pu + 16)
          (storeVec4 (storeVec4 m pdg (swigluDGateVec4 (loadVec4 src pdy) (loadVec4 src pu)))
            pdu (swigluDUpVec4 (loadVec4 src pdy) (loadVec4 src pg))) p =
        storeVec4 (storeVec4 m pdg (swigluDGateVec4 (loadVec4 src pdy) (loadVec4 src pu)))
          pdu (swigluDUpVec4 (loadVec4 src pdy) (loadVec4 src pg)) p :=
      fun p h1 h2 => swigluBwdMemNeon_outside src n _ _ _ _ _ _ p (by omega) (by omega)
    rw [loadVec4_eq_of_region hreg, loadVec4_storeVec4_same]; rfl
  | n + 1, pdg, pdu, pdy, pg, pu, m, hdgu, k + 1, hk, i => by
    simp only [swigluBwdMemNeon]
    have h0 : pdu + 16 * (k + 1) = (pdu + 16) + 16 * k := by omega
    have h1 : pdy + 16 * (k + 1) = (pdy + 16) + 16 * k := by omega
    have h2 : pg  + 16 * (k + 1) = (pg  + 16) + 16 * k := by omega
    rw [h0, h1, h2]
    exact swigluBwdMemNeon_readDU src n (pdg + 16) (pdu + 16) (pdy + 16) (pg + 16) (pu + 16) _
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
    let dg := swigluDGateVec4 (loadVec4 s.mem (s.x x2).toNat) (loadVec4 s.mem (s.x x4).toNat)
    let du := swigluDUpVec4 (loadVec4 s.mem (s.x x2).toNat) (loadVec4 s.mem (s.x x3).toNat)
    e.x x0 = s.x x0 + BitVec.ofNat 64 16 ∧
    e.x x1 = s.x x1 + BitVec.ofNat 64 16 ∧
    e.x x2 = s.x x2 + BitVec.ofNat 64 16 ∧
    e.x x3 = s.x x3 + BitVec.ofNat 64 16 ∧
    e.x x4 = s.x x4 + BitVec.ofNat 64 16 ∧
    e.x x5 = s.x x5 - BitVec.ofNat 64 1 ∧
    (∀ r : XReg, r ≠ x0 → r ≠ x1 → r ≠ x2 → r ≠ x3 → r ≠ x4 → r ≠ x5 → e.x r = s.x r) ∧
    e.mem = storeVec4 (storeVec4 s.mem (s.x x0).toNat dg) (s.x x1).toNat du ∧
    e.zf = (s.x x5 - BitVec.ofNat 64 1 == 0#64) := by
  dsimp only
  simp only [opsLoop, eval, List.foldl_cons, List.foldl_nil, step, State.setV, State.setX]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [x0, x1, x2, x3, x4, x5]
  · simp [x0, x1, x2, x3, x4, x5]
  · simp [x0, x1, x2, x3, x4, x5]
  · simp [x0, x1, x2, x3, x4, x5]
  · simp [x0, x1, x2, x3, x4, x5]
  · simp [x0, x1, x2, x3, x4, x5]
  · intro r hr0 hr1 hr2 hr3 hr4 hr5
    have h0 : r ≠ 0 := hr0; have h1 : r ≠ 1 := hr1
    simp [h0, h1, hr2, hr3, hr4, hr5]
  · simp [x0, x1, x2, x3, x4, v0, v1, v2]; rfl
  · simp [x0, x1, x2, x3, x4, x5]

private theorem loop_run (src : Memory) :
    ∀ k (s : State),
      k > 0 → k < 2 ^ 64 →
      s.x x5 = BitVec.ofNat 64 k →
      (s.x x0).toNat + 16 * k < 2 ^ 64 →
      (s.x x1).toNat + 16 * k < 2 ^ 64 →
      (s.x x2).toNat + 16 * k < 2 ^ 64 →
      (s.x x3).toNat + 16 * k < 2 ^ 64 →
      (s.x x4).toNat + 16 * k < 2 ^ 64 →
      (∀ p, (s.x x2).toNat ≤ p → p < (s.x x2).toNat + 16 * k → s.mem p = src p) →
      (∀ p, (s.x x3).toNat ≤ p → p < (s.x x3).toNat + 16 * k → s.mem p = src p) →
      (∀ p, (s.x x4).toNat ≤ p → p < (s.x x4).toNat + 16 * k → s.mem p = src p) →
      ((s.x x0).toNat + 16 * k ≤ (s.x x2).toNat ∨ (s.x x2).toNat + 16 * k ≤ (s.x x0).toNat) →
      ((s.x x0).toNat + 16 * k ≤ (s.x x3).toNat ∨ (s.x x3).toNat + 16 * k ≤ (s.x x0).toNat) →
      ((s.x x0).toNat + 16 * k ≤ (s.x x4).toNat ∨ (s.x x4).toNat + 16 * k ≤ (s.x x0).toNat) →
      ((s.x x1).toNat + 16 * k ≤ (s.x x2).toNat ∨ (s.x x2).toNat + 16 * k ≤ (s.x x1).toNat) →
      ((s.x x1).toNat + 16 * k ≤ (s.x x3).toNat ∨ (s.x x3).toNat + 16 * k ≤ (s.x x1).toNat) →
      ((s.x x1).toNat + 16 * k ≤ (s.x x4).toNat ∨ (s.x x4).toNat + 16 * k ≤ (s.x x1).toNat) →
      ∃ sFinal,
        Run bytes 4 s sFinal ∧
        (∀ r : XReg, r ≠ x0 → r ≠ x1 → r ≠ x2 → r ≠ x3 → r ≠ x4 → r ≠ x5 → sFinal.x r = s.x r) ∧
        sFinal.mem = swigluBwdMemNeon src k
          (s.x x0).toNat (s.x x1).toNat (s.x x2).toNat (s.x x3).toNat (s.x x4).toNat s.mem
  | 0, _, hk, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by omega
  | 1, s, _, _, hx5, _, _, _, _, _, hm2, hm3, hm4, _, _, _, _, _, _ => by
    have hsum := loop_step_summary s
    generalize he : eval s opsLoop = e at hsum
    obtain ⟨_, _, _, _, _, _, hrx, hmem, hzf⟩ := hsum
    have hzfT : e.zf = true := by rw [hzf, hx5]; decide
    have h2 : loadVec4 s.mem (s.x x2).toNat = loadVec4 src (s.x x2).toNat :=
      loadVec4_eq_of_region (fun p a b => hm2 p a (by omega))
    have h3 : loadVec4 s.mem (s.x x3).toNat = loadVec4 src (s.x x3).toNat :=
      loadVec4_eq_of_region (fun p a b => hm3 p a (by omega))
    have h4 : loadVec4 s.mem (s.x x4).toNat = loadVec4 src (s.x x4).toNat :=
      loadVec4_eq_of_region (fun p a b => hm4 p a (by omega))
    refine ⟨e, ?_, hrx, ?_⟩
    · apply Run.bne decode_loop
      rw [he]; simp only [hzfT, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact Run.ret decode_done
    · rw [hmem, h2, h3, h4]; rfl
  | k + 2, s, _, hk, hx5, h0b, h1b, h2b, h3b, h4b, hm2, hm3, hm4,
      hd02, hd03, hd04, hd12, hd13, hd14 => by
    have hsum := loop_step_summary s
    generalize he : eval s opsLoop = e at hsum
    obtain ⟨he0, he1, he2, he3, he4, he5, hrx, hmem, hzf⟩ := hsum
    have hsub : s.x x5 - BitVec.ofNat 64 1 = BitVec.ofNat 64 (k + 1) := by
      rw [hx5]; exact sub1_toNat (k + 1) hk
    have hzfF : e.zf = false := by
      rw [hzf, hsub]; simp only [beq_eq_false_iff_ne, ne_eq]
      intro h0; have htn := congrArg BitVec.toNat h0; simp only [BitVec.toNat_ofNat] at htn; omega
    have hn0 : (e.x x0).toNat = (s.x x0).toNat + 16 := by rw [he0]; exact add16_toNat _ (by omega)
    have hn1 : (e.x x1).toNat = (s.x x1).toNat + 16 := by rw [he1]; exact add16_toNat _ (by omega)
    have hn2 : (e.x x2).toNat = (s.x x2).toNat + 16 := by rw [he2]; exact add16_toNat _ (by omega)
    have hn3 : (e.x x3).toNat = (s.x x3).toNat + 16 := by rw [he3]; exact add16_toNat _ (by omega)
    have hn4 : (e.x x4).toNat = (s.x x4).toNat + 16 := by rw [he4]; exact add16_toNat _ (by omega)
    have h2 : loadVec4 s.mem (s.x x2).toNat = loadVec4 src (s.x x2).toNat :=
      loadVec4_eq_of_region (fun p a b => hm2 p a (by omega))
    have h3 : loadVec4 s.mem (s.x x3).toNat = loadVec4 src (s.x x3).toNat :=
      loadVec4_eq_of_region (fun p a b => hm3 p a (by omega))
    have h4 : loadVec4 s.mem (s.x x4).toNat = loadVec4 src (s.x x4).toNat :=
      loadVec4_eq_of_region (fun p a b => hm4 p a (by omega))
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
    have hm4' : ∀ p, (e.x x4).toNat ≤ p → p < (e.x x4).toNat + 16 * (k + 1) → e.mem p = src p := by
      intro p a b
      rw [hmem, storeVec4_outside _ _ p _ (by rw [hn4] at a b; omega),
          storeVec4_outside _ _ p _ (by rw [hn4] at a b; omega)]
      exact hm4 p (by rw [hn4] at a; omega) (by rw [hn4] at b; omega)
    obtain ⟨sFinal, hrun, hrx', hmem'⟩ :=
      loop_run src (k + 1) e (by omega) (by omega) (by rw [he5, hsub])
        (by rw [hn0]; omega) (by rw [hn1]; omega) (by rw [hn2]; omega)
        (by rw [hn3]; omega) (by rw [hn4]; omega)
        hm2' hm3' hm4'
        (by rw [hn0, hn2]; omega) (by rw [hn0, hn3]; omega) (by rw [hn0, hn4]; omega)
        (by rw [hn1, hn2]; omega) (by rw [hn1, hn3]; omega) (by rw [hn1, hn4]; omega)
    refine ⟨sFinal, ?_, ?_, ?_⟩
    · apply Run.bne decode_loop
      rw [he]; simp only [hzfF, Bool.not_false, ↓reduceIte]
      exact hrun
    · intro r a0 a1 a2 a3 a4 a5; rw [hrx' r a0 a1 a2 a3 a4 a5, hrx r a0 a1 a2 a3 a4 a5]
    · rw [hmem', hn0, hn1, hn2, hn3, hn4, hmem, h2, h3, h4]; rfl

theorem neon_swiglu_bwd_correct (s : State) (n : Nat)
    (hn   : n < 2 ^ 64)
    (hx5  : s.x x5 = BitVec.ofNat 64 n)
    (h0b  : (s.x x0).toNat + 16 * n < 2 ^ 64)
    (h1b  : (s.x x1).toNat + 16 * n < 2 ^ 64)
    (h2b  : (s.x x2).toNat + 16 * n < 2 ^ 64)
    (h3b  : (s.x x3).toNat + 16 * n < 2 ^ 64)
    (h4b  : (s.x x4).toNat + 16 * n < 2 ^ 64)
    (hd01 : (s.x x0).toNat + 16 * n ≤ (s.x x1).toNat ∨ (s.x x1).toNat + 16 * n ≤ (s.x x0).toNat)
    (hd02 : (s.x x0).toNat + 16 * n ≤ (s.x x2).toNat ∨ (s.x x2).toNat + 16 * n ≤ (s.x x0).toNat)
    (hd03 : (s.x x0).toNat + 16 * n ≤ (s.x x3).toNat ∨ (s.x x3).toNat + 16 * n ≤ (s.x x0).toNat)
    (hd04 : (s.x x0).toNat + 16 * n ≤ (s.x x4).toNat ∨ (s.x x4).toNat + 16 * n ≤ (s.x x0).toNat)
    (hd12 : (s.x x1).toNat + 16 * n ≤ (s.x x2).toNat ∨ (s.x x2).toNat + 16 * n ≤ (s.x x1).toNat)
    (hd13 : (s.x x1).toNat + 16 * n ≤ (s.x x3).toNat ∨ (s.x x3).toNat + 16 * n ≤ (s.x x1).toNat)
    (hd14 : (s.x x1).toNat + 16 * n ≤ (s.x x4).toNat ∨ (s.x x4).toNat + 16 * n ≤ (s.x x1).toNat) :
    ∃ sFinal,
      Run bytes 0 s sFinal ∧
      (∀ r : XReg, r ≠ x0 → r ≠ x1 → r ≠ x2 → r ≠ x3 → r ≠ x4 → r ≠ x5 → sFinal.x r = s.x r) ∧
      (∀ k < n, ∀ i : Fin 4,
        loadVec4 sFinal.mem ((s.x x0).toNat + 16 * k) i =
          swigluDGateNeon
            (loadVec4 s.mem ((s.x x2).toNat + 16 * k) i)
            (loadVec4 s.mem ((s.x x4).toNat + 16 * k) i)) ∧
      (∀ k < n, ∀ i : Fin 4,
        loadVec4 sFinal.mem ((s.x x1).toNat + 16 * k) i =
          swigluDUpNeon
            (loadVec4 s.mem ((s.x x2).toNat + 16 * k) i)
            (loadVec4 s.mem ((s.x x3).toNat + 16 * k) i)) ∧
      (∀ p,
        (p < (s.x x0).toNat ∨ (s.x x0).toNat + 16 * n ≤ p) →
        (p < (s.x x1).toNat ∨ (s.x x1).toNat + 16 * n ≤ p) →
        sFinal.mem p = s.mem p) := by
  cases n with
  | zero =>
    refine ⟨s, ?_, fun _ _ _ _ _ _ _ => rfl, fun _ hk => by omega, fun _ hk => by omega,
      fun _ _ _ => rfl⟩
    apply Run.cbz decode_entry
    have hcbz : (s.x x5 == 0#64) = true := by rw [hx5]; decide
    simp only [eval, List.foldl_nil, hcbz, ↓reduceIte]
    exact Run.ret decode_done
  | succ m =>
    have hcbz : (s.x x5 == 0#64) = false := by
      rw [hx5]; simp only [beq_eq_false_iff_ne, ne_eq]
      intro h0; have htn := congrArg BitVec.toNat h0; simp only [BitVec.toNat_ofNat] at htn; omega
    obtain ⟨sFinal, hrun4, hrx, hmem⟩ :=
      loop_run s.mem (m + 1) s (by omega) hn hx5 h0b h1b h2b h3b h4b
        (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
        hd02 hd03 hd04 hd12 hd13 hd14
    refine ⟨sFinal, ?_, hrx, ?_, ?_, ?_⟩
    · apply Run.cbz decode_entry
      simp only [eval, List.foldl_nil, hcbz, Bool.false_eq_true, ↓reduceIte]
      exact hrun4
    · intro k hk i; rw [hmem]
      exact swigluBwdMemNeon_readDG s.mem (m + 1) _ _ _ _ _ s.mem hd01 k hk i
    · intro k hk i; rw [hmem]
      exact swigluBwdMemNeon_readDU s.mem (m + 1) _ _ _ _ _ s.mem hd01 k hk i
    · intro p hp0 hp1; rw [hmem]
      exact swigluBwdMemNeon_outside s.mem (m + 1) _ _ _ _ _ s.mem p hp0 hp1

theorem neon_swiglu_dgate_eq_avx512 (dy up : DWord)
    (hdy : EFTDot2NEON.isFinite32 dy) (hu : EFTDot2NEON.isFinite32 up) :
    swigluDGateNeon dy up = AsIf.X86.SwiGLUBwd.swigluDGateX86 dy up := by
  unfold swigluDGateNeon AsIf.X86.SwiGLUBwd.swigluDGateX86
  have m0 := EFTDot2NEON.fmul32_eq_x86 dy up hdy hu
  simp only [AsIf.X86.ISA.fpBin32] at m0
  exact m0

theorem neon_swiglu_dup_eq_avx512 (dy gate : DWord)
    (hdy : EFTDot2NEON.isFinite32 dy) (hg : EFTDot2NEON.isFinite32 gate) :
    swigluDUpNeon dy gate = AsIf.X86.SwiGLUBwd.swigluDUpX86 dy gate := by
  unfold swigluDUpNeon AsIf.X86.SwiGLUBwd.swigluDUpX86
  have m0 := EFTDot2NEON.fmul32_eq_x86 dy gate hdy hg
  simp only [AsIf.X86.ISA.fpBin32] at m0
  exact m0

end AsIf.AArch64.SwiGLUBwdNEON
