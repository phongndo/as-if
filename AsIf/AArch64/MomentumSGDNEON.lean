import AsIf.AArch64.EFTDot2NEON
import AsIf.X86.MomentumSGD

/-!
Heavy-ball momentum SGD step, a loop over four-lane vectors: the 60 bytes of
`as_if_momentum_sgd_neon_loop` (`kernels/aarch64/momentum_sgd_neon.S`).

`neon_momentum_sgd_correct` assumes nonwrapping buffers and the listed
aliasing conditions, and covers any vector count below 2^64: termination,
preserved registers, memory outside the outputs and every stored lane.

`neon_momentum_vel_eq_avx512` and `neon_momentum_weight_eq_avx512` equate the
lane arithmetic with the x86 model when the listed inputs and intermediate
results are finite.
-/

namespace AsIf.AArch64.MomentumSGDNEON

open AsIf AsIf.AArch64.ISA

/-- Exact 60-byte `.text` of `as_if_momentum_sgd_neon_loop`
(`kernels/aarch64/momentum_sgd_neon.S`,
SHA-256 `a41fdebdd41fc8b6895bc5ed0a6df4b28135d27372af9f501aec3c699aedb898`). -/
def bytes : List Byte :=
  [ 0xc5, 0x01, 0x00, 0xb4, 0x03, 0x04, 0x04, 0x4e, 0x24, 0x04, 0x04, 0x4e,
    0x40, 0x04, 0xc1, 0x3c, 0x61, 0x04, 0xc1, 0x3c, 0x82, 0x04, 0xc1, 0x3c,
    0x61, 0xdc, 0x21, 0x6e, 0x21, 0xd4, 0x22, 0x4e, 0x21, 0x04, 0x81, 0x3c,
    0x82, 0xdc, 0x21, 0x6e, 0x00, 0xd4, 0xa2, 0x4e, 0x00, 0x04, 0x81, 0x3c,
    0xa5, 0x04, 0x00, 0xf1, 0xc1, 0xfe, 0xff, 0x54, 0xc0, 0x03, 0x5f, 0xd6 ]

private abbrev x0 : XReg := ⟨0, by decide⟩
private abbrev x1 : XReg := ⟨1, by decide⟩
private abbrev x2 : XReg := ⟨2, by decide⟩
private abbrev x3 : XReg := ⟨3, by decide⟩
private abbrev x4 : XReg := ⟨4, by decide⟩
private abbrev x5 : XReg := ⟨5, by decide⟩
private abbrev v0 : VReg := ⟨0, by decide⟩
private abbrev v1 : VReg := ⟨1, by decide⟩
private abbrev v2 : VReg := ⟨2, by decide⟩
private abbrev v3 : VReg := ⟨3, by decide⟩
private abbrev v4 : VReg := ⟨4, by decide⟩

private def opsPre : List Instr :=
  [ .dup4s v3 v0,
    .dup4s v4 v1 ]

private def opsLoop : List Instr :=
  [ .ldrQPost16 v0 x2,
    .ldrQPost16 v1 x3,
    .ldrQPost16 v2 x4,
    .fmul4s v1 v3 v1,
    .fadd4s v1 v1 v2,
    .strQPost16 v1 x1,
    .fmul4s v2 v4 v1,
    .fsub4s v0 v0 v2,
    .strQPost16 v0 x0,
    .subsX1 x5 x5 ]

theorem decode_entry : decodeAt bytes 0  = some ([],                .cbz x5 56 4) := by decide +kernel
theorem decode_pre   : decodeAt bytes 4  = some (opsPre ++ opsLoop, .bne 12 56)   := by decide +kernel
theorem decode_loop  : decodeAt bytes 12 = some (opsLoop,           .bne 12 56)   := by decide +kernel
theorem decode_done  : decodeAt bytes 56 = some ([],                .ret)         := by decide +kernel

def momentumVelNeon (mu v g : DWord) : DWord :=
  fadd32 (fmul32 mu v) g

def momentumWeightNeon (mu lr w v g : DWord) : DWord :=
  fsub32 w (fmul32 lr (momentumVelNeon mu v g))

def momentumVelVec4 (mu : DWord) (vv vg : Vec4) : Vec4 :=
  fun i => momentumVelNeon mu (vv i) (vg i)

def momentumWeightVec4 (mu lr : DWord) (vw vv vg : Vec4) : Vec4 :=
  fun i => momentumWeightNeon mu lr (vw i) (vv i) (vg i)

def momentumMemNeon (src : Memory) (mu lr : DWord) :
    Nat → Nat → Nat → Nat → Nat → Nat → Memory → Memory
  | 0, _, _, _, _, _, mem => mem
  | n + 1, pwo, pvo, pwi, pvi, pg, mem =>
    let vo := momentumVelVec4 mu (loadVec4 src pvi) (loadVec4 src pg)
    let wo := momentumWeightVec4 mu lr (loadVec4 src pwi) (loadVec4 src pvi) (loadVec4 src pg)
    let m1 := storeVec4 mem pvo vo
    let m2 := storeVec4 m1 pwo wo
    momentumMemNeon src mu lr n (pwo + 16) (pvo + 16) (pwi + 16) (pvi + 16) (pg + 16) m2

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

private theorem momentumMemNeon_outside (src : Memory) (mu lr : DWord) :
    ∀ n pwo pvo pwi pvi pg m p,
      (p < pwo ∨ pwo + 16 * n ≤ p) →
      (p < pvo ∨ pvo + 16 * n ≤ p) →
      momentumMemNeon src mu lr n pwo pvo pwi pvi pg m p = m p
  | 0, _, _, _, _, _, _, _, _, _ => rfl
  | n + 1, pwo, pvo, pwi, pvi, pg, m, p, hpw, hpv => by
    simp only [momentumMemNeon]
    rw [momentumMemNeon_outside src mu lr n (pwo + 16) (pvo + 16) (pwi + 16) (pvi + 16) (pg + 16) _ p
      (by omega) (by omega)]
    rw [storeVec4_outside _ pwo p _ (by omega), storeVec4_outside _ pvo p _ (by omega)]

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

private theorem momentumMemNeon_readW (src : Memory) (mu lr : DWord) :
    ∀ n pwo pvo pwi pvi pg m,
      (pwo + 16 * n ≤ pvo ∨ pvo + 16 * n ≤ pwo) →
      ∀ k < n, ∀ i : Fin 4,
        loadVec4 (momentumMemNeon src mu lr n pwo pvo pwi pvi pg m) (pwo + 16 * k) i =
          momentumWeightNeon mu lr
            (loadVec4 src (pwi + 16 * k) i)
            (loadVec4 src (pvi + 16 * k) i)
            (loadVec4 src (pg  + 16 * k) i)
  | 0, _, _, _, _, _, _, _, _, hk, _ => by omega
  | n + 1, pwo, pvo, pwi, pvi, pg, m, hdwv, 0, _, i => by
    simp only [momentumMemNeon, Nat.mul_zero, Nat.add_zero]
    have hreg : ∀ p, pwo ≤ p → p < pwo + 16 →
        momentumMemNeon src mu lr n (pwo + 16) (pvo + 16) (pwi + 16) (pvi + 16) (pg + 16)
          (storeVec4 (storeVec4 m pvo (momentumVelVec4 mu (loadVec4 src pvi) (loadVec4 src pg)))
            pwo (momentumWeightVec4 mu lr (loadVec4 src pwi) (loadVec4 src pvi) (loadVec4 src pg))) p =
        storeVec4 (storeVec4 m pvo (momentumVelVec4 mu (loadVec4 src pvi) (loadVec4 src pg)))
          pwo (momentumWeightVec4 mu lr (loadVec4 src pwi) (loadVec4 src pvi) (loadVec4 src pg)) p :=
      fun p h1 h2 => momentumMemNeon_outside src mu lr n _ _ _ _ _ _ p (by omega) (by omega)
    rw [loadVec4_eq_of_region hreg, loadVec4_storeVec4_same]; rfl
  | n + 1, pwo, pvo, pwi, pvi, pg, m, hdwv, k + 1, hk, i => by
    simp only [momentumMemNeon]
    have h0 : pwo + 16 * (k + 1) = (pwo + 16) + 16 * k := by omega
    have h1 : pwi + 16 * (k + 1) = (pwi + 16) + 16 * k := by omega
    have h2 : pvi + 16 * (k + 1) = (pvi + 16) + 16 * k := by omega
    have h3 : pg  + 16 * (k + 1) = (pg  + 16) + 16 * k := by omega
    rw [h0, h1, h2, h3]
    exact momentumMemNeon_readW src mu lr n (pwo + 16) (pvo + 16) (pwi + 16) (pvi + 16) (pg + 16) _
      (by omega) k (by omega) i

private theorem momentumMemNeon_readV (src : Memory) (mu lr : DWord) :
    ∀ n pwo pvo pwi pvi pg m,
      (pwo + 16 * n ≤ pvo ∨ pvo + 16 * n ≤ pwo) →
      ∀ k < n, ∀ i : Fin 4,
        loadVec4 (momentumMemNeon src mu lr n pwo pvo pwi pvi pg m) (pvo + 16 * k) i =
          momentumVelNeon mu
            (loadVec4 src (pvi + 16 * k) i)
            (loadVec4 src (pg  + 16 * k) i)
  | 0, _, _, _, _, _, _, _, _, hk, _ => by omega
  | n + 1, pwo, pvo, pwi, pvi, pg, m, hdwv, 0, _, i => by
    simp only [momentumMemNeon, Nat.mul_zero, Nat.add_zero]
    have hreg : ∀ p, pvo ≤ p → p < pvo + 16 →
        momentumMemNeon src mu lr n (pwo + 16) (pvo + 16) (pwi + 16) (pvi + 16) (pg + 16)
          (storeVec4 (storeVec4 m pvo (momentumVelVec4 mu (loadVec4 src pvi) (loadVec4 src pg)))
            pwo (momentumWeightVec4 mu lr (loadVec4 src pwi) (loadVec4 src pvi) (loadVec4 src pg))) p =
        storeVec4 (storeVec4 m pvo (momentumVelVec4 mu (loadVec4 src pvi) (loadVec4 src pg)))
          pwo (momentumWeightVec4 mu lr (loadVec4 src pwi) (loadVec4 src pvi) (loadVec4 src pg)) p :=
      fun p h1 h2 => momentumMemNeon_outside src mu lr n _ _ _ _ _ _ p (by omega) (by omega)
    rw [loadVec4_eq_of_region hreg, loadVec4_storeVec4_disjoint _ _ (by omega),
        loadVec4_storeVec4_same]; rfl
  | n + 1, pwo, pvo, pwi, pvi, pg, m, hdwv, k + 1, hk, i => by
    simp only [momentumMemNeon]
    have h0 : pvo + 16 * (k + 1) = (pvo + 16) + 16 * k := by omega
    have h1 : pvi + 16 * (k + 1) = (pvi + 16) + 16 * k := by omega
    have h2 : pg  + 16 * (k + 1) = (pg  + 16) + 16 * k := by omega
    rw [h0, h1, h2]
    exact momentumMemNeon_readV src mu lr n (pwo + 16) (pvo + 16) (pwi + 16) (pvi + 16) (pg + 16) _
      (by omega) k (by omega) i

private theorem add16_toNat (a : QWord) (h : a.toNat + 16 < 2 ^ 64) :
    (a + BitVec.ofNat 64 16).toNat = a.toNat + 16 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem sub1_toNat (k : Nat) (_hk : k + 1 < 2 ^ 64) :
    BitVec.ofNat 64 (k + 1) - BitVec.ofNat 64 1 = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem loop_step_summary (s : State) (mu lr : DWord)
    (hv3 : s.v v3 = fun _ => mu)
    (hv4 : s.v v4 = fun _ => lr) :
    let e := eval s opsLoop
    let vo := momentumVelVec4 mu (loadVec4 s.mem (s.x x3).toNat) (loadVec4 s.mem (s.x x4).toNat)
    let wo := momentumWeightVec4 mu lr (loadVec4 s.mem (s.x x2).toNat)
                (loadVec4 s.mem (s.x x3).toNat) (loadVec4 s.mem (s.x x4).toNat)
    e.x x0 = s.x x0 + BitVec.ofNat 64 16 ∧
    e.x x1 = s.x x1 + BitVec.ofNat 64 16 ∧
    e.x x2 = s.x x2 + BitVec.ofNat 64 16 ∧
    e.x x3 = s.x x3 + BitVec.ofNat 64 16 ∧
    e.x x4 = s.x x4 + BitVec.ofNat 64 16 ∧
    e.x x5 = s.x x5 - BitVec.ofNat 64 1 ∧
    (∀ r : XReg, r ≠ x0 → r ≠ x1 → r ≠ x2 → r ≠ x3 → r ≠ x4 → r ≠ x5 → e.x r = s.x r) ∧
    e.v v3 = (fun _ => mu) ∧
    e.v v4 = (fun _ => lr) ∧
    e.mem = storeVec4 (storeVec4 s.mem (s.x x1).toNat vo) (s.x x0).toNat wo ∧
    e.zf = (s.x x5 - BitVec.ofNat 64 1 == 0#64) := by
  dsimp only
  simp only [opsLoop, eval, List.foldl_cons, List.foldl_nil, step, State.setV, State.setX]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [x0, x1, x2, x3, x4, x5]
  · simp [x0, x1, x2, x3, x4, x5]
  · simp [x0, x1, x2, x3, x4, x5]
  · simp [x0, x1, x2, x3, x4, x5]
  · simp [x0, x1, x2, x3, x4, x5]
  · simp [x0, x1, x2, x3, x4, x5]
  · intro r hr0 hr1 hr2 hr3 hr4 hr5
    have h0 : r ≠ 0 := hr0; have h1 : r ≠ 1 := hr1
    simp [h0, h1, hr2, hr3, hr4, hr5]
  · have h3 : s.v 3 = fun _ => mu := hv3
    simp [v0, v1, v2, v3, h3]
  · have h4 : s.v 4 = fun _ => lr := hv4
    simp [v0, v1, v2, v4, h4]
  · have h3 : s.v 3 = fun _ => mu := hv3
    have h4 : s.v 4 = fun _ => lr := hv4
    simp [x0, x1, x2, x3, x4, v0, v1, v2, v3, v4, h3, h4]; rfl
  · simp [x0, x1, x2, x3, x4, x5]

private theorem loop_run (src : Memory) (mu lr : DWord) :
    ∀ k (s : State),
      k > 0 → k < 2 ^ 64 →
      s.x x5 = BitVec.ofNat 64 k →
      s.v v3 = (fun _ => mu) →
      s.v v4 = (fun _ => lr) →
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
        Run bytes 12 s sFinal ∧
        (∀ r : XReg, r ≠ x0 → r ≠ x1 → r ≠ x2 → r ≠ x3 → r ≠ x4 → r ≠ x5 → sFinal.x r = s.x r) ∧
        sFinal.mem = momentumMemNeon src mu lr k
          (s.x x0).toNat (s.x x1).toNat (s.x x2).toNat (s.x x3).toNat (s.x x4).toNat s.mem
  | 0, _, hk, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by omega
  | 1, s, _, _, hx5, hv3, hv4, _, _, _, _, _, hm2, hm3, hm4, _, _, _, _, _, _ => by
    have hsum := loop_step_summary s mu lr hv3 hv4
    generalize he : eval s opsLoop = e at hsum
    obtain ⟨_, _, _, _, _, _, hrx, _, _, hmem, hzf⟩ := hsum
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
  | k + 2, s, _, hk, hx5, hv3, hv4, h0b, h1b, h2b, h3b, h4b, hm2, hm3, hm4,
      hd02, hd03, hd04, hd12, hd13, hd14 => by
    have hsum := loop_step_summary s mu lr hv3 hv4
    generalize he : eval s opsLoop = e at hsum
    obtain ⟨he0, he1, he2, he3, he4, he5, hrx, hev3, hev4, hmem, hzf⟩ := hsum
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
      loop_run src mu lr (k + 1) e (by omega) (by omega) (by rw [he5, hsub]) hev3 hev4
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

theorem neon_momentum_sgd_correct (s : State) (n : Nat)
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
    let mu := s.v v0 ⟨0, by decide⟩
    let lr := s.v v1 ⟨0, by decide⟩
    ∃ sFinal,
      Run bytes 0 s sFinal ∧
      (∀ r : XReg, r ≠ x0 → r ≠ x1 → r ≠ x2 → r ≠ x3 → r ≠ x4 → r ≠ x5 → sFinal.x r = s.x r) ∧
      (∀ k < n, ∀ i : Fin 4,
        loadVec4 sFinal.mem ((s.x x1).toNat + 16 * k) i =
          momentumVelNeon mu
            (loadVec4 s.mem ((s.x x3).toNat + 16 * k) i)
            (loadVec4 s.mem ((s.x x4).toNat + 16 * k) i)) ∧
      (∀ k < n, ∀ i : Fin 4,
        loadVec4 sFinal.mem ((s.x x0).toNat + 16 * k) i =
          momentumWeightNeon mu lr
            (loadVec4 s.mem ((s.x x2).toNat + 16 * k) i)
            (loadVec4 s.mem ((s.x x3).toNat + 16 * k) i)
            (loadVec4 s.mem ((s.x x4).toNat + 16 * k) i)) ∧
      (∀ p,
        (p < (s.x x0).toNat ∨ (s.x x0).toNat + 16 * n ≤ p) →
        (p < (s.x x1).toNat ∨ (s.x x1).toNat + 16 * n ≤ p) →
        sFinal.mem p = s.mem p) := by
  dsimp only
  let mu := s.v v0 ⟨0, by decide⟩
  let lr := s.v v1 ⟨0, by decide⟩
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
    let sPre := eval s opsPre
    have hpre_x : ∀ r, sPre.x r = s.x r := fun r => by
      simp [sPre, opsPre, eval, step, State.setV]
    have hpre_mem : sPre.mem = s.mem := by
      simp [sPre, opsPre, eval, step, State.setV]
    have hpre_v3 : sPre.v v3 = (fun _ => mu) := by
      funext i; simp [sPre, opsPre, eval, step, State.setV, v0, v1, v3, v4, mu]
    have hpre_v4 : sPre.v v4 = (fun _ => lr) := by
      funext i; simp [sPre, opsPre, eval, step, State.setV, v0, v1, v3, v4, lr]
    have hsum := loop_step_summary sPre mu lr hpre_v3 hpre_v4
    have heval_app : eval s (opsPre ++ opsLoop) = eval sPre opsLoop := by
      simp only [eval, List.foldl_append, sPre]
    cases m with
    | zero =>
      generalize he : eval sPre opsLoop = e at hsum
      obtain ⟨_, _, _, _, _, _, hrx, _, _, hmem, hzf⟩ := hsum
      have hzfT : e.zf = true := by rw [hzf, hpre_x x5, hx5]; decide
      refine ⟨e, ?_, ?_, ?_, ?_, ?_⟩
      · apply Run.cbz decode_entry
        simp only [eval, List.foldl_nil, hcbz, Bool.false_eq_true, ↓reduceIte]
        apply Run.bne decode_pre
        rw [heval_app, he]; simp only [hzfT, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact Run.ret decode_done
      · intro r a0 a1 a2 a3 a4 a5; rw [hrx r a0 a1 a2 a3 a4 a5, hpre_x]
      · intro k hk i
        have hk0 : k = 0 := by omega
        subst hk0
        simp only [Nat.mul_zero, Nat.add_zero]
        rw [hmem, hpre_mem, hpre_x x0, hpre_x x1, hpre_x x2, hpre_x x3, hpre_x x4,
            loadVec4_storeVec4_disjoint _ _ (by omega), loadVec4_storeVec4_same]; rfl
      · intro k hk i
        have hk0 : k = 0 := by omega
        subst hk0
        simp only [Nat.mul_zero, Nat.add_zero]
        rw [hmem, hpre_mem, hpre_x x0, hpre_x x1, hpre_x x2, hpre_x x3, hpre_x x4,
            loadVec4_storeVec4_same]; rfl
      · intro p hp0 hp1
        rw [hmem, hpre_mem, hpre_x x0, hpre_x x1,
            storeVec4_outside _ _ p _ (by omega), storeVec4_outside _ _ p _ (by omega)]
    | succ m' =>
      generalize he : eval sPre opsLoop = e at hsum
      obtain ⟨he0, he1, he2, he3, he4, he5, hrx, hev3, hev4, hmem, hzf⟩ := hsum
      have hsub : sPre.x x5 - BitVec.ofNat 64 1 = BitVec.ofNat 64 (m' + 1) := by
        rw [hpre_x x5, hx5]; exact sub1_toNat (m' + 1) hn
      have hzfF : e.zf = false := by
        rw [hzf, hsub]; simp only [beq_eq_false_iff_ne, ne_eq]
        intro h0; have htn := congrArg BitVec.toNat h0; simp only [BitVec.toNat_ofNat] at htn; omega
      have hn0 : (e.x x0).toNat = (s.x x0).toNat + 16 := by
        rw [he0, hpre_x x0]; exact add16_toNat _ (by omega)
      have hn1 : (e.x x1).toNat = (s.x x1).toNat + 16 := by
        rw [he1, hpre_x x1]; exact add16_toNat _ (by omega)
      have hn2 : (e.x x2).toNat = (s.x x2).toNat + 16 := by
        rw [he2, hpre_x x2]; exact add16_toNat _ (by omega)
      have hn3 : (e.x x3).toNat = (s.x x3).toNat + 16 := by
        rw [he3, hpre_x x3]; exact add16_toNat _ (by omega)
      have hn4 : (e.x x4).toNat = (s.x x4).toNat + 16 := by
        rw [he4, hpre_x x4]; exact add16_toNat _ (by omega)
      have hm2' : ∀ p, (e.x x2).toNat ≤ p → p < (e.x x2).toNat + 16 * (m' + 1) → e.mem p = s.mem p := by
        intro p a b
        rw [hmem, hpre_mem, hpre_x x0, hpre_x x1,
            storeVec4_outside _ _ p _ (by rw [hn2] at a b; omega),
            storeVec4_outside _ _ p _ (by rw [hn2] at a b; omega)]
      have hm3' : ∀ p, (e.x x3).toNat ≤ p → p < (e.x x3).toNat + 16 * (m' + 1) → e.mem p = s.mem p := by
        intro p a b
        rw [hmem, hpre_mem, hpre_x x0, hpre_x x1,
            storeVec4_outside _ _ p _ (by rw [hn3] at a b; omega),
            storeVec4_outside _ _ p _ (by rw [hn3] at a b; omega)]
      have hm4' : ∀ p, (e.x x4).toNat ≤ p → p < (e.x x4).toNat + 16 * (m' + 1) → e.mem p = s.mem p := by
        intro p a b
        rw [hmem, hpre_mem, hpre_x x0, hpre_x x1,
            storeVec4_outside _ _ p _ (by rw [hn4] at a b; omega),
            storeVec4_outside _ _ p _ (by rw [hn4] at a b; omega)]
      obtain ⟨sFinal, hrun12, hrx', hmem'⟩ :=
        loop_run s.mem mu lr (m' + 1) e (by omega) (by omega) (by rw [he5, hsub]) hev3 hev4
          (by rw [hn0]; omega) (by rw [hn1]; omega) (by rw [hn2]; omega)
          (by rw [hn3]; omega) (by rw [hn4]; omega)
          hm2' hm3' hm4'
          (by rw [hn0, hn2]; omega) (by rw [hn0, hn3]; omega) (by rw [hn0, hn4]; omega)
          (by rw [hn1, hn2]; omega) (by rw [hn1, hn3]; omega) (by rw [hn1, hn4]; omega)
      have hmem_full : sFinal.mem = momentumMemNeon s.mem mu lr (m' + 2)
          (s.x x0).toNat (s.x x1).toNat (s.x x2).toNat (s.x x3).toNat (s.x x4).toNat s.mem := by
        rw [hmem', hn0, hn1, hn2, hn3, hn4, hmem, hpre_mem,
            hpre_x x0, hpre_x x1, hpre_x x2, hpre_x x3, hpre_x x4]; rfl
      refine ⟨sFinal, ?_, ?_, ?_, ?_, ?_⟩
      · apply Run.cbz decode_entry
        simp only [eval, List.foldl_nil, hcbz, Bool.false_eq_true, ↓reduceIte]
        apply Run.bne decode_pre
        rw [heval_app, he]; simp only [hzfF, Bool.not_false, ↓reduceIte]
        exact hrun12
      · intro r a0 a1 a2 a3 a4 a5
        rw [hrx' r a0 a1 a2 a3 a4 a5, hrx r a0 a1 a2 a3 a4 a5, hpre_x]
      · intro k hk i
        rw [hmem_full]
        exact momentumMemNeon_readV s.mem mu lr (m' + 2) _ _ _ _ _ s.mem hd01 k hk i
      · intro k hk i
        rw [hmem_full]
        exact momentumMemNeon_readW s.mem mu lr (m' + 2) _ _ _ _ _ s.mem hd01 k hk i
      · intro p hp0 hp1
        rw [hmem_full]
        exact momentumMemNeon_outside s.mem mu lr (m' + 2) _ _ _ _ _ s.mem p hp0 hp1

theorem neon_momentum_vel_eq_avx512 (mu v g : DWord)
    (hmu : EFTDot2NEON.isFinite32 mu)
    (hv  : EFTDot2NEON.isFinite32 v)
    (hg  : EFTDot2NEON.isFinite32 g)
    (hm  : EFTDot2NEON.isFinite32 (fmul32 mu v)) :
    momentumVelNeon mu v g = AsIf.X86.MomentumSGD.momentumVelX86 mu v g := by
  unfold momentumVelNeon AsIf.X86.MomentumSGD.momentumVelX86
  have m0 := EFTDot2NEON.fmul32_eq_x86 mu v hmu hv
  have a0 := EFTDot2NEON.fadd32_eq_x86 (fmul32 mu v) g hm hg
  simp only [AsIf.X86.ISA.fpBin32] at m0 a0
  rw [← m0, ← a0]

theorem neon_momentum_weight_eq_avx512 (mu lr w v g : DWord)
    (hmu : EFTDot2NEON.isFinite32 mu)
    (hlr : EFTDot2NEON.isFinite32 lr)
    (hw  : EFTDot2NEON.isFinite32 w)
    (hv  : EFTDot2NEON.isFinite32 v)
    (hg  : EFTDot2NEON.isFinite32 g)
    (hm1 : EFTDot2NEON.isFinite32 (fmul32 mu v))
    (hvo : EFTDot2NEON.isFinite32 (momentumVelNeon mu v g))
    (hm2 : EFTDot2NEON.isFinite32 (fmul32 lr (momentumVelNeon mu v g))) :
    momentumWeightNeon mu lr w v g = AsIf.X86.MomentumSGD.momentumWeightX86 mu lr w v g := by
  unfold momentumWeightNeon AsIf.X86.MomentumSGD.momentumWeightX86
  have hv_eq := neon_momentum_vel_eq_avx512 mu v g hmu hv hg hm1
  have m1 := EFTDot2NEON.fmul32_eq_x86 lr (momentumVelNeon mu v g) hlr hvo
  have s0 := EFTDot2NEON.fsub32_eq_x86 w (fmul32 lr (momentumVelNeon mu v g)) hw hm2
  simp only [AsIf.X86.ISA.fpBin32] at m1 s0
  rw [← hv_eq, ← m1, ← s0]

end AsIf.AArch64.MomentumSGDNEON
