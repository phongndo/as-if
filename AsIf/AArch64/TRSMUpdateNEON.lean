import AsIf.AArch64.EFTDot2NEON
import AsIf.X86.TRSMUpdate

/-!
Triangular-solve row update `y - l * x`, a loop over four-lane vectors: the 40
bytes of `as_if_trsm_update_neon_loop` (`kernels/aarch64/trsm_update_neon.S`).

`trsm_update_neon_loop_correct` assumes nonwrapping buffers and the listed
aliasing conditions, and covers any vector count below 2^64: termination,
preserved registers, memory outside the outputs and every stored lane.

`neon_trsm_update_eq_avx512` equates the lane arithmetic with the x86 model
when the listed inputs and intermediate results are finite.
-/

namespace AsIf.AArch64.TRSMUpdateNEON

open AsIf AsIf.AArch64.ISA

/-- Exact 40-byte `.text` of `as_if_trsm_update_neon_loop`
(`kernels/aarch64/trsm_update_neon.S`,
SHA-256 `61cc4c000365a75245c23b86a0876298ff24e79f5a126fb41defc8fdf6e76709`). -/
def bytes : List Byte :=
  [ 0x22, 0x01, 0x00, 0xb4, 0x02, 0x04, 0x04, 0x4e, 0x00, 0x00, 0xc0, 0x3d,
    0x21, 0x04, 0xc1, 0x3c, 0x41, 0xdc, 0x21, 0x6e, 0x00, 0xd4, 0xa1, 0x4e,
    0x00, 0x04, 0x81, 0x3c, 0x42, 0x04, 0x00, 0xf1, 0x41, 0xff, 0xff, 0x54,
    0xc0, 0x03, 0x5f, 0xd6 ]

private abbrev x0 : XReg := ⟨0, by decide⟩
private abbrev x1 : XReg := ⟨1, by decide⟩
private abbrev x2 : XReg := ⟨2, by decide⟩
private abbrev v0 : VReg := ⟨0, by decide⟩
private abbrev v1 : VReg := ⟨1, by decide⟩
private abbrev v2 : VReg := ⟨2, by decide⟩

private def opsLoop : List Instr :=
  [ .ldrQ v0 x0,
    .ldrQPost16 v1 x1,
    .fmul4s v1 v2 v1,
    .fsub4s v0 v0 v1,
    .strQPost16 v0 x0,
    .subsX1 x2 x2 ]

private def opsEntry : List Instr :=
  .dup4s v2 v0 :: opsLoop

theorem decode_entry : decodeAt bytes 0  = some ([],       .cbz x2 36 4) := by decide +kernel
theorem decode_prol  : decodeAt bytes 4  = some (opsEntry, .bne 8 36)    := by decide +kernel
theorem decode_loop  : decodeAt bytes 8  = some (opsLoop,  .bne 8 36)    := by decide +kernel
theorem decode_done  : decodeAt bytes 36 = some ([],       .ret)         := by decide +kernel

/-- Lane function of the NEON leaf. Every operation is rounded separately. -/
def trsmLaneNeon (scale a b : DWord) : DWord :=
  fsub32 a (fmul32 scale b)

def trsmVec4Neon (scale : DWord) (va vb : Vec4) : Vec4 :=
  fun i => trsmLaneNeon scale (va i) (vb i)

def trsmMemNeon (scale : DWord) (src : Memory) : Nat → Nat → Nat → Memory → Memory
  | 0, _, _, m => m
  | n + 1, pa, pb, m =>
    let res := trsmVec4Neon scale (loadVec4 src pa) (loadVec4 src pb)
    trsmMemNeon scale src n (pa + 16) (pb + 16) (storeVec4 m pa res)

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

private theorem trsmMemNeon_outside (scale : DWord) (src : Memory) :
    ∀ n pa pb m p, (p < pa ∨ pa + 16 * n ≤ p) → trsmMemNeon scale src n pa pb m p = m p
  | 0, _, _, _, _, _ => rfl
  | n + 1, pa, pb, m, p, hpa => by
    simp only [trsmMemNeon]
    rw [trsmMemNeon_outside scale src n (pa + 16) (pb + 16) _ p (by omega)]
    rw [storeVec4_outside _ pa p _ (by omega)]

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

private theorem trsmMemNeon_read (scale : DWord) (src : Memory) :
    ∀ n pa pb m, ∀ k < n, ∀ i : Fin 4,
      loadVec4 (trsmMemNeon scale src n pa pb m) (pa + 16 * k) i =
        trsmLaneNeon scale (loadVec4 src (pa + 16 * k) i) (loadVec4 src (pb + 16 * k) i)
  | 0, _, _, _, _, hk, _ => by omega
  | n + 1, pa, pb, m, 0, _, i => by
    simp only [trsmMemNeon, Nat.mul_zero, Nat.add_zero]
    have hreg : ∀ p, pa ≤ p → p < pa + 16 →
        trsmMemNeon scale src n (pa + 16) (pb + 16)
          (storeVec4 m pa (trsmVec4Neon scale (loadVec4 src pa) (loadVec4 src pb))) p =
        storeVec4 m pa (trsmVec4Neon scale (loadVec4 src pa) (loadVec4 src pb)) p :=
      fun p h1 h2 => trsmMemNeon_outside scale src n _ _ _ p (by omega)
    rw [loadVec4_eq_of_region hreg, loadVec4_storeVec4_same]
    rfl
  | n + 1, pa, pb, m, k + 1, hk, i => by
    simp only [trsmMemNeon]
    have h1 : pa + 16 * (k + 1) = (pa + 16) + 16 * k := by omega
    have h2 : pb + 16 * (k + 1) = (pb + 16) + 16 * k := by omega
    rw [h1, h2]
    exact trsmMemNeon_read scale src n (pa + 16) (pb + 16) _ k (by omega) i

private theorem add16_toNat (a : QWord) (h : a.toNat + 16 < 2 ^ 64) :
    (a + BitVec.ofNat 64 16).toNat = a.toNat + 16 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem sub1_toNat (k : Nat) (_hk : k + 1 < 2 ^ 64) :
    BitVec.ofNat 64 (k + 1) - BitVec.ofNat 64 1 = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem loop_step_summary (s : State) (scale : DWord)
    (hv2 : s.v v2 = fun _ => scale) :
    let e := eval s opsLoop
    let res := trsmVec4Neon scale (loadVec4 s.mem (s.x x0).toNat) (loadVec4 s.mem (s.x x1).toNat)
    e.x x0 = s.x x0 + BitVec.ofNat 64 16 ∧
    e.x x1 = s.x x1 + BitVec.ofNat 64 16 ∧
    e.x x2 = s.x x2 - BitVec.ofNat 64 1 ∧
    (∀ r : XReg, r ≠ x0 → r ≠ x1 → r ≠ x2 → e.x r = s.x r) ∧
    e.v v2 = (fun _ => scale) ∧
    e.mem = storeVec4 s.mem (s.x x0).toNat res ∧
    e.zf = (s.x x2 - BitVec.ofNat 64 1 == 0#64) := by
  dsimp only
  simp only [opsLoop, eval, List.foldl_cons, List.foldl_nil, step, State.setV, State.setX]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [x0, x1, x2]
  · simp [x0, x1, x2]
  · simp [x0, x1, x2]
  · intro r hr0 hr1 hr2
    have h0 : r ≠ 0 := hr0; have h1 : r ≠ 1 := hr1
    simp [h0, h1, hr2]
  · simp [v0, v1, v2]; exact hv2
  · simp [x0, x1, v0, v1, v2]
    congr 1; funext i
    change fsub32 _ (fmul32 (s.v v2 i) _) = _
    rw [hv2]; rfl
  · simp [x0, x1, x2]

private theorem loop_run (scale : DWord) (src : Memory) :
    ∀ k (s : State),
      k > 0 → k < 2 ^ 64 →
      s.x x2 = BitVec.ofNat 64 k →
      s.v v2 = (fun _ => scale) →
      (s.x x0).toNat + 16 * k < 2 ^ 64 →
      (s.x x1).toNat + 16 * k < 2 ^ 64 →
      (∀ p, (s.x x0).toNat ≤ p → p < (s.x x0).toNat + 16 * k → s.mem p = src p) →
      (∀ p, (s.x x1).toNat ≤ p → p < (s.x x1).toNat + 16 * k → s.mem p = src p) →
      ((s.x x0).toNat + 16 * k ≤ (s.x x1).toNat ∨ (s.x x1).toNat + 16 * k ≤ (s.x x0).toNat) →
      ∃ sFinal, Run bytes 8 s sFinal ∧
        (∀ r : XReg, r ≠ x0 → r ≠ x1 → r ≠ x2 → sFinal.x r = s.x r) ∧
        sFinal.mem = trsmMemNeon scale src k (s.x x0).toNat (s.x x1).toNat s.mem
  | 0, _, hk, _, _, _, _, _, _, _, _ => by omega
  | 1, s, _, _, hx2, hv2, _, _, hma, hmb, _ => by
    have hsum := loop_step_summary s scale hv2
    generalize he : eval s opsLoop = e at hsum
    obtain ⟨_, _, _, hrx, _, hmem, hzf⟩ := hsum
    have hzfT : e.zf = true := by rw [hzf, hx2]; decide
    have hlda : loadVec4 s.mem (s.x x0).toNat = loadVec4 src (s.x x0).toNat :=
      loadVec4_eq_of_region (fun p h1 h2 => hma p h1 (by omega))
    have hldb : loadVec4 s.mem (s.x x1).toNat = loadVec4 src (s.x x1).toNat :=
      loadVec4_eq_of_region (fun p h1 h2 => hmb p h1 (by omega))
    refine ⟨e, ?_, hrx, ?_⟩
    · apply Run.bne decode_loop
      rw [he]
      simp only [hzfT, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact Run.ret decode_done
    · simp only [trsmMemNeon]
      rw [hmem, hlda, hldb]
  | k + 2, s, _, hlt, hx2, hv2, ha, hb, hma, hmb, hdab => by
    have hsum := loop_step_summary s scale hv2
    generalize he : eval s opsLoop = e at hsum
    obtain ⟨he0, he1, he2, hrx, hev2, hmem, hzf⟩ := hsum
    have hsub : s.x x2 - BitVec.ofNat 64 1 = BitVec.ofNat 64 (k + 1) := by
      rw [hx2]; exact sub1_toNat (k + 1) hlt
    have hzfF : e.zf = false := by
      rw [hzf, hsub]
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro h0; have htn := congrArg BitVec.toNat h0; simp only [BitVec.toNat_ofNat] at htn; omega
    have hn0 : (e.x x0).toNat = (s.x x0).toNat + 16 := by rw [he0]; exact add16_toNat _ (by omega)
    have hn1 : (e.x x1).toNat = (s.x x1).toNat + 16 := by rw [he1]; exact add16_toNat _ (by omega)
    have hlda : loadVec4 s.mem (s.x x0).toNat = loadVec4 src (s.x x0).toNat :=
      loadVec4_eq_of_region (fun p h1 h2 => hma p h1 (by omega))
    have hldb : loadVec4 s.mem (s.x x1).toNat = loadVec4 src (s.x x1).toNat :=
      loadVec4_eq_of_region (fun p h1 h2 => hmb p h1 (by omega))
    have hma' : ∀ p, (e.x x0).toNat ≤ p → p < (e.x x0).toNat + 16 * (k + 1) → e.mem p = src p := by
      intro p h1 h2
      rw [hmem, storeVec4_outside _ _ _ _ (by rw [hn0] at h1 h2; omega)]
      exact hma p (by rw [hn0] at h1; omega) (by rw [hn0] at h2; omega)
    have hmb' : ∀ p, (e.x x1).toNat ≤ p → p < (e.x x1).toNat + 16 * (k + 1) → e.mem p = src p := by
      intro p h1 h2
      rw [hmem, storeVec4_outside _ _ _ _ (by rw [hn1] at h1 h2; omega)]
      exact hmb p (by rw [hn1] at h1; omega) (by rw [hn1] at h2; omega)
    obtain ⟨sFinal, hrun_ih, hrx_ih, hmem_ih⟩ :=
      loop_run scale src (k + 1) e (by omega) (by omega) (by rw [he2, hsub])
        hev2 (by rw [hn0]; omega) (by rw [hn1]; omega) hma' hmb' (by rw [hn0, hn1]; omega)
    refine ⟨sFinal, ?_, ?_, ?_⟩
    · apply Run.bne decode_loop
      rw [he]
      simp only [hzfF, Bool.not_false, ↓reduceIte]
      exact hrun_ih
    · intro r h0 h1 h2
      rw [hrx_ih r h0 h1 h2, hrx r h0 h1 h2]
    · rw [hmem_ih, hn0, hn1, hmem, hlda, hldb]
      rfl

/-- Modeled execution of the 40 bytes of `as_if_trsm_update_neon_loop`:
termination, preserved registers, memory frame and every stored lane. -/
theorem trsm_update_neon_loop_correct (s : State) (n : Nat)
    (hn : n < 2 ^ 64)
    (hx2 : s.x x2 = BitVec.ofNat 64 n)
    (ha : (s.x x0).toNat + 16 * n < 2 ^ 64)
    (hb : (s.x x1).toNat + 16 * n < 2 ^ 64)
    (hdab : (s.x x0).toNat + 16 * n ≤ (s.x x1).toNat ∨ (s.x x1).toNat + 16 * n ≤ (s.x x0).toNat) :
    let sc := s.v v0 ⟨0, by decide⟩
    ∃ sFinal, Run bytes 0 s sFinal ∧
      (∀ r : XReg, r ≠ x0 → r ≠ x1 → r ≠ x2 → sFinal.x r = s.x r) ∧
      (∀ k < n, ∀ i : Fin 4,
        loadVec4 sFinal.mem ((s.x x0).toNat + 16 * k) i =
          trsmLaneNeon sc (loadVec4 s.mem ((s.x x0).toNat + 16 * k) i)
                          (loadVec4 s.mem ((s.x x1).toNat + 16 * k) i)) ∧
      (∀ p : Nat, (p < (s.x x0).toNat ∨ (s.x x0).toNat + 16 * n ≤ p) → sFinal.mem p = s.mem p) := by
  dsimp only
  let sc := s.v v0 ⟨0, by decide⟩
  cases n with
  | zero =>
    refine ⟨s, ?_, fun _ _ _ _ => rfl, fun _ hk => by omega, fun _ _ => rfl⟩
    apply Run.cbz decode_entry
    have hcbz : (s.x x2 == 0#64) = true := by rw [hx2]; decide
    simp only [eval, List.foldl_nil, hcbz, ↓reduceIte]
    exact Run.ret decode_done
  | succ m =>
    have hcbz : (s.x x2 == 0#64) = false := by
      rw [hx2]
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro h0; have htn := congrArg BitVec.toNat h0; simp only [BitVec.toNat_ofNat] at htn; omega
    let sProl : State := eval s [.dup4s v2 v0]
    have hsProl_eq : eval s opsEntry = eval sProl opsLoop := by
      simp [sProl, opsEntry, eval]
    have hsp_v2 : sProl.v v2 = (fun _ => sc) := by
      simp [sProl, eval, step, State.setV, v2, v0, sc]
    have hsp_x : ∀ r, sProl.x r = s.x r := by
      intro r; simp [sProl, eval, step, State.setV]
    have hsp_mem : sProl.mem = s.mem := by
      simp [sProl, eval, step, State.setV]
    have hsum := loop_step_summary sProl sc hsp_v2
    generalize he : eval sProl opsLoop = e at hsum
    obtain ⟨he0, he1, he2, hrx, hev2, hmem, hzf⟩ := hsum
    cases m with
    | zero =>
      have hzfT : e.zf = true := by rw [hzf, hsp_x x2, hx2]; decide
      refine ⟨e, ?_, ?_, ?_, ?_⟩
      · apply Run.cbz decode_entry
        simp only [eval, List.foldl_nil, hcbz, Bool.false_eq_true, ↓reduceIte]
        apply Run.bne decode_prol
        rw [hsProl_eq, he]
        simp only [hzfT, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact Run.ret decode_done
      · intro r h0 h1 h2; rw [hrx r h0 h1 h2, hsp_x r]
      · intro k hk i
        have hk0 : k = 0 := by omega
        subst hk0
        simp only [hmem, hsp_x, hsp_mem, Nat.mul_zero, Nat.add_zero, loadVec4_storeVec4_same, trsmVec4Neon]
        rfl
      · intro p hp
        simp only [hmem, hsp_x, hsp_mem]
        exact storeVec4_outside _ _ _ _ (by omega)
    | succ m' =>
      have hsub : sProl.x x2 - BitVec.ofNat 64 1 = BitVec.ofNat 64 (m' + 1) := by
        rw [hsp_x x2, hx2]; exact sub1_toNat (m' + 1) hn
      have hzfF : e.zf = false := by
        rw [hzf, hsub]
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro h0; have htn := congrArg BitVec.toNat h0; simp only [BitVec.toNat_ofNat] at htn; omega
      have hn0 : (e.x x0).toNat = (s.x x0).toNat + 16 := by rw [he0, hsp_x]; exact add16_toNat _ (by omega)
      have hn1 : (e.x x1).toNat = (s.x x1).toNat + 16 := by rw [he1, hsp_x]; exact add16_toNat _ (by omega)
      have hma' : ∀ p, (e.x x0).toNat ≤ p → p < (e.x x0).toNat + 16 * (m' + 1) → e.mem p = s.mem p := by
        intro p h1 h2; rw [hmem, hsp_x, hsp_mem]
        exact storeVec4_outside _ _ _ _ (by rw [hn0] at h1 h2; omega)
      have hmb' : ∀ p, (e.x x1).toNat ≤ p → p < (e.x x1).toNat + 16 * (m' + 1) → e.mem p = s.mem p := by
        intro p h1 h2; rw [hmem, hsp_x, hsp_mem]
        exact storeVec4_outside _ _ _ _ (by rw [hn1] at h1 h2; omega)
      obtain ⟨sFinal, hrun8, hrx', hmem'⟩ :=
        loop_run sc s.mem (m' + 1) e (by omega) (by omega) (by rw [he2, hsub])
          hev2 (by rw [hn0]; omega) (by rw [hn1]; omega) hma' hmb' (by rw [hn0, hn1]; omega)
      have hmem_full : sFinal.mem = trsmMemNeon sc s.mem (m' + 2)
          (s.x x0).toNat (s.x x1).toNat s.mem := by
        rw [hmem', hn0, hn1, hmem, hsp_x, hsp_mem]
        rfl
      refine ⟨sFinal, ?_, ?_, ?_, ?_⟩
      · apply Run.cbz decode_entry
        simp only [eval, List.foldl_nil, hcbz, Bool.false_eq_true, ↓reduceIte]
        apply Run.bne decode_prol
        rw [hsProl_eq, he]
        simp only [hzfF, Bool.not_false, ↓reduceIte]
        exact hrun8
      · intro r h0 h1 h2; rw [hrx' r h0 h1 h2, hrx r h0 h1 h2, hsp_x r]
      · intro k hk i; rw [hmem_full]; exact trsmMemNeon_read sc s.mem (m' + 2) _ _ s.mem k hk i
      · intro p hp; rw [hmem_full]; exact trsmMemNeon_outside sc s.mem (m' + 2) _ _ s.mem p hp

/-- The NEON and x86 lane functions agree under the listed finiteness
hypotheses. -/
theorem neon_trsm_update_eq_avx512 (scale a b : DWord)
    (hs : scale.toNat % 0x80000000 < 0x7f800000)
    (ha : a.toNat % 0x80000000 < 0x7f800000)
    (hb : b.toNat % 0x80000000 < 0x7f800000)
    (hm : (fmul32 scale b).toNat % 0x80000000 < 0x7f800000) :
    trsmLaneNeon scale a b = AsIf.X86.TRSMUpdate.trsmLaneX86 scale a b := by
  unfold trsmLaneNeon AsIf.X86.TRSMUpdate.trsmLaneX86
  have h1 := AsIf.AArch64.EFTDot2NEON.fmul32_eq_x86 scale b hs hb
  have h2 := AsIf.AArch64.EFTDot2NEON.fsub32_eq_x86 a (fmul32 scale b) ha hm
  simp only [AsIf.X86.ISA.fpBin32] at h1 h2
  rw [h2, h1]

end AsIf.AArch64.TRSMUpdateNEON
