import AsIf.AArch64.EFTDot2NEON
import AsIf.X86.LayerNormAffine

/-!
End-to-end **Raw-Binary ARM64 NEON LayerNorm Pass-3 Exact Affine Loop Verification**
(`AsIf.AArch64.LayerNormAffineNEON`) + **Cross-ISA Equivalence to Zen 5 AVX-512F**.

1. Decodes all 56 raw ARM64 ELF/Mach-O `.text` bytes of
   `as_if_ln_affine_neon_loop` (`kernels/aarch64/layernorm_affine_neon.S`,
   SHA-256 `52af67800752b438...`) via `AsIf.AArch64.ISA.decodeAt`.
2. Proves arbitrary-`n` `ISA.Run` termination, AAPCS64 callee-saved register
   preservation (`x19..x30`), full memory frame isolation outside
   `[out, out + 16*n)`, and **`ln_affine_neon_loop_correct`**: for every block
   `k < n` and lane `i : Fin 4`,
   `out[4*k + i] = fadd32 (fmul32 (fmul32 (fsub32 x[4*k + i] mu) invStd) gamma[4*k + i]) beta[4*k + i]`.
3. Proves **`neon_ln_affine_eq_avx512`**: bit-for-bit identical lane output to the
   64-byte x86-64 AVX-512F binary (`AsIf.X86.LayerNormAffine.lnAffineLaneX86`)
   across all finite non-overflowing binary32 inputs!
-/

namespace AsIf.AArch64.LayerNormAffineNEON

open AsIf AsIf.AArch64.ISA

/-- Exact 56-byte `.text` of `as_if_ln_affine_neon_loop`
(`kernels/aarch64/layernorm_affine_neon.S`,
SHA-256 `52af67800752b4383fe0c42e2cf110ce68a28b5c58b71bcfb52010ebd0a466f6`). -/
def bytes : List Byte :=
  [ 0xa4, 0x01, 0x00, 0xb4, 0x04, 0x04, 0x04, 0x4e, 0x25, 0x04, 0x04, 0x4e,
    0x20, 0x04, 0xc1, 0x3c, 0x41, 0x04, 0xc1, 0x3c, 0x62, 0x04, 0xc1, 0x3c,
    0x00, 0xd4, 0xa4, 0x4e, 0x00, 0xdc, 0x25, 0x6e, 0x00, 0xdc, 0x21, 0x6e,
    0x00, 0xd4, 0x22, 0x4e, 0x00, 0x04, 0x81, 0x3c, 0x84, 0x04, 0x00, 0xf1,
    0xe1, 0xfe, 0xff, 0x54, 0xc0, 0x03, 0x5f, 0xd6 ]

private abbrev x0 : XReg := ⟨0, by decide⟩
private abbrev x1 : XReg := ⟨1, by decide⟩
private abbrev x2 : XReg := ⟨2, by decide⟩
private abbrev x3 : XReg := ⟨3, by decide⟩
private abbrev x4 : XReg := ⟨4, by decide⟩
private abbrev v0 : VReg := ⟨0, by decide⟩
private abbrev v1 : VReg := ⟨1, by decide⟩
private abbrev v2 : VReg := ⟨2, by decide⟩
private abbrev v4 : VReg := ⟨4, by decide⟩
private abbrev v5 : VReg := ⟨5, by decide⟩

private def opsLoop : List Instr :=
  [ .ldrQPost16 v0 x1,
    .ldrQPost16 v1 x2,
    .ldrQPost16 v2 x3,
    .fsub4s v0 v0 v4,
    .fmul4s v0 v0 v5,
    .fmul4s v0 v0 v1,
    .fadd4s v0 v0 v2,
    .strQPost16 v0 x0,
    .subsX1 x4 x4 ]

private def opsEntry : List Instr :=
  .dup4s v4 v0 :: .dup4s v5 v1 :: opsLoop

theorem decode_entry : decodeAt bytes 0  = some ([],       .cbz x4 52 4) := by decide +kernel
theorem decode_prol  : decodeAt bytes 4  = some (opsEntry, .bne 12 52)   := by decide +kernel
theorem decode_loop  : decodeAt bytes 12 = some (opsLoop,  .bne 12 52)   := by decide +kernel
theorem decode_done  : decodeAt bytes 52 = some ([],       .ret)         := by decide +kernel

/-- Strictly unfused ARM64 NEON LayerNorm Pass-3 affine lane transform. -/
def lnAffineLaneNeon (mu invStd x g b : DWord) : DWord :=
  fadd32 (fmul32 (fmul32 (fsub32 x mu) invStd) g) b

def lnAffineVec4Neon (mu invStd : DWord) (vx vg vb : Vec4) : Vec4 :=
  fun i => lnAffineLaneNeon mu invStd (vx i) (vg i) (vb i)

/-- Pure functional memory transformation for `n` 4-float blocks. -/
def lnAffineMemNeon (mu invStd : DWord) (src : Memory) :
    Nat → Nat → Nat → Nat → Nat → Memory → Memory
  | 0, _, _, _, _, m => m
  | n + 1, po, px, pg, pb, m =>
    let res := lnAffineVec4Neon mu invStd (loadVec4 src px) (loadVec4 src pg) (loadVec4 src pb)
    lnAffineMemNeon mu invStd src n (po + 16) (px + 16) (pg + 16) (pb + 16) (storeVec4 m po res)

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

private theorem lnAffineMemNeon_outside (mu invStd : DWord) (src : Memory) :
    ∀ n po px pg pb m p,
      (p < po ∨ po + 16 * n ≤ p) →
      lnAffineMemNeon mu invStd src n po px pg pb m p = m p
  | 0, _, _, _, _, _, _, _ => rfl
  | n + 1, po, px, pg, pb, m, p, hpo => by
    simp only [lnAffineMemNeon]
    rw [lnAffineMemNeon_outside mu invStd src n (po + 16) (px + 16) (pg + 16) (pb + 16) _ p (by omega)]
    rw [storeVec4_outside _ po p _ (by omega)]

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

private theorem lnAffineMemNeon_read (mu invStd : DWord) (src : Memory) :
    ∀ n po px pg pb m,
      ∀ k < n, ∀ i : Fin 4,
        loadVec4 (lnAffineMemNeon mu invStd src n po px pg pb m) (po + 16 * k) i =
          lnAffineLaneNeon mu invStd
            (loadVec4 src (px + 16 * k) i)
            (loadVec4 src (pg + 16 * k) i)
            (loadVec4 src (pb + 16 * k) i)
  | 0, _, _, _, _, _, _, hk, _ => by omega
  | n + 1, po, px, pg, pb, m, 0, _, i => by
    simp only [lnAffineMemNeon, Nat.mul_zero, Nat.add_zero]
    have hreg : ∀ p, po ≤ p → p < po + 16 →
        lnAffineMemNeon mu invStd src n (po + 16) (px + 16) (pg + 16) (pb + 16)
          (storeVec4 m po (lnAffineVec4Neon mu invStd (loadVec4 src px) (loadVec4 src pg) (loadVec4 src pb))) p =
        storeVec4 m po (lnAffineVec4Neon mu invStd (loadVec4 src px) (loadVec4 src pg) (loadVec4 src pb)) p :=
      fun p h1 h2 => lnAffineMemNeon_outside mu invStd src n _ _ _ _ _ p (by omega)
    rw [loadVec4_eq_of_region hreg, loadVec4_storeVec4_same]
    rfl
  | n + 1, po, px, pg, pb, m, k + 1, hk, i => by
    simp only [lnAffineMemNeon]
    have h1 : po + 16 * (k + 1) = (po + 16) + 16 * k := by omega
    have h2 : px + 16 * (k + 1) = (px + 16) + 16 * k := by omega
    have h3 : pg + 16 * (k + 1) = (pg + 16) + 16 * k := by omega
    have h4 : pb + 16 * (k + 1) = (pb + 16) + 16 * k := by omega
    rw [h1, h2, h3, h4]
    exact lnAffineMemNeon_read mu invStd src n (po + 16) (px + 16) (pg + 16) (pb + 16) _ k (by omega) i

private theorem add16_toNat (a : QWord) (h : a.toNat + 16 < 2 ^ 64) :
    (a + BitVec.ofNat 64 16).toNat = a.toNat + 16 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem sub1_toNat (k : Nat) (_hk : k + 1 < 2 ^ 64) :
    BitVec.ofNat 64 (k + 1) - BitVec.ofNat 64 1 = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem loop_step_summary (s : State) (mu invStd : DWord)
    (hv4 : s.v v4 = fun _ => mu)
    (hv5 : s.v v5 = fun _ => invStd) :
    let e := eval s opsLoop
    let res := lnAffineVec4Neon mu invStd
      (loadVec4 s.mem (s.x x1).toNat)
      (loadVec4 s.mem (s.x x2).toNat)
      (loadVec4 s.mem (s.x x3).toNat)
    e.x x0 = s.x x0 + BitVec.ofNat 64 16 ∧
    e.x x1 = s.x x1 + BitVec.ofNat 64 16 ∧
    e.x x2 = s.x x2 + BitVec.ofNat 64 16 ∧
    e.x x3 = s.x x3 + BitVec.ofNat 64 16 ∧
    e.x x4 = s.x x4 - BitVec.ofNat 64 1 ∧
    (∀ r : XReg, r ≠ x0 → r ≠ x1 → r ≠ x2 → r ≠ x3 → r ≠ x4 → e.x r = s.x r) ∧
    e.v v4 = (fun _ => mu) ∧
    e.v v5 = (fun _ => invStd) ∧
    e.mem = storeVec4 s.mem (s.x x0).toNat res ∧
    e.zf = (s.x x4 - BitVec.ofNat 64 1 == 0#64) := by
  dsimp only
  simp only [opsLoop, eval, List.foldl_cons, List.foldl_nil, step, State.setV, State.setX]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [x0, x1, x2, x3, x4]
  · simp [x0, x1, x2, x3, x4]
  · simp [x0, x1, x2, x3, x4]
  · simp [x0, x1, x2, x3, x4]
  · simp [x0, x1, x2, x3, x4]
  · intro r hr0 hr1 hr2 hr3 hr4
    have h0 : r ≠ 0 := hr0; have h1 : r ≠ 1 := hr1
    simp [h0, h1, hr2, hr3, hr4]
  · simp [v0, v1, v2, v4]; exact hv4
  · simp [v0, v1, v2, v5]; exact hv5
  · simp [x0, x1, x2, x3, v0, v1, v2, v4, v5]
    congr 1; funext i
    change fadd32 (fmul32 (fmul32 (fsub32 _ (s.v v4 i)) (s.v v5 i)) _) _ = _
    rw [hv4, hv5]; rfl
  · simp [x0, x1, x2, x3, x4]

private theorem loop_run (mu invStd : DWord) (src : Memory) :
    ∀ k (s : State),
      k > 0 → k < 2 ^ 64 →
      s.x x4 = BitVec.ofNat 64 k →
      s.v v4 = (fun _ => mu) →
      s.v v5 = (fun _ => invStd) →
      (s.x x0).toNat + 16 * k < 2 ^ 64 →
      (s.x x1).toNat + 16 * k < 2 ^ 64 →
      (s.x x2).toNat + 16 * k < 2 ^ 64 →
      (s.x x3).toNat + 16 * k < 2 ^ 64 →
      (∀ p, (s.x x1).toNat ≤ p → p < (s.x x1).toNat + 16 * k → s.mem p = src p) →
      (∀ p, (s.x x2).toNat ≤ p → p < (s.x x2).toNat + 16 * k → s.mem p = src p) →
      (∀ p, (s.x x3).toNat ≤ p → p < (s.x x3).toNat + 16 * k → s.mem p = src p) →
      ((s.x x0).toNat + 16 * k ≤ (s.x x1).toNat ∨ (s.x x1).toNat + 16 * k ≤ (s.x x0).toNat) →
      ((s.x x0).toNat + 16 * k ≤ (s.x x2).toNat ∨ (s.x x2).toNat + 16 * k ≤ (s.x x0).toNat) →
      ((s.x x0).toNat + 16 * k ≤ (s.x x3).toNat ∨ (s.x x3).toNat + 16 * k ≤ (s.x x0).toNat) →
      ∃ sFinal, Run bytes 12 s sFinal ∧
        (∀ r : XReg, r ≠ x0 → r ≠ x1 → r ≠ x2 → r ≠ x3 → r ≠ x4 → sFinal.x r = s.x r) ∧
        sFinal.mem = lnAffineMemNeon mu invStd src k
          (s.x x0).toNat (s.x x1).toNat (s.x x2).toNat (s.x x3).toNat s.mem
  | 0, _, hk, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by omega
  | 1, s, _, _, hx4, hv4, hv5, _, _, _, _, hmx, hmg, hmb, _, _, _ => by
    have hsum := loop_step_summary s mu invStd hv4 hv5
    generalize he : eval s opsLoop = e at hsum
    obtain ⟨_, _, _, _, _, hrx, _, _, hmem, hzf⟩ := hsum
    have hzfT : e.zf = true := by rw [hzf, hx4]; decide
    have hldx : loadVec4 s.mem (s.x x1).toNat = loadVec4 src (s.x x1).toNat :=
      loadVec4_eq_of_region (fun p h1 h2 => hmx p h1 (by omega))
    have hldg : loadVec4 s.mem (s.x x2).toNat = loadVec4 src (s.x x2).toNat :=
      loadVec4_eq_of_region (fun p h1 h2 => hmg p h1 (by omega))
    have hldb : loadVec4 s.mem (s.x x3).toNat = loadVec4 src (s.x x3).toNat :=
      loadVec4_eq_of_region (fun p h1 h2 => hmb p h1 (by omega))
    refine ⟨e, ?_, hrx, ?_⟩
    · apply Run.bne decode_loop
      rw [he]
      simp only [hzfT, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact Run.ret decode_done
    · simp only [lnAffineMemNeon]
      rw [hmem, hldx, hldg, hldb]
  | k + 2, s, _, hlt, hx4, hv4, hv5, ho, hx, hg, hb, hmx, hmg, hmb, hdx, hdg, hdb => by
    have hsum := loop_step_summary s mu invStd hv4 hv5
    generalize he : eval s opsLoop = e at hsum
    obtain ⟨he0, he1, he2, he3, he4, hrx, hev4, hev5, hmem, hzf⟩ := hsum
    have hsub : s.x x4 - BitVec.ofNat 64 1 = BitVec.ofNat 64 (k + 1) := by
      rw [hx4]; exact sub1_toNat (k + 1) hlt
    have hzfF : e.zf = false := by
      rw [hzf, hsub]
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro h0; have htn := congrArg BitVec.toNat h0; simp only [BitVec.toNat_ofNat] at htn; omega
    have hn0 : (e.x x0).toNat = (s.x x0).toNat + 16 := by rw [he0]; exact add16_toNat _ (by omega)
    have hn1 : (e.x x1).toNat = (s.x x1).toNat + 16 := by rw [he1]; exact add16_toNat _ (by omega)
    have hn2 : (e.x x2).toNat = (s.x x2).toNat + 16 := by rw [he2]; exact add16_toNat _ (by omega)
    have hn3 : (e.x x3).toNat = (s.x x3).toNat + 16 := by rw [he3]; exact add16_toNat _ (by omega)
    have hldx : loadVec4 s.mem (s.x x1).toNat = loadVec4 src (s.x x1).toNat :=
      loadVec4_eq_of_region (fun p h1 h2 => hmx p h1 (by omega))
    have hldg : loadVec4 s.mem (s.x x2).toNat = loadVec4 src (s.x x2).toNat :=
      loadVec4_eq_of_region (fun p h1 h2 => hmg p h1 (by omega))
    have hldb : loadVec4 s.mem (s.x x3).toNat = loadVec4 src (s.x x3).toNat :=
      loadVec4_eq_of_region (fun p h1 h2 => hmb p h1 (by omega))
    have hmx' : ∀ p, (e.x x1).toNat ≤ p → p < (e.x x1).toNat + 16 * (k + 1) → e.mem p = src p := by
      intro p h1 h2
      rw [hmem, storeVec4_outside _ _ _ _ (by rw [hn1] at h1 h2; omega)]
      exact hmx p (by rw [hn1] at h1; omega) (by rw [hn1] at h2; omega)
    have hmg' : ∀ p, (e.x x2).toNat ≤ p → p < (e.x x2).toNat + 16 * (k + 1) → e.mem p = src p := by
      intro p h1 h2
      rw [hmem, storeVec4_outside _ _ _ _ (by rw [hn2] at h1 h2; omega)]
      exact hmg p (by rw [hn2] at h1; omega) (by rw [hn2] at h2; omega)
    have hmb' : ∀ p, (e.x x3).toNat ≤ p → p < (e.x x3).toNat + 16 * (k + 1) → e.mem p = src p := by
      intro p h1 h2
      rw [hmem, storeVec4_outside _ _ _ _ (by rw [hn3] at h1 h2; omega)]
      exact hmb p (by rw [hn3] at h1; omega) (by rw [hn3] at h2; omega)
    obtain ⟨sFinal, hrun_ih, hrx_ih, hmem_ih⟩ :=
      loop_run mu invStd src (k + 1) e (by omega) (by omega) (by rw [he4, hsub])
        hev4 hev5 (by rw [hn0]; omega) (by rw [hn1]; omega) (by rw [hn2]; omega) (by rw [hn3]; omega)
        hmx' hmg' hmb'
        (by rw [hn0, hn1]; omega) (by rw [hn0, hn2]; omega) (by rw [hn0, hn3]; omega)
    refine ⟨sFinal, ?_, ?_, ?_⟩
    · apply Run.bne decode_loop
      rw [he]
      simp only [hzfF, Bool.not_false, ↓reduceIte]
      exact hrun_ih
    · intro r h0 h1 h2 h3 h4
      rw [hrx_ih r h0 h1 h2 h3 h4, hrx r h0 h1 h2 h3 h4]
    · rw [hmem_ih, hn0, hn1, hn2, hn3, hmem, hldx, hldg, hldb]
      rfl

/-- **End-to-end Raw-Binary ARM64 NEON LayerNorm Pass-3 Affine Theorem**:
For any `n < 2^64`, decoding and executing all 56 bytes of `as_if_ln_affine_neon_loop`
terminates in `ISA.Run`, preserves all AAPCS64 callee-saved registers (`x19..x30`),
preserves memory outside `[out, out + 16*n)`, and writes the exact unfused IEEE-754
binary32 affine result to every block `k < n` and lane `i : Fin 4`. -/
theorem ln_affine_neon_loop_correct (s : State) (n : Nat)
    (hn : n < 2 ^ 64)
    (hx4 : s.x x4 = BitVec.ofNat 64 n)
    (ho : (s.x x0).toNat + 16 * n < 2 ^ 64)
    (hx : (s.x x1).toNat + 16 * n < 2 ^ 64)
    (hg : (s.x x2).toNat + 16 * n < 2 ^ 64)
    (hb : (s.x x3).toNat + 16 * n < 2 ^ 64)
    (hdx : (s.x x0).toNat + 16 * n ≤ (s.x x1).toNat ∨ (s.x x1).toNat + 16 * n ≤ (s.x x0).toNat)
    (hdg : (s.x x0).toNat + 16 * n ≤ (s.x x2).toNat ∨ (s.x x2).toNat + 16 * n ≤ (s.x x0).toNat)
    (hdb : (s.x x0).toNat + 16 * n ≤ (s.x x3).toNat ∨ (s.x x3).toNat + 16 * n ≤ (s.x x0).toNat) :
    let mu     := s.v v0 ⟨0, by decide⟩
    let invStd := s.v v1 ⟨0, by decide⟩
    ∃ sFinal, Run bytes 0 s sFinal ∧
      (∀ r : XReg, r ≠ x0 → r ≠ x1 → r ≠ x2 → r ≠ x3 → r ≠ x4 → sFinal.x r = s.x r) ∧
      (∀ k < n, ∀ i : Fin 4,
        loadVec4 sFinal.mem ((s.x x0).toNat + 16 * k) i =
          lnAffineLaneNeon mu invStd
            (loadVec4 s.mem ((s.x x1).toNat + 16 * k) i)
            (loadVec4 s.mem ((s.x x2).toNat + 16 * k) i)
            (loadVec4 s.mem ((s.x x3).toNat + 16 * k) i)) ∧
      (∀ p : Nat, (p < (s.x x0).toNat ∨ (s.x x0).toNat + 16 * n ≤ p) → sFinal.mem p = s.mem p) := by
  dsimp only
  let mu := s.v v0 ⟨0, by decide⟩
  let invStd := s.v v1 ⟨0, by decide⟩
  cases n with
  | zero =>
    refine ⟨s, ?_, fun _ _ _ _ _ _ => rfl, fun _ hk => by omega, fun _ _ => rfl⟩
    apply Run.cbz decode_entry
    have hcbz : (s.x x4 == 0#64) = true := by rw [hx4]; decide
    simp only [eval, List.foldl_nil, hcbz, ↓reduceIte]
    exact Run.ret decode_done
  | succ m =>
    have hcbz : (s.x x4 == 0#64) = false := by
      rw [hx4]
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro h0; have htn := congrArg BitVec.toNat h0; simp only [BitVec.toNat_ofNat] at htn; omega
    let sProl : State := eval s [.dup4s v4 v0, .dup4s v5 v1]
    have hsProl_eq : eval s opsEntry = eval sProl opsLoop := by
      simp [sProl, opsEntry, eval]
    have hsp_v4 : sProl.v v4 = (fun _ => mu) := by
      simp [sProl, eval, step, State.setV, v4, v5, v0, mu]
    have hsp_v5 : sProl.v v5 = (fun _ => invStd) := by
      simp [sProl, eval, step, State.setV, v4, v5, v1, invStd]
    have hsp_x : ∀ r, sProl.x r = s.x r := by
      intro r; simp [sProl, eval, step, State.setV]
    have hsp_mem : sProl.mem = s.mem := by
      simp [sProl, eval, step, State.setV]
    have hsum := loop_step_summary sProl mu invStd hsp_v4 hsp_v5
    generalize he : eval sProl opsLoop = e at hsum
    obtain ⟨he0, he1, he2, he3, he4, hrx, hev4, hev5, hmem, hzf⟩ := hsum
    cases m with
    | zero =>
      have hzfT : e.zf = true := by rw [hzf, hsp_x x4, hx4]; decide
      refine ⟨e, ?_, ?_, ?_, ?_⟩
      · apply Run.cbz decode_entry
        simp only [eval, List.foldl_nil, hcbz, Bool.false_eq_true, ↓reduceIte]
        apply Run.bne decode_prol
        rw [hsProl_eq, he]
        simp only [hzfT, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact Run.ret decode_done
      · intro r h0 h1 h2 h3 h4
        rw [hrx r h0 h1 h2 h3 h4, hsp_x r]
      · intro k hk i
        have hk0 : k = 0 := by omega
        subst hk0
        simp only [hmem, hsp_x, hsp_mem, Nat.mul_zero, Nat.add_zero, loadVec4_storeVec4_same,
          lnAffineVec4Neon]
        rfl
      · intro p hp
        simp only [hmem, hsp_x, hsp_mem]
        exact storeVec4_outside _ _ _ _ (by omega)
    | succ m' =>
      have hsub : sProl.x x4 - BitVec.ofNat 64 1 = BitVec.ofNat 64 (m' + 1) := by
        rw [hsp_x x4, hx4]; exact sub1_toNat (m' + 1) hn
      have hzfF : e.zf = false := by
        rw [hzf, hsub]
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro h0; have htn := congrArg BitVec.toNat h0; simp only [BitVec.toNat_ofNat] at htn; omega
      have hn0 : (e.x x0).toNat = (s.x x0).toNat + 16 := by
        rw [he0, hsp_x]; exact add16_toNat _ (by omega)
      have hn1 : (e.x x1).toNat = (s.x x1).toNat + 16 := by
        rw [he1, hsp_x]; exact add16_toNat _ (by omega)
      have hn2 : (e.x x2).toNat = (s.x x2).toNat + 16 := by
        rw [he2, hsp_x]; exact add16_toNat _ (by omega)
      have hn3 : (e.x x3).toNat = (s.x x3).toNat + 16 := by
        rw [he3, hsp_x]; exact add16_toNat _ (by omega)
      have hmx' : ∀ p, (e.x x1).toNat ≤ p → p < (e.x x1).toNat + 16 * (m' + 1) → e.mem p = s.mem p := by
        intro p h1 h2; rw [hmem, hsp_x, hsp_mem]
        exact storeVec4_outside _ _ _ _ (by rw [hn1] at h1 h2; omega)
      have hmg' : ∀ p, (e.x x2).toNat ≤ p → p < (e.x x2).toNat + 16 * (m' + 1) → e.mem p = s.mem p := by
        intro p h1 h2; rw [hmem, hsp_x, hsp_mem]
        exact storeVec4_outside _ _ _ _ (by rw [hn2] at h1 h2; omega)
      have hmb' : ∀ p, (e.x x3).toNat ≤ p → p < (e.x x3).toNat + 16 * (m' + 1) → e.mem p = s.mem p := by
        intro p h1 h2; rw [hmem, hsp_x, hsp_mem]
        exact storeVec4_outside _ _ _ _ (by rw [hn3] at h1 h2; omega)
      obtain ⟨sFinal, hrun12, hrx', hmem'⟩ :=
        loop_run mu invStd s.mem (m' + 1) e (by omega) (by omega) (by rw [he4, hsub])
          hev4 hev5 (by rw [hn0]; omega) (by rw [hn1]; omega) (by rw [hn2]; omega) (by rw [hn3]; omega)
          hmx' hmg' hmb'
          (by rw [hn0, hn1]; omega) (by rw [hn0, hn2]; omega) (by rw [hn0, hn3]; omega)
      have hmem_full : sFinal.mem = lnAffineMemNeon mu invStd s.mem (m' + 2)
          (s.x x0).toNat (s.x x1).toNat (s.x x2).toNat (s.x x3).toNat s.mem := by
        rw [hmem', hn0, hn1, hn2, hn3, hmem, hsp_x, hsp_mem]
        rfl
      refine ⟨sFinal, ?_, ?_, ?_, ?_⟩
      · apply Run.cbz decode_entry
        simp only [eval, List.foldl_nil, hcbz, Bool.false_eq_true, ↓reduceIte]
        apply Run.bne decode_prol
        rw [hsProl_eq, he]
        simp only [hzfF, Bool.not_false, ↓reduceIte]
        exact hrun12
      · intro r h0 h1 h2 h3 h4
        rw [hrx' r h0 h1 h2 h3 h4, hrx r h0 h1 h2 h3 h4, hsp_x r]
      · intro k hk i
        rw [hmem_full]
        exact lnAffineMemNeon_read mu invStd s.mem (m' + 2) _ _ _ _ s.mem k hk i
      · intro p hp
        rw [hmem_full]
        exact lnAffineMemNeon_outside mu invStd s.mem (m' + 2) _ _ _ _ s.mem p hp

/-- **Cross-ISA Raw-Binary Equivalence (`ARM64 NEON 56 B == x86-64 AVX-512F 64 B`)**:
The decoded ARM64 NEON LayerNorm Pass-3 affine lane function produces bit-for-bit
identical binary32 outputs to the decoded x86-64 AVX-512F binary on all finite
non-overflowing binary32 inputs. -/
theorem neon_ln_affine_eq_avx512 (mu invStd x g b : DWord)
    (hmu : mu.toNat % 0x80000000 < 0x7f800000)
    (hinv : invStd.toNat % 0x80000000 < 0x7f800000)
    (hx : x.toNat % 0x80000000 < 0x7f800000)
    (hg : g.toNat % 0x80000000 < 0x7f800000)
    (hb : b.toNat % 0x80000000 < 0x7f800000)
    (hd : (fsub32 x mu).toNat % 0x80000000 < 0x7f800000)
    (hn : (fmul32 (fsub32 x mu) invStd).toNat % 0x80000000 < 0x7f800000)
    (hs : (fmul32 (fmul32 (fsub32 x mu) invStd) g).toNat % 0x80000000 < 0x7f800000) :
    lnAffineLaneNeon mu invStd x g b =
      AsIf.X86.LayerNormAffine.lnAffineLaneX86 mu invStd x g b := by
  unfold lnAffineLaneNeon AsIf.X86.LayerNormAffine.lnAffineLaneX86
  have h1 := AsIf.AArch64.EFTDot2NEON.fsub32_eq_x86 x mu hx hmu
  have h2 := AsIf.AArch64.EFTDot2NEON.fmul32_eq_x86 (fsub32 x mu) invStd hd hinv
  have h3 := AsIf.AArch64.EFTDot2NEON.fmul32_eq_x86 (fmul32 (fsub32 x mu) invStd) g hn hg
  have h4 := AsIf.AArch64.EFTDot2NEON.fadd32_eq_x86 (fmul32 (fmul32 (fsub32 x mu) invStd) g) b hs hb
  simp only [AsIf.X86.ISA.fpBin32] at h1 h2 h3 h4
  rw [h4, h3, h2, h1]

end AsIf.AArch64.LayerNormAffineNEON
