import AsIf.AArch64.EFTDot2NEON
import AsIf.X86.MSESq

/-!
Squared difference `(pred - target) * (pred - target)`, a loop over four-lane
vectors: the 36 bytes of `as_if_mse_sq_neon_loop`
(`kernels/aarch64/mse_sq_neon.S`).

`neon_mse_sq_correct` assumes nonwrapping buffers and the listed aliasing
conditions, and covers any vector count below 2^64: termination, preserved
registers, memory outside the outputs and every stored lane.

`neon_mse_sq_eq_avx512` equates the lane arithmetic with the x86 model when
the listed inputs and intermediate results are finite.
-/

namespace AsIf.AArch64.MSESqNEON

open AsIf AsIf.AArch64.ISA

/-- Exact 36-byte `.text` of `as_if_mse_sq_neon_loop`
(`kernels/aarch64/mse_sq_neon.S`,
SHA-256 `58ba2c5e377325ab7c475dc8151172664b560c8196f49ecb23e168613ad2ac14`). -/
def bytes : List Byte :=
  [ 0x03, 0x01, 0x00, 0xb4, 0x20, 0x04, 0xc1, 0x3c, 0x41, 0x04, 0xc1, 0x3c,
    0x00, 0xd4, 0xa1, 0x4e, 0x00, 0xdc, 0x20, 0x6e, 0x00, 0x04, 0x81, 0x3c,
    0x63, 0x04, 0x00, 0xf1, 0x41, 0xff, 0xff, 0x54, 0xc0, 0x03, 0x5f, 0xd6 ]

private abbrev x0 : XReg := ⟨0, by decide⟩
private abbrev x1 : XReg := ⟨1, by decide⟩
private abbrev x2 : XReg := ⟨2, by decide⟩
private abbrev x3 : XReg := ⟨3, by decide⟩
private abbrev v0 : VReg := ⟨0, by decide⟩
private abbrev v1 : VReg := ⟨1, by decide⟩

private def opsLoop : List Instr :=
  [ .ldrQPost16 v0 x1,
    .ldrQPost16 v1 x2,
    .fsub4s v0 v0 v1,
    .fmul4s v0 v0 v0,
    .strQPost16 v0 x0,
    .subsX1 x3 x3 ]

theorem decode_entry : decodeAt bytes 0  = some ([],      .cbz x3 32 4) := by decide +kernel
theorem decode_loop  : decodeAt bytes 4  = some (opsLoop, .bne 4 32)    := by decide +kernel
theorem decode_done  : decodeAt bytes 32 = some ([],      .ret)         := by decide +kernel

def mseSqNeon (pred target : DWord) : DWord :=
  let d := fsub32 pred target
  fmul32 d d

def mseSqVec4 (vp vt : Vec4) : Vec4 :=
  fun i => mseSqNeon (vp i) (vt i)

def mseSqMemNeon (src : Memory) :
    Nat → Nat → Nat → Nat → Memory → Memory
  | 0, _, _, _, mem => mem
  | n + 1, pout, pp, pt, mem =>
    let out := mseSqVec4 (loadVec4 src pp) (loadVec4 src pt)
    mseSqMemNeon src n (pout + 16) (pp + 16) (pt + 16) (storeVec4 mem pout out)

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

private theorem mseSqMemNeon_outside (src : Memory) :
    ∀ n pout pp pt m p,
      (p < pout ∨ pout + 16 * n ≤ p) →
      mseSqMemNeon src n pout pp pt m p = m p
  | 0, _, _, _, _, _, _ => rfl
  | n + 1, pout, pp, pt, m, p, hp => by
    simp only [mseSqMemNeon]
    rw [mseSqMemNeon_outside src n (pout + 16) (pp + 16) (pt + 16) _ p (by omega)]
    rw [storeVec4_outside _ pout p _ (by omega)]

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

private theorem mseSqMemNeon_read (src : Memory) :
    ∀ n pout pp pt m,
      ∀ k < n, ∀ i : Fin 4,
        loadVec4 (mseSqMemNeon src n pout pp pt m) (pout + 16 * k) i =
          mseSqNeon (loadVec4 src (pp + 16 * k) i) (loadVec4 src (pt + 16 * k) i)
  | 0, _, _, _, _, _, hk, _ => by omega
  | n + 1, pout, pp, pt, m, 0, _, i => by
    simp only [mseSqMemNeon, Nat.mul_zero, Nat.add_zero]
    have hreg : ∀ p, pout ≤ p → p < pout + 16 →
        mseSqMemNeon src n (pout + 16) (pp + 16) (pt + 16)
          (storeVec4 m pout (mseSqVec4 (loadVec4 src pp) (loadVec4 src pt))) p =
        storeVec4 m pout (mseSqVec4 (loadVec4 src pp) (loadVec4 src pt)) p :=
      fun p h1 h2 => mseSqMemNeon_outside src n _ _ _ _ p (by omega)
    rw [loadVec4_eq_of_region hreg, loadVec4_storeVec4_same]; rfl
  | n + 1, pout, pp, pt, m, k + 1, hk, i => by
    simp only [mseSqMemNeon]
    have h0 : pout + 16 * (k + 1) = (pout + 16) + 16 * k := by omega
    have h1 : pp   + 16 * (k + 1) = (pp   + 16) + 16 * k := by omega
    have h2 : pt   + 16 * (k + 1) = (pt   + 16) + 16 * k := by omega
    rw [h0, h1, h2]
    exact mseSqMemNeon_read src n (pout + 16) (pp + 16) (pt + 16) _ k (by omega) i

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
    let out := mseSqVec4 (loadVec4 s.mem (s.x x1).toNat) (loadVec4 s.mem (s.x x2).toNat)
    e.x x0 = s.x x0 + BitVec.ofNat 64 16 ∧
    e.x x1 = s.x x1 + BitVec.ofNat 64 16 ∧
    e.x x2 = s.x x2 + BitVec.ofNat 64 16 ∧
    e.x x3 = s.x x3 - BitVec.ofNat 64 1 ∧
    (∀ r : XReg, r ≠ x0 → r ≠ x1 → r ≠ x2 → r ≠ x3 → e.x r = s.x r) ∧
    e.mem = storeVec4 s.mem (s.x x0).toNat out ∧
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
  · simp [x0, x1, x2, v0, v1]; rfl
  · simp [x0, x1, x2, x3]

private theorem loop_run (src : Memory) :
    ∀ k (s : State),
      k > 0 → k < 2 ^ 64 →
      s.x x3 = BitVec.ofNat 64 k →
      (s.x x0).toNat + 16 * k < 2 ^ 64 →
      (s.x x1).toNat + 16 * k < 2 ^ 64 →
      (s.x x2).toNat + 16 * k < 2 ^ 64 →
      (∀ p, (s.x x1).toNat ≤ p → p < (s.x x1).toNat + 16 * k → s.mem p = src p) →
      (∀ p, (s.x x2).toNat ≤ p → p < (s.x x2).toNat + 16 * k → s.mem p = src p) →
      ((s.x x0).toNat + 16 * k ≤ (s.x x1).toNat ∨ (s.x x1).toNat + 16 * k ≤ (s.x x0).toNat) →
      ((s.x x0).toNat + 16 * k ≤ (s.x x2).toNat ∨ (s.x x2).toNat + 16 * k ≤ (s.x x0).toNat) →
      ∃ sFinal,
        Run bytes 4 s sFinal ∧
        (∀ r : XReg, r ≠ x0 → r ≠ x1 → r ≠ x2 → r ≠ x3 → sFinal.x r = s.x r) ∧
        sFinal.mem = mseSqMemNeon src k (s.x x0).toNat (s.x x1).toNat (s.x x2).toNat s.mem
  | 0, _, hk, _, _, _, _, _, _, _, _, _ => by omega
  | 1, s, _, _, hx3, _, _, _, hm1, hm2, _, _ => by
    have hsum := loop_step_summary s
    generalize he : eval s opsLoop = e at hsum
    obtain ⟨_, _, _, _, hrx, hmem, hzf⟩ := hsum
    have hzfT : e.zf = true := by rw [hzf, hx3]; decide
    have h1 : loadVec4 s.mem (s.x x1).toNat = loadVec4 src (s.x x1).toNat :=
      loadVec4_eq_of_region (fun p a b => hm1 p a (by omega))
    have h2 : loadVec4 s.mem (s.x x2).toNat = loadVec4 src (s.x x2).toNat :=
      loadVec4_eq_of_region (fun p a b => hm2 p a (by omega))
    refine ⟨e, ?_, hrx, ?_⟩
    · apply Run.bne decode_loop
      rw [he]; simp only [hzfT, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact Run.ret decode_done
    · rw [hmem, h1, h2]; rfl
  | k + 2, s, _, hk, hx3, h0b, h1b, h2b, hm1, hm2, hd01, hd02 => by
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
    have h1 : loadVec4 s.mem (s.x x1).toNat = loadVec4 src (s.x x1).toNat :=
      loadVec4_eq_of_region (fun p a b => hm1 p a (by omega))
    have h2 : loadVec4 s.mem (s.x x2).toNat = loadVec4 src (s.x x2).toNat :=
      loadVec4_eq_of_region (fun p a b => hm2 p a (by omega))
    have hm1' : ∀ p, (e.x x1).toNat ≤ p → p < (e.x x1).toNat + 16 * (k + 1) → e.mem p = src p := by
      intro p a b; rw [hmem, storeVec4_outside _ _ p _ (by rw [hn1] at a b; omega)]
      exact hm1 p (by rw [hn1] at a; omega) (by rw [hn1] at b; omega)
    have hm2' : ∀ p, (e.x x2).toNat ≤ p → p < (e.x x2).toNat + 16 * (k + 1) → e.mem p = src p := by
      intro p a b; rw [hmem, storeVec4_outside _ _ p _ (by rw [hn2] at a b; omega)]
      exact hm2 p (by rw [hn2] at a; omega) (by rw [hn2] at b; omega)
    obtain ⟨sFinal, hrun, hrx', hmem'⟩ :=
      loop_run src (k + 1) e (by omega) (by omega) (by rw [he3, hsub])
        (by rw [hn0]; omega) (by rw [hn1]; omega) (by rw [hn2]; omega)
        hm1' hm2' (by rw [hn0, hn1]; omega) (by rw [hn0, hn2]; omega)
    refine ⟨sFinal, ?_, ?_, ?_⟩
    · apply Run.bne decode_loop
      rw [he]; simp only [hzfF, Bool.not_false, ↓reduceIte]
      exact hrun
    · intro r a0 a1 a2 a3; rw [hrx' r a0 a1 a2 a3, hrx r a0 a1 a2 a3]
    · rw [hmem', hn0, hn1, hn2, hmem, h1, h2]; rfl

theorem neon_mse_sq_correct (s : State) (n : Nat)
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
          mseSqNeon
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
        (fun _ _ _ => rfl) (fun _ _ _ => rfl) hd01 hd02
    refine ⟨sFinal, ?_, hrx, ?_, ?_⟩
    · apply Run.cbz decode_entry
      simp only [eval, List.foldl_nil, hcbz, Bool.false_eq_true, ↓reduceIte]
      exact hrun4
    · intro k hk i; rw [hmem]; exact mseSqMemNeon_read s.mem (m + 1) _ _ _ s.mem k hk i
    · intro p hp; rw [hmem]; exact mseSqMemNeon_outside s.mem (m + 1) _ _ _ s.mem p hp

theorem neon_mse_sq_eq_avx512 (pred target : DWord)
    (hp : EFTDot2NEON.isFinite32 pred)
    (ht : EFTDot2NEON.isFinite32 target)
    (hd : EFTDot2NEON.isFinite32 (fsub32 pred target)) :
    mseSqNeon pred target = AsIf.X86.MSESq.mseSqX86 pred target := by
  unfold mseSqNeon AsIf.X86.MSESq.mseSqX86
  have d0 := EFTDot2NEON.fsub32_eq_x86 pred target hp ht
  have m0 := EFTDot2NEON.fmul32_eq_x86 (fsub32 pred target) (fsub32 pred target) hd hd
  simp only [AsIf.X86.ISA.fpBin32] at d0 m0
  rw [← d0, ← m0]

end AsIf.AArch64.MSESqNEON
