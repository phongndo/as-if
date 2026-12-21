import AsIf.AArch64.EFTDot2NEON
import AsIf.X86.AXPBY

/-!
Linear combination `alpha * x + beta * y`, a loop over four-lane vectors: the
48 bytes of `as_if_axpby_neon_loop` (`kernels/aarch64/axpby_neon.S`).

`neon_axpby_correct` assumes nonwrapping buffers and the listed aliasing
conditions, and covers any vector count below 2^64: termination, preserved
registers, memory outside the outputs and every stored lane.

`neon_axpby_eq_avx512` equates the lane arithmetic with the x86 model when the
listed inputs and intermediate results are finite.
-/

namespace AsIf.AArch64.AXPBYNEON

open AsIf AsIf.AArch64.ISA

/-- Exact 48-byte `.text` of `as_if_axpby_neon_loop`
(`kernels/aarch64/axpby_neon.S`,
SHA-256 `35280dba51eb51b2cfdf92bf6d6bec226d58ea28217d67b5f5169adec470070f`). -/
def bytes : List Byte :=
  [ 0x63, 0x01, 0x00, 0xb4, 0x02, 0x04, 0x04, 0x4e, 0x23, 0x04, 0x04, 0x4e,
    0x20, 0x04, 0xc1, 0x3c, 0x41, 0x04, 0xc1, 0x3c, 0x40, 0xdc, 0x20, 0x6e,
    0x61, 0xdc, 0x21, 0x6e, 0x00, 0xd4, 0x21, 0x4e, 0x00, 0x04, 0x81, 0x3c,
    0x63, 0x04, 0x00, 0xf1, 0x21, 0xff, 0xff, 0x54, 0xc0, 0x03, 0x5f, 0xd6 ]

private abbrev x0 : XReg := ⟨0, by decide⟩
private abbrev x1 : XReg := ⟨1, by decide⟩
private abbrev x2 : XReg := ⟨2, by decide⟩
private abbrev x3 : XReg := ⟨3, by decide⟩
private abbrev v0 : VReg := ⟨0, by decide⟩
private abbrev v1 : VReg := ⟨1, by decide⟩
private abbrev v2 : VReg := ⟨2, by decide⟩
private abbrev v3 : VReg := ⟨3, by decide⟩

private def opsPre : List Instr :=
  [ .dup4s v2 v0,
    .dup4s v3 v1 ]

private def opsLoop : List Instr :=
  [ .ldrQPost16 v0 x1,
    .ldrQPost16 v1 x2,
    .fmul4s v0 v2 v0,
    .fmul4s v1 v3 v1,
    .fadd4s v0 v0 v1,
    .strQPost16 v0 x0,
    .subsX1 x3 x3 ]

theorem decode_entry : decodeAt bytes 0  = some ([],                .cbz x3 44 4) := by decide +kernel
theorem decode_pre   : decodeAt bytes 4  = some (opsPre ++ opsLoop, .bne 12 44)   := by decide +kernel
theorem decode_loop  : decodeAt bytes 12 = some (opsLoop,           .bne 12 44)   := by decide +kernel
theorem decode_done  : decodeAt bytes 44 = some ([],                .ret)         := by decide +kernel

def axpbyNeon (alpha beta x y : DWord) : DWord :=
  fadd32 (fmul32 alpha x) (fmul32 beta y)

def axpbyVec4 (alpha beta : DWord) (vx vy : Vec4) : Vec4 :=
  fun i => axpbyNeon alpha beta (vx i) (vy i)

def axpbyMemNeon (src : Memory) (alpha beta : DWord) :
    Nat → Nat → Nat → Nat → Memory → Memory
  | 0, _, _, _, mem => mem
  | n + 1, pd, px, py, mem =>
    let out := axpbyVec4 alpha beta (loadVec4 src px) (loadVec4 src py)
    axpbyMemNeon src alpha beta n (pd + 16) (px + 16) (py + 16) (storeVec4 mem pd out)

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

private theorem axpbyMemNeon_outside (src : Memory) (alpha beta : DWord) :
    ∀ n pd px py m p,
      (p < pd ∨ pd + 16 * n ≤ p) →
      axpbyMemNeon src alpha beta n pd px py m p = m p
  | 0, _, _, _, _, _, _ => rfl
  | n + 1, pd, px, py, m, p, hp => by
    simp only [axpbyMemNeon]
    rw [axpbyMemNeon_outside src alpha beta n (pd + 16) (px + 16) (py + 16) _ p (by omega)]
    rw [storeVec4_outside _ pd p _ (by omega)]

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

private theorem axpbyMemNeon_read (src : Memory) (alpha beta : DWord) :
    ∀ n pd px py m,
      ∀ k < n, ∀ i : Fin 4,
        loadVec4 (axpbyMemNeon src alpha beta n pd px py m) (pd + 16 * k) i =
          axpbyNeon alpha beta (loadVec4 src (px + 16 * k) i) (loadVec4 src (py + 16 * k) i)
  | 0, _, _, _, _, _, hk, _ => by omega
  | n + 1, pd, px, py, m, 0, _, i => by
    simp only [axpbyMemNeon, Nat.mul_zero, Nat.add_zero]
    have hreg : ∀ p, pd ≤ p → p < pd + 16 →
        axpbyMemNeon src alpha beta n (pd + 16) (px + 16) (py + 16)
          (storeVec4 m pd (axpbyVec4 alpha beta (loadVec4 src px) (loadVec4 src py))) p =
        storeVec4 m pd (axpbyVec4 alpha beta (loadVec4 src px) (loadVec4 src py)) p :=
      fun p h1 h2 => axpbyMemNeon_outside src alpha beta n _ _ _ _ p (by omega)
    rw [loadVec4_eq_of_region hreg, loadVec4_storeVec4_same]; rfl
  | n + 1, pd, px, py, m, k + 1, hk, i => by
    simp only [axpbyMemNeon]
    have h0 : pd + 16 * (k + 1) = (pd + 16) + 16 * k := by omega
    have h1 : px + 16 * (k + 1) = (px + 16) + 16 * k := by omega
    have h2 : py + 16 * (k + 1) = (py + 16) + 16 * k := by omega
    rw [h0, h1, h2]
    exact axpbyMemNeon_read src alpha beta n (pd + 16) (px + 16) (py + 16) _ k (by omega) i

private theorem add16_toNat (a : QWord) (h : a.toNat + 16 < 2 ^ 64) :
    (a + BitVec.ofNat 64 16).toNat = a.toNat + 16 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem sub1_toNat (k : Nat) (_hk : k + 1 < 2 ^ 64) :
    BitVec.ofNat 64 (k + 1) - BitVec.ofNat 64 1 = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem loop_step_summary (s : State) (alpha beta : DWord)
    (hv2 : s.v v2 = fun _ => alpha)
    (hv3 : s.v v3 = fun _ => beta) :
    let e := eval s opsLoop
    let out := axpbyVec4 alpha beta (loadVec4 s.mem (s.x x1).toNat) (loadVec4 s.mem (s.x x2).toNat)
    e.x x0 = s.x x0 + BitVec.ofNat 64 16 ∧
    e.x x1 = s.x x1 + BitVec.ofNat 64 16 ∧
    e.x x2 = s.x x2 + BitVec.ofNat 64 16 ∧
    e.x x3 = s.x x3 - BitVec.ofNat 64 1 ∧
    (∀ r : XReg, r ≠ x0 → r ≠ x1 → r ≠ x2 → r ≠ x3 → e.x r = s.x r) ∧
    e.v v2 = (fun _ => alpha) ∧
    e.v v3 = (fun _ => beta) ∧
    e.mem = storeVec4 s.mem (s.x x0).toNat out ∧
    e.zf = (s.x x3 - BitVec.ofNat 64 1 == 0#64) := by
  dsimp only
  simp only [opsLoop, eval, List.foldl_cons, List.foldl_nil, step, State.setV, State.setX]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [x0, x1, x2, x3]
  · simp [x0, x1, x2, x3]
  · simp [x0, x1, x2, x3]
  · simp [x0, x1, x2, x3]
  · intro r hr0 hr1 hr2 hr3
    have h0 : r ≠ 0 := hr0; have h1 : r ≠ 1 := hr1
    simp [h0, h1, hr2, hr3]
  · have h2 : s.v 2 = fun _ => alpha := hv2; simp [v0, v1, v2, h2]
  · have h3 : s.v 3 = fun _ => beta  := hv3; simp [v0, v1, v3, h3]
  · have h2 : s.v 2 = fun _ => alpha := hv2
    have h3 : s.v 3 = fun _ => beta  := hv3
    simp [x0, x1, x2, v0, v1, v2, v3, h2, h3]; rfl
  · simp [x0, x1, x2, x3]

private theorem loop_run (src : Memory) (alpha beta : DWord) :
    ∀ k (s : State),
      k > 0 → k < 2 ^ 64 →
      s.x x3 = BitVec.ofNat 64 k →
      s.v v2 = (fun _ => alpha) →
      s.v v3 = (fun _ => beta) →
      (s.x x0).toNat + 16 * k < 2 ^ 64 →
      (s.x x1).toNat + 16 * k < 2 ^ 64 →
      (s.x x2).toNat + 16 * k < 2 ^ 64 →
      (∀ p, (s.x x1).toNat ≤ p → p < (s.x x1).toNat + 16 * k → s.mem p = src p) →
      (∀ p, (s.x x2).toNat ≤ p → p < (s.x x2).toNat + 16 * k → s.mem p = src p) →
      ((s.x x0).toNat + 16 * k ≤ (s.x x1).toNat ∨ (s.x x1).toNat + 16 * k ≤ (s.x x0).toNat) →
      ((s.x x0).toNat + 16 * k ≤ (s.x x2).toNat ∨ (s.x x2).toNat + 16 * k ≤ (s.x x0).toNat) →
      ∃ sFinal,
        Run bytes 12 s sFinal ∧
        (∀ r : XReg, r ≠ x0 → r ≠ x1 → r ≠ x2 → r ≠ x3 → sFinal.x r = s.x r) ∧
        sFinal.mem = axpbyMemNeon src alpha beta k
          (s.x x0).toNat (s.x x1).toNat (s.x x2).toNat s.mem
  | 0, _, hk, _, _, _, _, _, _, _, _, _, _, _ => by omega
  | 1, s, _, _, hx3, hv2, hv3, _, _, _, hm1, hm2, _, _ => by
    have hsum := loop_step_summary s alpha beta hv2 hv3
    generalize he : eval s opsLoop = e at hsum
    obtain ⟨_, _, _, _, hrx, _, _, hmem, hzf⟩ := hsum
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
  | k + 2, s, _, hk, hx3, hv2, hv3, h0b, h1b, h2b, hm1, hm2, hd01, hd02 => by
    have hsum := loop_step_summary s alpha beta hv2 hv3
    generalize he : eval s opsLoop = e at hsum
    obtain ⟨he0, he1, he2, he3, hrx, hev2, hev3, hmem, hzf⟩ := hsum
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
      loop_run src alpha beta (k + 1) e (by omega) (by omega) (by rw [he3, hsub]) hev2 hev3
        (by rw [hn0]; omega) (by rw [hn1]; omega) (by rw [hn2]; omega)
        hm1' hm2' (by rw [hn0, hn1]; omega) (by rw [hn0, hn2]; omega)
    refine ⟨sFinal, ?_, ?_, ?_⟩
    · apply Run.bne decode_loop
      rw [he]; simp only [hzfF, Bool.not_false, ↓reduceIte]
      exact hrun
    · intro r a0 a1 a2 a3; rw [hrx' r a0 a1 a2 a3, hrx r a0 a1 a2 a3]
    · rw [hmem', hn0, hn1, hn2, hmem, h1, h2]; rfl

theorem neon_axpby_correct (s : State) (n : Nat)
    (hn   : n < 2 ^ 64)
    (hx3  : s.x x3 = BitVec.ofNat 64 n)
    (h0b  : (s.x x0).toNat + 16 * n < 2 ^ 64)
    (h1b  : (s.x x1).toNat + 16 * n < 2 ^ 64)
    (h2b  : (s.x x2).toNat + 16 * n < 2 ^ 64)
    (hd01 : (s.x x0).toNat + 16 * n ≤ (s.x x1).toNat ∨ (s.x x1).toNat + 16 * n ≤ (s.x x0).toNat)
    (hd02 : (s.x x0).toNat + 16 * n ≤ (s.x x2).toNat ∨ (s.x x2).toNat + 16 * n ≤ (s.x x0).toNat) :
    let alpha := s.v v0 ⟨0, by decide⟩
    let beta  := s.v v1 ⟨0, by decide⟩
    ∃ sFinal,
      Run bytes 0 s sFinal ∧
      (∀ r : XReg, r ≠ x0 → r ≠ x1 → r ≠ x2 → r ≠ x3 → sFinal.x r = s.x r) ∧
      (∀ k < n, ∀ i : Fin 4,
        loadVec4 sFinal.mem ((s.x x0).toNat + 16 * k) i =
          axpbyNeon alpha beta
            (loadVec4 s.mem ((s.x x1).toNat + 16 * k) i)
            (loadVec4 s.mem ((s.x x2).toNat + 16 * k) i)) ∧
      (∀ p, (p < (s.x x0).toNat ∨ (s.x x0).toNat + 16 * n ≤ p) →
        sFinal.mem p = s.mem p) := by
  dsimp only
  let alpha := s.v v0 ⟨0, by decide⟩
  let beta  := s.v v1 ⟨0, by decide⟩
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
    let sPre := eval s opsPre
    have hpre_x : ∀ r, sPre.x r = s.x r := fun r => by
      simp [sPre, opsPre, eval, step, State.setV]
    have hpre_mem : sPre.mem = s.mem := by
      simp [sPre, opsPre, eval, step, State.setV]
    have hpre_v2 : sPre.v v2 = (fun _ => alpha) := by
      funext i; simp [sPre, opsPre, eval, step, State.setV, v0, v1, v2, v3, alpha]
    have hpre_v3 : sPre.v v3 = (fun _ => beta) := by
      funext i; simp [sPre, opsPre, eval, step, State.setV, v0, v1, v2, v3, beta]
    have hsum := loop_step_summary sPre alpha beta hpre_v2 hpre_v3
    have heval_app : eval s (opsPre ++ opsLoop) = eval sPre opsLoop := by
      simp only [eval, List.foldl_append, sPre]
    cases m with
    | zero =>
      generalize he : eval sPre opsLoop = e at hsum
      obtain ⟨_, _, _, _, hrx, _, _, hmem, hzf⟩ := hsum
      have hzfT : e.zf = true := by rw [hzf, hpre_x x3, hx3]; decide
      refine ⟨e, ?_, ?_, ?_, ?_⟩
      · apply Run.cbz decode_entry
        simp only [eval, List.foldl_nil, hcbz, Bool.false_eq_true, ↓reduceIte]
        apply Run.bne decode_pre
        rw [heval_app, he]; simp only [hzfT, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact Run.ret decode_done
      · intro r a0 a1 a2 a3; rw [hrx r a0 a1 a2 a3, hpre_x]
      · intro k hk i
        have hk0 : k = 0 := by omega
        subst hk0; simp only [Nat.mul_zero, Nat.add_zero]
        rw [hmem, hpre_mem, hpre_x x0, hpre_x x1, hpre_x x2, loadVec4_storeVec4_same]; rfl
      · intro p hp
        rw [hmem, hpre_mem, hpre_x x0, storeVec4_outside _ _ p _ (by omega)]
    | succ m' =>
      generalize he : eval sPre opsLoop = e at hsum
      obtain ⟨he0, he1, he2, he3, hrx, hev2, hev3, hmem, hzf⟩ := hsum
      have hsub : sPre.x x3 - BitVec.ofNat 64 1 = BitVec.ofNat 64 (m' + 1) := by
        rw [hpre_x x3, hx3]; exact sub1_toNat (m' + 1) hn
      have hzfF : e.zf = false := by
        rw [hzf, hsub]; simp only [beq_eq_false_iff_ne, ne_eq]
        intro h0; have htn := congrArg BitVec.toNat h0; simp only [BitVec.toNat_ofNat] at htn; omega
      have hn0 : (e.x x0).toNat = (s.x x0).toNat + 16 := by
        rw [he0, hpre_x x0]; exact add16_toNat _ (by omega)
      have hn1 : (e.x x1).toNat = (s.x x1).toNat + 16 := by
        rw [he1, hpre_x x1]; exact add16_toNat _ (by omega)
      have hn2 : (e.x x2).toNat = (s.x x2).toNat + 16 := by
        rw [he2, hpre_x x2]; exact add16_toNat _ (by omega)
      have hm1' : ∀ p, (e.x x1).toNat ≤ p → p < (e.x x1).toNat + 16 * (m' + 1) → e.mem p = s.mem p := by
        intro p a b; rw [hmem, hpre_mem, hpre_x x0, storeVec4_outside _ _ p _ (by rw [hn1] at a b; omega)]
      have hm2' : ∀ p, (e.x x2).toNat ≤ p → p < (e.x x2).toNat + 16 * (m' + 1) → e.mem p = s.mem p := by
        intro p a b; rw [hmem, hpre_mem, hpre_x x0, storeVec4_outside _ _ p _ (by rw [hn2] at a b; omega)]
      obtain ⟨sFinal, hrun12, hrx', hmem'⟩ :=
        loop_run s.mem alpha beta (m' + 1) e (by omega) (by omega) (by rw [he3, hsub]) hev2 hev3
          (by rw [hn0]; omega) (by rw [hn1]; omega) (by rw [hn2]; omega)
          hm1' hm2' (by rw [hn0, hn1]; omega) (by rw [hn0, hn2]; omega)
      have hmem_full : sFinal.mem = axpbyMemNeon s.mem alpha beta (m' + 2)
          (s.x x0).toNat (s.x x1).toNat (s.x x2).toNat s.mem := by
        rw [hmem', hn0, hn1, hn2, hmem, hpre_mem, hpre_x x0, hpre_x x1, hpre_x x2]; rfl
      refine ⟨sFinal, ?_, ?_, ?_, ?_⟩
      · apply Run.cbz decode_entry
        simp only [eval, List.foldl_nil, hcbz, Bool.false_eq_true, ↓reduceIte]
        apply Run.bne decode_pre
        rw [heval_app, he]; simp only [hzfF, Bool.not_false, ↓reduceIte]
        exact hrun12
      · intro r a0 a1 a2 a3; rw [hrx' r a0 a1 a2 a3, hrx r a0 a1 a2 a3, hpre_x]
      · intro k hk i; rw [hmem_full]; exact axpbyMemNeon_read s.mem alpha beta (m' + 2) _ _ _ s.mem k hk i
      · intro p hp; rw [hmem_full]; exact axpbyMemNeon_outside s.mem alpha beta (m' + 2) _ _ _ s.mem p hp

theorem neon_axpby_eq_avx512 (alpha beta x y : DWord)
    (ha : EFTDot2NEON.isFinite32 alpha) (hb : EFTDot2NEON.isFinite32 beta)
    (hx : EFTDot2NEON.isFinite32 x)     (hy : EFTDot2NEON.isFinite32 y)
    (h1 : EFTDot2NEON.isFinite32 (fmul32 alpha x))
    (h2 : EFTDot2NEON.isFinite32 (fmul32 beta y)) :
    axpbyNeon alpha beta x y = AsIf.X86.AXPBY.axpbyX86 alpha beta x y := by
  unfold axpbyNeon AsIf.X86.AXPBY.axpbyX86
  have m1 := EFTDot2NEON.fmul32_eq_x86 alpha x ha hx
  have m2 := EFTDot2NEON.fmul32_eq_x86 beta y hb hy
  have a0 := EFTDot2NEON.fadd32_eq_x86 (fmul32 alpha x) (fmul32 beta y) h1 h2
  simp only [AsIf.X86.ISA.fpBin32] at m1 m2 a0
  rw [← m1, ← m2, ← a0]

end AsIf.AArch64.AXPBYNEON
