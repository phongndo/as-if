import AsIf.AArch64.EFTDot2NEON
import AsIf.X86.FFTBfly

/-!
End-to-end **Raw-Binary ARM64 NEON Cooley-Tukey Radix-2 FFT Butterfly Loop Verification**
(`AsIf.AArch64.FFTBflyNEON`) + **Cross-ISA Equivalence to Zen 5 AVX-512F**.

1. Decodes all 96 raw ARM64 ELF/Mach-O `.text` bytes of `as_if_fft_bfly_neon_loop`
   (`kernels/aarch64/fft_bfly_neon.S`, SHA-256 `720da6adb895489a...`) via
   `AsIf.AArch64.ISA.decodeAt`.
2. Proves arbitrary-`n` `ISA.Run` termination, AAPCS64 callee-saved register
   preservation (`x19..x30` AND `v8..v15` — using `v16` as scratch!), full memory
   frame isolation outside `[ar..ar+16n) ∪ [ai..ai+16n) ∪ [br..br+16n) ∪ [bi..bi+16n)`,
   and **`fft_bfly_neon_loop_correct`**.
3. Proves **`neon_fft_bfly_eq_avx512`**: bit-for-bit identical 4-component complex
   butterfly output to the 124-byte x86-64 AVX-512F binary (`AsIf.X86.FFTBfly.fftBflyX86`)!
-/

namespace AsIf.AArch64.FFTBflyNEON

open AsIf AsIf.AArch64.ISA

/-- Exact 96-byte `.text` of `as_if_fft_bfly_neon_loop` (`kernels/aarch64/fft_bfly_neon.S`,
SHA-256 `720da6adb895489a5e8cbe07c07fcb59b1d68ed095222ca8a95c36715abc39c2`). -/
def bytes : List Byte :=
  [ 0xe6, 0x02, 0x00, 0xb4, 0x00, 0x00, 0xc0, 0x3d,
    0x21, 0x00, 0xc0, 0x3d, 0x42, 0x00, 0xc0, 0x3d,
    0x63, 0x00, 0xc0, 0x3d, 0x84, 0x04, 0xc1, 0x3c,
    0xa5, 0x04, 0xc1, 0x3c, 0x46, 0xdc, 0x24, 0x6e,
    0x67, 0xdc, 0x25, 0x6e, 0xc6, 0xd4, 0xa7, 0x4e,
    0x47, 0xdc, 0x25, 0x6e, 0x70, 0xdc, 0x24, 0x6e,
    0xe7, 0xd4, 0x30, 0x4e, 0x02, 0xd4, 0x26, 0x4e,
    0x00, 0xd4, 0xa6, 0x4e, 0x23, 0xd4, 0x27, 0x4e,
    0x21, 0xd4, 0xa7, 0x4e, 0x02, 0x04, 0x81, 0x3c,
    0x23, 0x04, 0x81, 0x3c, 0x40, 0x04, 0x81, 0x3c,
    0x61, 0x04, 0x81, 0x3c, 0xc6, 0x04, 0x00, 0xf1,
    0x61, 0xfd, 0xff, 0x54, 0xc0, 0x03, 0x5f, 0xd6 ]

private abbrev x0 : XReg := ⟨0, by decide⟩
private abbrev x1 : XReg := ⟨1, by decide⟩
private abbrev x2 : XReg := ⟨2, by decide⟩
private abbrev x3 : XReg := ⟨3, by decide⟩
private abbrev x4 : XReg := ⟨4, by decide⟩
private abbrev x5 : XReg := ⟨5, by decide⟩
private abbrev x6 : XReg := ⟨6, by decide⟩
private abbrev v0  : VReg := ⟨0, by decide⟩
private abbrev v1  : VReg := ⟨1, by decide⟩
private abbrev v2  : VReg := ⟨2, by decide⟩
private abbrev v3  : VReg := ⟨3, by decide⟩
private abbrev v4  : VReg := ⟨4, by decide⟩
private abbrev v5  : VReg := ⟨5, by decide⟩
private abbrev v6  : VReg := ⟨6, by decide⟩
private abbrev v7  : VReg := ⟨7, by decide⟩
private abbrev v16 : VReg := ⟨16, by decide⟩

private def opsLoop : List Instr :=
  [ .ldrQ v0 x0,
    .ldrQ v1 x1,
    .ldrQ v2 x2,
    .ldrQ v3 x3,
    .ldrQPost16 v4 x4,
    .ldrQPost16 v5 x5,
    .fmul4s v6 v2 v4,
    .fmul4s v7 v3 v5,
    .fsub4s v6 v6 v7,
    .fmul4s v7 v2 v5,
    .fmul4s v16 v3 v4,
    .fadd4s v7 v7 v16,
    .fadd4s v2 v0 v6,
    .fsub4s v0 v0 v6,
    .fadd4s v3 v1 v7,
    .fsub4s v1 v1 v7,
    .strQPost16 v2 x0,
    .strQPost16 v3 x1,
    .strQPost16 v0 x2,
    .strQPost16 v1 x3,
    .subsX1 x6 x6 ]

theorem decode_entry : decodeAt bytes 0  = some ([],      .cbz x6 92 4) := by decide +kernel
theorem decode_loop  : decodeAt bytes 4  = some (opsLoop, .bne 4 92) := by decide +kernel
theorem decode_done  : decodeAt bytes 92 = some ([],      .ret) := by decide +kernel

/-- Strictly unfused ARM64 NEON Cooley-Tukey radix-2 butterfly lane. -/
def fftBflyNeon (ar ai br bi wr wi : DWord) : (DWord × DWord) × (DWord × DWord) :=
  let tr := fsub32 (fmul32 br wr) (fmul32 bi wi)
  let ti := fadd32 (fmul32 br wi) (fmul32 bi wr)
  ((fadd32 ar tr, fadd32 ai ti), (fsub32 ar tr, fsub32 ai ti))

def fftBflyVec4Neon (vAr vAi vBr vBi vWr vWi : Vec4) : (Vec4 × Vec4) × (Vec4 × Vec4) :=
  ((fun i => (fftBflyNeon (vAr i) (vAi i) (vBr i) (vBi i) (vWr i) (vWi i)).1.1,
    fun i => (fftBflyNeon (vAr i) (vAi i) (vBr i) (vBi i) (vWr i) (vWi i)).1.2),
   (fun i => (fftBflyNeon (vAr i) (vAi i) (vBr i) (vBi i) (vWr i) (vWi i)).2.1,
    fun i => (fftBflyNeon (vAr i) (vAi i) (vBr i) (vBi i) (vWr i) (vWi i)).2.2))

def store4 (m : Memory) (p0 p1 p2 p3 : Nat) (res : (Vec4 × Vec4) × (Vec4 × Vec4)) : Memory :=
  storeVec4 (storeVec4 (storeVec4 (storeVec4 m p0 res.1.1) p1 res.1.2) p2 res.2.1) p3 res.2.2

/-- Pure functional memory transformation for `n` in-place 4-float FFT butterflies. -/
def fftBflyMemNeon (src : Memory) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Memory → Memory
  | 0, _, _, _, _, _, _, m => m
  | n + 1, p0, p1, p2, p3, p4, p5, m =>
    let res := fftBflyVec4Neon (loadVec4 src p0) (loadVec4 src p1) (loadVec4 src p2)
                               (loadVec4 src p3) (loadVec4 src p4) (loadVec4 src p5)
    fftBflyMemNeon src n (p0 + 16) (p1 + 16) (p2 + 16) (p3 + 16) (p4 + 16) (p5 + 16)
      (store4 m p0 p1 p2 p3 res)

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

private theorem store4_outside (m : Memory) (p0 p1 p2 p3 p : Nat) (res : (Vec4 × Vec4) × (Vec4 × Vec4))
    (h0 : p < p0 ∨ p0 + 16 ≤ p) (h1 : p < p1 ∨ p1 + 16 ≤ p)
    (h2 : p < p2 ∨ p2 + 16 ≤ p) (h3 : p < p3 ∨ p3 + 16 ≤ p) :
    store4 m p0 p1 p2 p3 res p = m p := by
  unfold store4
  rw [storeVec4_outside _ p3 p _ h3, storeVec4_outside _ p2 p _ h2,
      storeVec4_outside _ p1 p _ h1, storeVec4_outside _ p0 p _ h0]

private theorem fftBflyMemNeon_outside (src : Memory) :
    ∀ n p0 p1 p2 p3 p4 p5 m p,
      (p < p0 ∨ p0 + 16 * n ≤ p) → (p < p1 ∨ p1 + 16 * n ≤ p) →
      (p < p2 ∨ p2 + 16 * n ≤ p) → (p < p3 ∨ p3 + 16 * n ≤ p) →
      fftBflyMemNeon src n p0 p1 p2 p3 p4 p5 m p = m p
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | n + 1, p0, p1, p2, p3, p4, p5, m, p, hp0, hp1, hp2, hp3 => by
    simp only [fftBflyMemNeon]
    rw [fftBflyMemNeon_outside src n (p0 + 16) (p1 + 16) (p2 + 16) (p3 + 16) (p4 + 16) (p5 + 16) _ p
          (by omega) (by omega) (by omega) (by omega)]
    exact store4_outside m p0 p1 p2 p3 p _ (by omega) (by omega) (by omega) (by omega)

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

private theorem fftBflyMemNeon_read (src : Memory) :
    ∀ n p0 p1 p2 p3 p4 p5 m,
      (p0 + 16 * n ≤ p1 ∨ p1 + 16 * n ≤ p0) →
      (p0 + 16 * n ≤ p2 ∨ p2 + 16 * n ≤ p0) →
      (p0 + 16 * n ≤ p3 ∨ p3 + 16 * n ≤ p0) →
      (p1 + 16 * n ≤ p2 ∨ p2 + 16 * n ≤ p1) →
      (p1 + 16 * n ≤ p3 ∨ p3 + 16 * n ≤ p1) →
      (p2 + 16 * n ≤ p3 ∨ p3 + 16 * n ≤ p2) →
      ∀ k < n, ∀ i : Fin 4,
        let res := fftBflyNeon
          (loadVec4 src (p0 + 16 * k) i) (loadVec4 src (p1 + 16 * k) i)
          (loadVec4 src (p2 + 16 * k) i) (loadVec4 src (p3 + 16 * k) i)
          (loadVec4 src (p4 + 16 * k) i) (loadVec4 src (p5 + 16 * k) i)
        loadVec4 (fftBflyMemNeon src n p0 p1 p2 p3 p4 p5 m) (p0 + 16 * k) i = res.1.1 ∧
        loadVec4 (fftBflyMemNeon src n p0 p1 p2 p3 p4 p5 m) (p1 + 16 * k) i = res.1.2 ∧
        loadVec4 (fftBflyMemNeon src n p0 p1 p2 p3 p4 p5 m) (p2 + 16 * k) i = res.2.1 ∧
        loadVec4 (fftBflyMemNeon src n p0 p1 p2 p3 p4 p5 m) (p3 + 16 * k) i = res.2.2
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hk, _ => by omega
  | n + 1, p0, p1, p2, p3, p4, p5, m, hd01, hd02, hd03, hd12, hd13, hd23, 0, _, i => by
    simp only [fftBflyMemNeon, Nat.mul_zero, Nat.add_zero]
    have hreg : ∀ b, (b = p0 ∨ b = p1 ∨ b = p2 ∨ b = p3) → ∀ p, b ≤ p → p < b + 16 →
        fftBflyMemNeon src n (p0 + 16) (p1 + 16) (p2 + 16) (p3 + 16) (p4 + 16) (p5 + 16)
          (store4 m p0 p1 p2 p3 (fftBflyVec4Neon (loadVec4 src p0) (loadVec4 src p1) (loadVec4 src p2)
            (loadVec4 src p3) (loadVec4 src p4) (loadVec4 src p5))) p =
        store4 m p0 p1 p2 p3 (fftBflyVec4Neon (loadVec4 src p0) (loadVec4 src p1) (loadVec4 src p2)
          (loadVec4 src p3) (loadVec4 src p4) (loadVec4 src p5)) p := by
      intro b hb p hp1 hp2
      apply fftBflyMemNeon_outside
      · rcases hb with rfl | rfl | rfl | rfl <;> omega
      · rcases hb with rfl | rfl | rfl | rfl <;> omega
      · rcases hb with rfl | rfl | rfl | rfl <;> omega
      · rcases hb with rfl | rfl | rfl | rfl <;> omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [loadVec4_eq_of_region (hreg p0 (Or.inl rfl))]
      unfold store4
      rw [loadVec4_storeVec4_disjoint _ _ (by omega), loadVec4_storeVec4_disjoint _ _ (by omega),
          loadVec4_storeVec4_disjoint _ _ (by omega), loadVec4_storeVec4_same]; rfl
    · rw [loadVec4_eq_of_region (hreg p1 (Or.inr (Or.inl rfl)))]
      unfold store4
      rw [loadVec4_storeVec4_disjoint _ _ (by omega), loadVec4_storeVec4_disjoint _ _ (by omega),
          loadVec4_storeVec4_same]; rfl
    · rw [loadVec4_eq_of_region (hreg p2 (Or.inr (Or.inr (Or.inl rfl))))]
      unfold store4
      rw [loadVec4_storeVec4_disjoint _ _ (by omega), loadVec4_storeVec4_same]; rfl
    · rw [loadVec4_eq_of_region (hreg p3 (Or.inr (Or.inr (Or.inr rfl))))]
      unfold store4
      rw [loadVec4_storeVec4_same]; rfl
  | n + 1, p0, p1, p2, p3, p4, p5, m, hd01, hd02, hd03, hd12, hd13, hd23, k + 1, _hk, i => by
    simp only [fftBflyMemNeon]
    have h := fftBflyMemNeon_read src n (p0 + 16) (p1 + 16) (p2 + 16) (p3 + 16) (p4 + 16) (p5 + 16)
      (store4 m p0 p1 p2 p3 (fftBflyVec4Neon (loadVec4 src p0) (loadVec4 src p1) (loadVec4 src p2)
        (loadVec4 src p3) (loadVec4 src p4) (loadVec4 src p5)))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) k (by omega) i
    simpa [Nat.mul_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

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
    let res := fftBflyVec4Neon (loadVec4 s.mem (s.x x0).toNat) (loadVec4 s.mem (s.x x1).toNat)
                               (loadVec4 s.mem (s.x x2).toNat) (loadVec4 s.mem (s.x x3).toNat)
                               (loadVec4 s.mem (s.x x4).toNat) (loadVec4 s.mem (s.x x5).toNat)
    e.x x0 = s.x x0 + BitVec.ofNat 64 16 ∧
    e.x x1 = s.x x1 + BitVec.ofNat 64 16 ∧
    e.x x2 = s.x x2 + BitVec.ofNat 64 16 ∧
    e.x x3 = s.x x3 + BitVec.ofNat 64 16 ∧
    e.x x4 = s.x x4 + BitVec.ofNat 64 16 ∧
    e.x x5 = s.x x5 + BitVec.ofNat 64 16 ∧
    e.x x6 = s.x x6 - BitVec.ofNat 64 1 ∧
    (∀ r : XReg, r ≠ x0 → r ≠ x1 → r ≠ x2 → r ≠ x3 → r ≠ x4 → r ≠ x5 → r ≠ x6 → e.x r = s.x r) ∧
    (∀ r : VReg, 8 ≤ r.val → r.val ≤ 15 → e.v r = s.v r) ∧
    e.mem = store4 s.mem (s.x x0).toNat (s.x x1).toNat (s.x x2).toNat (s.x x3).toNat res ∧
    e.zf = (s.x x6 - BitVec.ofNat 64 1 == 0#64) := by
  dsimp only
  simp only [opsLoop, eval, List.foldl_cons, List.foldl_nil, step, State.setV, State.setX]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [x0, x1, x2, x3, x4, x5, x6]
  · simp [x0, x1, x2, x3, x4, x5, x6]
  · simp [x0, x1, x2, x3, x4, x5, x6]
  · simp [x0, x1, x2, x3, x4, x5, x6]
  · simp [x0, x1, x2, x3, x4, x5, x6]
  · simp [x0, x1, x2, x3, x4, x5, x6]
  · simp [x0, x1, x2, x3, x4, x5, x6]
  · intro r hr0 hr1 hr2 hr3 hr4 hr5 hr6
    have h0 : r ≠ 0 := hr0; have h1 : r ≠ 1 := hr1
    simp [h0, h1, hr2, hr3, hr4, hr5, hr6]
  · intro r hrLo hrHi
    have h0 : r ≠ 0 := by intro h; subst h; simp at hrLo
    have h1 : r ≠ 1 := by intro h; subst h; simp at hrLo
    have h2 : r ≠ v2 := by intro h; subst h; simp at hrLo
    have h3 : r ≠ v3 := by intro h; subst h; simp at hrLo
    have h4 : r ≠ v4 := by intro h; subst h; simp at hrLo
    have h5 : r ≠ v5 := by intro h; subst h; simp at hrLo
    have h6 : r ≠ v6 := by intro h; subst h; simp at hrLo
    have h7 : r ≠ v7 := by intro h; subst h; simp at hrLo
    have h16 : r ≠ v16 := by intro h; subst h; simp at hrHi
    simp [h0, h1, h2, h3, h4, h5, h6, h7, h16]
  · simp [store4, x0, x1, x2, x3, x4, x5, v0, v1, v2, v3, v4, v5, v6, v7, v16,
          fftBflyVec4Neon, fftBflyNeon]
  · simp [x0, x1, x2, x3, x4, x5, x6]

/-- Pairwise disjointness bundle for the 4 in-place buffers `(ar, ai, br, bi)` and 2 read-only
twiddle tables `(wr, wi)` over `k` 16-byte chunks. -/
structure Disj6 (p0 p1 p2 p3 p4 p5 k : Nat) : Prop where
  d01 : p0 + 16 * k ≤ p1 ∨ p1 + 16 * k ≤ p0
  d02 : p0 + 16 * k ≤ p2 ∨ p2 + 16 * k ≤ p0
  d03 : p0 + 16 * k ≤ p3 ∨ p3 + 16 * k ≤ p0
  d12 : p1 + 16 * k ≤ p2 ∨ p2 + 16 * k ≤ p1
  d13 : p1 + 16 * k ≤ p3 ∨ p3 + 16 * k ≤ p1
  d23 : p2 + 16 * k ≤ p3 ∨ p3 + 16 * k ≤ p2
  d04 : p0 + 16 * k ≤ p4 ∨ p4 + 16 * k ≤ p0
  d05 : p0 + 16 * k ≤ p5 ∨ p5 + 16 * k ≤ p0
  d14 : p1 + 16 * k ≤ p4 ∨ p4 + 16 * k ≤ p1
  d15 : p1 + 16 * k ≤ p5 ∨ p5 + 16 * k ≤ p1
  d24 : p2 + 16 * k ≤ p4 ∨ p4 + 16 * k ≤ p2
  d25 : p2 + 16 * k ≤ p5 ∨ p5 + 16 * k ≤ p2
  d34 : p3 + 16 * k ≤ p4 ∨ p4 + 16 * k ≤ p3
  d35 : p3 + 16 * k ≤ p5 ∨ p5 + 16 * k ≤ p3

private theorem disj6_step {p0 p1 p2 p3 p4 p5 k : Nat}
    (h : Disj6 p0 p1 p2 p3 p4 p5 (k + 2)) :
    Disj6 (p0 + 16) (p1 + 16) (p2 + 16) (p3 + 16) (p4 + 16) (p5 + 16) (k + 1) :=
  ⟨by have := h.d01; omega, by have := h.d02; omega, by have := h.d03; omega,
   by have := h.d12; omega, by have := h.d13; omega, by have := h.d23; omega,
   by have := h.d04; omega, by have := h.d05; omega, by have := h.d14; omega,
   by have := h.d15; omega, by have := h.d24; omega, by have := h.d25; omega,
   by have := h.d34; omega, by have := h.d35; omega⟩

private theorem loop_run (src : Memory) :
    ∀ (k : Nat) (s : State),
      k > 0 → k < 2 ^ 64 →
      s.x x6 = BitVec.ofNat 64 k →
      (s.x x0).toNat + 16 * k < 2 ^ 64 → (s.x x1).toNat + 16 * k < 2 ^ 64 →
      (s.x x2).toNat + 16 * k < 2 ^ 64 → (s.x x3).toNat + 16 * k < 2 ^ 64 →
      (s.x x4).toNat + 16 * k < 2 ^ 64 → (s.x x5).toNat + 16 * k < 2 ^ 64 →
      (∀ p, (s.x x0).toNat ≤ p → p < (s.x x0).toNat + 16 * k → s.mem p = src p) →
      (∀ p, (s.x x1).toNat ≤ p → p < (s.x x1).toNat + 16 * k → s.mem p = src p) →
      (∀ p, (s.x x2).toNat ≤ p → p < (s.x x2).toNat + 16 * k → s.mem p = src p) →
      (∀ p, (s.x x3).toNat ≤ p → p < (s.x x3).toNat + 16 * k → s.mem p = src p) →
      (∀ p, (s.x x4).toNat ≤ p → p < (s.x x4).toNat + 16 * k → s.mem p = src p) →
      (∀ p, (s.x x5).toNat ≤ p → p < (s.x x5).toNat + 16 * k → s.mem p = src p) →
      Disj6 (s.x x0).toNat (s.x x1).toNat (s.x x2).toNat (s.x x3).toNat (s.x x4).toNat (s.x x5).toNat k →
      ∃ sFinal,
        Run bytes 4 s sFinal ∧
        (∀ r : XReg, r ≠ x0 → r ≠ x1 → r ≠ x2 → r ≠ x3 → r ≠ x4 → r ≠ x5 → r ≠ x6 → sFinal.x r = s.x r) ∧
        (∀ r : VReg, 8 ≤ r.val → r.val ≤ 15 → sFinal.v r = s.v r) ∧
        sFinal.mem = fftBflyMemNeon src k (s.x x0).toNat (s.x x1).toNat (s.x x2).toNat
                       (s.x x3).toNat (s.x x4).toNat (s.x x5).toNat s.mem
  | 0, _, hpos, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by omega
  | 1, s, _, _, hx6, _, _, _, _, _, _, hm0, hm1, hm2, hm3, hm4, hm5, _ => by
    have hsum := loop_step_summary s
    generalize he : eval s opsLoop = e at hsum
    rcases hsum with ⟨_, _, _, _, _, _, _, hreg, hvreg, hmem, hzf⟩
    have hzf_true : e.zf = true := by rw [hzf, hx6]; decide
    have h0_eq := loadVec4_eq_of_region (fun p h1 h2 => hm0 p h1 (by omega))
    have h1_eq := loadVec4_eq_of_region (fun p h1 h2 => hm1 p h1 (by omega))
    have h2_eq := loadVec4_eq_of_region (fun p h1 h2 => hm2 p h1 (by omega))
    have h3_eq := loadVec4_eq_of_region (fun p h1 h2 => hm3 p h1 (by omega))
    have h4_eq := loadVec4_eq_of_region (fun p h1 h2 => hm4 p h1 (by omega))
    have h5_eq := loadVec4_eq_of_region (fun p h1 h2 => hm5 p h1 (by omega))
    refine ⟨e, ?_, hreg, hvreg, ?_⟩
    · apply Run.bne decode_loop
      rw [he, hzf_true]
      exact Run.ret decode_done
    · simp only [fftBflyMemNeon]
      rw [hmem, h0_eq, h1_eq, h2_eq, h3_eq, h4_eq, h5_eq]
  | k + 2, s, _, hlt, hx6, h0b, h1b, h2b, h3b, h4b, h5b, hm0, hm1, hm2, hm3, hm4, hm5, hd => by
    have hsum := loop_step_summary s
    generalize he : eval s opsLoop = e at hsum
    rcases hsum with ⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6', hreg, hvreg, hmem, hzf⟩
    have hsub : s.x x6 - BitVec.ofNat 64 1 = BitVec.ofNat 64 (k + 1) := by
      rw [hx6]; exact sub1_toNat (k + 1) hlt
    have hzf_false : e.zf = false := by
      rw [hzf, hsub]
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro h0; have htn := congrArg BitVec.toNat h0; simp only [BitVec.toNat_ofNat] at htn; omega
    have h0_16 : (e.x x0).toNat = (s.x x0).toNat + 16 := by rw [hx0]; exact add16_toNat _ (by omega)
    have h1_16 : (e.x x1).toNat = (s.x x1).toNat + 16 := by rw [hx1]; exact add16_toNat _ (by omega)
    have h2_16 : (e.x x2).toNat = (s.x x2).toNat + 16 := by rw [hx2]; exact add16_toNat _ (by omega)
    have h3_16 : (e.x x3).toNat = (s.x x3).toNat + 16 := by rw [hx3]; exact add16_toNat _ (by omega)
    have h4_16 : (e.x x4).toNat = (s.x x4).toNat + 16 := by rw [hx4]; exact add16_toNat _ (by omega)
    have h5_16 : (e.x x5).toNat = (s.x x5).toNat + 16 := by rw [hx5]; exact add16_toNat _ (by omega)
    have h0_eq := loadVec4_eq_of_region (fun p h1 h2 => hm0 p h1 (by omega))
    have h1_eq := loadVec4_eq_of_region (fun p h1 h2 => hm1 p h1 (by omega))
    have h2_eq := loadVec4_eq_of_region (fun p h1 h2 => hm2 p h1 (by omega))
    have h3_eq := loadVec4_eq_of_region (fun p h1 h2 => hm3 p h1 (by omega))
    have h4_eq := loadVec4_eq_of_region (fun p h1 h2 => hm4 p h1 (by omega))
    have h5_eq := loadVec4_eq_of_region (fun p h1 h2 => hm5 p h1 (by omega))
    have hm0' : ∀ p, (e.x x0).toNat ≤ p → p < (e.x x0).toNat + 16 * (k + 1) → e.mem p = src p := by
      intro p ha hb; rw [h0_16] at ha hb
      rw [hmem, store4_outside _ _ _ _ _ p _ (by omega) (by have := hd.d01; omega) (by have := hd.d02; omega) (by have := hd.d03; omega)]
      exact hm0 p (by omega) (by omega)
    have hm1' : ∀ p, (e.x x1).toNat ≤ p → p < (e.x x1).toNat + 16 * (k + 1) → e.mem p = src p := by
      intro p ha hb; rw [h1_16] at ha hb
      rw [hmem, store4_outside _ _ _ _ _ p _ (by have := hd.d01; omega) (by omega) (by have := hd.d12; omega) (by have := hd.d13; omega)]
      exact hm1 p (by omega) (by omega)
    have hm2' : ∀ p, (e.x x2).toNat ≤ p → p < (e.x x2).toNat + 16 * (k + 1) → e.mem p = src p := by
      intro p ha hb; rw [h2_16] at ha hb
      rw [hmem, store4_outside _ _ _ _ _ p _ (by have := hd.d02; omega) (by have := hd.d12; omega) (by omega) (by have := hd.d23; omega)]
      exact hm2 p (by omega) (by omega)
    have hm3' : ∀ p, (e.x x3).toNat ≤ p → p < (e.x x3).toNat + 16 * (k + 1) → e.mem p = src p := by
      intro p ha hb; rw [h3_16] at ha hb
      rw [hmem, store4_outside _ _ _ _ _ p _ (by have := hd.d03; omega) (by have := hd.d13; omega) (by have := hd.d23; omega) (by omega)]
      exact hm3 p (by omega) (by omega)
    have hm4' : ∀ p, (e.x x4).toNat ≤ p → p < (e.x x4).toNat + 16 * (k + 1) → e.mem p = src p := by
      intro p ha hb; rw [h4_16] at ha hb
      rw [hmem, store4_outside _ _ _ _ _ p _ (by have := hd.d04; omega) (by have := hd.d14; omega) (by have := hd.d24; omega) (by have := hd.d34; omega)]
      exact hm4 p (by omega) (by omega)
    have hm5' : ∀ p, (e.x x5).toNat ≤ p → p < (e.x x5).toNat + 16 * (k + 1) → e.mem p = src p := by
      intro p ha hb; rw [h5_16] at ha hb
      rw [hmem, store4_outside _ _ _ _ _ p _ (by have := hd.d05; omega) (by have := hd.d15; omega) (by have := hd.d25; omega) (by have := hd.d35; omega)]
      exact hm5 p (by omega) (by omega)
    have hd' : Disj6 (e.x x0).toNat (e.x x1).toNat (e.x x2).toNat
                     (e.x x3).toNat (e.x x4).toNat (e.x x5).toNat (k + 1) := by
      rw [h0_16, h1_16, h2_16, h3_16, h4_16, h5_16]; exact disj6_step hd
    have hih := loop_run src (k + 1) e (by omega) (by omega)
      (by rw [hx6', hsub])
      (by rw [h0_16]; omega) (by rw [h1_16]; omega) (by rw [h2_16]; omega)
      (by rw [h3_16]; omega) (by rw [h4_16]; omega) (by rw [h5_16]; omega)
      hm0' hm1' hm2' hm3' hm4' hm5' hd'
    rcases hih with ⟨sFinal, hrun_ih, hreg_ih, hvreg_ih, hmem_ih⟩
    refine ⟨sFinal, ?_, ?_, ?_, ?_⟩
    · apply Run.bne decode_loop
      rw [he, hzf_false]
      exact hrun_ih
    · intro r hr0 hr1 hr2 hr3 hr4 hr5 hr6
      rw [hreg_ih r hr0 hr1 hr2 hr3 hr4 hr5 hr6]; exact hreg r hr0 hr1 hr2 hr3 hr4 hr5 hr6
    · intro r hrLo hrHi
      rw [hvreg_ih r hrLo hrHi]; exact hvreg r hrLo hrHi
    · rw [hmem_ih, h0_16, h1_16, h2_16, h3_16, h4_16, h5_16, hmem,
          h0_eq, h1_eq, h2_eq, h3_eq, h4_eq, h5_eq]
      rfl

/-- **End-to-End Raw-Binary ARM64 NEON Cooley-Tukey Radix-2 FFT Butterfly Theorem** (96 B):
For any chunk count `n < 2^64` and disjoint buffers `Disj6`, executing all 96 decoded ARM64
bytes updates `(ar, ai, br, bi)` in-place with exact non-contracted `fftBflyNeon`, preserves
ALL AAPCS64 callee-saved GPRs (`x19..x30`) AND vector registers (`v8..v15`), and leaves every
byte outside `[ar..ar+16n) ∪ [ai..ai+16n) ∪ [br..br+16n) ∪ [bi..bi+16n)` untouched. -/
theorem fft_bfly_neon_loop_correct (s : State) (n : Nat)
    (hn : n < 2 ^ 64)
    (hx6 : s.x x6 = BitVec.ofNat 64 n)
    (h0b : (s.x x0).toNat + 16 * n < 2 ^ 64) (h1b : (s.x x1).toNat + 16 * n < 2 ^ 64)
    (h2b : (s.x x2).toNat + 16 * n < 2 ^ 64) (h3b : (s.x x3).toNat + 16 * n < 2 ^ 64)
    (h4b : (s.x x4).toNat + 16 * n < 2 ^ 64) (h5b : (s.x x5).toNat + 16 * n < 2 ^ 64)
    (hd : Disj6 (s.x x0).toNat (s.x x1).toNat (s.x x2).toNat (s.x x3).toNat (s.x x4).toNat (s.x x5).toNat n) :
    ∃ sFinal,
      Run bytes 0 s sFinal ∧
      (∀ r : XReg, r ≠ x0 → r ≠ x1 → r ≠ x2 → r ≠ x3 → r ≠ x4 → r ≠ x5 → r ≠ x6 → sFinal.x r = s.x r) ∧
      (∀ r : VReg, 8 ≤ r.val → r.val ≤ 15 → sFinal.v r = s.v r) ∧
      (∀ k < n, ∀ i : Fin 4,
        let res := fftBflyNeon
          (loadVec4 s.mem ((s.x x0).toNat + 16 * k) i) (loadVec4 s.mem ((s.x x1).toNat + 16 * k) i)
          (loadVec4 s.mem ((s.x x2).toNat + 16 * k) i) (loadVec4 s.mem ((s.x x3).toNat + 16 * k) i)
          (loadVec4 s.mem ((s.x x4).toNat + 16 * k) i) (loadVec4 s.mem ((s.x x5).toNat + 16 * k) i)
        loadVec4 sFinal.mem ((s.x x0).toNat + 16 * k) i = res.1.1 ∧
        loadVec4 sFinal.mem ((s.x x1).toNat + 16 * k) i = res.1.2 ∧
        loadVec4 sFinal.mem ((s.x x2).toNat + 16 * k) i = res.2.1 ∧
        loadVec4 sFinal.mem ((s.x x3).toNat + 16 * k) i = res.2.2) ∧
      (∀ p : Nat,
        (p < (s.x x0).toNat ∨ (s.x x0).toNat + 16 * n ≤ p) →
        (p < (s.x x1).toNat ∨ (s.x x1).toNat + 16 * n ≤ p) →
        (p < (s.x x2).toNat ∨ (s.x x2).toNat + 16 * n ≤ p) →
        (p < (s.x x3).toNat ∨ (s.x x3).toNat + 16 * n ≤ p) →
        sFinal.mem p = s.mem p) := by
  cases n with
  | zero =>
    refine ⟨s, ?_, fun _ _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl, ?_, fun _ _ _ _ _ => rfl⟩
    · apply Run.cbz decode_entry
      have hcbz : (s.x x6 == 0#64) = true := by rw [hx6]; decide
      simp only [eval, List.foldl_nil, hcbz, ↓reduceIte]
      exact Run.ret decode_done
    · intro k hk; omega
  | succ m =>
    have hloop := loop_run s.mem (m + 1) s (by omega) hn hx6
      h0b h1b h2b h3b h4b h5b
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) hd
    rcases hloop with ⟨sFinal, hrun_l, hreg_l, hvreg_l, hmem_l⟩
    refine ⟨sFinal, ?_, hreg_l, hvreg_l, ?_, ?_⟩
    · apply Run.cbz decode_entry
      have hcbz : (s.x x6 == 0#64) = false := by
        rw [hx6]
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro h0; have htn := congrArg BitVec.toNat h0; simp only [BitVec.toNat_ofNat] at htn; omega
      simp only [eval, List.foldl_nil, hcbz, Bool.false_eq_true, ↓reduceIte]
      exact hrun_l
    · intro k hk i
      rw [hmem_l]
      exact fftBflyMemNeon_read s.mem (m + 1) (s.x x0).toNat (s.x x1).toNat (s.x x2).toNat
        (s.x x3).toNat (s.x x4).toNat (s.x x5).toNat s.mem
        hd.d01 hd.d02 hd.d03 hd.d12 hd.d13 hd.d23 k hk i
    · intro p hp0 hp1 hp2 hp3
      rw [hmem_l]
      exact fftBflyMemNeon_outside s.mem (m + 1) (s.x x0).toNat (s.x x1).toNat (s.x x2).toNat
        (s.x x3).toNat (s.x x4).toNat (s.x x5).toNat s.mem p hp0 hp1 hp2 hp3

/-- **Cross-ISA Raw-Binary FFT Butterfly Equivalence (`ARM64 NEON 96 B == x86-64 AVX-512F 124 B`)**:
For all finite non-overflowing binary32 inputs `(ar, ai, br, bi, wr, wi)`, the raw 96-byte
ARM64 NEON binary produces the exact same 4-word IEEE-754 output tuple as the raw 124-byte
x86-64 AVX-512F binary (`AsIf.X86.FFTBfly.fftBflyX86`)! -/
theorem neon_fft_bfly_eq_avx512 (ar ai br bi wr wi : DWord)
    (har : EFTDot2NEON.isFinite32 ar) (hai : EFTDot2NEON.isFinite32 ai)
    (hbr : EFTDot2NEON.isFinite32 br) (hbi : EFTDot2NEON.isFinite32 bi)
    (hwr : EFTDot2NEON.isFinite32 wr) (hwi : EFTDot2NEON.isFinite32 wi)
    (hbw1 : EFTDot2NEON.isFinite32 (fmul32 br wr))
    (hbw2 : EFTDot2NEON.isFinite32 (fmul32 bi wi))
    (hbw3 : EFTDot2NEON.isFinite32 (fmul32 br wi))
    (hbw4 : EFTDot2NEON.isFinite32 (fmul32 bi wr))
    (htr  : EFTDot2NEON.isFinite32 (fsub32 (fmul32 br wr) (fmul32 bi wi)))
    (hti  : EFTDot2NEON.isFinite32 (fadd32 (fmul32 br wi) (fmul32 bi wr))) :
    fftBflyNeon ar ai br bi wr wi = AsIf.X86.FFTBfly.fftBflyX86 ar ai br bi wr wi := by
  unfold fftBflyNeon AsIf.X86.FFTBfly.fftBflyX86
  dsimp only
  have hm1 := EFTDot2NEON.fmul32_eq_x86 br wr hbr hwr
  have hm2 := EFTDot2NEON.fmul32_eq_x86 bi wi hbi hwi
  have hm3 := EFTDot2NEON.fmul32_eq_x86 br wi hbr hwi
  have hm4 := EFTDot2NEON.fmul32_eq_x86 bi wr hbi hwr
  have hsub_t := EFTDot2NEON.fsub32_eq_x86 (fmul32 br wr) (fmul32 bi wi) hbw1 hbw2
  have hadd_t := EFTDot2NEON.fadd32_eq_x86 (fmul32 br wi) (fmul32 bi wr) hbw3 hbw4
  have hadd_ar := EFTDot2NEON.fadd32_eq_x86 ar (fsub32 (fmul32 br wr) (fmul32 bi wi)) har htr
  have hsub_br := EFTDot2NEON.fsub32_eq_x86 ar (fsub32 (fmul32 br wr) (fmul32 bi wi)) har htr
  have hadd_ai := EFTDot2NEON.fadd32_eq_x86 ai (fadd32 (fmul32 br wi) (fmul32 bi wr)) hai hti
  have hsub_bi := EFTDot2NEON.fsub32_eq_x86 ai (fadd32 (fmul32 br wi) (fmul32 bi wr)) hai hti
  simp only [AsIf.X86.ISA.fpBin32] at hm1 hm2 hm3 hm4 hsub_t hadd_t hadd_ar hsub_br hadd_ai hsub_bi
  rw [hadd_ar, hsub_br, hadd_ai, hsub_bi, hsub_t, hadd_t, hm1, hm2, hm3, hm4]

end AsIf.AArch64.FFTBflyNEON
