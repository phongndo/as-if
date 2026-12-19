import AsIf.X86.ISA.Semantics
import AsIf.Optimizations.HypotCompare

/-!
End-to-end machine-code verification of `as_if_hypotf_lt_block16` (121 bytes,
AVX-512 FP32) and `as_if_hypot_lt_block8` (126 bytes, AVX-512 FP64) from
`kernels/x86_64/hypot_lt.S`.

Both functions are decoded directly from their assembled ELF `.text` byte
sequences by the unified x86-64 decoder (`AsIf.X86.ISA.decodeAt`) and proved
against `AsIf.HypotCompare.fma2_uniform_guard`:
- Unique terminating execution satisfying the System V AMD64 ABI return and
  callee-saved contract (`Core.Returns`).
- Explicit read/write/stack permission safety and memory frame preservation.
- For EVERY lane `i` and EVERY bit pattern `(x_i, y_i)` (including NaNs, ±∞,
  signed zeros, subnormals, and exact Pythagorean ties): whenever bit `i` of
  the returned ambiguity mask is `0`, bit `i` of the result mask equals the
  exact IEEE-754 predicate `RN(√(x_i² + y_i²)) < r`.
-/

namespace AsIf.X86.HypotBlock

open AsIf AsIf.X86 AsIf.X86.ISA AsIf.X86.ISA.FloatOps
open AsIf.Hypot AsIf.HypotCompare

/-- Exact 121-byte `.text` of `as_if_hypotf_lt_block16`. -/
def bytes32 : Code :=
  [ 0xb8, 0xff, 0xff, 0xff, 0x7f, 0x62, 0xf2, 0x7d, 0x48, 0x7c, 0xe8,
    0x62, 0xf2, 0x7d, 0x48, 0x18, 0xc0, 0x62, 0xf2, 0x7d, 0x48, 0x18, 0xc9,
    0x62, 0xf2, 0x7d, 0x48, 0x18, 0xd2, 0x62, 0xf1, 0x4c, 0x48, 0x57, 0xf6,
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x1f, 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x26,
    0x62, 0xf1, 0x65, 0x48, 0xdb, 0xfd, 0x62, 0x71, 0x5d, 0x48, 0xdb, 0xc5,
    0x62, 0xf1, 0x44, 0x48, 0xc2, 0xc8, 0x11, 0x62, 0xf1, 0x3c, 0x49, 0xc2, 0xc8, 0x11,
    0x62, 0xf2, 0x65, 0x48, 0xb8, 0xcb, 0x62, 0xf2, 0x5d, 0x48, 0xb8, 0xcc,
    0x62, 0xf1, 0x75, 0x48, 0xdb, 0xfd, 0x62, 0xf1, 0x44, 0x49, 0xc2, 0xd2, 0x12,
    0x62, 0xf1, 0x74, 0x49, 0xc2, 0xde, 0x11,
    0xc5, 0xf8, 0x91, 0x1a, 0xc5, 0xf8, 0x91, 0x11, 0xc5, 0xf8, 0x93, 0xc2,
    0xc5, 0xf8, 0x77, 0xc3 ]

/-- Exact 126-byte `.text` of `as_if_hypot_lt_block8`. -/
def bytes64 : Code :=
  [ 0x48, 0xb8, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x7f,
    0x62, 0xf2, 0xfd, 0x48, 0x7c, 0xe8,
    0x62, 0xf2, 0xfd, 0x48, 0x19, 0xc0, 0x62, 0xf2, 0xfd, 0x48, 0x19, 0xc9,
    0x62, 0xf2, 0xfd, 0x48, 0x19, 0xd2, 0x62, 0xf1, 0xcd, 0x48, 0x57, 0xf6,
    0x62, 0xf1, 0xfd, 0x48, 0x10, 0x1f, 0x62, 0xf1, 0xfd, 0x48, 0x10, 0x26,
    0x62, 0xf1, 0xe5, 0x48, 0xdb, 0xfd, 0x62, 0x71, 0xdd, 0x48, 0xdb, 0xc5,
    0x62, 0xf1, 0xc5, 0x48, 0xc2, 0xc8, 0x11, 0x62, 0xf1, 0xbd, 0x49, 0xc2, 0xc8, 0x11,
    0x62, 0xf2, 0xe5, 0x48, 0xb8, 0xcb, 0x62, 0xf2, 0xdd, 0x48, 0xb8, 0xcc,
    0x62, 0xf1, 0xf5, 0x48, 0xdb, 0xfd, 0x62, 0xf1, 0xc5, 0x49, 0xc2, 0xd2, 0x12,
    0x62, 0xf1, 0xf5, 0x49, 0xc2, 0xde, 0x11,
    0xc5, 0xf9, 0x91, 0x1a, 0xc5, 0xf9, 0x91, 0x11, 0xc5, 0xf8, 0x93, 0xc2,
    0xc5, 0xf8, 0x77, 0xc3 ]

private abbrev z0 : ZReg := ⟨0, by decide⟩
private abbrev z1 : ZReg := ⟨1, by decide⟩
private abbrev z2 : ZReg := ⟨2, by decide⟩
private abbrev z3 : ZReg := ⟨3, by decide⟩
private abbrev z4 : ZReg := ⟨4, by decide⟩
private abbrev z5 : ZReg := ⟨5, by decide⟩
private abbrev z6 : ZReg := ⟨6, by decide⟩
private abbrev z7 : ZReg := ⟨7, by decide⟩
private abbrev z8 : ZReg := ⟨8, by decide⟩
private abbrev k0 : KReg := ⟨0, by decide⟩
private abbrev k1 : KReg := ⟨1, by decide⟩
private abbrev k2 : KReg := ⟨2, by decide⟩
private abbrev k3 : KReg := ⟨3, by decide⟩
private def addrOf (r : Reg) : Addr := ⟨some r, none, 0⟩

def ops32 : List Instr :=
  [ .movImm32 rax (BitVec.ofNat 32 0x7fffffff),
    .vpbcast32GPR z5 k0 false rax,
    .vbcst32Reg z0 k0 false z0,
    .vbcst32Reg z1 k0 false z1,
    .vbcst32Reg z2 k0 false z2,
    .vfp32 .bxor z6 k0 false z6 (.reg z6),
    .vmovLoad32 z3 k0 false (addrOf rdi),
    .vmovLoad32 z4 k0 false (addrOf rsi),
    .vint32 .band z7 k0 false z3 (.reg z5),
    .vint32 .band z8 k0 false z4 (.reg z5),
    .vcmp32 k1 k0 z7 (.reg z0) 17,
    .vcmp32 k1 k1 z8 (.reg z0) 17,
    .vfma32 .fmadd231 z1 k0 false z3 (.reg z3),
    .vfma32 .fmadd231 z1 k0 false z4 (.reg z4),
    .vint32 .band z7 k0 false z1 (.reg z5),
    .vcmp32 k2 k1 z7 (.reg z2) 18,
    .vcmp32 k3 k1 z1 (.reg z6) 17,
    .kmovWStore (addrOf rdx) k3,
    .kmovWStore (addrOf rcx) k2,
    .kmovWToGPR rax k2,
    .vzeroupper ]

def ops64 : List Instr :=
  [ .movImm64 rax (BitVec.ofNat 64 0x7fffffffffffffff),
    .vpbcast64GPR z5 k0 false rax,
    .vbcst64Reg z0 k0 false z0,
    .vbcst64Reg z1 k0 false z1,
    .vbcst64Reg z2 k0 false z2,
    .vfp64 .bxor z6 k0 false z6 (.reg z6),
    .vmovLoad64 z3 k0 false (addrOf rdi),
    .vmovLoad64 z4 k0 false (addrOf rsi),
    .vint64 .band z7 k0 false z3 (.reg z5),
    .vint64 .band z8 k0 false z4 (.reg z5),
    .vcmp64 k1 k0 z7 (.reg z0) 17,
    .vcmp64 k1 k1 z8 (.reg z0) 17,
    .vfma64 .fmadd231 z1 k0 false z3 (.reg z3),
    .vfma64 .fmadd231 z1 k0 false z4 (.reg z4),
    .vint64 .band z7 k0 false z1 (.reg z5),
    .vcmp64 k2 k1 z7 (.reg z2) 18,
    .vcmp64 k3 k1 z1 (.reg z6) 17,
    .kmovBStore (addrOf rdx) k3,
    .kmovBStore (addrOf rcx) k2,
    .kmovWToGPR rax k2,
    .vzeroupper ]

/-- Kernel-checked decoding of the exact 121-byte FP32 ELF `.text`. -/
theorem decode32 : decodeAt bytes32 0 = some (ops32, .ret) := by decide +kernel

/-- Kernel-checked decoding of the exact 126-byte FP64 ELF `.text`. -/
theorem decode64 : decodeAt bytes64 0 = some (ops64, .ret) := by decide +kernel

/-! ### Bit-level bridges between x86 lane ops and `AsIf.HypotCompare` -/

private theorem abs32_toNat (x : DWord) :
    (x &&& BitVec.ofNat 32 0x7fffffff).toNat = x.toNat % Format.binary32.sign := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat]
  change x.toNat &&& (2 ^ 31 - 1) = x.toNat % 2 ^ 31
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 31

private theorem abs64_toNat (x : QWord) :
    (x &&& BitVec.ofNat 64 0x7fffffffffffffff).toNat = x.toNat % Format.binary64.sign := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat]
  change x.toNat &&& (2 ^ 63 - 1) = x.toNat % 2 ^ 63
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 63

private theorem evalAddr_addrOf (s : Machine) (r : Reg) : evalAddr s (addrOf r) = s.reg r := by
  simp [evalAddr, addrOf]

/-- `vcmpps $17` (`|x| < r`) with finite positive `r` equals `x % sign < r`. -/
private theorem cmp32_abs_lt {r : Nat} (hr : r < Format.binary32.inf) (x : DWord) :
    cmp32 17 (x &&& BitVec.ofNat 32 0x7fffffff) (BitVec.ofNat 32 r) =
      decide (x.toNat % Format.binary32.sign < r) := by
  rw [cmp32_lt_oq, abs32_toNat]
  have hr_lt : r < 2 ^ 32 := Nat.lt_trans (Nat.lt_trans hr Format.binary32.room) (by decide)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr_lt, word_pos_finite .binary32 hr]
  have ha_lt : x.toNat % Format.binary32.sign < Format.binary32.sign := Nat.mod_lt _ (by decide)
  generalize x.toNat % Format.binary32.sign = a at ha_lt ⊢
  by_cases ha_nan : Format.binary32.inf < a
  · have hwn : Ordered.word .binary32 a = 0 :=
      Ordered.word_nan (by rwa [Nat.mod_eq_of_lt ha_lt])
    simp [hwn, show ¬ (a < r) by omega]
  · have ha_le : a ≤ Format.binary32.inf := by omega
    have hw : Ordered.word .binary32 a = Ordered.zero .binary32 + a := by
      have := Ordered.word_pack .binary32 false ha_le
      simpa [Format.pack, Ordered.signed] using this
    rw [hw]
    have hzp : 0 < Ordered.zero .binary32 := by decide
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega

private theorem cmp64_abs_lt {r : Nat} (hr : r < Format.binary64.inf) (x : QWord) :
    cmp64 17 (x &&& BitVec.ofNat 64 0x7fffffffffffffff) (BitVec.ofNat 64 r) =
      decide (x.toNat % Format.binary64.sign < r) := by
  rw [cmp64_lt_oq, abs64_toNat]
  have hr_lt : r < 2 ^ 64 := Nat.lt_trans (Nat.lt_trans hr Format.binary64.room) (by decide)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr_lt, word_pos_finite .binary64 hr]
  have ha_lt : x.toNat % Format.binary64.sign < Format.binary64.sign := Nat.mod_lt _ (by decide)
  generalize x.toNat % Format.binary64.sign = a at ha_lt ⊢
  by_cases ha_nan : Format.binary64.inf < a
  · have hwn : Ordered.word .binary64 a = 0 :=
      Ordered.word_nan (by rwa [Nat.mod_eq_of_lt ha_lt])
    simp [hwn, show ¬ (a < r) by omega]
  · have ha_le : a ≤ Format.binary64.inf := by omega
    have hw : Ordered.word .binary64 a = Ordered.zero .binary64 + a := by
      have := Ordered.word_pack .binary64 false ha_le
      simpa [Format.pack, Ordered.signed] using this
    rw [hw]
    have hzp : 0 < Ordered.zero .binary64 := by decide
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega

/-- `vcmpps $18` (`|d| <= eps`) with finite `d` and finite positive `eps` equals `|d| ≤ eps`. -/
private theorem cmp32_abs_le {eps : Nat} (he : eps < Format.binary32.inf)
    {d : DWord} (hd : d.toNat % Format.binary32.sign < Format.binary32.inf) :
    cmp32 18 (d &&& BitVec.ofNat 32 0x7fffffff) (BitVec.ofNat 32 eps) =
      decide (d.toNat % Format.binary32.sign ≤ eps) := by
  rw [cmp32_le_oq, abs32_toNat]
  have he_lt : eps < 2 ^ 32 := Nat.lt_trans (Nat.lt_trans he Format.binary32.room) (by decide)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt he_lt, word_pos_finite .binary32 he,
    word_pos_finite .binary32 hd]
  have hzp : 0 < Ordered.zero .binary32 := by decide
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

private theorem cmp64_abs_le {eps : Nat} (he : eps < Format.binary64.inf)
    {d : QWord} (hd : d.toNat % Format.binary64.sign < Format.binary64.inf) :
    cmp64 18 (d &&& BitVec.ofNat 64 0x7fffffffffffffff) (BitVec.ofNat 64 eps) =
      decide (d.toNat % Format.binary64.sign ≤ eps) := by
  rw [cmp64_le_oq, abs64_toNat]
  have he_lt : eps < 2 ^ 64 := Nat.lt_trans (Nat.lt_trans he Format.binary64.room) (by decide)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt he_lt, word_pos_finite .binary64 he,
    word_pos_finite .binary64 hd]
  have hzp : 0 < Ordered.zero .binary64 := by decide
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

/-- For finite nonzero `d` (`0 < |d| < inf`), `vcmpps $17 d 0.0` equals `sign ≤ d`. -/
private theorem cmp32_lt_zero {d : DWord}
    (hd_fin : d.toNat % Format.binary32.sign < Format.binary32.inf)
    (hd_nz : 0 < d.toNat % Format.binary32.sign) :
    cmp32 17 d 0 = decide (Format.binary32.sign ≤ d.toNat) := by
  rw [cmp32_lt_oq]
  obtain ⟨s, m, hm, heq⟩ := Format.words (f := .binary32) (show d.toNat < 2 * Format.binary32.sign from d.isLt)
  rw [heq, (Format.packed s hm).1] at hd_fin hd_nz
  rw [heq, (Format.packed s hm).2]
  have hw_d := Ordered.word_pack .binary32 s (Nat.le_of_lt hd_fin)
  have hw_0 : Ordered.word .binary32 (BitVec.toNat (0 : DWord)) = Ordered.zero .binary32 := by
    have := Ordered.word_pack .binary32 false (Nat.zero_le Format.binary32.inf)
    simpa [Format.pack, Ordered.signed] using this
  rw [hw_d, hw_0]
  cases s
  · simp [Ordered.signed]
  · simp only [Ordered.signed, ↓reduceIte, Ordered.zero]
    have hpos : 0 < Format.binary32.inf + 1 - m ∧ Format.binary32.inf + 1 - m < Format.binary32.inf + 1 := by
      omega
    simp [hpos]

private theorem cmp64_lt_zero {d : QWord}
    (hd_fin : d.toNat % Format.binary64.sign < Format.binary64.inf)
    (hd_nz : 0 < d.toNat % Format.binary64.sign) :
    cmp64 17 d 0 = decide (Format.binary64.sign ≤ d.toNat) := by
  rw [cmp64_lt_oq]
  obtain ⟨s, m, hm, heq⟩ := Format.words (f := .binary64) (show d.toNat < 2 * Format.binary64.sign from d.isLt)
  rw [heq, (Format.packed s hm).1] at hd_fin hd_nz
  rw [heq, (Format.packed s hm).2]
  have hw_d := Ordered.word_pack .binary64 s (Nat.le_of_lt hd_fin)
  have hw_0 : Ordered.word .binary64 (BitVec.toNat (0 : QWord)) = Ordered.zero .binary64 := by
    have := Ordered.word_pack .binary64 false (Nat.zero_le Format.binary64.inf)
    simpa [Format.pack, Ordered.signed] using this
  rw [hw_d, hw_0]
  cases s
  · simp [Ordered.signed]
  · simp only [Ordered.signed, ↓reduceIte, Ordered.zero]
    have hpos : 0 < Format.binary64.inf + 1 - m ∧ Format.binary64.inf + 1 - m < Format.binary64.inf + 1 := by
      omega
    simp [hpos]

/-- On finite inputs `a, b, c`, `fmadd32 a b c` equals `Fused.fma .binary32 .nearest qnan32`. -/
private theorem fmadd32_finite {a b c : DWord}
    (ha : a.toNat % Format.binary32.sign < Format.binary32.inf)
    (hb : b.toNat % Format.binary32.sign < Format.binary32.inf)
    (hc : c.toNat % Format.binary32.sign < Format.binary32.inf) :
    (fmadd32 a b c).toNat =
      Fused.fma .binary32 .nearest qnan32
        (Fused.read .binary32 a.toNat) (Fused.read .binary32 b.toNat) (Fused.read .binary32 c.toNat) := by
  have hnan : nan3 .binary32 qbit32 qnan32 a.toNat b.toNat c.toNat = qnan32 := by
    simp [nan3, isNaN, Nat.not_lt.mpr (Nat.le_of_lt ha),
      Nat.not_lt.mpr (Nat.le_of_lt hb), Nat.not_lt.mpr (Nat.le_of_lt hc)]
  simp only [fmadd32, fma, hnan, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Fused.write_bound (f := .binary32) (by decide) .nearest _)

private theorem fmadd64_finite {a b c : QWord}
    (ha : a.toNat % Format.binary64.sign < Format.binary64.inf)
    (hb : b.toNat % Format.binary64.sign < Format.binary64.inf)
    (hc : c.toNat % Format.binary64.sign < Format.binary64.inf) :
    (fmadd64 a b c).toNat =
      Fused.fma .binary64 .nearest qnan64
        (Fused.read .binary64 a.toNat) (Fused.read .binary64 b.toNat) (Fused.read .binary64 c.toNat) := by
  have hnan : nan3 .binary64 qbit64 qnan64 a.toNat b.toNat c.toNat = qnan64 := by
    simp [nan3, isNaN, Nat.not_lt.mpr (Nat.le_of_lt ha),
      Nat.not_lt.mpr (Nat.le_of_lt hb), Nat.not_lt.mpr (Nat.le_of_lt hc)]
  simp only [fmadd64, fma, hnan, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Fused.write_bound (f := .binary64) (by decide) .nearest _)

/-! ### Main Machine-Code Verification Theorems -/

/-- Valid uniform guard parameters for a threshold `r` in format `f`. -/
structure GuardParams (f : Format) (r cut cap dcap eps : Nat) : Prop where
  hr0 : 0 < r
  hr : r < f.inf
  hcut_eq : cut = Grid.round f (4 * 2 ^ f.q) (Grid.midpoint4 f.n (r - 1))
  hcut_le : cut ≤ cap
  hcap : cap < f.inf
  hdcap : dcap < f.inf
  heps_fin : eps < f.inf
  hx_bound : Grid.value f.n (r - 1) ^ 2 ≤ 2 ^ f.q * Grid.value f.n cap
  hd_bound : Grid.value f.n (r - 1) ^ 2 + 2 ^ f.q * Grid.value f.n cap ≤ 2 ^ f.q * Grid.value f.n dcap
  heps_bound : 2 * Grid.spacing f.n cap + Grid.spacing f.n dcap ≤ 2 * Grid.value f.n eps

/-- Shared per-lane 2-FMA guard soundness for binary32 (`as_if_hypotf_lt_block16` and `as_if_hypotf_lt_row`). -/
theorem lane32_sound {r cut cap dcap eps : Nat}
    (gp : GuardParams .binary32 r cut cap dcap eps) (xi yi : DWord) :
    let m32 := BitVec.ofNat 32 0x7fffffff
    let negCut := BitVec.ofNat 32 (Format.binary32.pack true cut)
    let inBox := cmp32 17 (xi &&& m32) (BitVec.ofNat 32 r) && cmp32 17 (yi &&& m32) (BitVec.ofNat 32 r)
    let d := fmadd32 yi yi (fmadd32 xi xi negCut)
    (inBox && cmp32 18 (d &&& m32) (BitVec.ofNat 32 eps)) = false →
    (inBox && cmp32 17 d 0) = ordLt .binary32 (hypot .binary32 qnan32 xi.toNat yi.toNat) r := by
  intro m32 negCut inBox d hamb
  dsimp only [inBox, d, m32, negCut] at hamb ⊢
  rw [cmp32_abs_lt gp.hr xi, cmp32_abs_lt gp.hr yi] at hamb ⊢
  by_cases hbox : xi.toNat % Format.binary32.sign < r ∧ yi.toNat % Format.binary32.sign < r
  · have ⟨hxr, hyr⟩ := hbox
    have hguard := fma2_uniform_guard (f := .binary32) (nan := qnan32)
      (by decide) (by decide) gp.hr0 gp.hr gp.hcut_eq gp.hcut_le gp.hcap gp.hdcap
      gp.hx_bound gp.hd_bound gp.heps_bound xi.isLt yi.isLt hxr hyr
    dsimp only at hguard
    obtain ⟨ht_le, hd_le, hdec⟩ := hguard
    have hfc : cut < Format.binary32.inf := Nat.lt_of_le_of_lt gp.hcut_le gp.hcap
    have hcut_lt : Format.binary32.pack true cut < 2 ^ 32 := by
      have hsign : Format.binary32.sign = 2 ^ 31 := rfl
      have hinf : Format.binary32.inf < Format.binary32.sign := Format.binary32.room
      simp only [Format.pack, ↓reduceIte]; omega
    have hnc_toNat : negCut.toNat = Format.binary32.pack true cut := by
      simp [negCut, Nat.mod_eq_of_lt hcut_lt]
    have hnc_fin : negCut.toNat % Format.binary32.sign < Format.binary32.inf := by
      rw [hnc_toNat, (Format.packed true (Nat.lt_trans hfc Format.binary32.room)).1]; exact hfc
    have hti_eq : (fmadd32 xi xi negCut).toNat = Fused.fma .binary32 .nearest qnan32
        (Fused.read .binary32 xi.toNat) (Fused.read .binary32 xi.toNat)
        (Fused.read .binary32 (Format.binary32.pack true cut)) := by
      rw [fmadd32_finite (Nat.lt_trans hxr gp.hr) (Nat.lt_trans hxr gp.hr) hnc_fin, hnc_toNat]
    have hti_fin : (fmadd32 xi xi negCut).toNat % Format.binary32.sign < Format.binary32.inf := by
      rw [hti_eq]; exact Nat.lt_of_le_of_lt ht_le gp.hcap
    have hdi_eq : (fmadd32 yi yi (fmadd32 xi xi negCut)).toNat = Fused.fma .binary32 .nearest qnan32
        (Fused.read .binary32 yi.toNat) (Fused.read .binary32 yi.toNat)
        (Fused.read .binary32 (Fused.fma .binary32 .nearest qnan32
          (Fused.read .binary32 xi.toNat) (Fused.read .binary32 xi.toNat)
          (Fused.read .binary32 (Format.binary32.pack true cut)))) := by
      rw [fmadd32_finite (Nat.lt_trans hyr gp.hr) (Nat.lt_trans hyr gp.hr) hti_fin, hti_eq]
    have hdi_fin : (fmadd32 yi yi (fmadd32 xi xi negCut)).toNat % Format.binary32.sign < Format.binary32.inf := by
      rw [hdi_eq]; exact Nat.lt_of_le_of_lt hd_le gp.hdcap
    rw [cmp32_abs_le gp.heps_fin hdi_fin] at hamb
    simp only [hxr, hyr, decide_true, Bool.true_and, decide_eq_false_iff_not, Nat.not_le] at hamb
    have hdi_nz : 0 < (fmadd32 yi yi (fmadd32 xi xi negCut)).toNat % Format.binary32.sign := by omega
    rw [cmp32_lt_zero hdi_fin hdi_nz]
    simp only [hxr, hyr, decide_true, Bool.true_and]
    have hiff := hdec (by rwa [← hdi_eq])
    rw [← hdi_eq] at hiff
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact hiff.symm
  · have hfalse : (decide (xi.toNat % Format.binary32.sign < r) &&
        decide (yi.toNat % Format.binary32.sign < r)) = false := by
      by_cases h1 : xi.toNat % Format.binary32.sign < r
      · have h2 : ¬ (yi.toNat % Format.binary32.sign < r) := fun h2 => hbox ⟨h1, h2⟩
        simp [h1, h2]
      · simp [h1]
    rw [hfalse, Bool.false_and]
    symm
    rw [Bool.eq_false_iff]
    intro hlt
    have ⟨h1, h2, _⟩ := (hypot_lt_iff (by decide) gp.hr0 gp.hr xi.toNat yi.toNat).mp hlt
    exact hbox ⟨h1, h2⟩

private theorem eval_ops32_summary (s : Machine) :
    let e := eval s ops32
    let x : Fin 16 → DWord := fun i => readD s.mem ((s.reg rdi).toNat + 4 * i.val)
    let y : Fin 16 → DWord := fun i => readD s.mem ((s.reg rsi).toNat + 4 * i.val)
    let r0 := s.zmm z0 ⟨0, by decide⟩
    let c0 := s.zmm z1 ⟨0, by decide⟩
    let e0 := s.zmm z2 ⟨0, by decide⟩
    let m32 := BitVec.ofNat 32 0x7fffffff
    let inBox : Fin 16 → Bool := fun i => cmp32 17 (x i &&& m32) r0 && cmp32 17 (y i &&& m32) r0
    let d : Fin 16 → DWord := fun i => fmadd32 (y i) (y i) (fmadd32 (x i) (x i) c0)
    let k2v := buildMask16 fun i => inBox i && cmp32 18 (d i &&& m32) e0
    let k3v := buildMask16 fun i => inBox i && cmp32 17 (d i) 0
    (∀ reg : Reg, reg ≠ rax → e.reg reg = s.reg reg) ∧
    e.reg rax = (k2v &&& BitVec.ofNat 64 0xffff) ∧
    e.mxcsr = s.mxcsr ∧
    e.k k2 = k2v ∧
    e.k k3 = k3v ∧
    e.mem = writeU16 (writeU16 s.mem (s.reg rdx).toNat (k3v.setWidth 16)) (s.reg rcx).toNat (k2v.setWidth 16) := by
  dsimp only
  simp [ops32, eval, step, evalAddr_addrOf, evalVecSrc, applyMask32, maskActive,
    ZVal.broadcast32, fpBin32, fma32Lane, intVec32, buildMask16_bit,
    k0, k1, k2, k3, z0, z1, z2, z3, z4, z5, z6, z7, z8, rdi, rsi, rdx, rcx, rax]
  intro reg hne
  simp [hne]

/-- **End-to-End Binary32 AVX-512 Verification Theorem (`as_if_hypotf_lt_block16`)**:
From the exact 121-byte ELF `.text`, proves:
1. Unique terminating decoded execution (`ISA.Run`).
2. System V AMD64 ABI return contract (`Core.Returns`: RSP, RIP, MXCSR, callee-saved GPRs).
3. Exact memory frame: only the 2-byte `*out_res` and 2-byte `*out_ambig` slots change.
4. For EVERY lane `i < 16` and EVERY arbitrary 32-bit `(x_i, y_i)`:
   if bit `i` of `*out_ambig` (equivalently bit `i` of `RAX`) is `0`,
   then bit `i` of `*out_res` equals exact IEEE-754 `hypotf(x_i, y_i) < r`! -/
theorem block16_correct {p : Permissions} {s : Machine} {r cut cap dcap eps : Nat}
    (gp : GuardParams .binary32 r cut cap dcap eps)
    (hr_reg : s.zmm z0 ⟨0, by decide⟩ = BitVec.ofNat 32 r)
    (hc_reg : s.zmm z1 ⟨0, by decide⟩ = BitVec.ofNat 32 (Format.binary32.pack true cut))
    (he_reg : s.zmm z2 ⟨0, by decide⟩ = BitVec.ofNat 32 eps)
    (hpx : ∀ i : Fin 16, p.read ((s.reg rdi).toNat + 4 * i.val) 4)
    (hpy : ∀ i : Fin 16, p.read ((s.reg rsi).toNat + 4 * i.val) 4)
    (hpres : p.write (s.reg rdx).toNat 2)
    (hpamb : p.write (s.reg rcx).toNat 2)
    (hpstk : p.stack (s.reg rsp).toNat)
    (hdisj_ra : (s.reg rdx).toNat + 2 ≤ (s.reg rcx).toNat ∨ (s.reg rcx).toNat + 2 ≤ (s.reg rdx).toNat)
    (hdisj_rs : (s.reg rdx).toNat + 2 ≤ (s.reg rsp).toNat ∨ (s.reg rsp).toNat + 8 ≤ (s.reg rdx).toNat)
    (hdisj_as : (s.reg rcx).toNat + 2 ≤ (s.reg rsp).toNat ∨ (s.reg rsp).toNat + 8 ≤ (s.reg rcx).toNat) :
    ∃ t, ISA.Run p bytes32 0 s t ∧
      Returns s.toCore t.toCore ∧
      (∀ a, ¬ ((s.reg rdx).toNat ≤ a ∧ a < (s.reg rdx).toNat + 2) →
            ¬ ((s.reg rcx).toNat ≤ a ∧ a < (s.reg rcx).toNat + 2) →
            t.mem a = s.mem a) ∧
      let resMask := BitVec.ofNat 16 (readLE t.mem (s.reg rdx).toNat 2)
      let ambMask := BitVec.ofNat 16 (readLE t.mem (s.reg rcx).toNat 2)
      t.reg rax = ambMask.setWidth 64 ∧
      ∀ i : Fin 16,
        ambMask.getLsbD i.val = false →
        let xi := readD s.mem ((s.reg rdi).toNat + 4 * i.val)
        let yi := readD s.mem ((s.reg rsi).toNat + 4 * i.val)
        resMask.getLsbD i.val = ordLt .binary32 (hypot .binary32 qnan32 xi.toNat yi.toNat) r := by
  have hsafe : Safe p s ops32 := by
    simp only [ops32, Safe, Allowed, AllowedSrc, evalAddr_addrOf, step, maskActive,
      putGPR32_reg, putZMM_reg, putK_reg, putMem_reg,
      show rdi ≠ rax by decide, show rsi ≠ rax by decide, show rdx ≠ rax by decide,
      show rcx ≠ rax by decide, ↓reduceIte]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial,
      fun i _ => hpx i, fun i _ => hpy i,
      trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      hpres, hpamb, trivial, trivial, trivial⟩
  have ⟨hreg, hrax, hmxcsr, hk2, hk3, hmem⟩ := eval_ops32_summary s
  have hrsp : (eval s ops32).reg rsp = s.reg rsp := hreg rsp (by decide)
  have hstk' : p.stack ((eval s ops32).reg rsp).toNat := by rwa [hrsp]
  refine ⟨{ eval s ops32 with toCore := (eval s ops32).toCore.ret },
    ISA.Run.ret decode32 hsafe hstk', ?_, ?_, ?_, ?_⟩
  · -- System V AMD64 ABI return contract (`Core.Returns`)
    have hmem_stk : readLE (eval s ops32).mem (s.reg rsp).toNat 8 = readLE s.mem (s.reg rsp).toNat 8 := by
      rw [hmem, writeU16, writeU16, readLE_writeLE_disjoint hdisj_as, readLE_writeLE_disjoint hdisj_rs]
    refine ⟨?_, ?_, hmxcsr, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Core.ret, Core.write, hrsp]
    · simp [Core.ret, Core.write, hrsp, hmem_stk]
    · simp [Core.ret, Core.write, show rbx ≠ rsp by decide, hreg rbx (by decide)]
    · simp [Core.ret, Core.write, show rbp ≠ rsp by decide, hreg rbp (by decide)]
    · simp [Core.ret, Core.write, show (12 : Reg) ≠ rsp by decide, hreg 12 (by decide)]
    · simp [Core.ret, Core.write, show (13 : Reg) ≠ rsp by decide, hreg 13 (by decide)]
    · simp [Core.ret, Core.write, show (14 : Reg) ≠ rsp by decide, hreg 14 (by decide)]
    · simp [Core.ret, Core.write, show (15 : Reg) ≠ rsp by decide, hreg 15 (by decide)]
  · -- Memory frame preservation
    intro a hnr hna
    change (eval s ops32).mem a = s.mem a
    rw [hmem, writeU16, writeU16, writeLE_ne (by omega), writeLE_ne (by omega)]
  · -- RAX = setWidth 64 ambMask
    dsimp only [Core.ret, Core.write]
    rw [ite_eq_right (by decide : rax ≠ rsp), hrax, hmem, readU16_writeU16_same]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
    rw [Nat.and_two_pow_sub_one_eq_mod _ 16]
    omega
  · -- Per-lane mathematical soundness!
    dsimp only
    intro i hamb
    have hmem_res : BitVec.ofNat 16 (readLE (eval s ops32).mem (s.reg rdx).toNat 2) =
        ((eval s ops32).k k3).setWidth 16 := by
      rw [hmem, hk3, writeU16, readLE_writeLE_disjoint (by omega)]
      exact readU16_writeU16_same ..
    have hmem_amb : BitVec.ofNat 16 (readLE (eval s ops32).mem (s.reg rcx).toNat 2) =
        ((eval s ops32).k k2).setWidth 16 := by
      rw [hmem, hk2]
      exact readU16_writeU16_same ..
    change (BitVec.ofNat 16 (readLE (eval s ops32).mem (s.reg rcx).toNat 2)).getLsbD i.val = false at hamb
    change (BitVec.ofNat 16 (readLE (eval s ops32).mem (s.reg rdx).toNat 2)).getLsbD i.val = _
    rw [hmem_amb, hk2] at hamb
    rw [hmem_res, hk3]
    simp only [BitVec.getLsbD_setWidth, show i.val < 16 from i.isLt, decide_true, Bool.true_and, buildMask16_bit] at hamb ⊢
    rw [hr_reg, hc_reg] at hamb ⊢
    rw [he_reg] at hamb
    exact lane32_sound gp _ _ hamb

private theorem eval_ops64_summary (s : Machine) :
    let e := eval s ops64
    let x : Fin 8 → QWord := fun i => readQ s.mem ((s.reg rdi).toNat + 8 * i.val)
    let y : Fin 8 → QWord := fun i => readQ s.mem ((s.reg rsi).toNat + 8 * i.val)
    let r0 := (s.zmm z0).toQWord ⟨0, by decide⟩
    let c0 := (s.zmm z1).toQWord ⟨0, by decide⟩
    let e0 := (s.zmm z2).toQWord ⟨0, by decide⟩
    let m64 := BitVec.ofNat 64 0x7fffffffffffffff
    let inBox : Fin 8 → Bool := fun i => cmp64 17 (x i &&& m64) r0 && cmp64 17 (y i &&& m64) r0
    let d : Fin 8 → QWord := fun i => fmadd64 (y i) (y i) (fmadd64 (x i) (x i) c0)
    let k2v := buildMask8 fun i => inBox i && cmp64 18 (d i &&& m64) e0
    let k3v := buildMask8 fun i => inBox i && cmp64 17 (d i) 0
    (∀ reg : Reg, reg ≠ rax → e.reg reg = s.reg reg) ∧
    e.reg rax = (k2v &&& BitVec.ofNat 64 0xffff) ∧
    e.mxcsr = s.mxcsr ∧
    e.k k2 = k2v ∧
    e.k k3 = k3v ∧
    e.mem = writeByte (writeByte s.mem (s.reg rdx).toNat (k3v.setWidth 8)) (s.reg rcx).toNat (k2v.setWidth 8) := by
  dsimp only
  simp [ops64, eval, step, evalAddr_addrOf, evalVecSrc, applyMask64, maskActive,
    ZVal.broadcast64, ZVal.toQWord_ofQWord, fpBin64, fma64Lane, intVec64, buildMask8_bit,
    k0, k1, k2, k3, z0, z1, z2, z3, z4, z5, z6, z7, z8, rdi, rsi, rdx, rcx, rax]
  intro reg hne
  simp [hne]

/-- Single-lane binary64 soundness: if lane `(xi, yi)` is not flagged ambiguous,
its fast-path result equals exact IEEE-754 `hypot(xi, yi) < r`. -/
theorem lane64_sound {r cut cap dcap eps : Nat}
    (gp : GuardParams .binary64 r cut cap dcap eps)
    (xi yi : QWord) :
    let m64 := BitVec.ofNat 64 0x7fffffffffffffff
    let negCut := BitVec.ofNat 64 (Format.binary64.pack true cut)
    let inBox := cmp64 17 (xi &&& m64) (BitVec.ofNat 64 r) && cmp64 17 (yi &&& m64) (BitVec.ofNat 64 r)
    let di := fmadd64 yi yi (fmadd64 xi xi negCut)
    (inBox && cmp64 18 (di &&& m64) (BitVec.ofNat 64 eps)) = false →
    (inBox && cmp64 17 di 0) =
      ordLt .binary64 (hypot .binary64 qnan64 xi.toNat yi.toNat) r := by
  intro m64 negCut inBox di hamb
  dsimp only [inBox, di, m64] at hamb ⊢
  rw [cmp64_abs_lt gp.hr xi, cmp64_abs_lt gp.hr yi] at hamb ⊢
  by_cases hbox : xi.toNat % Format.binary64.sign < r ∧ yi.toNat % Format.binary64.sign < r
  · have ⟨hxr, hyr⟩ := hbox
    have hguard := fma2_uniform_guard (f := .binary64) (nan := qnan64)
      (by decide) (by decide) gp.hr0 gp.hr gp.hcut_eq gp.hcut_le gp.hcap gp.hdcap
      gp.hx_bound gp.hd_bound gp.heps_bound xi.isLt yi.isLt hxr hyr
    dsimp only at hguard
    obtain ⟨ht_le, hd_le, hdec⟩ := hguard
    have hfc : cut < Format.binary64.inf := Nat.lt_of_le_of_lt gp.hcut_le gp.hcap
    have hcut_lt : Format.binary64.pack true cut < 2 ^ 64 := by
      have hsign : Format.binary64.sign = 2 ^ 63 := rfl
      have hinf : Format.binary64.inf < Format.binary64.sign := Format.binary64.room
      simp only [Format.pack, ↓reduceIte]; omega
    have hnc_toNat : negCut.toNat = Format.binary64.pack true cut := by
      simp [negCut, Nat.mod_eq_of_lt hcut_lt]
    have hnc_fin : negCut.toNat % Format.binary64.sign < Format.binary64.inf := by
      rw [hnc_toNat, (Format.packed true (Nat.lt_trans hfc Format.binary64.room)).1]; exact hfc
    have hti_eq : (fmadd64 xi xi negCut).toNat = Fused.fma .binary64 .nearest qnan64
        (Fused.read .binary64 xi.toNat) (Fused.read .binary64 xi.toNat)
        (Fused.read .binary64 (Format.binary64.pack true cut)) := by
      rw [fmadd64_finite (Nat.lt_trans hxr gp.hr) (Nat.lt_trans hxr gp.hr) hnc_fin, hnc_toNat]
    have hti_fin : (fmadd64 xi xi negCut).toNat % Format.binary64.sign < Format.binary64.inf := by
      rw [hti_eq]; exact Nat.lt_of_le_of_lt ht_le gp.hcap
    have hdi_eq : (fmadd64 yi yi (fmadd64 xi xi negCut)).toNat = Fused.fma .binary64 .nearest qnan64
        (Fused.read .binary64 yi.toNat) (Fused.read .binary64 yi.toNat)
        (Fused.read .binary64 (Fused.fma .binary64 .nearest qnan64
          (Fused.read .binary64 xi.toNat) (Fused.read .binary64 xi.toNat)
          (Fused.read .binary64 (Format.binary64.pack true cut)))) := by
      rw [fmadd64_finite (Nat.lt_trans hyr gp.hr) (Nat.lt_trans hyr gp.hr) hti_fin, hti_eq]
    have hdi_fin : (fmadd64 yi yi (fmadd64 xi xi negCut)).toNat % Format.binary64.sign < Format.binary64.inf := by
      rw [hdi_eq]; exact Nat.lt_of_le_of_lt hd_le gp.hdcap
    rw [cmp64_abs_le gp.heps_fin hdi_fin] at hamb
    simp only [hxr, hyr, decide_true, Bool.true_and, decide_eq_false_iff_not, Nat.not_le] at hamb
    have hdi_nz : 0 < (fmadd64 yi yi (fmadd64 xi xi negCut)).toNat % Format.binary64.sign := by omega
    rw [cmp64_lt_zero hdi_fin hdi_nz]
    simp only [hxr, hyr, decide_true, Bool.true_and]
    have hiff := hdec (by rwa [← hdi_eq])
    rw [← hdi_eq] at hiff
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact hiff.symm
  · have hfalse : (decide (xi.toNat % Format.binary64.sign < r) &&
        decide (yi.toNat % Format.binary64.sign < r)) = false := by
      by_cases h1 : xi.toNat % Format.binary64.sign < r
      · have h2 : ¬ (yi.toNat % Format.binary64.sign < r) := fun h2 => hbox ⟨h1, h2⟩
        simp [h1, h2]
      · simp [h1]
    rw [hfalse, Bool.false_and]
    symm
    rw [Bool.eq_false_iff]
    intro hlt
    have ⟨h1, h2, _⟩ := (hypot_lt_iff (by decide) gp.hr0 gp.hr xi.toNat yi.toNat).mp hlt
    exact hbox ⟨h1, h2⟩

/-- **End-to-End Binary64 AVX-512 Verification Theorem (`as_if_hypot_lt_block8`)**:
Exact counterpart of `block16_correct` for the 126-byte FP64 AVX-512 ELF `.text`,
covering ALL 2¹²⁸ pairs of binary64 inputs per lane! -/
theorem block8_correct {p : Permissions} {s : Machine} {r cut cap dcap eps : Nat}
    (gp : GuardParams .binary64 r cut cap dcap eps)
    (hr_reg : (s.zmm z0).toQWord ⟨0, by decide⟩ = BitVec.ofNat 64 r)
    (hc_reg : (s.zmm z1).toQWord ⟨0, by decide⟩ = BitVec.ofNat 64 (Format.binary64.pack true cut))
    (he_reg : (s.zmm z2).toQWord ⟨0, by decide⟩ = BitVec.ofNat 64 eps)
    (hpx : ∀ i : Fin 8, p.read ((s.reg rdi).toNat + 8 * i.val) 8)
    (hpy : ∀ i : Fin 8, p.read ((s.reg rsi).toNat + 8 * i.val) 8)
    (hpres : p.write (s.reg rdx).toNat 1)
    (hpamb : p.write (s.reg rcx).toNat 1)
    (hpstk : p.stack (s.reg rsp).toNat)
    (hdisj_ra : (s.reg rdx).toNat + 1 ≤ (s.reg rcx).toNat ∨ (s.reg rcx).toNat + 1 ≤ (s.reg rdx).toNat)
    (hdisj_rs : (s.reg rdx).toNat + 1 ≤ (s.reg rsp).toNat ∨ (s.reg rsp).toNat + 8 ≤ (s.reg rdx).toNat)
    (hdisj_as : (s.reg rcx).toNat + 1 ≤ (s.reg rsp).toNat ∨ (s.reg rsp).toNat + 8 ≤ (s.reg rcx).toNat) :
    ∃ t, ISA.Run p bytes64 0 s t ∧
      Returns s.toCore t.toCore ∧
      (∀ a, a ≠ (s.reg rdx).toNat → a ≠ (s.reg rcx).toNat → t.mem a = s.mem a) ∧
      let resMask := t.mem (s.reg rdx).toNat
      let ambMask := t.mem (s.reg rcx).toNat
      t.reg rax = ambMask.setWidth 64 ∧
      ∀ i : Fin 8,
        ambMask.getLsbD i.val = false →
        let xi := readQ s.mem ((s.reg rdi).toNat + 8 * i.val)
        let yi := readQ s.mem ((s.reg rsi).toNat + 8 * i.val)
        resMask.getLsbD i.val = ordLt .binary64 (hypot .binary64 qnan64 xi.toNat yi.toNat) r := by
  have hsafe : Safe p s ops64 := by
    simp only [ops64, Safe, Allowed, AllowedSrc, evalAddr_addrOf, step, maskActive,
      putGPR_reg, putZMM_reg, putK_reg, putMem_reg,
      show rdi ≠ rax by decide, show rsi ≠ rax by decide, show rdx ≠ rax by decide,
      show rcx ≠ rax by decide, ↓reduceIte]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial,
      fun i _ => hpx i, fun i _ => hpy i,
      trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      hpres, hpamb, trivial, trivial, trivial⟩
  have ⟨hreg, hrax, hmxcsr, hk2, hk3, hmem⟩ := eval_ops64_summary s
  have hrsp : (eval s ops64).reg rsp = s.reg rsp := hreg rsp (by decide)
  have hstk' : p.stack ((eval s ops64).reg rsp).toNat := by rwa [hrsp]
  refine ⟨{ eval s ops64 with toCore := (eval s ops64).toCore.ret },
    ISA.Run.ret decode64 hsafe hstk', ?_, ?_, ?_, ?_⟩
  · -- System V AMD64 ABI return contract
    have hmem_stk : readLE (eval s ops64).mem (s.reg rsp).toNat 8 = readLE s.mem (s.reg rsp).toNat 8 := by
      rw [hmem, readLE_writeByte_ne (by omega), readLE_writeByte_ne (by omega)]
    refine ⟨?_, ?_, hmxcsr, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Core.ret, Core.write, hrsp]
    · simp [Core.ret, Core.write, hrsp, hmem_stk]
    · simp [Core.ret, Core.write, show rbx ≠ rsp by decide, hreg rbx (by decide)]
    · simp [Core.ret, Core.write, show rbp ≠ rsp by decide, hreg rbp (by decide)]
    · simp [Core.ret, Core.write, show (12 : Reg) ≠ rsp by decide, hreg 12 (by decide)]
    · simp [Core.ret, Core.write, show (13 : Reg) ≠ rsp by decide, hreg 13 (by decide)]
    · simp [Core.ret, Core.write, show (14 : Reg) ≠ rsp by decide, hreg 14 (by decide)]
    · simp [Core.ret, Core.write, show (15 : Reg) ≠ rsp by decide, hreg 15 (by decide)]
  · -- Memory frame preservation
    intro a hnr hna
    change (eval s ops64).mem a = s.mem a
    rw [hmem, writeByte, writeByte]
    simp [hnr, hna]
  · -- RAX = setWidth 64 ambMask
    dsimp only
    have hbm8_lt : ∀ f : Fin 8 → Bool, (buildMask8 f).toNat < 256 := by
      intro f
      have hfold : ∀ (l : List (Fin 8)) (acc : KVal), acc.toNat < 256 →
          (l.foldl (fun a x => if f x then a ||| (BitVec.ofNat 64 1 <<< x.val) else a) acc).toNat < 256 := by
        intro l
        induction l with
        | nil => intro acc h; exact h
        | cons x xs ih =>
          intro acc h
          simp only [List.foldl_cons]
          apply ih
          split
          · rw [BitVec.toNat_or]
            have hsh : (BitVec.ofNat 64 1 <<< x.val).toNat < 256 := by
              have hx := x.isLt
              simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
              have hlt : 1 <<< x.val < 256 := by
                rw [Nat.shiftLeft_eq, Nat.one_mul]
                exact Nat.pow_lt_pow_right (by decide) hx
              rw [show 1 % 2 ^ 64 = 1 from rfl, Nat.mod_eq_of_lt (by omega : 1 <<< x.val < 2 ^ 64)]
              exact hlt
            exact Nat.or_lt_two_pow (n := 8) h hsh
          · exact h
      exact hfold (List.finRange 8) 0 (by decide)
    dsimp only [Core.ret, Core.write]
    rw [ite_eq_right (by decide : rax ≠ rsp), hrax, hmem, writeByte, ite_eq_left rfl]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
    rw [Nat.and_two_pow_sub_one_eq_mod _ 16, Nat.mod_eq_of_lt (Nat.lt_trans (hbm8_lt _) (by decide)),
      Nat.mod_eq_of_lt (hbm8_lt _), Nat.mod_eq_of_lt (Nat.lt_trans (hbm8_lt _) (by decide))]
  · -- Per-lane mathematical soundness!
    dsimp only
    intro i hamb
    have hmem_res : (eval s ops64).mem (s.reg rdx).toNat = ((eval s ops64).k k3).setWidth 8 := by
      rw [hmem, hk3, writeByte, ite_eq_right (by omega), writeByte, ite_eq_left rfl]
    have hmem_amb : (eval s ops64).mem (s.reg rcx).toNat = ((eval s ops64).k k2).setWidth 8 := by
      rw [hmem, hk2, writeByte, ite_eq_left rfl]
    change ((eval s ops64).mem (s.reg rcx).toNat).getLsbD i.val = false at hamb
    change ((eval s ops64).mem (s.reg rdx).toNat).getLsbD i.val = _
    rw [hmem_amb, hk2] at hamb
    rw [hmem_res, hk3]
    simp only [BitVec.getLsbD_setWidth, show i.val < 8 from i.isLt, decide_true, Bool.true_and, buildMask8_bit] at hamb ⊢
    rw [hr_reg, hc_reg] at hamb ⊢
    rw [he_reg] at hamb
    exact lane64_sound gp _ _ hamb

end AsIf.X86.HypotBlock
