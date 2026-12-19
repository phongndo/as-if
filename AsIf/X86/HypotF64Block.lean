import AsIf.X86.ISA.Semantics
import AsIf.Optimizations.HypotCompare
import AsIf.Optimizations.HypotExact

/-!
End-to-end machine-code verification of `as_if_hypotf_lt_f64_block8` (130 bytes,
AVX-512 branchless widened binary64 Sterbenz 8-lane FP32 `hypotf(x, y) < r`
kernel from `kernels/x86_64/hypot_lt.S`).

Directly decodes the exact 130-byte ELF `.text` sequence via
`AsIf.X86.ISA.decodeAt` and proves:
1. Unique terminating execution (`ISA.Run`) obeying the System V AMD64 ABI
   return and callee-saved register contract (`Core.Returns`).
2. Read/stack permission safety and ZERO memory writes (`s'.mem = s.mem`).
3. For EVERY lane `i : Fin 8`, EVERY arbitrary 32-bit IEEE-754 pair `(x_i, y_i)`
   (including NaNs, ±∞, ±0, subnormals, `FLT_MAX`, and Pythagorean ties), and
   EVERY positive finite binary32 threshold `r32` (both even AND odd bit parity):
   bit `i` of the returned 8-bit mask in `RAX` equals exact IEEE-754-2019
   `ordLt .binary32 (hypot .binary32 qnan32 x_i y_i) r32` with ZERO ambiguity
   and ZERO fallback!
-/

namespace AsIf.X86.HypotF64Block

open AsIf AsIf.X86 AsIf.X86.ISA AsIf.X86.ISA.FloatOps
open AsIf.Grid AsIf.Format AsIf.Fused AsIf.Hypot AsIf.HypotCompare AsIf.HypotExact

/-- Exact 130-byte `.text` of `as_if_hypotf_lt_f64_block8`. -/
def bytesF64Block8 : Code :=
  [ 0x62, 0xf1, 0x7c, 0x48, 0x5a, 0x17, 0x62, 0xf1, 0x7c, 0x48, 0x5a, 0x1e, 0x48, 0xb8, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0x7f, 0x62, 0xf2, 0xfd, 0x48, 0x7c, 0xe0, 0x62, 0xf2, 0xfd, 0x48,
    0x19, 0xc0, 0x62, 0xf2, 0xfd, 0x48, 0x19, 0xc9, 0x62, 0xf1, 0xed, 0x48, 0xdb, 0xd4, 0x62, 0xf1,
    0xe5, 0x48, 0xdb, 0xdc, 0x62, 0xf1, 0xed, 0x48, 0xc2, 0xc8, 0x11, 0x62, 0xf1, 0xe5, 0x49, 0xc2,
    0xc8, 0x11, 0x62, 0xf1, 0xed, 0x48, 0x59, 0xd2, 0x62, 0xf1, 0xe5, 0x48, 0x59, 0xdb, 0x62, 0xf1,
    0xed, 0x48, 0x5f, 0xe3, 0x62, 0xf1, 0xed, 0x48, 0x5d, 0xeb, 0x62, 0xf1, 0xf5, 0x48, 0x5c, 0xcc,
    0x85, 0xd2, 0x75, 0x0f, 0x62, 0xf1, 0xd5, 0x49, 0xc2, 0xd1, 0x11, 0xc5, 0xf8, 0x93, 0xc2, 0xc5,
    0xf8, 0x77, 0xc3, 0x62, 0xf1, 0xd5, 0x49, 0xc2, 0xd1, 0x12, 0xc5, 0xf8, 0x93, 0xc2, 0xc5, 0xf8,
    0x77, 0xc3 ]

private abbrev z0 : ZReg := ⟨0, by decide⟩
private abbrev z1 : ZReg := ⟨1, by decide⟩
private abbrev z2 : ZReg := ⟨2, by decide⟩
private abbrev z3 : ZReg := ⟨3, by decide⟩
private abbrev z4 : ZReg := ⟨4, by decide⟩
private abbrev z5 : ZReg := ⟨5, by decide⟩
private abbrev k0 : KReg := ⟨0, by decide⟩
private abbrev k1 : KReg := ⟨1, by decide⟩
private abbrev k2 : KReg := ⟨2, by decide⟩
private def addrOf (r : Reg) : Addr := ⟨some r, none, 0⟩

private def ops_0 : List Instr :=
  [ .vcvtps2pdMem z2 k0 false (addrOf rdi),
    .vcvtps2pdMem z3 k0 false (addrOf rsi),
    .movImm64 rax (BitVec.ofNat 64 0x7fffffffffffffff),
    .vpbcast64GPR z4 k0 false rax,
    .vbcst64Reg z0 k0 false z0,
    .vbcst64Reg z1 k0 false z1,
    .vint64 .band z2 k0 false z2 (.reg z4),
    .vint64 .band z3 k0 false z3 (.reg z4),
    .vcmp64 k1 k0 z2 (.reg z0) 17,
    .vcmp64 k1 k1 z3 (.reg z0) 17,
    .vfp64 .mul z2 k0 false z2 (.reg z2),
    .vfp64 .mul z3 k0 false z3 (.reg z3),
    .vfp64 .max z4 k0 false z2 (.reg z3),
    .vfp64 .min z5 k0 false z2 (.reg z3),
    .vfp64 .sub z1 k0 false z1 (.reg z4),
    .test32 rdx rdx ]

private def ops_even : List Instr :=
  [ .vcmp64 k2 k1 z5 (.reg z1) 17,
    .kmovWToGPR rax k2,
    .vzeroupper ]

private def ops_odd : List Instr :=
  [ .vcmp64 k2 k1 z5 (.reg z1) 18,
    .kmovWToGPR rax k2,
    .vzeroupper ]

/-- Kernel-checked decoding of all 3 basic blocks in `as_if_hypotf_lt_f64_block8`. -/
theorem decode_0   : decodeAt bytesF64Block8 0   = some (ops_0,    .jcc .nz 115 100) := by decide +kernel
theorem decode_100 : decodeAt bytesF64Block8 100 = some (ops_even, .ret)             := by decide +kernel
theorem decode_115 : decodeAt bytesF64Block8 115 = some (ops_odd,  .ret)             := by decide +kernel

private theorem evalAddr_addrOf (s : Machine) (r : Reg) : evalAddr s (addrOf r) = s.reg r := by
  simp [evalAddr, addrOf]

/-! ### Bit-level IEEE-754 bridges -/

private theorem pow_f32ToF64Shift :
    2 ^ (Format.binary64.q - Format.binary32.q) = 2 ^ f32ToF64Shift :=
  congrArg (2 ^ ·) rfl

private theorem mask63_toNat (x : QWord) :
    (x &&& BitVec.ofNat 64 0x7fffffffffffffff).toNat = x.toNat % Format.binary64.sign := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat]
  change x.toNat &&& (2 ^ 63 - 1) = x.toNat % 2 ^ 63
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 63

private theorem pack64_bound (s : Bool) {m : Nat} (hm : m < Format.binary64.sign) :
    Format.binary64.pack s m < 2 ^ 64 := by
  have hsign : Format.binary64.sign = 2 ^ 63 := rfl
  unfold Format.pack; split <;> omega

private theorem f32ToF64_bound (a : DWord) : f32ToF64Nat a.toNat < 2 ^ 64 := by
  unfold f32ToF64Nat
  dsimp only
  split
  · apply pack64_bound
    have hp : ((a.toNat % Format.binary32.sign % 0x800000) ||| 0x400000) < 0x800000 :=
      Nat.or_lt_two_pow (n := 23) (Nat.mod_lt _ (by decide)) (by decide)
    change 0x7ff0000000000000 + _ * 2 ^ 29 < 0x8000000000000000
    omega
  · split
    · exact pack64_bound _ Format.binary64.room
    · split
      · exact pack64_bound _ (by decide)
      · have hm : a.toNat % Format.binary32.sign < Format.binary32.inf := by omega
        obtain ⟨u, hu, heq, _⟩ := widen_f32_exact hm
        rw [pow_f32ToF64Shift, heq]
        exact pack64_bound _ (Nat.lt_trans hu Format.binary64.room)

private theorem abs_f32ToF64_finite {w : DWord} (hfin : w.toNat % Format.binary32.sign < Format.binary32.inf) :
    ∃ u < Format.binary64.inf,
      (f32ToF64 w &&& BitVec.ofNat 64 0x7fffffffffffffff).toNat = u ∧
      value Format.binary64.n u = value Format.binary32.n (w.toNat % Format.binary32.sign) * 2 ^ f32ToF64Shift := by
  rw [mask63_toNat, f32ToF64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (f32ToF64_bound w)]
  unfold f32ToF64Nat
  have hnotnan : ¬ (Format.binary32.inf < w.toNat % Format.binary32.sign) := by omega
  have hnotinf : w.toNat % Format.binary32.sign ≠ Format.binary32.inf := by omega
  simp only [hnotnan, hnotinf, ↓reduceIte]
  by_cases hz : w.toNat % Format.binary32.sign = 0
  · simp only [hz, ↓reduceIte]
    refine ⟨0, by decide, ?_, by rw [show value Format.binary32.n 0 = 0 from rfl, Nat.zero_mul]; rfl⟩
    exact (Format.packed _ (by decide : 0 < Format.binary64.sign)).1
  · simp only [hz, ↓reduceIte]
    obtain ⟨u, hu, heq, hval⟩ := widen_f32_exact hfin
    refine ⟨u, hu, ?_, hval⟩
    rw [pow_f32ToF64Shift, heq]
    exact (Format.packed _ (Nat.lt_trans hu Format.binary64.room)).1

private theorem word64_of_nan {x : Nat} (h : Format.binary64.inf < x % Format.binary64.sign) :
    Ordered.word .binary64 x = 0 := by
  unfold Ordered.word Format.rank Format.classify Ordered.key
  simp only [h, ↓reduceIte]

private theorem abs_f32ToF64_nan {w : DWord} (hnan : Format.binary32.inf < w.toNat % Format.binary32.sign) :
    Ordered.word .binary64 (f32ToF64 w &&& BitVec.ofNat 64 0x7fffffffffffffff).toNat = 0 := by
  apply word64_of_nan
  rw [mask63_toNat, f32ToF64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (f32ToF64_bound w)]
  unfold f32ToF64Nat
  simp only [hnan, ↓reduceIte]
  have hp_lo : 0 < ((w.toNat % Format.binary32.sign % 0x800000) ||| 0x400000) := by
    have hbit := Nat.testBit_or (w.toNat % Format.binary32.sign % 0x800000) 0x400000 22
    have h22 : Nat.testBit 0x400000 22 = true := by decide
    rw [h22, Bool.or_true] at hbit
    have : (w.toNat % Format.binary32.sign % 0x800000 ||| 0x400000) / 2 ^ 22 % 2 = 1 := by
      simpa [Nat.testBit, Nat.shiftRight_eq_div_pow] using hbit
    omega
  have hp_hi : ((w.toNat % Format.binary32.sign % 0x800000) ||| 0x400000) < 0x800000 :=
    Nat.or_lt_two_pow (n := 23) (Nat.mod_lt _ (by decide)) (by decide)
  have hlt : Format.binary64.inf + ((w.toNat % Format.binary32.sign % 0x800000) ||| 0x400000) * 2 ^ 29 <
      Format.binary64.sign := by
    change 0x7ff0000000000000 + _ * 2 ^ 29 < 0x8000000000000000; omega
  rw [(Format.packed _ hlt).1, Nat.mod_eq_of_lt hlt]
  omega

private theorem abs_f32ToF64_inf {w : DWord} (hinf : w.toNat % Format.binary32.sign = Format.binary32.inf) :
    (f32ToF64 w &&& BitVec.ofNat 64 0x7fffffffffffffff).toNat = Format.binary64.inf := by
  rw [mask63_toNat, f32ToF64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (f32ToF64_bound w)]
  unfold f32ToF64Nat
  simp only [hinf, ↓reduceIte]
  exact (Format.packed _ Format.binary64.room).1

private theorem f32ToF64_pos_finite {r : Nat} (hr0 : 0 < r) (hr : r < Format.binary32.inf) :
    ∃ ur < Format.binary64.inf,
      (f32ToF64 (BitVec.ofNat 32 r)).toNat = ur ∧
      value Format.binary64.n ur = value Format.binary32.n r * 2 ^ f32ToF64Shift := by
  have hr_lt32 : r < 2 ^ 32 := Nat.lt_trans hr (by decide)
  have hr_mod : r % Format.binary32.sign = r := Nat.mod_eq_of_lt (Nat.lt_trans hr Format.binary32.room)
  have hpos : ¬ (Format.binary32.sign ≤ r) := by
    have := Format.binary32.room; omega
  rw [f32ToF64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (f32ToF64_bound _)]
  unfold f32ToF64Nat
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr_lt32, hr_mod]
  have hnotnan : ¬ (Format.binary32.inf < r) := by omega
  have hnotinf : r ≠ Format.binary32.inf := by omega
  have hnot0 : r ≠ 0 := by omega
  simp only [hpos, decide_false, hnotnan, hnotinf, hnot0, ↓reduceIte, Format.pack]
  obtain ⟨ur, hur, heq, hval⟩ := widen_f32_exact hr
  rw [pow_f32ToF64Shift, heq]
  exact ⟨ur, hur, rfl, hval⟩

/-- `cmp64 17 (abs (f32ToF64 w)) (f32ToF64 r32) = true ↔ w % sign < r32`. -/
private theorem cmp64_abs_widen_lt_iff {r32 : Nat} (hr0 : 0 < r32) (hr : r32 < Format.binary32.inf) (w : DWord) :
    cmp64 17 (f32ToF64 w &&& BitVec.ofNat 64 0x7fffffffffffffff) (f32ToF64 (BitVec.ofNat 32 r32)) = true ↔
      w.toNat % Format.binary32.sign < r32 := by
  obtain ⟨ur, hur, hreq, hrval⟩ := f32ToF64_pos_finite hr0 hr
  rw [cmp64_lt_oq, decide_eq_true_eq, hreq, word_pos_finite .binary64 hur]
  have hzero : 0 < Ordered.zero .binary64 := by decide
  by_cases hnan : Format.binary32.inf < w.toNat % Format.binary32.sign
  · rw [abs_f32ToF64_nan hnan]; omega
  · by_cases hinf : w.toNat % Format.binary32.sign = Format.binary32.inf
    · rw [abs_f32ToF64_inf hinf]
      have htop : Ordered.word .binary64 Format.binary64.inf = Ordered.zero .binary64 + Format.binary64.inf := by
        have := Ordered.word_pack .binary64 false (Nat.le_refl Format.binary64.inf)
        simpa [Format.pack, Ordered.signed] using this
      rw [htop]; omega
    · have hfin : w.toNat % Format.binary32.sign < Format.binary32.inf := by omega
      obtain ⟨u, hu, hueq, huval⟩ := abs_f32ToF64_finite hfin
      rw [hueq, word_pos_finite .binary64 hu]
      constructor
      · intro ⟨_, hlt⟩
        have hult : u < ur := by omega
        have hvlt : value Format.binary64.n u < value Format.binary64.n ur :=
          increasing Format.binary64.nt hult
        rw [huval, hrval] at hvlt
        have hv32 : value Format.binary32.n (w.toNat % Format.binary32.sign) < value Format.binary32.n r32 :=
          Nat.lt_of_mul_lt_mul_right hvlt
        exact Nat.lt_of_not_ge fun hge => by
          have : value Format.binary32.n r32 ≤ value Format.binary32.n (w.toNat % Format.binary32.sign) := by
            rcases Nat.eq_or_lt_of_le hge with eq | lt
            · exact Nat.le_of_eq (congrArg _ eq)
            · exact Nat.le_of_lt (increasing Format.binary32.nt lt)
          omega
      · intro hlt
        have hv32 : value Format.binary32.n (w.toNat % Format.binary32.sign) < value Format.binary32.n r32 :=
          increasing Format.binary32.nt hlt
        have hv64 : value Format.binary64.n u < value Format.binary64.n ur := by
          rw [huval, hrval]
          exact Nat.mul_lt_mul_of_pos_right hv32 (Nat.pow_pos (by decide))
        have hult : u < ur := Nat.lt_of_not_ge fun hge => by
          have : value Format.binary64.n ur ≤ value Format.binary64.n u := by
            rcases Nat.eq_or_lt_of_le hge with eq | lt
            · exact Nat.le_of_eq (congrArg _ eq)
            · exact Nat.le_of_lt (increasing Format.binary64.nt lt)
          omega
        omega

/-- Exact binary64 squaring of a widened finite binary32 magnitude. -/
private theorem mul64_widen_sq {a u : Nat} (ha : a < Format.binary32.inf) (hu : u < Format.binary64.inf)
    (hvu : value Format.binary64.n u = value Format.binary32.n a * 2 ^ f32ToF64Shift) :
    ∃ p < Format.binary64.inf,
      (mul64 (BitVec.ofNat 64 u) (BitVec.ofNat 64 u)).toNat = p ∧
      value Format.binary64.n p * 2 ^ Format.binary64.q = (value Format.binary32.n a * 2 ^ f32ToF64Shift) ^ 2 := by
  obtain ⟨p, hp, hround, hvp⟩ := widen_f32_sq_exact ha
  refine ⟨p, hp, ?_, hvp⟩
  have hu64 : u < 2 ^ 64 := Nat.lt_trans hu (by decide)
  have hu_sign : u < Format.binary64.sign := Nat.lt_trans hu Format.binary64.room
  have hmod : u % Format.binary64.sign = u := Nat.mod_eq_of_lt hu_sign
  have hnotnan : isNaN .binary64 u = false := by
    unfold isNaN; rw [hmod]; exact decide_eq_false (by omega)
  have hread : Fused.read .binary64 u = .finite (↑(value Format.binary64.n u)) false := by
    unfold Fused.read; rw [hmod]
    have h1 : ¬ (Format.binary64.inf < u) := by omega
    have h2 : u ≠ Format.binary64.inf := by omega
    have h3 : ¬ (Format.binary64.sign ≤ u) := by omega
    simp [h1, h2, h3]
  have hmul_ex : (Fused.read .binary64 u).mul (Fused.read .binary64 u) =
      .finite (↑((value Format.binary32.n a * 2 ^ f32ToF64Shift) ^ 2 : Nat)) false := by
    rw [hread]
    dsimp only [Exact.mul]
    rw [Bool.xor_self, hvu, Nat.pow_two, ← Int.natCast_mul]
  have hneg : ∀ x : Nat, Fused.negative (↑x : Int) false = false := fun x => by
    unfold Fused.negative
    simp only [Bool.and_false, Bool.or_false]
    exact decide_eq_false (Int.not_lt.mpr (Int.natCast_nonneg x))
  have hwrite : Fused.write .binary64 .nearest qnan64
      (.finite (↑((value Format.binary32.n a * 2 ^ f32ToF64Shift) ^ 2 : Nat)) false) = p := by
    dsimp only [Fused.write, Fused.magnitude]
    rw [hneg, Int.natAbs_natCast, hround]
    rfl
  simp only [mul64, fmul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu64, nan2, hnotnan,
    Bool.false_eq_true, ↓reduceIte, hmul_ex, hwrite,
    Nat.mod_eq_of_lt (Nat.lt_trans hp (by decide : Format.binary64.inf < 2 ^ 64))]

/-- Exact `sub64 m2 pa` when `pa < m2 < Format.binary64.inf`. -/
private theorem sub64_pos_finite {m2 pa : Nat} (hm2 : m2 < Format.binary64.inf) (hpa : pa < Format.binary64.inf)
    (hlt : value Format.binary64.n pa < value Format.binary64.n m2) :
    (sub64 (BitVec.ofNat 64 m2) (BitVec.ofNat 64 pa)).toNat =
      round .binary64 1 (value Format.binary64.n m2 - value Format.binary64.n pa) := by
  have hm64 : m2 < 2 ^ 64 := Nat.lt_trans hm2 (by decide)
  have hp64 : pa < 2 ^ 64 := Nat.lt_trans hpa (by decide)
  have hm_s : m2 < Format.binary64.sign := Nat.lt_trans hm2 Format.binary64.room
  have hp_s : pa < Format.binary64.sign := Nat.lt_trans hpa Format.binary64.room
  have hm_mod : m2 % Format.binary64.sign = m2 := Nat.mod_eq_of_lt hm_s
  have hp_mod : pa % Format.binary64.sign = pa := Nat.mod_eq_of_lt hp_s
  have hnm : isNaN .binary64 m2 = false := by unfold isNaN; rw [hm_mod]; exact decide_eq_false (by omega)
  have hnp : isNaN .binary64 pa = false := by unfold isNaN; rw [hp_mod]; exact decide_eq_false (by omega)
  have hrm : Fused.read .binary64 m2 = .finite (↑(value Format.binary64.n m2)) false := by
    unfold Fused.read; rw [hm_mod]
    simp [show ¬ (Format.binary64.inf < m2) by omega, show m2 ≠ Format.binary64.inf by omega,
      show ¬ (Format.binary64.sign ≤ m2) by omega]
  have hfneg_pa : fneg .binary64 pa = Format.binary64.sign + pa := by
    unfold fneg
    have hsign : Format.binary64.sign = 2 ^ 63 := rfl
    rw [hsign]
    have hbit : ∀ j, (pa ^^^ 2 ^ 63).testBit j = (2 ^ 63 + pa).testBit j := by
      intro j
      rw [Nat.testBit_xor, Nat.testBit_two_pow]
      by_cases hj : j < 63
      · have hne : decide (63 = j) = false := decide_eq_false (by omega)
        rw [hne, Bool.xor_false]
        have hadd : (2 ^ 63 + pa) / 2 ^ j = 2 ^ (63 - j) + pa / 2 ^ j := by
          have : 2 ^ 63 = 2 ^ j * 2 ^ (63 - j) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hj)]
          rw [this, Nat.mul_add_div (Nat.pow_pos (by decide : 0 < 2))]
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hadd]
        have heven : 2 ^ (63 - j) % 2 = 0 := by
          have h1 : 63 - j = (63 - j - 1) + 1 := by omega
          rw [h1, Nat.pow_succ]; omega
        have hmod_eq : (2 ^ (63 - j) + pa / 2 ^ j) % 2 = (pa / 2 ^ j) % 2 := by omega
        have : 1 &&& (2 ^ (63 - j) + pa / 2 ^ j) = 1 &&& (pa / 2 ^ j) := by
          rw [Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod, hmod_eq]
        rw [this]
      · by_cases hj63 : j = 63
        · subst hj63
          have hpa_lt : pa < 2 ^ 63 := hp_s
          simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hpa_lt]
          have hadd : (2 ^ 63 + pa) / 2 ^ 63 = 1 := by
            rw [Nat.add_comm, Nat.add_div_right _ (by decide), Nat.div_eq_of_lt hpa_lt]
          rw [hadd]; decide
        · have hgt : 63 < j := by omega
          have hne : decide (63 = j) = false := decide_eq_false (by omega)
          have hpa_lt : pa < 2 ^ j := Nat.lt_trans hp_s (Nat.pow_lt_pow_right (by decide : 1 < 2) hgt)
          have hsum_lt : 2 ^ 63 + pa < 2 ^ j := by
            have h2 : 2 ^ 63 + 2 ^ 63 = 2 ^ 64 := by decide
            have h3 : 2 ^ 64 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
            omega
          simp only [hne, Bool.xor_false, Nat.testBit, Nat.shiftRight_eq_div_pow,
            Nat.div_eq_of_lt hpa_lt, Nat.div_eq_of_lt hsum_lt]
    exact Nat.eq_of_testBit_eq hbit
  have hrp : Fused.read .binary64 (fneg .binary64 pa) = .finite (-(↑(value Format.binary64.n pa) : Int)) true := by
    rw [hfneg_pa]
    unfold Fused.read
    have hmod' : (Format.binary64.sign + pa) % Format.binary64.sign = pa := by
      rw [Nat.add_mod_left, hp_mod]
    rw [hmod']
    simp [show ¬ (Format.binary64.inf < pa) by omega, show pa ≠ Format.binary64.inf by omega,
      show Format.binary64.sign ≤ Format.binary64.sign + pa by omega]
  have hsub_int : (↑(value Format.binary64.n m2) : Int) + -(↑(value Format.binary64.n pa) : Int) =
      ↑(value Format.binary64.n m2 - value Format.binary64.n pa) := by omega
  have hadd : Exact.add .nearest (.finite (↑(value Format.binary64.n m2)) false)
      (.finite (-(↑(value Format.binary64.n pa) : Int)) true) =
      .finite (↑(value Format.binary64.n m2 - value Format.binary64.n pa)) false := by
    have hneg_m2 : Fused.negative (↑(value Format.binary64.n m2) : Int) false = false := by
      unfold Fused.negative
      simp only [Bool.and_false, Bool.or_false]
      exact decide_eq_false (Int.not_lt.mpr (Int.natCast_nonneg _))
    dsimp only [Exact.add]
    rw [hsub_int, hneg_m2]
    rfl
  have hscale : (Exact.finite (↑(value Format.binary64.n m2 - value Format.binary64.n pa)) false).scale
      Format.binary64.q =
      .finite (↑((value Format.binary64.n m2 - value Format.binary64.n pa) * 2 ^ Format.binary64.q)) false := by
    unfold Exact.scale
    simp only [Int.natCast_mul]
  have hround_eq : round .binary64 (2 ^ Format.binary64.q)
      ((value Format.binary64.n m2 - value Format.binary64.n pa) * 2 ^ Format.binary64.q) =
      round .binary64 1 (value Format.binary64.n m2 - value Format.binary64.n pa) := by
    have ⟨_, hrc1⟩ := round_correct .binary64 (d := 1) (by decide)
      (value Format.binary64.n m2 - value Format.binary64.n pa)
    have ⟨_, hrcQ⟩ := round_correct .binary64 (d := 2 ^ Format.binary64.q) (Nat.pow_pos (by decide))
      ((value Format.binary64.n m2 - value Format.binary64.n pa) * 2 ^ Format.binary64.q)
    have hcut : ∀ i, i < Format.binary64.inf →
        (i < round .binary64 (2 ^ Format.binary64.q)
          ((value Format.binary64.n m2 - value Format.binary64.n pa) * 2 ^ Format.binary64.q) ↔
          i < round .binary64 1 (value Format.binary64.n m2 - value Format.binary64.n pa)) := by
      intro i hi
      rw [hrcQ i hi, hrc1 i hi]
      unfold Above
      simp only [Nat.one_mul]
      have hP : 0 < 2 ^ Format.binary64.q := Nat.pow_pos (by decide)
      have hL : 2 ^ Format.binary64.q * value Format.binary64.n i +
          2 ^ Format.binary64.q * value Format.binary64.n (i + 1) =
          (value Format.binary64.n i + value Format.binary64.n (i + 1)) * 2 ^ Format.binary64.q := by
        rw [← Nat.mul_add, Nat.mul_comm]
      have hR : 2 * ((value Format.binary64.n m2 - value Format.binary64.n pa) * 2 ^ Format.binary64.q) =
          (2 * (value Format.binary64.n m2 - value Format.binary64.n pa)) * 2 ^ Format.binary64.q := by
        rw [Nat.mul_assoc]
      rw [hL, hR]
      exact ⟨fun h => by
        rcases h with hl | ⟨he, ho⟩
        · exact Or.inl (Nat.lt_of_mul_lt_mul_right hl)
        · exact Or.inr ⟨Nat.eq_of_mul_eq_mul_right hP he, ho⟩,
        fun h => by
        rcases h with hl | ⟨he, ho⟩
        · exact Or.inl (Nat.mul_lt_mul_of_pos_right hl hP)
        · exact Or.inr ⟨congrArg (· * 2 ^ Format.binary64.q) he, ho⟩⟩
    have hle1 : round .binary64 1 (value Format.binary64.n m2 - value Format.binary64.n pa) ≤ Format.binary64.inf :=
      (round_correct .binary64 (by decide) _).1
    have hleQ : round .binary64 (2 ^ Format.binary64.q)
        ((value Format.binary64.n m2 - value Format.binary64.n pa) * 2 ^ Format.binary64.q) ≤ Format.binary64.inf :=
      (round_correct .binary64 (Nat.pow_pos (by decide)) _).1
    rcases Nat.lt_trichotomy
        (round .binary64 (2 ^ Format.binary64.q) ((value Format.binary64.n m2 - value Format.binary64.n pa) * 2 ^ Format.binary64.q))
        (round .binary64 1 (value Format.binary64.n m2 - value Format.binary64.n pa)) with h1 | heq | h2
    · exfalso; exact Nat.lt_irrefl _ ((hcut _ (Nat.lt_of_lt_of_le h1 hle1)).mpr h1)
    · exact heq
    · exfalso; exact Nat.lt_irrefl _ ((hcut _ (Nat.lt_of_lt_of_le h2 hleQ)).mp h2)
  have hdiff_le : round .binary64 1 (value Format.binary64.n m2 - value Format.binary64.n pa) ≤ m2 := by
    have h1 : round .binary64 1 (value Format.binary64.n m2 - value Format.binary64.n pa) ≤
        round .binary64 1 (value Format.binary64.n m2) :=
      round_mono .binary64 (by decide : 0 < 1) (by decide : 0 < 1)
        (by simpa only [Nat.one_mul] using Nat.sub_le (value Format.binary64.n m2) (value Format.binary64.n pa))
    have h2 : round .binary64 1 (value Format.binary64.n m2) = m2 := by
      simpa using round_exact .binary64 (d := 1) (by decide) (Nat.le_of_lt hm2)
    omega
  have hneg : ∀ x : Nat, Fused.negative (↑x : Int) false = false := fun x => by
    unfold Fused.negative
    simp only [Bool.and_false, Bool.or_false]
    exact decide_eq_false (Int.not_lt.mpr (Int.natCast_nonneg x))
  have hwrite : Fused.write .binary64 .nearest (nan2 .binary64 qbit64 qnan64 m2 pa)
      (.finite (↑((value Format.binary64.n m2 - value Format.binary64.n pa) * 2 ^ Format.binary64.q)) false) =
      round .binary64 1 (value Format.binary64.n m2 - value Format.binary64.n pa) := by
    dsimp only [Fused.write, Fused.magnitude]
    rw [hneg, Int.natAbs_natCast, hround_eq]
    rfl
  simp only [sub64, fsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm64, Nat.mod_eq_of_lt hp64,
    hrm, hrp, hadd, hscale, hwrite,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hdiff_le hm64)]

/-- Exact lane-level correctness of the widened binary64 Sterbenz pipeline for ALL
`2^64` binary32 input pairs `(wx, wy)` and ALL positive finite `r32` (both parities!). -/
theorem lane_f64_sterbenz_exact {r32 m2 : Nat}
    (hr0 : 0 < r32) (hr : r32 < Format.binary32.inf)
    (hm2_fin : m2 < Format.binary64.inf)
    (hm2 : 4 * (value Format.binary64.n m2 * 2 ^ Format.binary64.q) =
      midpoint4 Format.binary32.n (r32 - 1) * (2 ^ f32ToF64Shift) ^ 2)
    (wx wy : DWord) :
    let r64 := f32ToF64 (BitVec.ofNat 32 r32)
    let ax := f32ToF64 wx &&& BitVec.ofNat 64 0x7fffffffffffffff
    let ay := f32ToF64 wy &&& BitVec.ofNat 64 0x7fffffffffffffff
    let inbox := cmp64 17 ax r64 && cmp64 17 ay r64
    let x2 := mul64 ax ax
    let y2 := mul64 ay ay
    let pa := max64 x2 y2
    let pb := min64 x2 y2
    let diff := sub64 (BitVec.ofNat 64 m2) pa
    let want := HypotCompare.ordLt .binary32 (Hypot.hypot .binary32 qnan32 wx.toNat wy.toNat) r32
    (r32 % 2 = 0 → (inbox && cmp64 17 pb diff) = want) ∧
    (r32 % 2 = 1 → (inbox && cmp64 18 pb diff) = want) := by
  dsimp only
  have hqnan : Format.binary32.inf < qnan32 % Format.binary32.sign := by decide
  have hwant_iff := hypot_lt_iff hqnan hr0 hr wx.toNat wy.toNat
  have hbox_x := cmp64_abs_widen_lt_iff hr0 hr wx
  have hbox_y := cmp64_abs_widen_lt_iff hr0 hr wy
  by_cases hbox : wx.toNat % Format.binary32.sign < r32 ∧ wy.toNat % Format.binary32.sign < r32
  · have hcx : cmp64 17 (f32ToF64 wx &&& BitVec.ofNat 64 0x7fffffffffffffff)
        (f32ToF64 (BitVec.ofNat 32 r32)) = true := hbox_x.mpr hbox.1
    have hcy : cmp64 17 (f32ToF64 wy &&& BitVec.ofNat 64 0x7fffffffffffffff)
        (f32ToF64 (BitVec.ofNat 32 r32)) = true := hbox_y.mpr hbox.2
    simp only [hcx, hcy, Bool.and_true, Bool.true_and]
    have hx_fin : wx.toNat % Format.binary32.sign < Format.binary32.inf := Nat.lt_trans hbox.1 hr
    have hy_fin : wy.toNat % Format.binary32.sign < Format.binary32.inf := Nat.lt_trans hbox.2 hr
    obtain ⟨ux, hux, hux_eq, hux_val⟩ := abs_f32ToF64_finite hx_fin
    obtain ⟨uy, huy, huy_eq, huy_val⟩ := abs_f32ToF64_finite hy_fin
    have hax_bv : (f32ToF64 wx &&& BitVec.ofNat 64 0x7fffffffffffffff) = BitVec.ofNat 64 ux :=
      BitVec.eq_of_toNat_eq (by rw [hux_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hux (by decide))])
    have hay_bv : (f32ToF64 wy &&& BitVec.ofNat 64 0x7fffffffffffffff) = BitVec.ofNat 64 uy :=
      BitVec.eq_of_toNat_eq (by rw [huy_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans huy (by decide))])
    rw [hax_bv, hay_bv]
    obtain ⟨px, hpx, hpx_eq, hpx_val⟩ := mul64_widen_sq hx_fin hux hux_val
    obtain ⟨py, hpy, hpy_eq, hpy_val⟩ := mul64_widen_sq hy_fin huy huy_val
    have hx2_bv : mul64 (BitVec.ofNat 64 ux) (BitVec.ofNat 64 ux) = BitVec.ofNat 64 px :=
      BitVec.eq_of_toNat_eq (by rw [hpx_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hpx (by decide))])
    have hy2_bv : mul64 (BitVec.ofNat 64 uy) (BitVec.ofNat 64 uy) = BitVec.ofNat 64 py :=
      BitVec.eq_of_toNat_eq (by rw [hpy_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hpy (by decide))])
    rw [hx2_bv, hy2_bv]
    have hpx64 : px < 2 ^ 64 := Nat.lt_trans hpx (by decide)
    have hpy64 : py < 2 ^ 64 := Nat.lt_trans hpy (by decide)
    have hwpx : Ordered.word .binary64 px = Ordered.zero .binary64 + px := word_pos_finite .binary64 hpx
    have hwpy : Ordered.word .binary64 py = Ordered.zero .binary64 + py := word_pos_finite .binary64 hpy
    have hzero : 0 < Ordered.zero .binary64 := by decide
    have hmax_val : (max64 (BitVec.ofNat 64 px) (BitVec.ofNat 64 py)).toNat = max px py := by
      simp only [max64, fmax, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpx64, Nat.mod_eq_of_lt hpy64,
        hwpx, hwpy, show ¬ (Ordered.zero .binary64 + px = 0 ∨ Ordered.zero .binary64 + py = 0) by omega,
        ↓reduceIte]
      by_cases hlt : py < px
      · simp [show Ordered.zero .binary64 + py < Ordered.zero .binary64 + px by omega,
          Nat.mod_eq_of_lt hpx64, Nat.max_eq_left (Nat.le_of_lt hlt)]
      · simp [show ¬ (Ordered.zero .binary64 + py < Ordered.zero .binary64 + px) by omega,
          Nat.mod_eq_of_lt hpy64, Nat.max_eq_right (Nat.le_of_not_lt hlt)]
    have hmin_val : (min64 (BitVec.ofNat 64 px) (BitVec.ofNat 64 py)).toNat = min px py := by
      simp only [min64, fmin, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpx64, Nat.mod_eq_of_lt hpy64,
        hwpx, hwpy, show ¬ (Ordered.zero .binary64 + px = 0 ∨ Ordered.zero .binary64 + py = 0) by omega,
        ↓reduceIte]
      by_cases hlt : px < py
      · simp [show Ordered.zero .binary64 + px < Ordered.zero .binary64 + py by omega,
          Nat.mod_eq_of_lt hpx64, Nat.min_eq_left (Nat.le_of_lt hlt)]
      · simp [show ¬ (Ordered.zero .binary64 + px < Ordered.zero .binary64 + py) by omega,
          Nat.mod_eq_of_lt hpy64, Nat.min_eq_right (Nat.le_of_not_lt hlt)]
    -- Order `(a, b) = (max(|x|, |y|), min(|x|, |y|))` and match `max px py` / `min px py`
    let ax32 := wx.toNat % Format.binary32.sign
    let ay32 := wy.toNat % Format.binary32.sign
    let a := max ax32 ay32
    let b := min ax32 ay32
    have hpx_le_py_iff : ax32 ≤ ay32 → px ≤ py := fun hle => by
      have hv : value Format.binary32.n ax32 ≤ value Format.binary32.n ay32 := by
        rcases Nat.eq_or_lt_of_le hle with eq | lt
        · exact Nat.le_of_eq (congrArg _ eq)
        · exact Nat.le_of_lt (increasing Format.binary32.nt lt)
      have hsq : (value Format.binary32.n ax32 * 2 ^ f32ToF64Shift) ^ 2 ≤
          (value Format.binary32.n ay32 * 2 ^ f32ToF64Shift) ^ 2 := by
        rw [Nat.pow_two, Nat.pow_two]
        exact Nat.mul_le_mul (Nat.mul_le_mul_right _ hv) (Nat.mul_le_mul_right _ hv)
      rw [← hpx_val, ← hpy_val] at hsq
      have hv64 := Nat.le_of_mul_le_mul_right hsq (Nat.pow_pos (by decide))
      exact Nat.le_of_not_lt fun hgt => Nat.not_lt_of_le hv64 (increasing Format.binary64.nt hgt)
    have hpy_le_px_iff : ay32 ≤ ax32 → py ≤ px := fun hle => by
      have hv : value Format.binary32.n ay32 ≤ value Format.binary32.n ax32 := by
        rcases Nat.eq_or_lt_of_le hle with eq | lt
        · exact Nat.le_of_eq (congrArg _ eq)
        · exact Nat.le_of_lt (increasing Format.binary32.nt lt)
      have hsq : (value Format.binary32.n ay32 * 2 ^ f32ToF64Shift) ^ 2 ≤
          (value Format.binary32.n ax32 * 2 ^ f32ToF64Shift) ^ 2 := by
        rw [Nat.pow_two, Nat.pow_two]
        exact Nat.mul_le_mul (Nat.mul_le_mul_right _ hv) (Nat.mul_le_mul_right _ hv)
      rw [← hpy_val, ← hpx_val] at hsq
      have hv64 := Nat.le_of_mul_le_mul_right hsq (Nat.pow_pos (by decide))
      exact Nat.le_of_not_lt fun hgt => Nat.not_lt_of_le hv64 (increasing Format.binary64.nt hgt)
    have hpa_fin : max px py < Format.binary64.inf := by omega
    have hpb_fin : min px py < Format.binary64.inf := by omega
    have hpa_val : value Format.binary64.n (max px py) * 2 ^ Format.binary64.q =
        (value Format.binary32.n a * 2 ^ f32ToF64Shift) ^ 2 := by
      by_cases hle : ax32 ≤ ay32
      · rw [Nat.max_eq_right (hpx_le_py_iff hle), show a = ay32 from Nat.max_eq_right hle]; exact hpy_val
      · have hge : ay32 ≤ ax32 := Nat.le_of_not_ge hle
        rw [Nat.max_eq_left (hpy_le_px_iff hge), show a = ax32 from Nat.max_eq_left hge]; exact hpx_val
    have hpb_val : value Format.binary64.n (min px py) * 2 ^ Format.binary64.q =
        (value Format.binary32.n b * 2 ^ f32ToF64Shift) ^ 2 := by
      by_cases hle : ax32 ≤ ay32
      · rw [Nat.min_eq_left (hpx_le_py_iff hle), show b = ax32 from Nat.min_eq_left hle]; exact hpx_val
      · have hge : ay32 ≤ ax32 := Nat.le_of_not_ge hle
        rw [Nat.min_eq_right (hpy_le_px_iff hge), show b = ay32 from Nat.min_eq_right hge]; exact hpy_val
    have hba : b ≤ a := by dsimp only [a, b]; omega
    have har : a < r32 := by dsimp only [a, ax32, ay32]; omega
    have hpa_lt_m2 : value Format.binary64.n (max px py) < value Format.binary64.n m2 :=
      f32_widen_pa_lt_m2 hr0 har hpa_val hm2
    have hmax_bv : max64 (BitVec.ofNat 64 px) (BitVec.ofNat 64 py) = BitVec.ofNat 64 (max px py) :=
      BitVec.eq_of_toNat_eq (by rw [hmax_val, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hpa_fin (by decide))])
    have hmin_bv : min64 (BitVec.ofNat 64 px) (BitVec.ofNat 64 py) = BitVec.ofNat 64 (min px py) :=
      BitVec.eq_of_toNat_eq (by rw [hmin_val, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hpb_fin (by decide))])
    rw [hmax_bv, hmin_bv]
    have hsub_eq := sub64_pos_finite hm2_fin hpa_fin hpa_lt_m2
    have hdiff_fin : round .binary64 1 (value Format.binary64.n m2 - value Format.binary64.n (max px py)) <
        Format.binary64.inf := by
      have h1 : round .binary64 1 (value Format.binary64.n m2 - value Format.binary64.n (max px py)) ≤
          round .binary64 1 (value Format.binary64.n m2) :=
        round_mono .binary64 (by decide : 0 < 1) (by decide : 0 < 1)
          (by simpa only [Nat.one_mul] using Nat.sub_le (value Format.binary64.n m2) (value Format.binary64.n (max px py)))
      have h2 : round .binary64 1 (value Format.binary64.n m2) = m2 := by
        simpa using round_exact .binary64 (d := 1) (by decide) (Nat.le_of_lt hm2_fin)
      omega
    have hS_comm : value Format.binary32.n a ^ 2 + value Format.binary32.n b ^ 2 =
        value Format.binary32.n ax32 ^ 2 + value Format.binary32.n ay32 ^ 2 := by
      dsimp only [a, b]
      by_cases hle : ax32 ≤ ay32
      · rw [Nat.max_eq_right hle, Nat.min_eq_left hle, Nat.add_comm]
      · have hge : ay32 ≤ ax32 := Nat.le_of_not_ge hle
        rw [Nat.max_eq_left hge, Nat.min_eq_right hge]
    have hmag_eq_want : (decide (mag .binary32 (value Format.binary32.n a ^ 2 + value Format.binary32.n b ^ 2) < r32)) =
        ordLt .binary32 (hypot .binary32 qnan32 wx.toNat wy.toNat) r32 := by
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq, hwant_iff]
      have ⟨_, hck⟩ := mag_correct .binary32 (value Format.binary32.n ax32 ^ 2 + value Format.binary32.n ay32 ^ 2)
      have h1 := hck (r32 - 1) (by omega)
      rw [hS_comm]
      exact ⟨fun hlt => ⟨hbox.1, hbox.2, fun hab => by have := h1.mpr hab; omega⟩,
             fun ⟨_, _, hna⟩ => Nat.lt_of_not_ge fun hge => hna (h1.mp (by omega))⟩
    obtain ⟨heven, hodd⟩ := f32_widen_sterbenz_lt_exact hr0 hr hba har hpa_fin hm2_fin hpa_val hpb_val hm2
    constructor
    · intro hpar
      rw [← hmag_eq_want]
      apply Bool.eq_iff_iff.mpr
      rw [cmp64_lt_oq, decide_eq_true_eq, decide_eq_true_eq, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_trans hpb_fin (by decide)), hsub_eq,
        word_pos_finite .binary64 hpb_fin, word_pos_finite .binary64 hdiff_fin,
        heven (by omega)]
      omega
    · intro hpar
      rw [← hmag_eq_want]
      apply Bool.eq_iff_iff.mpr
      rw [cmp64_le_oq, decide_eq_true_eq, decide_eq_true_eq, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_trans hpb_fin (by decide)), hsub_eq,
        word_pos_finite .binary64 hpb_fin, word_pos_finite .binary64 hdiff_fin,
        hodd (by omega)]
      omega
  · -- Outside bounding box: `inbox = false` and `want = false`
    have hinbox : (cmp64 17 (f32ToF64 wx &&& BitVec.ofNat 64 0x7fffffffffffffff)
          (f32ToF64 (BitVec.ofNat 32 r32)) &&
        cmp64 17 (f32ToF64 wy &&& BitVec.ofNat 64 0x7fffffffffffffff)
          (f32ToF64 (BitVec.ofNat 32 r32))) = false := by
      cases hcx : cmp64 17 (f32ToF64 wx &&& BitVec.ofNat 64 0x7fffffffffffffff) (f32ToF64 (BitVec.ofNat 32 r32))
      · rfl
      · cases hcy : cmp64 17 (f32ToF64 wy &&& BitVec.ofNat 64 0x7fffffffffffffff) (f32ToF64 (BitVec.ofNat 32 r32))
        · rfl
        · exfalso; exact hbox ⟨hbox_x.mp hcx, hbox_y.mp hcy⟩
    have hwant : ordLt .binary32 (hypot .binary32 qnan32 wx.toNat wy.toNat) r32 = false := by
      cases hw : ordLt .binary32 (hypot .binary32 qnan32 wx.toNat wy.toNat) r32
      · rfl
      · exfalso
        have ⟨h1, h2, _⟩ := hwant_iff.mp hw
        exact hbox ⟨h1, h2⟩
    simp [hinbox, hwant]

private theorem buildMask8_and_ffff (f : Fin 8 → Bool) :
    buildMask8 f &&& BitVec.ofNat 64 0xffff = buildMask8 f := by
  have hlt : (buildMask8 f).toNat < 256 := by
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
            have hlt1 : 1 <<< x.val < 256 := by
              rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) hx
            rw [show 1 % 2 ^ 64 = 1 from rfl, Nat.mod_eq_of_lt (by omega : 1 <<< x.val < 2 ^ 64)]
            exact hlt1
          exact Nat.or_lt_two_pow (n := 8) h hsh
        · exact h
    exact hfold (List.finRange 8) 0 (by decide)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat]
  change (buildMask8 f).toNat &&& (2 ^ 16 - 1) = (buildMask8 f).toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]

/-- **End-to-End Machine-Code Verification of `as_if_hypotf_lt_f64_block8` (130 bytes)**:
For ANY initial machine state `s` with valid inputs `(x, y)` (32 bytes readable each),
valid stack, `xmm0 = f32ToF64 r32`, `xmm1 = m2` (exact squared midpoint of `r32`),
and `edx` matching `r32 % 2` parity:
- Execution terminates uniquely (`Run bytesF64Block8 p s s'`) with `Core.Returns s s'`,
- Memory is completely unmodified (`s'.mem = s.mem`),
- For ALL 8 lanes `i : Fin 8` and ALL `2^64` IEEE-754 input pairs `(x[i], y[i])`:
  bit `i` of `RAX` equals exact IEEE-754 `hypotf(x[i], y[i]) < r32`! -/
private theorem eval_ops0_summary (s : Machine) :
    let s1 := eval s ops_0
    let r64 := (s.zmm z0).toQWord ⟨0, by decide⟩
    let m2v := (s.zmm z1).toQWord ⟨0, by decide⟩
    let ax : Fin 8 → QWord := fun i =>
      f32ToF64 (readD s.mem ((s.reg rdi).toNat + 4 * i.val)) &&& BitVec.ofNat 64 0x7fffffffffffffff
    let ay : Fin 8 → QWord := fun i =>
      f32ToF64 (readD s.mem ((s.reg rsi).toNat + 4 * i.val)) &&& BitVec.ofNat 64 0x7fffffffffffffff
    let x2 : Fin 8 → QWord := fun i => mul64 (ax i) (ax i)
    let y2 : Fin 8 → QWord := fun i => mul64 (ay i) (ay i)
    (∀ reg : Reg, reg ≠ rax → s1.reg reg = s.reg reg) ∧
    s1.mem = s.mem ∧
    s1.mxcsr = s.mxcsr ∧
    s1.zf = (((s.reg rdx).setWidth 32 &&& (s.reg rdx).setWidth 32) == 0) ∧
    (∀ i : Fin 8, (s1.zmm z1).toQWord i = sub64 m2v (max64 (x2 i) (y2 i))) ∧
    (∀ i : Fin 8, (s1.zmm z5).toQWord i = min64 (x2 i) (y2 i)) ∧
    (∀ i : Fin 8, (s1.k k1).getLsbD i.val = (cmp64 17 (ax i) r64 && cmp64 17 (ay i) r64)) := by
  dsimp only
  simp [ops_0, eval, ISA.step, evalAddr_addrOf, evalVecSrc, applyMask64, maskActive,
    ZVal.broadcast64, ZVal.toQWord_ofQWord, fpBin64, intVec64, buildMask8_bit,
    k0, k1, z0, z1, z2, z3, z4, z5, rdi, rsi, rdx, rax]
  intro reg hne
  simp [hne]

theorem f64_block8_correct (s : Machine) (p : Permissions)
    {r32 m2 : Nat} (hr0 : 0 < r32) (hr : r32 < Format.binary32.inf)
    (hm2_fin : m2 < Format.binary64.inf)
    (hm2 : 4 * (value Format.binary64.n m2 * 2 ^ Format.binary64.q) =
      midpoint4 Format.binary32.n (r32 - 1) * (2 ^ f32ToF64Shift) ^ 2)
    (hpx : ∀ i : Fin 8, p.read ((s.reg rdi).toNat + 4 * i.val) 4)
    (hpy : ∀ i : Fin 8, p.read ((s.reg rsi).toNat + 4 * i.val) 4)
    (hstk : p.stack (s.reg rsp).toNat)
    (hr_reg : (s.zmm z0).toQWord ⟨0, by decide⟩ = f32ToF64 (BitVec.ofNat 32 r32))
    (hm2_reg : (s.zmm z1).toQWord ⟨0, by decide⟩ = BitVec.ofNat 64 m2)
    (hpar : (s.reg rdx).toNat % 2 ^ 32 = 0 ↔ r32 % 2 = 0) :
    ∃ t, ISA.Run p bytesF64Block8 0 s t ∧
      Returns s.toCore t.toCore ∧
      t.mem = s.mem ∧
      ∀ i : Fin 8,
        (t.reg rax).getLsbD i.val =
          HypotCompare.ordLt .binary32
            (Hypot.hypot .binary32 qnan32
              (readD s.mem ((s.reg rdi).toNat + 4 * i.val)).toNat
              (readD s.mem ((s.reg rsi).toNat + 4 * i.val)).toNat)
            r32 := by
  let s1 := eval s ops_0
  have hsafe0 : Safe p s ops_0 := by
    simp only [ops_0, Safe, Allowed, AllowedSrc, evalAddr_addrOf, ISA.step, maskActive,
      putZMM_reg, ↓reduceIte]
    exact ⟨fun i _ => hpx i, fun i _ => hpy i, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  obtain ⟨hreg1, hmem1, hmxcsr1, hzf0, hz1, hz5, hk1⟩ := eval_ops0_summary s
  rw [hr_reg] at hk1
  rw [hm2_reg] at hz1
  have hzf : s1.zf = decide ((s.reg rdx).toNat % 2 ^ 32 = 0) := by
    rw [hzf0, BitVec.and_self]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      simpa [BitVec.toNat_setWidth] using this
    · intro h
      apply BitVec.eq_of_toNat_eq
      simpa [BitVec.toNat_setWidth] using h
  by_cases hmod : r32 % 2 = 0
  · have hzf_true : s1.zf = true := by rw [hzf, decide_eq_true_eq]; exact hpar.mpr hmod
    have htak : taken s1 .nz = false := by simp [taken, hzf_true]
    let s2 := eval s1 ops_even
    let t := { s2 with toCore := s2.toCore.ret }
    have hsafe2 : Safe p s1 ops_even := by
      simp [ops_even, Safe, Allowed, AllowedSrc]
    have hreg2 : ∀ reg : Reg, reg ≠ rax → s2.reg reg = s1.reg reg := by
      intro reg hne
      simp [s2, ops_even, eval, ISA.step, hne]
    have hrsp2 : s2.reg rsp = s.reg rsp := by
      rw [hreg2 rsp (by decide), hreg1 rsp (by decide)]
    have hmem2 : s2.mem = s.mem := hmem1
    have hmxcsr2 : s2.mxcsr = s.mxcsr := hmxcsr1
    refine ⟨t, ?_, ?_, hmem2, ?_⟩
    · refine ISA.Run.jcc decode_0 hsafe0 ?_
      change ISA.Run p bytesF64Block8 (if taken s1 .nz then 115 else 100) s1 t
      rw [htak]; exact ISA.Run.ret decode_100 hsafe2 (by rwa [hrsp2])
    · refine ⟨?_, ?_, hmxcsr2, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [t, Core.ret, Core.write, hrsp2]
      · simp [t, Core.ret, Core.write, hrsp2, hmem2]
      · simp only [t, Core.ret, Core.write, show rbx ≠ rsp by decide, ↓reduceIte]; exact (hreg2 rbx (by decide)).trans (hreg1 rbx (by decide))
      · simp only [t, Core.ret, Core.write, show rbp ≠ rsp by decide, ↓reduceIte]; exact (hreg2 rbp (by decide)).trans (hreg1 rbp (by decide))
      · simp only [t, Core.ret, Core.write, show (12 : Reg) ≠ rsp by decide, ↓reduceIte]; exact (hreg2 12 (by decide)).trans (hreg1 12 (by decide))
      · simp only [t, Core.ret, Core.write, show (13 : Reg) ≠ rsp by decide, ↓reduceIte]; exact (hreg2 13 (by decide)).trans (hreg1 13 (by decide))
      · simp only [t, Core.ret, Core.write, show (14 : Reg) ≠ rsp by decide, ↓reduceIte]; exact (hreg2 14 (by decide)).trans (hreg1 14 (by decide))
      · simp only [t, Core.ret, Core.write, show (15 : Reg) ≠ rsp by decide, ↓reduceIte]; exact (hreg2 15 (by decide)).trans (hreg1 15 (by decide))
    · intro i
      have hrax : t.reg rax = buildMask8 (fun j : Fin 8 =>
          (s1.k k1).getLsbD j.val && cmp64 17 ((s1.zmm z5).toQWord j) ((s1.zmm z1).toQWord j)) := by
        simp [t, s2, ops_even, eval, ISA.step, Core.ret, Core.write, evalVecSrc, maskActive,
          k1, k2, z1, z5, rax, rsp, buildMask8_and_ffff]
      rw [hrax, buildMask8_bit, hk1 i, hz5 i, hz1 i]
      exact (lane_f64_sterbenz_exact hr0 hr hm2_fin hm2 _ _).1 hmod
  · have hodd : r32 % 2 = 1 := by omega
    have hzf_false : s1.zf = false := by
      rw [hzf, decide_eq_false_iff_not]; exact fun h => hmod (hpar.mp h)
    have htak : taken s1 .nz = true := by simp [taken, hzf_false]
    let s2 := eval s1 ops_odd
    let t := { s2 with toCore := s2.toCore.ret }
    have hsafe2 : Safe p s1 ops_odd := by
      simp [ops_odd, Safe, Allowed, AllowedSrc]
    have hreg2 : ∀ reg : Reg, reg ≠ rax → s2.reg reg = s1.reg reg := by
      intro reg hne
      simp [s2, ops_odd, eval, ISA.step, hne]
    have hrsp2 : s2.reg rsp = s.reg rsp := by
      rw [hreg2 rsp (by decide), hreg1 rsp (by decide)]
    have hmem2 : s2.mem = s.mem := hmem1
    have hmxcsr2 : s2.mxcsr = s.mxcsr := hmxcsr1
    refine ⟨t, ?_, ?_, hmem2, ?_⟩
    · refine ISA.Run.jcc decode_0 hsafe0 ?_
      change ISA.Run p bytesF64Block8 (if taken s1 .nz then 115 else 100) s1 t
      rw [htak]; exact ISA.Run.ret decode_115 hsafe2 (by rwa [hrsp2])
    · refine ⟨?_, ?_, hmxcsr2, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [t, Core.ret, Core.write, hrsp2]
      · simp [t, Core.ret, Core.write, hrsp2, hmem2]
      · simp only [t, Core.ret, Core.write, show rbx ≠ rsp by decide, ↓reduceIte]; exact (hreg2 rbx (by decide)).trans (hreg1 rbx (by decide))
      · simp only [t, Core.ret, Core.write, show rbp ≠ rsp by decide, ↓reduceIte]; exact (hreg2 rbp (by decide)).trans (hreg1 rbp (by decide))
      · simp only [t, Core.ret, Core.write, show (12 : Reg) ≠ rsp by decide, ↓reduceIte]; exact (hreg2 12 (by decide)).trans (hreg1 12 (by decide))
      · simp only [t, Core.ret, Core.write, show (13 : Reg) ≠ rsp by decide, ↓reduceIte]; exact (hreg2 13 (by decide)).trans (hreg1 13 (by decide))
      · simp only [t, Core.ret, Core.write, show (14 : Reg) ≠ rsp by decide, ↓reduceIte]; exact (hreg2 14 (by decide)).trans (hreg1 14 (by decide))
      · simp only [t, Core.ret, Core.write, show (15 : Reg) ≠ rsp by decide, ↓reduceIte]; exact (hreg2 15 (by decide)).trans (hreg1 15 (by decide))
    · intro i
      have hrax : t.reg rax = buildMask8 (fun j : Fin 8 =>
          (s1.k k1).getLsbD j.val && cmp64 18 ((s1.zmm z5).toQWord j) ((s1.zmm z1).toQWord j)) := by
        simp [t, s2, ops_odd, eval, ISA.step, Core.ret, Core.write, evalVecSrc, maskActive,
          k1, k2, z1, z5, rax, rsp, buildMask8_and_ffff]
      rw [hrax, buildMask8_bit, hk1 i, hz5 i, hz1 i]
      exact (lane_f64_sterbenz_exact hr0 hr hm2_fin hm2 _ _).2 hodd

end AsIf.X86.HypotF64Block
